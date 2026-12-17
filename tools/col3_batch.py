#!/usr/bin/env python3
"""
Automated 3-coloring UNSAT Lean 4 proof generator & submitter for pequalnp:
  ∀ (E : List (ℕ × ℕ)), E = [...] → ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
Uses S_3 symmetry breaking on optimal edge + unit-propagation/MRV refutation tree
verified in pure kernel `decide` — zero sorry, standard axioms only.
"""
import ast, json, os, re, subprocess, sys

def solve_3col(E, n, max_nodes=2500, top_edges=15):
    adj = [[] for _ in range(n)]
    for u, v in E:
        adj[u].append(v)
        adj[v].append(u)

    def rec(col, budget):
        if budget <= 0:
            return None, 0
        for u, v in E:
            if col[u] is not None and col[v] is not None and col[u] == col[v]:
                return ("clash", u, v), 1
        for v in range(n):
            if col[v] is not None:
                continue
            used = {}
            for u in adj[v]:
                if col[u] is not None:
                    used[col[u]] = u
            if len(used) >= 2:
                keys = list(used.keys())[:2]
                c = (set([0, 1, 2]) - set(keys)).pop()
                col2 = list(col)
                col2[v] = c
                sub, cnt = rec(col2, budget - 1)
                if sub is None or sub[0] == "SAT":
                    return sub, 0
                return ("force", v, c, used[keys[0]], used[keys[1]], sub), cnt + 1
        cands = [v for v in range(n) if col[v] is None]
        if not cands:
            return ("SAT", col), 0
        v = max(cands, key=lambda x: (len({col[u] for u in adj[x] if col[u] is not None}), len(adj[x])))
        subs, tot = [], 1
        rem = budget - 1
        for c in range(3):
            col2 = list(col)
            col2[v] = c
            sub, cnt = rec(col2, rem)
            if sub is None or sub[0] == "SAT":
                return sub, 0
            subs.append(sub)
            tot += cnt
            rem -= cnt
        return ("split", v, subs[0], subs[1], subs[2]), tot

    # Try top 15 edges by degree sum (fast and finds tiny trees)
    edges_sorted = sorted(E, key=lambda e: len(adj[e[0]]) + len(adj[e[1]]), reverse=True)
    best = None
    for u, v in edges_sorted[:top_edges]:
        col = [None] * n
        col[u] = 0
        col[v] = 1
        limit = (best[0] - 1) if best is not None else max_nodes
        t, cnt = rec(col, limit)
        if t is not None and t[0] == "SAT":
            return None
        if t is not None and (best is None or cnt < best[0]):
            best = (cnt, u, v, t)
            if cnt <= 20:
                break
    return best

def fmt_cert(t):
    if t[0] == "clash":
        return f"(.clash {t[1]} {t[2]})"
    elif t[0] == "force":
        return f"(.force {t[1]} {t[2]} {t[3]} {t[4]} {fmt_cert(t[5])})"
    else:
        return f"(.split {t[1]} {fmt_cert(t[2])} {fmt_cert(t[3])} {fmt_cert(t[4])})"

def render_lean(mod, E_str, n, u0, v0, cert_str, thm_header):
    ns = f"PEqualNP.Outside.{mod}"
    return f"""import Mathlib
import PEqualNP.Defs

namespace {ns}

private def edges : List (ℕ × ℕ) :=
  {E_str}

private def hasEdge (u v : ℕ) : Bool :=
  edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private inductive Cert where
  | clash (u v : ℕ)
  | force (v : ℕ) (c : Fin 3) (u1 u2 : ℕ) (k : Cert)
  | split (v : ℕ) (k0 k1 k2 : Cert)

private def checkCert (a : List (Option (Fin 3))) : Cert → Bool
  | .clash u v =>
      hasEdge u v &&
      match a.getD u none, a.getD v none with
      | some c1, some c2 => c1 == c2
      | _, _ => false
  | .force v c u1 u2 k =>
      hasEdge v u1 && hasEdge v u2 &&
      match a.getD u1 none, a.getD u2 none with
      | some c1, some c2 =>
          c1 != c && c2 != c && c1 != c2 &&
          checkCert (a.set v (some c)) k
      | _, _ => false
  | .split v k0 k1 k2 =>
      checkCert (a.set v (some 0)) k0 &&
      checkCert (a.set v (some 1)) k1 &&
      checkCert (a.set v (some 2)) k2

private lemma hasEdge_ne {{col : ℕ → Fin 3}} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2)
    {{u v : ℕ}} (h : hasEdge u v = true) : col u ≠ col v := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hcol e he
  · exact (hcol e he).symm

private lemma set_agree {{col : ℕ → Fin 3}} {{a : List (Option (Fin 3))}} {{v : ℕ}} {{c : Fin 3}}
    (ha : ∀ i ci, a.getD i none = some ci → col i = ci) (hv : col v = c) :
    ∀ i ci, (a.set v (some c)).getD i none = some ci → col i = ci := by
  intro i ci hi
  by_cases hlt : i < a.length
  · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set] at hi
    split_ifs at hi with hvi
    · injection hi with h; exact hvi ▸ h ▸ hv
    · exact ha i ci (by rw [List.getD_eq_getElem _ _ hlt]; exact hi)
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi

private lemma fin3_forced (x c c1 c2 : Fin 3) (h1 : x ≠ c1) (h2 : x ≠ c2)
    (hc1 : c1 ≠ c) (hc2 : c2 ≠ c) (h12 : c1 ≠ c2) : x = c := by
  fin_cases x <;> fin_cases c <;> fin_cases c1 <;> fin_cases c2 <;> simp_all

private lemma checkCert_sound {{col : ℕ → Fin 3}} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2) :
    ∀ (cert : Cert) (a : List (Option (Fin 3))),
      (∀ i ci, a.getD i none = some ci → col i = ci) →
      checkCert a cert = true → False := by
  intro cert
  induction cert with
  | clash u v =>
      intro a ha hc
      simp only [checkCert, Bool.and_eq_true] at hc
      have hne := hasEdge_ne hcol hc.1
      cases hu : a.getD u none with
      | none => rw [hu] at hc; cases hc.2
      | some c1 =>
          cases hv : a.getD v none with
          | none => rw [hu, hv] at hc; cases hc.2
          | some c2 =>
              rw [hu, hv] at hc
              have heq : c1 = c2 := beq_iff_eq.mp hc.2
              exact hne ((ha u c1 hu).trans (heq.trans (ha v c2 hv).symm))
  | force v c u1 u2 k ih =>
      intro a ha hc
      simp only [checkCert, Bool.and_eq_true] at hc
      rcases hc with ⟨⟨he1, he2⟩, hrest⟩
      cases hu1 : a.getD u1 none with
      | none => rw [hu1] at hrest; cases hrest
      | some c1 =>
          cases hu2 : a.getD u2 none with
          | none => rw [hu1, hu2] at hrest; cases hrest
          | some c2 =>
              rw [hu1, hu2] at hrest
              simp only [Bool.and_eq_true, bne_iff_ne] at hrest
              rcases hrest with ⟨⟨⟨hne1, hne2⟩, hne12⟩, hk⟩
              have hv1 : col v ≠ c1 := by rw [← ha u1 c1 hu1]; exact hasEdge_ne hcol he1
              have hv2 : col v ≠ c2 := by rw [← ha u2 c2 hu2]; exact hasEdge_ne hcol he2
              have hcv : col v = c := fin3_forced (col v) c c1 c2 hv1 hv2 hne1 hne2 hne12
              exact ih (a.set v (some c)) (set_agree ha hcv) hk
  | split v k0 k1 k2 ih0 ih1 ih2 =>
      intro a ha hc
      simp only [checkCert, Bool.and_eq_true] at hc
      rcases hc with ⟨⟨h0, h1⟩, h2⟩
      match hv : col v with
      | ⟨0, _⟩ => exact ih0 (a.set v (some 0)) (set_agree ha hv) h0
      | ⟨1, _⟩ => exact ih1 (a.set v (some 1)) (set_agree ha hv) h1
      | ⟨2, _⟩ => exact ih2 (a.set v (some 2)) (set_agree ha hv) h2

private def initAssign : List (Option (Fin 3)) :=
  ((List.replicate {n} none).set {u0} (some 0)).set {v0} (some 1)

private def mainCert : Cert :=
  {cert_str}

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end {ns}

{thm_header}
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ {ns}.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : {ns}.hasEdge {u0} {v0} = true := by decide
  have hne0 : col {u0} ≠ col {v0} := {ns}.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col {u0} then 0 else if col v = col {v0} then 1 else 2
  have hcol' : ∀ e ∈ {ns}.edges, col' e.1 ≠ col' e.2 := fun e he =>
    {ns}.perm_ne (col {u0}) (col {v0}) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' {u0} = 0 := by simp [col']
  have hv0 : col' {v0} = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate {n} (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < {n}
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, {ns}.initAssign.getD i none = some ci → col' i = ci :=
    {ns}.set_agree ({ns}.set_agree hbase_agree hu0) hv0
  exact {ns}.checkCert_sound hcol' {ns}.mainCert {ns}.initAssign hinit_agree {ns}.mainCert_ok
"""

def process_one(repo_dir, sid, archive_dir, precomputed=None):
    env = os.environ.copy()
    env["PNP_MODEL"] = "gemini-4-neon"
    pr_out = subprocess.check_output(
        ["gh", "pr", "list", "--repo", "open-goat/pequalnp-proofs", "--state", "all",
         "--search", f"{sid} in:title", "--json", "number"],
        text=True,
    )
    if json.loads(pr_out):
        print(f"[SKIP] {sid}: PR already exists", flush=True)
        return "skip_pr"
    subprocess.run(["git", "-C", repo_dir, "checkout", "--detach", "upstream/main"],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    res = subprocess.run(
        ["tools/pnp.sh", "next", "--proof-of", sid],
        cwd=repo_dir, env=env, text=True, capture_output=True
    )
    out = res.stdout + res.stderr
    if "LEASE " not in out:
        print(f"[NO_LEASE] {sid}: {out.strip().splitlines()[-1] if out.strip() else 'empty'}", flush=True)
        return "no_lease"
    m_pts = re.search(r"TERMS\s+.*", out)
    terms = m_pts.group(0) if m_pts else ""
    mod = sid.replace("-", "_")
    fpath = os.path.join(repo_dir, "lean", "PEqualNP", "Outside", f"{mod}.lean")
    with open(fpath) as f:
        skel = f.read()
    m_E = re.search(r"E = (\[.*?\]) →", skel, re.S)
    if not m_E:
        print(f"[NOT_3COL] {sid}: releasing!", flush=True)
        subprocess.run(["tools/pnp.sh", "release", sid, "other"], cwd=repo_dir, env=env)
        os.remove(fpath)
        return "not_3col"
    E_str = m_E.group(1)
    E = ast.literal_eval(E_str)
    n = max(max(u, v) for u, v in E) + 1
    if precomputed is not None:
        best = (precomputed["cnt"], precomputed["u0"], precomputed["v0"], precomputed["tree"])
    else:
        best = solve_3col(E, n, max_nodes=2500)
    if best is None:
        print(f"[TOO_BIG] {sid}: n={n}, releasing!", flush=True)
        subprocess.run(["tools/pnp.sh", "release", sid, "other"], cwd=repo_dir, env=env)
        os.remove(fpath)
        return "too_big"
    cnt, u0, v0, tree = best
    idx_thm = skel.index(f"theorem PEqualNP.Outside.{mod}")
    thm_header = skel[idx_thm:skel.index(":= by", idx_thm) + 5]
    lean_src = render_lean(mod, E_str, n, u0, v0, fmt_cert(tree), thm_header)
    with open(fpath, "w") as f:
        f.write(lean_src)
    chk = subprocess.run(
        ["flock", "/tmp/pnp-lake.lock", "tools/pnp.sh", "check", sid],
        cwd=repo_dir, env=env, text=True, capture_output=True
    )
    if chk.returncode != 0:
        print(f"[CHECK_FAIL] {sid}:\n{(chk.stdout + chk.stderr)[-1000:]}", flush=True)
        subprocess.run(["tools/pnp.sh", "release", sid, "other"], cwd=repo_dir, env=env)
        os.remove(fpath)
        return "check_fail"
    sub = subprocess.run(
        ["/home/spinoza/github/research/ledgers/pequalnp/ledger/tools/submit.sh", sid, repo_dir],
        cwd=repo_dir, env=env, text=True, capture_output=True
    )
    sub_out = sub.stdout + sub.stderr
    if sub.returncode != 0:
        print(f"[SUBMIT_FAIL] {sid}:\n{sub_out[-600:]}", flush=True)
        return "submit_fail"
    m_pr = re.search(r"https://github\.com/open-goat/pequalnp-proofs/pull/\d+", sub_out)
    pr_url = m_pr.group(0) if m_pr else "?"
    os.makedirs(archive_dir, exist_ok=True)
    with open(os.path.join(archive_dir, f"{mod}.lean"), "w") as f:
        f.write(lean_src)
    subprocess.run(["git", "-C", repo_dir, "checkout", "--detach", "upstream/main"],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    print(f"[SUBMITTED] {sid} (n={n}, cert={cnt}) {terms} -> {pr_url}", flush=True)
    return pr_url

if __name__ == "__main__":
    repo_dir = sys.argv[1]
    archive_dir = "/home/spinoza/github/research/ledgers/pequalnp/ledger/proofs/submitted"
    sids = sys.argv[2:]
    for sid in sids:
        r = process_one(repo_dir, sid, archive_dir)
        if r == "check_fail" or r == "submit_fail":
            sys.exit(1)
