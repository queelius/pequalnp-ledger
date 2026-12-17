#!/usr/bin/env python3
"""
Pure List-Bool branch-and-prune Lean 4 proof generator for NO-two-walker instances
of any size (n = 5..25):
  ¬ (∃ p q : ℕ → ℕ, p 0 = p0 ∧ q 0 = q0 ∧
        (∀ i, p (i+1) ∈ N.getD (p i) [] ∧ q (i+1) ∈ N.getD (q i) []) ∧
        (∀ i j, p i ≠ q j))
Uses explicit dead-end elimination (dropP/dropQ) + case split (split v k1 k2) over
List Bool — ZERO Nat.pow/div/mod arithmetic, shallow recursion, pure kernel `decide`.
"""
import ast, json, os, re, subprocess, sys

def parse_nowalk_skeleton(text):
    m_mod = re.search(r"theorem\s+PEqualNP\.Outside\.(L_[A-Za-z0-9_]+)\s*:", text)
    mod = m_mod.group(1)
    m_N = re.search(r"let N : List \(List ℕ\) := (\[\[.*?\]\])", text, re.S)
    N_str = m_N.group(1)
    N = ast.literal_eval(N_str)
    m_pq = re.search(r"p 0 = (\d+)\s*∧\s*q 0 = (\d+)", text)
    p0, q0 = int(m_pq.group(1)), int(m_pq.group(2))
    idx_thm = text.index(f"theorem PEqualNP.Outside.{mod}")
    idx_by = text.index(":= by", idx_thm)
    thm_header = text[idx_thm:idx_by + len(":= by")]
    return mod, N, p0, q0, thm_header, N_str

def prune_trace(N, mask):
    """Return (final_mask, list_of_dropped_vertices_in_order)."""
    n = len(N)
    drops = []
    changed = True
    while changed:
        changed = False
        for v in range(n):
            if (mask >> v) & 1:
                if not any((mask >> u) & 1 for u in N[v]):
                    mask &= ~(1 << v)
                    drops.append(v)
                    changed = True
    return mask, drops

def wrap_drops(kind, drops, inner):
    cur = inner
    for v in reversed(drops):
        cur = (kind, v, cur)
    return cur

def solve_cert(N, p0, q0, A, B, budget=800):
    if budget <= 0:
        return None, 0
    A, dA = prune_trace(N, A)
    if not ((A >> p0) & 1):
        return wrap_drops("dropP", dA, ("deadP",)), len(dA) + 1
    B, dB = prune_trace(N, B)
    if not ((B >> q0) & 1):
        return wrap_drops("dropP", dA, wrap_drops("dropQ", dB, ("deadQ",))), len(dA) + len(dB) + 1

    n = len(N)
    both = A & B
    prefix_cost = len(dA) + len(dB)
    rem = budget - prefix_cost - 1
    if rem <= 0:
        return None, 0

    # Check mandatory vertices first
    for v in range(n):
        if (both >> v) & 1:
            A1, d1 = prune_trace(N, A & ~(1 << v))
            if not ((A1 >> p0) & 1):
                sub, cnt = solve_cert(N, p0, q0, A, B & ~(1 << v), rem - len(d1) - 1)
                if sub is None:
                    return None, 0
                node = ("split", v, wrap_drops("dropP", d1, ("deadP",)), sub)
                return wrap_drops("dropP", dA, wrap_drops("dropQ", dB, node)), prefix_cost + 1 + len(d1) + 1 + cnt
            B2, d2 = prune_trace(N, B & ~(1 << v))
            if not ((B2 >> q0) & 1):
                sub, cnt = solve_cert(N, p0, q0, A & ~(1 << v), B, rem - len(d2) - 1)
                if sub is None:
                    return None, 0
                node = ("split", v, sub, wrap_drops("dropQ", d2, ("deadQ",)))
                return wrap_drops("dropP", dA, wrap_drops("dropQ", dB, node)), prefix_cost + 1 + len(d2) + 1 + cnt

    cands = [v for v in range(n) if (both >> v) & 1]
    if not cands:
        return None, 0

    def score(v):
        A1, _ = prune_trace(N, A & ~(1 << v))
        B2, _ = prune_trace(N, B & ~(1 << v))
        return A1.bit_count() + B2.bit_count()

    v = min(cands, key=score)
    s1, c1 = solve_cert(N, p0, q0, A & ~(1 << v), B, rem)
    if s1 is None:
        return None, 0
    s2, c2 = solve_cert(N, p0, q0, A, B & ~(1 << v), rem - c1)
    if s2 is None:
        return None, 0
    node = ("split", v, s1, s2)
    return wrap_drops("dropP", dA, wrap_drops("dropQ", dB, node)), prefix_cost + 1 + c1 + c2

def fmt_cert(t):
    if t[0] == "deadP":
        return ".deadP"
    elif t[0] == "deadQ":
        return ".deadQ"
    elif t[0] == "dropP":
        return f"(.dropP {t[1]} {fmt_cert(t[2])})"
    elif t[0] == "dropQ":
        return f"(.dropQ {t[1]} {fmt_cert(t[2])})"
    else:
        return f"(.split {t[1]} {fmt_cert(t[2])} {fmt_cert(t[3])})"

def render_lean(mod, N_str, n, p0, q0, cert_str, thm_header):
    ns = f"PEqualNP.Outside.{mod}"
    return f"""import Mathlib
import PEqualNP.Defs

namespace {ns}

private def N : List (List ℕ) := {N_str}

private inductive Cert where
  | deadP
  | deadQ
  | dropP (v : ℕ) (k : Cert)
  | dropQ (v : ℕ) (k : Cert)
  | split (v : ℕ) (k1 k2 : Cert)

private def checkCert (p0 q0 : ℕ) (A B : List Bool) : Cert → Bool
  | .deadP => !(A.getD p0 false)
  | .deadQ => !(B.getD q0 false)
  | .dropP v k =>
      (N.getD v []).all (fun u => !(A.getD u false)) &&
      checkCert p0 q0 (A.set v false) B k
  | .dropQ v k =>
      (N.getD v []).all (fun u => !(B.getD u false)) &&
      checkCert p0 q0 A (B.set v false) k
  | .split v k1 k2 =>
      checkCert p0 q0 (A.set v false) B k1 &&
      checkCert p0 q0 A (B.set v false) k2

private def initA : List Bool := (List.replicate {n} true).set {q0} false
private def initB : List Bool := (List.replicate {n} true).set {p0} false

private def mainCert : Cert :=
  {cert_str}

private lemma mainCert_ok : checkCert {p0} {q0} initA initB mainCert = true := by
  decide

private lemma set_false_ok {{A : List Bool}} {{f : ℕ → Bool}} {{v : ℕ}}
    (hA : ∀ u, f u = true → A.getD u false = true) (hfv : f v = false) :
    ∀ u, f u = true → (A.set v false).getD u false = true := by
  intro u hfu
  have huv : u ≠ v := by rintro rfl; rw [hfv] at hfu; cases hfu
  have h1 := hA u hfu
  by_cases hlt : u < A.length
  · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set]
    rw [if_neg (Ne.symm huv), ← List.getD_eq_getElem _ _ hlt]
    exact h1
  · rw [List.getD_eq_default _ _ (by omega)] at h1; cases h1

private lemma checkCert_sound (fp fq : ℕ → Bool) (p0 q0 : ℕ)
    (hp0 : fp p0 = true) (hq0 : fq q0 = true)
    (hdisj : ∀ v, fp v = true → fq v = true → False)
    (hcp : ∀ v, fp v = true → ∃ u ∈ N.getD v [], fp u = true)
    (hcq : ∀ v, fq v = true → ∃ u ∈ N.getD v [], fq u = true) :
    ∀ (cert : Cert) (A B : List Bool),
      (∀ u, fp u = true → A.getD u false = true) →
      (∀ u, fq u = true → B.getD u false = true) →
      checkCert p0 q0 A B cert = true → False := by
  intro cert
  induction cert with
  | deadP =>
      intro A B hA _ hc
      simp only [checkCert, Bool.not_eq_true'] at hc
      have := hA p0 hp0; rw [hc] at this; cases this
  | deadQ =>
      intro A B _ hB hc
      simp only [checkCert, Bool.not_eq_true'] at hc
      have := hB q0 hq0; rw [hc] at this; cases this
  | dropP v k ih =>
      intro A B hA hB hc
      simp only [checkCert, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
      have hfv : fp v = false := by
        cases h : fp v
        · rfl
        · rcases hcp v h with ⟨u, hu_mem, hu_f⟩
          have h1 := hc.1 u hu_mem
          have h2 := hA u hu_f
          rw [h1] at h2; cases h2
      exact ih (A.set v false) B (set_false_ok hA hfv) hB hc.2
  | dropQ v k ih =>
      intro A B hA hB hc
      simp only [checkCert, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
      have hfv : fq v = false := by
        cases h : fq v
        · rfl
        · rcases hcq v h with ⟨u, hu_mem, hu_f⟩
          have h1 := hc.1 u hu_mem
          have h2 := hB u hu_f
          rw [h1] at h2; cases h2
      exact ih A (B.set v false) hA (set_false_ok hB hfv) hc.2
  | split v k1 k2 ih1 ih2 =>
      intro A B hA hB hc
      simp only [checkCert, Bool.and_eq_true] at hc
      cases hfv : fp v with
      | false => exact ih1 (A.set v false) B (set_false_ok hA hfv) hB hc.1
      | true =>
          have hfqv : fq v = false := by
            cases h : fq v
            · rfl
            · exact absurd h (fun hh => hdisj v hfv hh)
          exact ih2 A (B.set v false) hA (set_false_ok hB hfqv) hc.2

private lemma N_bounds : ∀ v ∈ List.range N.length, ∀ u ∈ N.getD v [], u < N.length := by
  decide

private lemma walk_lt {{w : ℕ → ℕ}} (hw0 : w 0 < N.length)
    (hstep : ∀ i, w (i + 1) ∈ N.getD (w i) []) : ∀ i, w i < N.length := by
  intro i
  induction i with
  | zero => exact hw0
  | succ i ih => exact N_bounds (w i) (List.mem_range.mpr ih) (w (i + 1)) (hstep i)

end {ns}

{thm_header}
  classical
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hp0_lt : {p0} < {ns}.N.length := by decide
  have hq0_lt : {q0} < {ns}.N.length := by decide
  have hp_lt : ∀ i, p i < {ns}.N.length :=
    {ns}.walk_lt (by rw [hp0]; exact hp0_lt) (fun i => (hstep i).1)
  have hq_lt : ∀ j, q j < {ns}.N.length :=
    {ns}.walk_lt (by rw [hq0]; exact hq0_lt) (fun j => (hstep j).2)
  let fp : ℕ → Bool := fun v => decide (∃ i, p i = v)
  let fq : ℕ → Bool := fun v => decide (∃ j, q j = v)
  have hfp_p0 : fp {p0} = true := decide_eq_true ⟨0, hp0⟩
  have hfq_q0 : fq {q0} = true := decide_eq_true ⟨0, hq0⟩
  have hfpq_disj : ∀ v, fp v = true → fq v = true → False := by
    intro v h1 h2
    rw [decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨i, hi⟩
    rcases h2 with ⟨j, hj⟩
    exact hdisj i j (hi.trans hj.symm)
  have hfp_closed : ∀ v, fp v = true → ∃ u ∈ {ns}.N.getD v [], fp u = true := by
    intro v hfv
    rw [decide_eq_true_eq] at hfv
    rcases hfv with ⟨i, hi⟩
    exact ⟨p (i + 1), hi ▸ (hstep i).1, decide_eq_true ⟨i + 1, rfl⟩⟩
  have hfq_closed : ∀ v, fq v = true → ∃ u ∈ {ns}.N.getD v [], fq u = true := by
    intro v hfv
    rw [decide_eq_true_eq] at hfv
    rcases hfv with ⟨j, hj⟩
    exact ⟨q (j + 1), hj ▸ (hstep j).2, decide_eq_true ⟨j + 1, rfl⟩⟩
  have hA0 : ∀ u, fp u = true → {ns}.initA.getD u false = true := by
    apply {ns}.set_false_ok
    · intro u hfu
      rw [decide_eq_true_eq] at hfu
      rcases hfu with ⟨i, rfl⟩
      have hlt : p i < {n} := hp_lt i
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
    · rw [decide_eq_false_iff_not]
      rintro ⟨i, hi⟩
      exact hdisj i 0 (hi.trans hq0.symm)
  have hB0 : ∀ u, fq u = true → {ns}.initB.getD u false = true := by
    apply {ns}.set_false_ok
    · intro u hfu
      rw [decide_eq_true_eq] at hfu
      rcases hfu with ⟨j, rfl⟩
      have hlt : q j < {n} := hq_lt j
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
    · rw [decide_eq_false_iff_not]
      rintro ⟨j, hj⟩
      exact hdisj 0 j (hp0.trans hj.symm)
  exact {ns}.checkCert_sound fp fq {p0} {q0} hfp_p0 hfq_q0
    hfpq_disj hfp_closed hfq_closed {ns}.mainCert {ns}.initA {ns}.initB hA0 hB0 {ns}.mainCert_ok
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
        return "skip_pr"
    subprocess.run(["git", "-C", repo_dir, "checkout", "--detach", "upstream/main"],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    res = subprocess.run(
        ["tools/pnp.sh", "next", "--proof-of", sid],
        cwd=repo_dir, env=env, text=True, capture_output=True
    )
    out = res.stdout + res.stderr
    if "LEASE " not in out:
        return "no_lease"
    m_pts = re.search(r"TERMS\s+.*", out)
    terms = m_pts.group(0) if m_pts else ""
    mod = sid.replace("-", "_")
    fpath = os.path.join(repo_dir, "lean", "PEqualNP", "Outside", f"{mod}.lean")
    with open(fpath) as f:
        skel = f.read()
    mod2, N, p0, q0, thm_header, N_str = parse_nowalk_skeleton(skel)
    assert mod2 == mod
    n = len(N)
    if precomputed is not None:
        cert, cnt = precomputed["cert"], precomputed["cnt"]
    else:
        allm = (1 << n) - 1
        cert, cnt = solve_cert(N, p0, q0, allm & ~(1 << q0), allm & ~(1 << p0), budget=800)
    if cert is None:
        subprocess.run(["tools/pnp.sh", "release", sid, "other"], cwd=repo_dir, env=env)
        os.remove(fpath)
        return "unverified"
    lean_src = render_lean(mod, N_str, n, p0, q0, fmt_cert(cert), thm_header)
    with open(fpath, "w") as f:
        f.write(lean_src)
    chk = subprocess.run(
        ["flock", "/tmp/pnp-lake.lock", "tools/pnp.sh", "check", sid],
        cwd=repo_dir, env=env, text=True, capture_output=True
    )
    if chk.returncode != 0:
        print(f"[CHECK_FAIL] {sid}:\n{(chk.stdout + chk.stderr)[-800:]}", flush=True)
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
    print(f"[SUBMITTED] {sid} (nowalk n={n}, cert={cnt}) {terms} -> {pr_url}", flush=True)
    return pr_url

if __name__ == "__main__":
    repo_dir = sys.argv[1]
    archive_dir = "/home/spinoza/github/research/ledgers/pequalnp/ledger/proofs/submitted"
    for sid in sys.argv[2:]:
        r = process_one(repo_dir, sid, archive_dir)
        if r in ("check_fail", "submit_fail"):
            sys.exit(1)
