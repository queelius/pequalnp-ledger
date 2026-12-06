#!/usr/bin/env python3
"""
Automated branch-and-prune Lean 4 proof generator & submitter for pequalnp
NO-two-walker (w=100 and w=200) instances on n-vertex directed graphs:
  ¬ (∃ p q : ℕ → ℕ, p 0 = p0 ∧ q 0 = q0 ∧
        (∀ i, p (i+1) ∈ N.getD (p i) [] ∧ q (i+1) ∈ N.getD (q i) []) ∧
        (∀ i j, p i ≠ q j))
Uses a tiny 15-40 node branch-and-prune certificate (deadP / deadQ / split v k1 k2)
verified in pure kernel `decide` — zero sorry, standard axioms only.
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

def prune_steps(N, m):
    n = len(N)
    steps = 0
    for _ in range(n):
        nxt = 0
        for v in range(n):
            if (m >> v) & 1 and any((m >> u) & 1 for u in N[v]):
                nxt |= (1 << v)
        if nxt == m:
            break
        m = nxt
        steps += 1
    return m, steps

def solve_cert(N, p0, q0, A, B):
    if not ((A >> p0) & 1):
        return ("deadP",), 1
    if not ((B >> q0) & 1):
        return ("deadQ",), 1
    n = len(N)
    both = A & B
    for v in range(n):
        if (both >> v) & 1:
            A1, ka = prune_steps(N, A & ~(1 << v))
            if not ((A1 >> p0) & 1):
                B2, kb = prune_steps(N, B & ~(1 << v))
                sub, cnt = solve_cert(N, p0, q0, A, B2)
                return ("split", v, ka, kb, ("deadP",), sub), cnt + 2
            B2, kb = prune_steps(N, B & ~(1 << v))
            if not ((B2 >> q0) & 1):
                sub, cnt = solve_cert(N, p0, q0, A1, B)
                return ("split", v, ka, kb, sub, ("deadQ",)), cnt + 2
    cands = [v for v in range(n) if (both >> v) & 1]
    if not cands:
        return None, 0
    def score(v):
        A1, _ = prune_steps(N, A & ~(1 << v))
        B2, _ = prune_steps(N, B & ~(1 << v))
        return A1.bit_count() + B2.bit_count()
    v = min(cands, key=score)
    A1, ka = prune_steps(N, A & ~(1 << v))
    B2, kb = prune_steps(N, B & ~(1 << v))
    s1, c1 = solve_cert(N, p0, q0, A1, B)
    if s1 is None:
        return None, 0
    s2, c2 = solve_cert(N, p0, q0, A, B2)
    if s2 is None:
        return None, 0
    return ("split", v, ka, kb, s1, s2), c1 + c2 + 1

def fmt_cert(t):
    if t[0] == "deadP":
        return ".deadP"
    elif t[0] == "deadQ":
        return ".deadQ"
    else:
        return f"(.split {t[1]} {t[2]} {t[3]} {fmt_cert(t[4])} {fmt_cert(t[5])})"

def render_lean(mod, N_str, p0, q0, ka0, kb0, cert_str, thm_header):
    ns = f"PEqualNP.Outside.{mod}"
    return f"""import Mathlib
import PEqualNP.Defs

namespace {ns}

private def N : List (List ℕ) := {N_str}

private def bit (m j : ℕ) : Bool := (m / 2 ^ j) % 2 == 1

private def toMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => toMask f k + if f k then 2 ^ k else 0

private lemma toMask_lt (f : ℕ → Bool) (k : ℕ) : toMask f k < 2 ^ k := by
  induction k with
  | zero => simp [toMask]
  | succ k ih =>
      simp only [toMask, Nat.pow_succ]
      split_ifs <;> omega

private lemma bit_toMask (f : ℕ → Bool) (k j : ℕ) (hj : j < k) :
    bit (toMask f k) j = f j := by
  induction k with
  | zero => omega
  | succ k ih =>
      simp only [toMask, bit]
      by_cases hjk : j < k
      · have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hjk)]
        have heven : 2 ∣ 2 ^ (k - j) := by
          have hd : k - j = (k - j - 1) + 1 := by omega
          rw [hd, Nat.pow_succ]; exact dvd_mul_left 2 _
        split_ifs with hfk
        · rw [hpow, Nat.add_mul_div_left _ _ hpos]
          rcases heven with ⟨q, hq⟩
          rw [hq, Nat.add_mul_mod_self_left]
          exact ih hjk
        · rw [Nat.add_zero]; exact ih hjk
      · have hjeq : j = k := by omega
        subst hjeq
        have hlt := toMask_lt f j
        have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
        split_ifs with hfk
        · rw [hfk, show toMask f j + 2 ^ j = toMask f j + 2 ^ j * 1 by omega,
              Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt]
          rfl
        · rw [Nat.add_zero, Nat.div_eq_of_lt hlt]
          cases hfv : f j
          · rfl
          · exact absurd hfv hfk

private def rm (m v : ℕ) : ℕ :=
  toMask (fun u => bit m u && u != v) N.length

private def pruneStep (m : ℕ) : ℕ :=
  toMask (fun v => bit m v && (N.getD v []).any (fun u => bit m u)) N.length

private def iterPrune : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => iterPrune k (pruneStep m)

private inductive Cert where
  | deadP
  | deadQ
  | split (v ka kb : ℕ) (k1 k2 : Cert)

private def checkCert (p0 q0 : ℕ) (A B : ℕ) : Cert → Bool
  | .deadP => !(bit A p0)
  | .deadQ => !(bit B q0)
  | .split v ka kb k1 k2 =>
      checkCert p0 q0 (iterPrune ka (rm A v)) B k1 &&
      checkCert p0 q0 A (iterPrune kb (rm B v)) k2

private def initA : ℕ := iterPrune {ka0} (toMask (fun u => u != {q0}) N.length)
private def initB : ℕ := iterPrune {kb0} (toMask (fun u => u != {p0}) N.length)

private def mainCert : Cert :=
  {cert_str}

private lemma N_bounds : ∀ v ∈ List.range N.length, ∀ u ∈ N.getD v [], u < N.length := by
  decide

private lemma mainCert_ok : checkCert {p0} {q0} initA initB mainCert = true := by
  decide

private lemma walk_lt {{w : ℕ → ℕ}} (hw0 : w 0 < N.length)
    (hstep : ∀ i, w (i + 1) ∈ N.getD (w i) []) : ∀ i, w i < N.length := by
  intro i
  induction i with
  | zero => exact hw0
  | succ i ih => exact N_bounds (w i) (List.mem_range.mpr ih) (w (i + 1)) (hstep i)

private lemma iterPrune_preserves (f : ℕ → Bool)
    (hclosed : ∀ v < N.length, f v = true → ∃ u ∈ N.getD v [], u < N.length ∧ f u = true) :
    ∀ (k m : ℕ), (∀ v < N.length, f v = true → bit m v = true) →
      ∀ v < N.length, f v = true → bit (iterPrune k m) v = true := by
  intro k
  induction k with
  | zero => intro m hm v hv hf; exact hm v hv hf
  | succ k ih =>
      intro m hm
      apply ih (pruneStep m)
      intro v hv hf
      rw [pruneStep, bit_toMask _ N.length v hv, Bool.and_eq_true]
      refine ⟨hm v hv hf, ?_⟩
      rcases hclosed v hv hf with ⟨u, hu_mem, hu_lt, hu_f⟩
      exact List.any_eq_true.mpr ⟨u, hu_mem, hm u hu_lt hu_f⟩

private lemma checkCert_sound (fp fq : ℕ → Bool) (p0 q0 : ℕ)
    (hp0_lt : p0 < N.length) (hq0_lt : q0 < N.length)
    (hp0 : fp p0 = true) (hq0 : fq q0 = true)
    (hdisj : ∀ v, fp v = true → fq v = true → False)
    (hcp : ∀ v < N.length, fp v = true → ∃ u ∈ N.getD v [], u < N.length ∧ fp u = true)
    (hcq : ∀ v < N.length, fq v = true → ∃ u ∈ N.getD v [], u < N.length ∧ fq u = true) :
    ∀ (cert : Cert) (A B : ℕ),
      (∀ v < N.length, fp v = true → bit A v = true) →
      (∀ v < N.length, fq v = true → bit B v = true) →
      checkCert p0 q0 A B cert = true → False := by
  intro cert
  induction cert with
  | deadP =>
      intro A B hA _ hc
      simp only [checkCert, Bool.not_eq_true'] at hc
      have := hA p0 hp0_lt hp0
      rw [hc] at this; cases this
  | deadQ =>
      intro A B _ hB hc
      simp only [checkCert, Bool.not_eq_true'] at hc
      have := hB q0 hq0_lt hq0
      rw [hc] at this; cases this
  | split v ka kb k1 k2 ih1 ih2 =>
      intro A B hA hB hc
      simp only [checkCert, Bool.and_eq_true] at hc
      cases hfv : fp v with
      | false =>
          apply ih1 (iterPrune ka (rm A v)) B _ hB hc.1
          apply iterPrune_preserves fp hcp ka (rm A v)
          intro u hu hfu
          rw [rm, bit_toMask _ N.length u hu, Bool.and_eq_true, bne_iff_ne]
          refine ⟨hA u hu hfu, ?_⟩
          rintro rfl; rw [hfv] at hfu; cases hfu
      | true =>
          apply ih2 A (iterPrune kb (rm B v)) hA _ hc.2
          apply iterPrune_preserves fq hcq kb (rm B v)
          intro u hu hfu
          rw [rm, bit_toMask _ N.length u hu, Bool.and_eq_true, bne_iff_ne]
          refine ⟨hB u hu hfu, ?_⟩
          rintro rfl; exact hdisj u hfv hfu

end {ns}

{thm_header}
  classical
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hp0_lt : {p0} < {ns}.N.length := by decide
  have hq0_lt : {q0} < {ns}.N.length := by decide
  have hp_lt : ∀ i, p i < {ns}.N.length :=
    {ns}.walk_lt (hp0 ▸ hp0_lt) (fun i => (hstep i).1)
  have hq_lt : ∀ j, q j < {ns}.N.length :=
    {ns}.walk_lt (hq0 ▸ hq0_lt) (fun j => (hstep j).2)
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
  have hfp_closed : ∀ v < {ns}.N.length, fp v = true →
      ∃ u ∈ {ns}.N.getD v [], u < {ns}.N.length ∧ fp u = true := by
    intro v _ hfv
    rw [decide_eq_true_eq] at hfv
    rcases hfv with ⟨i, hi⟩
    exact ⟨p (i + 1), hi ▸ (hstep i).1, hp_lt (i + 1), decide_eq_true ⟨i + 1, rfl⟩⟩
  have hfq_closed : ∀ v < {ns}.N.length, fq v = true →
      ∃ u ∈ {ns}.N.getD v [], u < {ns}.N.length ∧ fq u = true := by
    intro v _ hfv
    rw [decide_eq_true_eq] at hfv
    rcases hfv with ⟨j, hj⟩
    exact ⟨q (j + 1), hj ▸ (hstep j).2, hq_lt (j + 1), decide_eq_true ⟨j + 1, rfl⟩⟩
  have hA0 : ∀ v < {ns}.N.length, fp v = true → {ns}.bit {ns}.initA v = true := by
    apply {ns}.iterPrune_preserves fp hfp_closed {ka0}
    intro v hv hfv
    rw [{ns}.bit_toMask _ {ns}.N.length v hv, bne_iff_ne]
    rintro rfl
    exact hfpq_disj {q0} hfv hfq_q0
  have hB0 : ∀ v < {ns}.N.length, fq v = true → {ns}.bit {ns}.initB v = true := by
    apply {ns}.iterPrune_preserves fq hfq_closed {kb0}
    intro v hv hfv
    rw [{ns}.bit_toMask _ {ns}.N.length v hv, bne_iff_ne]
    rintro rfl
    exact hfpq_disj {p0} hfp_p0 hfv
  exact {ns}.checkCert_sound fp fq {p0} {q0} hp0_lt hq0_lt hfp_p0 hfq_q0
    hfpq_disj hfp_closed hfq_closed {ns}.mainCert {ns}.initA {ns}.initB hA0 hB0 {ns}.mainCert_ok
"""

def process_one(repo_dir, sid, archive_dir):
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
    mod2, N, p0, q0, thm_header, N_str = parse_nowalk_skeleton(skel)
    assert mod2 == mod
    n = len(N)
    allm = (1 << n) - 1
    A0, ka0 = prune_steps(N, allm & ~(1 << q0))
    B0, kb0 = prune_steps(N, allm & ~(1 << p0))
    cert, cnt = solve_cert(N, p0, q0, A0, B0)
    if cert is None or cnt > 400:
        print(f"[TOO_BIG_OR_SAT] {sid}: n={n}, cnt={cnt}, releasing!", flush=True)
        subprocess.run(["tools/pnp.sh", "release", sid, "other"], cwd=repo_dir, env=env)
        os.remove(fpath)
        return "unverified"
    lean_src = render_lean(mod, N_str, p0, q0, ka0, kb0, fmt_cert(cert), thm_header)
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
        ["/home/spinoza/github/research/pequalnp/ledger/tools/submit.sh", sid, repo_dir],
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
    archive_dir = "/home/spinoza/github/research/pequalnp/ledger/proofs/submitted"
    sids = sys.argv[2:]
    for sid in sids:
        r = process_one(repo_dir, sid, archive_dir)
        if r == "check_fail" or r == "submit_fail":
            sys.exit(1)
