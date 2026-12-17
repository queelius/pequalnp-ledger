#!/usr/bin/env python3
"""
Automated Lean 4 proof generator & submitter for pequalnp NO-two-walker (w=100) instances:
  ¬ (∃ p q : ℕ → ℕ, p 0 = p0 ∧ q 0 = q0 ∧
        (∀ i, p (i+1) ∈ N.getD (p i) [] ∧ q (i+1) ∈ N.getD (q i) []) ∧
        (∀ i j, p i ≠ q j))
Uses pure-kernel bitmask closed-set + iterative dead-end pruning (iterPrune)
over 2^n subsets — O(2^n) bit ops, zero sorry, standard axioms only.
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

def verify_no_two_python(N, p0, q0):
    n = len(N)
    if p0 >= n or q0 >= n:
        return False
    for u in range(n):
        for v in N[u]:
            if v < 0 or v >= n:
                return False
    for m in range(1 << n):
        if not ((m >> p0) & 1) or ((m >> q0) & 1):
            continue
        closed = True
        for v in range(n):
            if (m >> v) & 1:
                if not any((m >> u) & 1 for u in N[v]):
                    closed = False
                    break
        if not closed:
            continue
        live = ((1 << n) - 1) ^ m
        for _ in range(n):
            nxt = 0
            for v in range(n):
                if (live >> v) & 1 and any((live >> u) & 1 for u in N[v]):
                    nxt |= (1 << v)
            live = nxt
        if (live >> q0) & 1:
            return False
    return True

def render_nowalk_lean(mod, N_str, p0, q0, thm_header):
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

private def isClosed (m : ℕ) : Bool :=
  (List.range N.length).all fun v =>
    !(bit m v) || (N.getD v []).any (fun u => bit m u)

private def pruneStep (m : ℕ) : ℕ :=
  toMask (fun v => bit m v && (N.getD v []).any (fun u => bit m u)) N.length

private def iterPrune : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => iterPrune k (pruneStep m)

private def compMask (m : ℕ) : ℕ :=
  toMask (fun v => !(bit m v)) N.length

private def checkOne (p0 q0 m : ℕ) : Bool :=
  if bit m p0 && !(bit m q0) && isClosed m then
    !(bit (iterPrune N.length (compMask m)) q0)
  else true

private def checkRange (p0 q0 : ℕ) : ℕ → ℕ → Bool
  | 0, m => checkOne p0 q0 m
  | d + 1, lo => checkRange p0 q0 d lo && checkRange p0 q0 d (lo + 2 ^ d)

private lemma checkRange_sound (p0 q0 : ℕ) : ∀ (d lo m : ℕ),
    checkRange p0 q0 d lo = true → lo ≤ m → m < lo + 2 ^ d →
    checkOne p0 q0 m = true := by
  intro d
  induction d with
  | zero =>
      intro lo m h h1 h2
      have : m = lo := by omega
      subst this; exact h
  | succ d ih =>
      intro lo m h h1 h2
      simp only [checkRange, Bool.and_eq_true] at h
      simp only [Nat.pow_succ] at h2
      by_cases hlt : m < lo + 2 ^ d
      · exact ih lo m h.1 h1 hlt
      · exact ih (lo + 2 ^ d) m h.2 (by omega) (by omega)

private lemma N_bounds : ∀ v ∈ List.range N.length, ∀ u ∈ N.getD v [], u < N.length := by
  decide

private lemma check_ok : checkRange {p0} {q0} N.length 0 = true := by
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
  let ms : ℕ := {ns}.toMask fp {ns}.N.length
  have hms_lt : ms < 2 ^ {ns}.N.length := {ns}.toMask_lt fp {ns}.N.length
  have hbit_p0 : {ns}.bit ms {p0} = true := by
    rw [{ns}.bit_toMask fp {ns}.N.length {p0} hp0_lt]
    exact decide_eq_true ⟨0, hp0⟩
  have hbit_q0 : {ns}.bit ms {q0} = false := by
    rw [{ns}.bit_toMask fp {ns}.N.length {q0} hq0_lt]
    rw [decide_eq_false_iff_not]
    rintro ⟨i, hi⟩
    exact hdisj i 0 (hi.trans hq0.symm)
  have hclosed_ms : {ns}.isClosed ms = true := by
    rw [{ns}.isClosed, List.all_eq_true]
    intro v hv
    have hv_lt : v < {ns}.N.length := List.mem_range.mp hv
    rw [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hb : {ns}.bit ms v = true
    · right
      rw [{ns}.bit_toMask fp {ns}.N.length v hv_lt, decide_eq_true_eq] at hb
      rcases hb with ⟨i, hi⟩
      refine List.any_eq_true.mpr ⟨p (i + 1), hi ▸ (hstep i).1, ?_⟩
      rw [{ns}.bit_toMask fp {ns}.N.length (p (i + 1)) (hp_lt (i + 1))]
      exact decide_eq_true ⟨i + 1, rfl⟩
    · left
      cases hbv : {ns}.bit ms v
      · rfl
      · exact absurd hbv hb
  have hfq_closed : ∀ v < {ns}.N.length, fq v = true →
      ∃ u ∈ {ns}.N.getD v [], u < {ns}.N.length ∧ fq u = true := by
    intro v _ hfv
    rw [decide_eq_true_eq] at hfv
    rcases hfv with ⟨j, hj⟩
    exact ⟨q (j + 1), hj ▸ (hstep j).2, hq_lt (j + 1), decide_eq_true ⟨j + 1, rfl⟩⟩
  have hfq_comp : ∀ v < {ns}.N.length, fq v = true → {ns}.bit ({ns}.compMask ms) v = true := by
    intro v hv hfv
    rw [{ns}.compMask, {ns}.bit_toMask _ {ns}.N.length v hv, Bool.not_eq_true',
        {ns}.bit_toMask fp {ns}.N.length v hv, decide_eq_false_iff_not]
    rw [decide_eq_true_eq] at hfv
    rcases hfv with ⟨j, rfl⟩
    rintro ⟨i, hi⟩
    exact hdisj i j hi
  have hlive_q0 : {ns}.bit ({ns}.iterPrune {ns}.N.length ({ns}.compMask ms)) {q0} = true :=
    {ns}.iterPrune_preserves fq hfq_closed {ns}.N.length ({ns}.compMask ms) hfq_comp {q0} hq0_lt
      (decide_eq_true ⟨0, hq0⟩)
  have hall := {ns}.checkRange_sound {p0} {q0} {ns}.N.length 0 ms {ns}.check_ok (Nat.zero_le _) (by simpa using hms_lt)
  simp only [{ns}.checkOne, hbit_p0, hbit_q0, hclosed_ms, Bool.not_false, Bool.and_self, ↓reduceIte,
    hlive_q0, Bool.not_true] at hall
  cases hall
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
    if len(N) > 10 or not verify_no_two_python(N, p0, q0):
        print(f"[UNVERIFIED] {sid}: n={len(N)}, releasing!", flush=True)
        subprocess.run(["tools/pnp.sh", "release", sid, "other"], cwd=repo_dir, env=env)
        os.remove(fpath)
        return "unverified"
    lean_src = render_nowalk_lean(mod, N_str, p0, q0, thm_header)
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
    print(f"[SUBMITTED] {sid} (n={len(N)}) {terms} -> {pr_url}", flush=True)
    return pr_url

if __name__ == "__main__":
    repo_dir = sys.argv[1]
    archive_dir = "/home/spinoza/github/research/ledgers/pequalnp/ledger/proofs/submitted"
    sids = sys.argv[2:]
    for sid in sids:
        r = process_one(repo_dir, sid, archive_dir)
        if r == "check_fail" or r == "submit_fail":
            sys.exit(1)
