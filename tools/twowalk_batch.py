#!/usr/bin/env python3
"""
Automated solver & Lean 4 proof generator for pequalnp two-walker YES instances:
  ∃ p q : ℕ → ℕ, p 0 = p0 ∧ q 0 = q0 ∧
    (∀ i, p (i+1) ∈ N[p i] ∧ q (i+1) ∈ N[q i]) ∧ (∀ i j, p i ≠ q j)
Finds two vertex-disjoint lasso walks (lead + cycle) and emits a self-contained
zero-sorry, standard-axioms-only Lean 4.36 proof.
"""
import ast, json, os, re, subprocess, sys, time
from collections import deque

def find_lasso(adj, start, allowed):
    """Find a lasso (lead, cycle) starting at `start` staying strictly inside `allowed`."""
    if start not in allowed:
        return None
    # BFS to find all reachable vertices in `allowed` and their shortest paths from `start`
    parent = {start: None}
    q = deque([start])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v in allowed and v not in parent:
                parent[v] = u
                q.append(v)
    # Find shortest cycle reachable from `start` inside `allowed`
    best = None
    for u in parent:
        # BFS from u's neighbors back to u inside `allowed`
        dist_p = {}
        dq = deque()
        for nxt in adj[u]:
            if nxt in allowed:
                if nxt == u:
                    cycle = [u]
                    # build path from start to u
                    path = []
                    cur = u
                    while cur is not None:
                        path.append(cur)
                        cur = parent[cur]
                    path.reverse()
                    lead = path[:-1]
                    cand = (len(lead) + len(cycle), lead, cycle)
                    if best is None or cand[0] < best[0]:
                        best = cand
                    break
                if nxt not in dist_p:
                    dist_p[nxt] = u
                    dq.append(nxt)
        else:
            found = False
            while dq and not found:
                x = dq.popleft()
                for y in adj[x]:
                    if y not in allowed:
                        continue
                    if y == u:
                        # reconstruct cycle u -> ... -> x -> u
                        cyc = [x]
                        cur = x
                        while dist_p[cur] != u:
                            cur = dist_p[cur]
                            cyc.append(cur)
                        cyc.append(u)
                        cyc.reverse()
                        path = []
                        cur = u
                        while cur is not None:
                            path.append(cur)
                            cur = parent[cur]
                        path.reverse()
                        lead = path[:-1]
                        cand = (len(lead) + len(cyc), lead, cyc)
                        if best is None or cand[0] < best[0]:
                            best = cand
                        found = True
                        break
                    if y not in dist_p:
                        dist_p[y] = x
                        dq.append(y)
    if best is None:
        return None
    return best[1], best[2]

def find_disjoint_lassos(N, p0, q0, max_lassos=2000):
    """Find disjoint vertex sets (or direct lassos) for p starting at p0 and q starting at q0."""
    n = len(N)
    if p0 == q0:
        return None
    # First find all minimal lassos for p (by DFS/BFS of simple paths ending in a cycle)
    # Since n <= 16, enumerating simple lassos for p avoiding q0 is super fast!
    p_lassos = []
    def dfs_p(path, in_path):
        if len(p_lassos) >= max_lassos:
            return
        u = path[-1]
        for v in N[u]:
            if v == q0 or v >= n:
                continue
            if v in in_path:
                idx = path.index(v)
                lead = path[:idx]
                cyc = path[idx:]
                p_lassos.append((lead, cyc, set(path)))
            else:
                if len(path) < n:
                    in_path.add(v)
                    path.append(v)
                    dfs_p(path, in_path)
                    path.pop()
                    in_path.remove(v)
    dfs_p([p0], {p0})
    # Sort by smallest vertex footprint first so q has maximum room!
    p_lassos.sort(key=lambda t: len(t[2]))
    all_v = set(range(n))
    for lead_p, cyc_p, used_p in p_lassos:
        res_q = find_lasso(N, q0, all_v - used_p)
        if res_q is not None:
            lead_q, cyc_q = res_q
            # Double check validity!
            assert (lead_p + cyc_p)[0] == p0
            assert (lead_q + cyc_q)[0] == q0
            assert set(lead_p + cyc_p).isdisjoint(set(lead_q + cyc_q))
            return (lead_p, cyc_p), (lead_q, cyc_q)
    return None

def parse_skeleton(text):
    m_mod = re.search(r"theorem\s+PEqualNP\.Outside\.(L_[A-Za-z0-9_]+)\s*:", text)
    mod = m_mod.group(1)
    m_N = re.search(r"let N : List \(List ℕ\) := (\[\[.*?\]\])", text, re.S)
    N = ast.literal_eval(m_N.group(1))
    m_pq = re.search(r"p 0 = (\d+)\s*∧\s*q 0 = (\d+)", text)
    p0, q0 = int(m_pq.group(1)), int(m_pq.group(2))
    # Extract exact theorem header up to `:= by`
    idx_thm = text.index(f"theorem PEqualNP.Outside.{mod}")
    idx_by = text.index(":= by", idx_thm)
    thm_header = text[idx_thm:idx_by + len(":= by")]
    return mod, N, p0, q0, thm_header, m_N.group(1)

def render_lean(mod, N_str, lp, cp, lq, cq, thm_header):
    ns = f"PEqualNP.Outside.{mod}"
    return f"""import Mathlib
import PEqualNP.Defs

namespace {ns}

private def N : List (List ℕ) := {N_str}
private def Lp : List ℕ := {lp}
private def Cp : List ℕ := {cp}
private def Lq : List ℕ := {lq}
private def Cq : List ℕ := {cq}

private def walk (L C : List ℕ) (i : ℕ) : ℕ :=
  if i < L.length then L.getD i 0 else C.getD ((i - L.length) % C.length) 0

private lemma walk_mem {{L C : List ℕ}} (hC : 0 < C.length) (i : ℕ) :
    walk L C i ∈ L ++ C := by
  unfold walk
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.mem_append_left C (List.getElem_mem h)
  · have hm : (i - L.length) % C.length < C.length := Nat.mod_lt _ hC
    rw [List.getD_eq_getElem _ _ hm]
    exact List.mem_append_right L (List.getElem_mem hm)

private lemma walk_step {{L C : List ℕ}} (hC : 0 < C.length)
    (hL : ∀ r : Fin L.length,
      (if r.val + 1 < L.length then L.getD (r.val + 1) 0 else C.getD 0 0) ∈ N.getD (L.getD r.val 0) [])
    (hCy : ∀ r : Fin C.length,
      C.getD ((r.val + 1) % C.length) 0 ∈ N.getD (C.getD r.val 0) [])
    (i : ℕ) :
    walk L C (i + 1) ∈ N.getD (walk L C i) [] := by
  unfold walk
  by_cases h1 : i < L.length
  · rw [if_pos h1]
    by_cases h2 : i + 1 < L.length
    · rw [if_pos h2]
      have := hL ⟨i, h1⟩
      simpa [h2] using this
    · rw [if_neg h2]
      have heq : i + 1 - L.length = 0 := by omega
      rw [heq, Nat.zero_mod]
      have := hL ⟨i, h1⟩
      simpa [h2] using this
  · have h2 : ¬ i + 1 < L.length := by omega
    rw [if_neg h1, if_neg h2]
    have hmod : (i + 1 - L.length) % C.length = ((i - L.length) % C.length + 1) % C.length := by
      have : i + 1 - L.length = (i - L.length) + 1 := by omega
      simp [this, Nat.add_mod]
    rw [hmod]
    exact hCy ⟨(i - L.length) % C.length, Nat.mod_lt _ hC⟩

end {ns}

{thm_header}
  dsimp only
  refine ⟨{ns}.walk {ns}.Lp {ns}.Cp, {ns}.walk {ns}.Lq {ns}.Cq, by decide, by decide, ?_, ?_⟩
  · have hpL : ∀ r : Fin {ns}.Lp.length,
        (if r.val + 1 < {ns}.Lp.length then {ns}.Lp.getD (r.val + 1) 0 else {ns}.Cp.getD 0 0) ∈
        {ns}.N.getD ({ns}.Lp.getD r.val 0) [] := by decide
    have hpC : ∀ r : Fin {ns}.Cp.length,
        {ns}.Cp.getD ((r.val + 1) % {ns}.Cp.length) 0 ∈
        {ns}.N.getD ({ns}.Cp.getD r.val 0) [] := by decide
    have hqL : ∀ r : Fin {ns}.Lq.length,
        (if r.val + 1 < {ns}.Lq.length then {ns}.Lq.getD (r.val + 1) 0 else {ns}.Cq.getD 0 0) ∈
        {ns}.N.getD ({ns}.Lq.getD r.val 0) [] := by decide
    have hqC : ∀ r : Fin {ns}.Cq.length,
        {ns}.Cq.getD ((r.val + 1) % {ns}.Cq.length) 0 ∈
        {ns}.N.getD ({ns}.Cq.getD r.val 0) [] := by decide
    intro i
    exact ⟨{ns}.walk_step (by decide) hpL hpC i, {ns}.walk_step (by decide) hqL hqC i⟩
  · have hdisj : ∀ x ∈ {ns}.Lp ++ {ns}.Cp, ∀ y ∈ {ns}.Lq ++ {ns}.Cq, x ≠ y := by decide
    intro i j
    exact hdisj _ ({ns}.walk_mem (by decide) i) _ ({ns}.walk_mem (by decide) j)
"""

def process_one(repo_dir, sid, archive_dir, precomputed=None):
    env = os.environ.copy()
    env["PNP_MODEL"] = "gemini-4-neon"
    # Check 0 PRs first
    pr_out = subprocess.check_output(
        ["gh", "pr", "list", "--repo", "open-goat/pequalnp-proofs", "--state", "all",
         "--search", f"{sid} in:title", "--json", "number"],
        text=True,
    )
    if json.loads(pr_out):
        print(f"[SKIP] {sid}: PR already exists", flush=True)
        return "skip_pr"
    # Ensure clean detached upstream/main
    subprocess.run(["git", "-C", repo_dir, "checkout", "--detach", "upstream/main"],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    # Lease
    res = subprocess.run(
        ["tools/pnp.sh", "next", "--proof-of", sid],
        cwd=repo_dir, env=env, text=True, capture_output=True
    )
    out = res.stdout + res.stderr
    if "LEASE " not in out:
        print(f"[NO_LEASE] {sid}: {out.strip().splitlines()[-1] if out.strip() else 'empty'}", flush=True)
        return "no_lease"
    mod = sid.replace("-", "_")
    fpath = os.path.join(repo_dir, "lean", "PEqualNP", "Outside", f"{mod}.lean")
    with open(fpath) as f:
        skel = f.read()
    mod2, N, p0, q0, thm_header, N_str = parse_skeleton(skel)
    assert mod2 == mod
    if precomputed is not None:
        sol = ((precomputed["lp"], precomputed["cp"]), (precomputed["lq"], precomputed["cq"]))
    else:
        sol = find_disjoint_lassos(N, p0, q0)
    if sol is None:
        print(f"[UNSOLVED] {sid}: releasing!", flush=True)
        subprocess.run(["tools/pnp.sh", "release", sid, "other"], cwd=repo_dir, env=env)
        os.remove(fpath)
        return "unsolved"
    (lp, cp), (lq, cq) = sol
    lean_src = render_lean(mod, N_str, lp, cp, lq, cq, thm_header)
    with open(fpath, "w") as f:
        f.write(lean_src)
    # Check with flock
    chk = subprocess.run(
        ["flock", "/tmp/pnp-lake.lock", "tools/pnp.sh", "check", sid],
        cwd=repo_dir, env=env, text=True, capture_output=True
    )
    if chk.returncode != 0:
        print(f"[CHECK_FAIL] {sid}:\n{(chk.stdout + chk.stderr)[-800:]}", flush=True)
        subprocess.run(["tools/pnp.sh", "release", sid, "other"], cwd=repo_dir, env=env)
        os.remove(fpath)
        return "check_fail"
    # Submit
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
    print(f"[SUBMITTED] {sid} lp={lp} cp={cp} lq={lq} cq={cq} -> {pr_url}", flush=True)
    return pr_url

if __name__ == "__main__":
    repo_dir = sys.argv[1]
    archive_dir = "/home/spinoza/github/research/ledgers/pequalnp/ledger/proofs/submitted"
    sids = sys.argv[2:]
    for sid in sids:
        process_one(repo_dir, sid, archive_dir)
