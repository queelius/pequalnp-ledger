#!/usr/bin/env python3
"""
Automated prover & submitter for explicit NAE-fold negation rows (w=200, e.g. L-lib-27715..27767)
using the proven gen_nae_refute.py engine (pigeonhole + locked-variable witness tables).
"""
import json, os, re, subprocess, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import gen_nae_refute

def can_solve_nae_neg(sid: str, stmt: str):
    """Offline check: return (table_entries, data) if gen_nae_refute solves stmt quickly, else None."""
    try:
        # Must start with `¬ (` and contain `Cp.length ≤`
        s = stmt.strip()
        if not s.startswith("¬ (") or "Cp.length ≤" not in s:
            return None
        row = {"id": sid, "formal_statement": s}
        data = gen_nae_refute.solve_row(row)
        tot_w = sum(len(w) for _, _, w in data["locked"])
        if tot_w > 6000:
            return None
        return tot_w, data
    except Exception:
        return None

def render_from_skeleton(skel: str, sid: str, data: dict) -> str:
    mod = sid.replace("-", "_")
    # Use gen_nae_refute's template body up to `end PEqualNP.Outside.{MOD}`
    body_end = gen_nae_refute.LEAN_TEMPLATE.index("end PEqualNP.Outside.{MOD}") + len("end PEqualNP.Outside.{MOD}")
    body = (gen_nae_refute.LEAN_TEMPLATE[:body_end]
        .replace("{MOD}", mod)
        .replace("{CL0}", gen_nae_refute.fmt_cl(data["cl"]))
        .replace("{M0}", str(data["m"]))
        .replace("{V0}", str(data["V"]))
        .replace("{MU_MASKS}", gen_nae_refute.fmt_list_nat(data["mu_masks"]))
        .replace("{LOCK_TABLE}", gen_nae_refute.fmt_lock_table(data["locked"]))
    )
    # Keep the skeleton's EXACT theorem statement byte-identical!
    idx_thm = skel.index(f"theorem PEqualNP.Outside.{mod}")
    idx_by = skel.index(":= by", idx_thm)
    thm_header = skel[idx_thm:idx_by]
    return f"{body}\n\n{thm_header}:= PEqualNP.Outside.{mod}.main_refute\n"

def process_one(repo_dir: str, sid: str, archive_dir: str, precomputed=None):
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
    if precomputed is not None:
        chk_sol = (precomputed["tot_w"], precomputed["data"])
    else:
        try:
            idx_col = skel.index(": (") + 3
            idx_by = skel.index(":= by", idx_col)
            inner = skel[idx_col:idx_by].strip()
            if inner.endswith(")"):
                inner = inner[:-1].strip()
            chk_sol = can_solve_nae_neg(sid, inner)
        except Exception:
            chk_sol = None
    if chk_sol is None:
        subprocess.run(["tools/pnp.sh", "release", sid, "other"], cwd=repo_dir, env=env)
        os.remove(fpath)
        return "unsolved"
    tot_w, data = chk_sol
    lean_src = render_from_skeleton(skel, sid, data)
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
    print(f"[SUBMITTED] {sid} (nae_neg V={data['V']} m={data['m']} w={tot_w}) {terms} -> {pr_url}", flush=True)
    return pr_url

if __name__ == "__main__":
    repo_dir = sys.argv[1]
    archive_dir = "/home/spinoza/github/research/ledgers/pequalnp/ledger/proofs/submitted"
    for sid in sys.argv[2:]:
        r = process_one(repo_dir, sid, archive_dir)
        if r in ("check_fail", "submit_fail"):
            sys.exit(1)
