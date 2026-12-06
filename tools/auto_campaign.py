#!/usr/bin/env python3
"""
Zero-token autonomous pequalnp proof campaign daemon.
Continuously scans data.pequalnp.com for free (unreserved, 0-PR, unheld) L-lib-*
graph problems, pre-solves certificates offline (3-coloring UNSAT, directed
two-walker YES lassos, directed two-walker NO List-Bool branch-and-prune),
leases one unit at a time, runs `tools/pnp.sh check`, submits via `submit.sh`,
archives to ledger/proofs/submitted/, and periodically commits+pushes the ledger.
"""
import ast, concurrent.futures, datetime, json, os, re, subprocess, sys, time
from pathlib import Path

TOOLS_DIR = Path("/home/spinoza/github/research/pequalnp/ledger/tools")
LEDGER_DIR = Path("/home/spinoza/github/research/pequalnp/ledger")
REPO_DIR = Path("/home/spinoza/github/research/pequalnp/pequalnp-proofs")
ARCHIVE_DIR = LEDGER_DIR / "proofs" / "submitted"
LOG_PATH = Path("/tmp/pnp-goal/auto_campaign.log")

sys.path.insert(0, str(TOOLS_DIR))
import col3_batch
import nae_neg_batch
import nowalk_cert_batch
import twowalk_batch

def log(msg: str):
    ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    line = f"[{ts}] {msg}"
    print(line, flush=True)
    with open(LOG_PATH, "a", encoding="utf-8") as f:
        f.write(line + "\n")

def curl_json(url: str):
    out = subprocess.check_output(["curl", "-sS", "--max-time", "20", url], text=True)
    return json.loads(out)

def fetch_open_lib_ids(max_scan=1600):
    head = curl_json("https://data.pequalnp.com/head.json")
    ov = curl_json(f"https://data.pequalnp.com/{head['files']['map']}")
    lib_prog = next(p for p in ov["programs"] if p["key"] == "lib")
    d = curl_json(f"https://data.pequalnp.com/{lib_prog['file']}")
    nums = [
        int(n[0]) for n in d.get("nodes", [])
        if isinstance(n, list) and n[1] in ("j", "conjecture", "open") and str(n[0]).isdigit()
    ]
    nums.sort(reverse=True)
    return [f"L-lib-{k}" for k in nums[:max_scan]]

def probe_row(sid: str, enabled: dict):
    try:
        d = curl_json(f"https://pequalnp.com/desk/row?gap={sid}")
        gaps = d.get("gaps", [])
        if not gaps:
            return None
        g = gaps[0]
        if g.get("reserved") or (g.get("pr_open") or 0) > 0 or g.get("held_now"):
            return None
        title = g.get("title", "")
        stmt = g.get("statement", "")
        w = int(g.get("weight") or 0)

        if enabled["nae_neg"] and "not-all-equal" in title and stmt.strip().startswith("¬ ("):
            sol = nae_neg_batch.can_solve_nae_neg(sid, stmt)
            if sol is not None:
                return (-1, -w, sol[0], sid, "nae_neg")

        if enabled["col3"] and "proper 3-colouring" in title and "¬ ∃ col" in stmt:
            m_E = re.search(r"E = (\[.*?\]) →", stmt, re.S)
            if not m_E:
                return None
            E = ast.literal_eval(m_E.group(1))
            n = max(max(u, v) for u, v in E) + 1
            best = col3_batch.solve_3col(E, n, max_nodes=1200)
            if best is not None:
                return (0, -w, best[0], sid, "col3")

        if enabled["nowalk"] and "no two endless" in title and "let N : List (List ℕ)" in stmt:
            m_N = re.search(r"let N : List \(List ℕ\) := (\[\[.*?\]\])", stmt, re.S)
            m_pq = re.search(r"p 0 = (\d+)\s*∧\s*q 0 = (\d+)", stmt)
            if not (m_N and m_pq):
                return None
            N = ast.literal_eval(m_N.group(1))
            n = len(N)
            p0, q0 = int(m_pq.group(1)), int(m_pq.group(2))
            if n <= 20 and p0 < n and q0 < n:
                allm = (1 << n) - 1
                cert, cnt = nowalk_cert_batch.solve_cert(N, p0, q0, allm & ~(1 << q0), allm & ~(1 << p0), budget=600)
                if cert is not None:
                    return (1, -w, cnt, sid, "nowalk")

        if enabled["twowalk"] and "some two endless" in title and "let N : List (List ℕ)" in stmt:
            m_N = re.search(r"let N : List \(List ℕ\) := (\[\[.*?\]\])", stmt, re.S)
            m_pq = re.search(r"p 0 = (\d+)\s*∧\s*q 0 = (\d+)", stmt)
            if not (m_N and m_pq):
                return None
            N = ast.literal_eval(m_N.group(1))
            p0, q0 = int(m_pq.group(1)), int(m_pq.group(2))
            sol = twowalk_batch.find_disjoint_lassos(N, p0, q0)
            if sol is not None:
                return (2, -w, len(N), sid, "twowalk")
    except Exception:
        return None
    return None

def git_sync_ledger(count: int):
    try:
        subprocess.run(["git", "-C", str(LEDGER_DIR), "add", "proofs/submitted/"], check=True)
        diff = subprocess.run(["git", "-C", str(LEDGER_DIR), "diff", "--cached", "--quiet"])
        if diff.returncode != 0:
            subprocess.run(
                ["git", "-C", str(LEDGER_DIR), "commit", "-m", f"Auto-archive {count} newly submitted verified proofs"],
                check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL
            )
            subprocess.run(["git", "-C", str(LEDGER_DIR), "push", "origin", "master"],
                           check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            log(f"LEDGER_SYNC pushed ({count} new proofs)")
    except Exception as e:
        log(f"LEDGER_SYNC_ERR {e}")

def main():
    enabled = {"nae_neg": True, "col3": True, "nowalk": True, "twowalk": True}
    fails = {"nae_neg": 0, "col3": 0, "nowalk": 0, "twowalk": 0}
    total_submitted = 0
    since_sync = 0
    tried_recent = {}  # sid -> last_try_ts

    log("AUTO_CAMPAIGN started (engines: nae_neg, col3, nowalk, twowalk)")
    while True:
        try:
            subprocess.run(["git", "-C", str(REPO_DIR), "fetch", "upstream", "--quiet"],
                           check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            sids = fetch_open_lib_ids(max_scan=1600)
            now = time.time()
            # Filter out anything already archived or attempted in last 30 min
            fresh = []
            for sid in sids:
                mod = sid.replace("-", "_")
                if (ARCHIVE_DIR / f"{mod}.lean").exists():
                    continue
                if now - tried_recent.get(sid, 0) < 1800:
                    continue
                fresh.append(sid)

            cands = []
            with concurrent.futures.ThreadPoolExecutor(max_workers=16) as ex:
                futs = [ex.submit(probe_row, sid, enabled) for sid in fresh[:1200]]
                for fut in concurrent.futures.as_completed(futs):
                    r = fut.result()
                    if r is not None:
                        cands.append(r)

            cands.sort()
            log(f"SCAN open={len(sids)} fresh={len(fresh)} solvable={len(cands)} enabled={enabled}")

            if not cands:
                if since_sync > 0:
                    git_sync_ledger(since_sync)
                    since_sync = 0
                time.sleep(180)
                continue

            consec_no_lease = 0
            for _, neg_w, sz, sid, eng in cands[:40]:
                if not enabled[eng]:
                    continue
                tried_recent[sid] = time.time()
                if eng == "nae_neg":
                    res = nae_neg_batch.process_one(str(REPO_DIR), sid, str(ARCHIVE_DIR))
                elif eng == "col3":
                    res = col3_batch.process_one(str(REPO_DIR), sid, str(ARCHIVE_DIR))
                elif eng == "nowalk":
                    res = nowalk_cert_batch.process_one(str(REPO_DIR), sid, str(ARCHIVE_DIR))
                else:
                    res = twowalk_batch.process_one(str(REPO_DIR), sid, str(ARCHIVE_DIR))

                if isinstance(res, str) and res.startswith("https://"):
                    total_submitted += 1
                    since_sync += 1
                    consec_no_lease = 0
                    fails[eng] = 0
                    log(f"SUBMIT #{total_submitted} [{eng}] {sid} w={-neg_w} sz={sz} -> {res}")
                    if since_sync >= 15:
                        git_sync_ledger(since_sync)
                        since_sync = 0
                elif res == "no_lease":
                    consec_no_lease += 1
                    if consec_no_lease >= 8:
                        log("BACKOFF 120s (8 consecutive no_lease; likely capacity or contention)")
                        time.sleep(120)
                        consec_no_lease = 0
                elif res in ("check_fail", "submit_fail"):
                    fails[eng] += 1
                    log(f"FAIL [{eng}] {sid}: {res} (count={fails[eng]})")
                    if fails[eng] >= 2:
                        enabled[eng] = False
                        log(f"DISABLED engine {eng} after 2 failures")
                # brief polite pause
                time.sleep(1)

            if since_sync > 0:
                git_sync_ledger(since_sync)
                since_sync = 0
            time.sleep(30)
        except Exception as e:
            log(f"LOOP_ERR {type(e).__name__}: {e}")
            time.sleep(60)

if __name__ == "__main__":
    main()
