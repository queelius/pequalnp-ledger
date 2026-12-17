#!/usr/bin/env python3
"""
Zero-token autonomous pequalnp proof campaign daemon with clab compute offloading.
Continuously scans data.pequalnp.com for free (unreserved, 0-PR, unheld) L-lib-*
graph/SAT problems via lightweight HTTP on frodo, dispatches batch parallel solving
to clab CPU clusters (SIUE / SIUC, dynamically selected via `clab status --json`),
then on frodo only leases one pre-solved unit at a time, writes the Lean proof from
the clab certificate (zero local solving), runs `tools/pnp.sh check`, submits via
`submit.sh`, archives to ledger/proofs/submitted/, and syncs the ledger.
"""
import concurrent.futures
import datetime
import json
import subprocess
import sys
import time
from pathlib import Path

TOOLS_DIR = Path("/home/spinoza/github/research/ledgers/pequalnp/ledger/tools")
LEDGER_DIR = Path("/home/spinoza/github/research/ledgers/pequalnp/ledger")
REPO_DIR = Path("/home/spinoza/github/research/ledgers/pequalnp/pequalnp-proofs")
ARCHIVE_DIR = LEDGER_DIR / "proofs" / "submitted"
LOG_PATH = Path("/tmp/pnp-goal/auto_campaign.log")

sys.path.insert(0, str(TOOLS_DIR))
import clab_offload
import clab_solve_worker
import col3_batch
import nae_neg_batch
import nowalk_cert_batch
import twowalk_batch


def log(msg: str):
    ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    line = f"[{ts}] {msg}"
    print(line, flush=True)
    LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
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
        int(n[0])
        for n in d.get("nodes", [])
        if isinstance(n, list)
        and n[1] in ("j", "conjecture", "open")
        and str(n[0]).isdigit()
    ]
    nums.sort(reverse=True)
    return [f"L-lib-{k}" for k in nums[:max_scan]]


def classify_row(sid: str, enabled: dict):
    """Lightweight HTTP metadata check only (zero CPU solving on frodo)."""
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

        if enabled["nae_neg"] and "not-all-equal" in title and stmt.strip().startswith("¬ (") and "Cp.length ≤" in stmt:
            return {"sid": sid, "eng": "nae_neg", "w": w, "stmt": stmt}
        if enabled["col3"] and "proper 3-colouring" in title and "¬ ∃ col" in stmt:
            return {"sid": sid, "eng": "col3", "w": w, "stmt": stmt}
        if enabled["nowalk"] and "no two endless" in title and "let N : List (List ℕ)" in stmt:
            return {"sid": sid, "eng": "nowalk", "w": w, "stmt": stmt}
        if enabled["twowalk"] and "some two endless" in title and "let N : List (List ℕ)" in stmt:
            return {"sid": sid, "eng": "twowalk", "w": w, "stmt": stmt}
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
                check=True,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            subprocess.run(
                ["git", "-C", str(LEDGER_DIR), "push", "origin", "master"],
                check=True,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            log(f"LEDGER_SYNC pushed ({count} new proofs)")
    except Exception as e:
        log(f"LEDGER_SYNC_ERR {e}")


def main():
    enabled = {"nae_neg": True, "col3": True, "nowalk": True, "twowalk": True}
    fails = {"nae_neg": 0, "col3": 0, "nowalk": 0, "twowalk": 0}
    total_submitted = 0
    since_sync = 0
    tried_recent = {}    # sid -> last submit-attempt ts (30m cooldown)
    unsolved_clab = {}   # sid -> last clab-unsolved ts (6h cooldown)

    log("AUTO_CAMPAIGN started (clab-offloaded; engines: nae_neg, col3, nowalk, twowalk)")
    while True:
        try:
            subprocess.run(
                ["git", "-C", str(REPO_DIR), "fetch", "upstream", "--quiet"],
                check=False,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            sids = fetch_open_lib_ids(max_scan=1600)
            now = time.time()
            fresh = []
            for sid in sids:
                mod = sid.replace("-", "_")
                if (ARCHIVE_DIR / f"{mod}.lean").exists():
                    continue
                if now - tried_recent.get(sid, 0) < 1800:
                    continue
                if now - unsolved_clab.get(sid, 0) < 21600:
                    continue
                fresh.append(sid)

            raw_cands = []
            with concurrent.futures.ThreadPoolExecutor(max_workers=16) as ex:
                futs = [ex.submit(classify_row, sid, enabled) for sid in fresh[:1200]]
                for fut in concurrent.futures.as_completed(futs):
                    r = fut.result()
                    if r is not None:
                        raw_cands.append(r)

            solved_items = []
            if raw_cands:
                # Offload heavy multi-core solving to clab CPU cluster
                payload, err = clab_offload.solve_batch_on_clab(raw_cands, est="15m")
                if payload is not None:
                    solved_items = payload.get("solved", [])
                    solved_sids = {item["sid"] for item in solved_items}
                    ts_done = time.time()
                    for rc in raw_cands:
                        if rc["sid"] not in solved_sids:
                            unsolved_clab[rc["sid"]] = ts_done
                    log(
                        f"CLAB_SOLVE host={payload.get('host')} in={len(raw_cands)} "
                        f"solved={len(solved_items)} dt={payload.get('elapsed')}s"
                    )
                else:
                    log(f"CLAB_UNAVAILABLE ({err}); fallback local cap=12")
                    # Conservative local fallback so frodo stays light
                    for rc in raw_cands[:12]:
                        r = clab_solve_worker.solve_one_candidate(rc)
                        if r is not None:
                            solved_items.append(r)
                    solved_items.sort(key=lambda r: (r["priority"], -r["w"], r["sz"], r["sid"]))

            log(
                f"SCAN open={len(sids)} fresh={len(fresh)} matched={len(raw_cands)} "
                f"solvable={len(solved_items)} enabled={enabled}"
            )

            if not solved_items:
                if since_sync > 0:
                    git_sync_ledger(since_sync)
                    since_sync = 0
                time.sleep(180)
                continue

            consec_no_lease = 0
            for item in solved_items[:40]:
                sid = item["sid"]
                eng = item["eng"]
                w = item["w"]
                sz = item["sz"]
                cert = item["cert"]
                if not enabled[eng]:
                    continue
                tried_recent[sid] = time.time()
                if eng == "nae_neg":
                    res = nae_neg_batch.process_one(str(REPO_DIR), sid, str(ARCHIVE_DIR), precomputed=cert)
                elif eng == "col3":
                    res = col3_batch.process_one(str(REPO_DIR), sid, str(ARCHIVE_DIR), precomputed=cert)
                elif eng == "nowalk":
                    res = nowalk_cert_batch.process_one(str(REPO_DIR), sid, str(ARCHIVE_DIR), precomputed=cert)
                else:
                    res = twowalk_batch.process_one(str(REPO_DIR), sid, str(ARCHIVE_DIR), precomputed=cert)

                if isinstance(res, str) and res.startswith("https://"):
                    total_submitted += 1
                    since_sync += 1
                    consec_no_lease = 0
                    fails[eng] = 0
                    log(f"SUBMIT #{total_submitted} [{eng}] {sid} w={w} sz={sz} -> {res}")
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
