#!/usr/bin/env python3
"""
Parallel multi-core pequalnp solver worker designed to run on clab CPU nodes
(SIUE / SIUC). Reads a JSON list of candidate rows, solves them in parallel
across allocated CPU cores with generous search budgets, and writes compact
JSON certificates to the output file.

Also supports `--verify-lean <dir>` on nodes with a local Lean 4.36 pequalnp
workspace (/scratch/atowell/pnp/pequalnp-proofs/lean) to pre-verify generated
Lean files and check axioms before taking a live desk lease.
"""
import argparse
import ast
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import col3_batch
import nae_neg_batch
import nowalk_cert_batch
import twowalk_batch


def solve_one_candidate(cand: dict):
    sid = cand["sid"]
    eng = cand["eng"]
    w = int(cand.get("w") or 0)
    stmt = cand["stmt"]
    t0 = time.monotonic()
    try:
        if eng == "nae_neg":
            sol = nae_neg_batch.can_solve_nae_neg(sid, stmt)
            if sol is None:
                return None
            tot_w, data = sol
            return {
                "sid": sid,
                "eng": eng,
                "w": w,
                "priority": -1,
                "sz": tot_w,
                "elapsed": round(time.monotonic() - t0, 3),
                "cert": {"tot_w": tot_w, "data": data},
            }

        if eng == "col3":
            m_E = re.search(r"E = (\[.*?\]) →", stmt, re.S)
            if not m_E:
                return None
            E = ast.literal_eval(m_E.group(1))
            n = max(max(u, v) for u, v in E) + 1
            best = col3_batch.solve_3col(E, n, max_nodes=8000, top_edges=30)
            if best is None:
                return None
            cnt, u0, v0, tree = best
            return {
                "sid": sid,
                "eng": eng,
                "w": w,
                "priority": 0,
                "sz": cnt,
                "elapsed": round(time.monotonic() - t0, 3),
                "cert": {"cnt": cnt, "u0": u0, "v0": v0, "tree": tree, "n": n},
            }

        if eng == "nowalk":
            m_N = re.search(r"let N : List \(List ℕ\) := (\[\[.*?\]\])", stmt, re.S)
            m_pq = re.search(r"p 0 = (\d+)\s*∧\s*q 0 = (\d+)", stmt)
            if not (m_N and m_pq):
                return None
            N = ast.literal_eval(m_N.group(1))
            n = len(N)
            p0, q0 = int(m_pq.group(1)), int(m_pq.group(2))
            if n <= 28 and p0 < n and q0 < n:
                allm = (1 << n) - 1
                cert, cnt = nowalk_cert_batch.solve_cert(
                    N, p0, q0, allm & ~(1 << q0), allm & ~(1 << p0), budget=4000
                )
                if cert is not None:
                    return {
                        "sid": sid,
                        "eng": eng,
                        "w": w,
                        "priority": 1,
                        "sz": cnt,
                        "elapsed": round(time.monotonic() - t0, 3),
                        "cert": {"cnt": cnt, "cert": cert, "n": n},
                    }
            return None

        if eng == "twowalk":
            m_N = re.search(r"let N : List \(List ℕ\) := (\[\[.*?\]\])", stmt, re.S)
            m_pq = re.search(r"p 0 = (\d+)\s*∧\s*q 0 = (\d+)", stmt)
            if not (m_N and m_pq):
                return None
            N = ast.literal_eval(m_N.group(1))
            p0, q0 = int(m_pq.group(1)), int(m_pq.group(2))
            sol = twowalk_batch.find_disjoint_lassos(N, p0, q0, max_lassos=20000)
            if sol is None:
                return None
            (lp, cp), (lq, cq) = sol
            return {
                "sid": sid,
                "eng": eng,
                "w": w,
                "priority": 2,
                "sz": len(N),
                "elapsed": round(time.monotonic() - t0, 3),
                "cert": {"lp": lp, "cp": cp, "lq": lq, "cq": cq},
            }
    except Exception:
        return None
    return None


def verify_one_lean(args):
    name, src, lean_ws, elan_bin, tmp_root = args
    mod = Path(name).stem
    tmp_file = Path(tmp_root) / f"{mod}.lean"
    check_src = src + f"\n#print axioms PEqualNP.Outside.{mod}\n"
    tmp_file.write_text(check_src, encoding="utf-8")
    env = os.environ.copy()
    env["ELAN_HOME"] = str(Path(elan_bin).parent)
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    t0 = time.monotonic()
    p = subprocess.run(
        ["lake", "env", "lean", str(tmp_file)],
        cwd=lean_ws,
        env=env,
        text=True,
        capture_output=True,
        timeout=300,
    )
    out = (p.stdout + "\n" + p.stderr).strip()
    dt = round(time.monotonic() - t0, 2)
    bad_ax = any(
        bad in out for bad in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")
    )
    ok = (p.returncode == 0) and (not bad_ax)
    return name, {"ok": ok, "rc": p.returncode, "elapsed": dt, "tail": out[-800:]}


def run_verify_lean(verify_json: Path, output_path: Path, workers: int):
    items = json.loads(verify_json.read_text(encoding="utf-8"))
    lean_ws = Path("/scratch/atowell/pnp/pequalnp-proofs/lean")
    elan_bin = Path("/scratch/atowell/pnp/elan/bin")
    if not (lean_ws.is_dir() and (elan_bin / "lake").exists()):
        res = {"available": False, "error": "Lean workspace not present on this node", "results": {}}
        output_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
        return

    tmp_base = "/project/alex_phd/.cache" if Path("/project/alex_phd").is_dir() else tempfile.gettempdir()
    os.makedirs(tmp_base, exist_ok=True)
    tmp_root = tempfile.mkdtemp(prefix="pnp-lean-chk-", dir=tmp_base)
    results = {}
    try:
        tasks = [(k, v, str(lean_ws), str(elan_bin), tmp_root) for k, v in items.items()]
        with concurrent.futures.ProcessPoolExecutor(max_workers=max(1, min(workers, len(tasks)))) as ex:
            for name, r in ex.map(verify_one_lean, tasks):
                results[name] = r
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)

    output_path.write_text(
        json.dumps({"available": True, "results": results}, indent=2), encoding="utf-8"
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--input", required=True)
    ap.add_argument("--output", required=True)
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--mode", choices=("solve", "verify_lean"), default="solve")
    args = ap.parse_args()

    if args.mode == "verify_lean":
        run_verify_lean(Path(args.input), Path(args.output), args.workers)
        return

    cands = json.loads(Path(args.input).read_text(encoding="utf-8"))
    t0 = time.monotonic()
    solved = []
    if cands:
        n_workers = max(1, min(args.workers, len(cands)))
        with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers) as ex:
            for res in ex.map(solve_one_candidate, cands):
                if res is not None:
                    solved.append(res)
    solved.sort(key=lambda r: (r["priority"], -r["w"], r["sz"], r["sid"]))
    payload = {
        "host": os.uname().nodename,
        "workers": args.workers,
        "input_count": len(cands),
        "solved_count": len(solved),
        "elapsed": round(time.monotonic() - t0, 3),
        "solved": solved,
    }
    Path(args.output).write_text(json.dumps(payload), encoding="utf-8")
    print(
        f"CLAB_SOLVE_DONE host={payload['host']} in={len(cands)} solved={len(solved)} dt={payload['elapsed']}s",
        flush=True,
    )


if __name__ == "__main__":
    main()
