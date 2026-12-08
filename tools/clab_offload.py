#!/usr/bin/env python3
"""
Capability-based clab compute offloading helper for the pequalnp campaign.
Queries `clab status --json` dynamically (never hardcodes node names), picks an
eligible CPU cluster with sufficient free CPUs and wall-clock margin, syncs a
tiny self-contained work directory, runs parallel solving or Lean 4.36
pre-verification remotely, and pulls back compact JSON results.
"""
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent
SOLVER_FILES = [
    "clab_solve_worker.py",
    "col3_batch.py",
    "gen_nae_refute.py",
    "nae_neg_batch.py",
    "nowalk_cert_batch.py",
    "twowalk_batch.py",
]


def _parse_est_seconds(est: str) -> int:
    s = est.strip().lower()
    if s.endswith("h"):
        return int(float(s[:-1]) * 3600)
    if s.endswith("m"):
        return int(float(s[:-1]) * 60)
    if s.endswith("s"):
        return int(float(s[:-1]))
    return int(s)


def pick_cpu_cluster(
    min_cpus: int = 4,
    est: str = "15m",
    prefer_clusters=("siue", "siuc"),
    require_lean: bool = False,
):
    """Query `clab status --json` and return (cluster, alloc_cpus, ram_gb) or None."""
    try:
        raw = subprocess.check_output(
            ["clab", "status", "--json"], text=True, timeout=15
        )
        data = json.loads(raw)
    except Exception:
        return None

    est_sec = _parse_est_seconds(est)
    nodes = data.get("nodes", [])
    by_cluster = {}
    for w in nodes:
        if w.get("status") != "online" or w.get("drained") or w.get("provisioning_only"):
            continue
        cluster = w.get("cluster")
        if not cluster or cluster == "home":
            continue
        if require_lean and cluster != "siue":
            continue
        cap = w.get("capacity") or {}
        wall = cap.get("wall_remaining_sec")
        if wall is None:
            wall = w.get("wall_remaining_sec")
        if wall is not None and wall < est_sec + 600:
            continue
        free_cpus = int(cap.get("free_cpus") or 0)
        free_ram = float(cap.get("free_ram_gb") or 0.0)
        gpus_total = len(w.get("gpus") or [])
        if free_cpus < min_cpus or free_ram < 8.0:
            continue
        # Prefer CPU-only nodes over GPU nodes when scoring a cluster
        score = (0 if gpus_total == 0 else 1, -free_cpus)
        cur = by_cluster.get(cluster)
        if cur is None or score < cur[0]:
            by_cluster[cluster] = (score, free_cpus, int(free_ram))

    order = ["siue"] if require_lean else list(prefer_clusters)
    for c in order:
        if c in by_cluster:
            _, free_cpus, free_ram = by_cluster[c]
            alloc_cpus = min(16, max(min_cpus, free_cpus // 2 if free_cpus >= 8 else free_cpus))
            alloc_ram = min(32, max(8, min(free_ram, alloc_cpus * 2)))
            return c, alloc_cpus, alloc_ram
    return None


def _run_clab_job(
    work_dir: Path,
    cluster: str,
    cpus: int,
    ram_gb: int,
    est: str,
    cmd_str: str,
    out_filename: str,
    timeout_sec: int = 960,
):
    cmd = [
        "clab",
        "submit",
        "--project",
        "pequalnp",
        "--cluster",
        cluster,
        "--cpus",
        str(cpus),
        "--ram",
        str(ram_gb),
        "--priority",
        "low",
        "--est",
        est,
        "--sync",
        "--output",
        out_filename,
        "--wait",
        "--",
        "bash",
        "-c",
        cmd_str,
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(work_dir),
        text=True,
        capture_output=True,
        timeout=timeout_sec,
    )
    out_path = work_dir / out_filename
    if proc.returncode != 0 or not out_path.exists():
        tail = (proc.stdout + "\n" + proc.stderr)[-600:]
        return None, f"rc={proc.returncode} {tail}"
    return json.loads(out_path.read_text(encoding="utf-8")), None


def solve_batch_on_clab(candidates: list, est: str = "15m"):
    """
    Offload parallel candidate solving to an available clab CPU cluster.
    Returns (payload_dict, error_str). `payload_dict` is None on failure.
    """
    if not candidates:
        return {"input_count": 0, "solved_count": 0, "solved": [], "host": "none"}, None

    min_cpus = 2 if len(candidates) <= 4 else 4
    picked = pick_cpu_cluster(min_cpus=min_cpus, est=est)
    if picked is None:
        return None, "no_eligible_clab_cpu_cluster"

    cluster, cpus, ram_gb = picked
    cpus = min(cpus, max(2, len(candidates)))
    work_dir = Path(tempfile.mkdtemp(prefix="pnp-clab-solve-"))
    try:
        for fn in SOLVER_FILES:
            shutil.copy2(TOOLS_DIR / fn, work_dir / fn)
        (work_dir / "candidates.json").write_text(
            json.dumps(candidates), encoding="utf-8"
        )
        remote_cmd = (
            "export PYTHONDONTWRITEBYTECODE=1; "
            "if [ -d /project/alex_phd ]; then export TMPDIR=/project/alex_phd/.cache; mkdir -p \"$TMPDIR\"; "
            "elif [ -d /scratch/siu856591280 ]; then export TMPDIR=/scratch/siu856591280/tmp; mkdir -p \"$TMPDIR\"; fi; "
            "PY=$(command -v python3 || echo /home/atowell/.local/bin/python3); "
            f"\"$PY\" clab_solve_worker.py --mode solve --input candidates.json --output solved.json --workers {cpus}"
        )
        return _run_clab_job(
            work_dir, cluster, cpus, ram_gb, est, remote_cmd, "solved.json"
        )
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


def verify_lean_on_clab(files: dict, est: str = "15m"):
    """
    Pre-verify a dict of `{filename.lean: lean_source}` on SIUE clab using the
    node's Lean 4.36 workspace. Returns (payload_dict, error_str).
    """
    if not files:
        return {"available": True, "results": {}}, None

    picked = pick_cpu_cluster(min_cpus=2, est=est, require_lean=True)
    if picked is None:
        return None, "no_eligible_siue_cluster"

    cluster, cpus, ram_gb = picked
    cpus = min(cpus, max(2, len(files) * 2))
    work_dir = Path(tempfile.mkdtemp(prefix="pnp-clab-lean-"))
    try:
        for fn in SOLVER_FILES:
            shutil.copy2(TOOLS_DIR / fn, work_dir / fn)
        (work_dir / "lean_files.json").write_text(
            json.dumps(files), encoding="utf-8"
        )
        remote_cmd = (
            "export PYTHONDONTWRITEBYTECODE=1; "
            "PY=$(command -v python3 || echo /home/atowell/.local/bin/python3); "
            f"\"$PY\" clab_solve_worker.py --mode verify_lean --input lean_files.json --output verify_out.json --workers {max(1, cpus // 2)}"
        )
        return _run_clab_job(
            work_dir, cluster, cpus, ram_gb, est, remote_cmd, "verify_out.json"
        )
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    print(json.dumps({"picked_cpu": pick_cpu_cluster(), "picked_lean": pick_cpu_cluster(require_lean=True)}, indent=2))
