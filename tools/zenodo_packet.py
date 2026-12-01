"""Build the deterministic Zenodo packet for the pequalnp contributions collection (v2.0.0).

Usage: zenodo_packet.py VERSION REPRO_DIR OUT_DIR
  REPRO_DIR holds the replay evidence:
    run_stage1.sh, run_zeropr.sh, run_crown.sh, replay.txt, summary.tsv, negative.tsv, outside_guard.txt
Writes OUT_DIR/pequalnp-contributions-vVERSION.zip (fixed timestamps, sorted entries) and
prints its SHA-256. Every file in the ZIP is listed with its SHA-256 in MANIFEST.json.
"""
import glob
import hashlib
import json
import os
import re
import sys
import zipfile
from pathlib import Path

L = Path(__file__).resolve().parent.parent
EPOCH = (2026, 12, 1, 0, 0, 0)

UPSTREAM_COMMIT = "083ffc8ae0eee960f68c9c8c37dffeac2df0438c"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LEAN_VERSION = "4.36.0"

ACCEPTED = [
    {
        "step": "L-meta-73824",
        "file": "proofs/accepted/L_meta_73824.lean",
        "theorem": "PEqualNP.Outside.L_meta_73824",
        "status": "upstream_merged",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/108141",
        "submitted_at": "2026-11-30T09:44:16Z",
        "merged_at": "2026-11-30T16:11:21Z",
        "merge_commit": "780a095a0124ea83063cee96fd248b569ae3ebd1",
        "upstream_path": "lean/PEqualNP/Outside/L_meta_73824.lean",
        "generator": "tools/censusgen.py",
        "template": "tools/templates/L_meta_72710.lean",
        "template_credit": "HatBat, merged proof of L-meta-72710 (PR #88411)",
        "generate": "python3 tools/censusgen.py tools/templates/L_meta_72710.lean L_meta_73824 24689961 10 proofs/accepted/L_meta_73824.lean",
        "claim": "For the 5x5 bipartite graph A with A(i,j) = bit 5i+j of 24689961, no circuit of at most 10 "
                 "AND/OR gates of fan-in at most two, each gate reading only earlier wires (ReadsBack 10), "
                 "represents A.",
    },
]

ZERO_PR_SPECS = [
    {
        "step": "L-meta-115550",
        "src_rel": "proofs/presolved/L-meta-115550.lean",
        "file": "proofs/zero_pr/L_meta_115550.lean",
        "theorem": "PEqualNP.Outside.L_meta_115550",
        "family": "triangle_4v_mono",
        "status": "verified_zero_pr_unsubmitted",
        "pr_audit_at": "2026-12-01T02:17:27Z",
        "upstream_prs_found": 0,
        "submission_note": "Zero open or merged PRs in open-goat/pequalnp-proofs as of pr_audit_at; upstream submission blocked by pequalnp.com desk pause (tools/pnp.sh exits 3 while paused). Not yet upstream-accepted.",
        "generator": "tools/exact_dag.cpp + tools/exact_template.py",
        "template_credit": "Seonglae Cho (GitHub seonglae), merged proof V_meta_94657__k11.lean (PR #92490)",
        "claim": "No monotone fan-in-2 AND/OR circuit (Monotone2) of at most 8 gates computes 4-vertex triangle detection on 6 edge inputs (truth table 18370407733032681600).",
    },
    {
        "step": "L-meta-115551",
        "src_rel": "proofs/presolved/L-meta-115551.lean",
        "file": "proofs/zero_pr/L_meta_115551.lean",
        "theorem": "PEqualNP.Outside.L_meta_115551",
        "family": "triangle_4v_one_not",
        "status": "verified_zero_pr_unsubmitted",
        "pr_audit_at": "2026-12-01T02:17:27Z",
        "upstream_prs_found": 0,
        "submission_note": "Zero open or merged PRs in open-goat/pequalnp-proofs as of pr_audit_at; upstream submission blocked by pequalnp.com desk pause (tools/pnp.sh exits 3 while paused). Not yet upstream-accepted.",
        "generator": "tools/exact_dag.cpp + tools/exact_template.py",
        "template_credit": "Seonglae Cho (GitHub seonglae), merged proof V_meta_94657__k11.lean (PR #92490)",
        "claim": "No fan-in-2 AND/OR/NOT circuit (FanInTwo) with at most 1 NOT gate and at most 8 total gates computes 4-vertex triangle detection on 6 edge inputs (truth table 18370407733032681600).",
    },
    {
        "step": "L-meta-115542",
        "src_rel": "proofs/presolved/L-meta-115542.lean",
        "file": "proofs/zero_pr/L_meta_115542.lean",
        "theorem": "PEqualNP.Outside.L_meta_115542",
        "family": "crown_6x6",
        "status": "verified_zero_pr_unsubmitted",
        "pr_audit_at": "2026-12-01T02:18:20Z",
        "upstream_prs_found": 0,
        "submission_note": "Zero open or merged PRs in open-goat/pequalnp-proofs as of pr_audit_at; upstream submission blocked by pequalnp.com desk pause (tools/pnp.sh exits 3 while paused). Not yet upstream-accepted.",
        "generator": "standalone Lean 4 adaptation of crown threshold elimination",
        "template_credit": "GitHub user samspineai, merged proof L_meta_18487.lean (PR #23011)",
        "claim": "The 6x6 crown bipartite graph (u != v on Fin 6) cannot be represented by any monotone fan-in-2 AND/OR circuit of at most 17 gates (not RepSizeAtMost crown_6 17).",
    },
    {
        "step": "L-meta-115543",
        "src_rel": "proofs/presolved/L-meta-115543.lean",
        "file": "proofs/zero_pr/L_meta_115543.lean",
        "theorem": "PEqualNP.Outside.L_meta_115543",
        "family": "crown_7x7",
        "status": "verified_zero_pr_unsubmitted",
        "pr_audit_at": "2026-12-01T02:18:20Z",
        "upstream_prs_found": 0,
        "submission_note": "Zero open or merged PRs in open-goat/pequalnp-proofs as of pr_audit_at; upstream submission blocked by pequalnp.com desk pause (tools/pnp.sh exits 3 while paused). Not yet upstream-accepted.",
        "generator": "standalone Lean 4 adaptation of crown threshold elimination",
        "template_credit": "GitHub user samspineai, merged proof L_meta_18487.lean (PR #23011)",
        "claim": "The 7x7 crown bipartite graph (u != v on Fin 7) cannot be represented by any monotone fan-in-2 AND/OR circuit of at most 21 gates (not RepSizeAtMost crown_7 21).",
    },
]

ZERO_PR_IDS = {x["step"] for x in ZERO_PR_SPECS}

BUNDLED_TOOLS = [
    "tools/censusgen.py",
    "tools/templates/L_meta_72710.lean",
    "tools/exactgen.py",
    "tools/exact_dag.cpp",
    "tools/exact_template.py",
    "tools/mono7gen.py",
    "tools/mono7_dag.py",
    "tools/mono7_solver.py",
    "tools/mono7_template.py",
]

REPRO_FILES = [
    "run_stage1.sh",
    "run_zeropr.sh",
    "run_crown.sh",
    "run_neg19.sh",
    "replay.txt",
    "summary.tsv",
    "negative.tsv",
    "outside_guard.txt",
]


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def parse_independent_proofs():
    """Collect the 32 independently verified proofs (excluding the 4 zero-PR units)."""
    entries = []
    file_map = {}
    for mp in sorted(glob.glob(str(L / "proofs/presolved/*.meta.json"))):
        meta = json.loads(Path(mp).read_text(encoding="utf-8"))
        unit = meta["unit"]
        if unit in ZERO_PR_IDS:
            continue
        lean_p = Path(mp.replace(".meta.json", ".lean"))
        raw = lean_p.read_bytes()
        txt = raw.decode("utf-8")
        m = re.search(r"theorem\s+(PEqualNP\.Outside\.\w+)\s*:([\s\S]*?):=\s*by", txt)
        assert m, f"Missing theorem header in {lean_p}"
        thm = m.group(1)
        stmt = " ".join(m.group(2).split())
        canon = os.path.basename(meta["file"])
        arc_path = f"proofs/independent/{canon}"
        file_map[arc_path] = raw
        if meta["kind"] == "value":
            n = meta["n"]
            k = meta["value_k"]
            tm = re.search(r"\((\d+)\s*:\s*ℕ\)\.testBit", stmt)
            t_val = tm.group(1) if tm else "?"
            entries.append({
                "step": unit,
                "file": arc_path,
                "theorem": thm,
                "family": f"v_exact_n{n}",
                "n": n,
                "exact_k": k,
                "status": "independent_verified_unsubmitted",
                "priority_note": "Pre-existing upstream PR was already queued in open-goat/pequalnp-proofs; no duplicate PR opened and no discovery priority claimed.",
                "generator": "tools/exactgen.py",
                "template_credit": "Seonglae Cho (GitHub seonglae), merged proof V_meta_94657__k11.lean (PR #92490)",
                "bytes": len(raw),
                "sha256": sha(raw),
                "claim": f"Exact fan-in-2 AND/OR/NOT circuit size of the {n}-input Boolean function with truth table {t_val} is {k}.",
            })
        else:
            nm = re.search(r"HasCircuitSize\s+(\d+)", stmt)
            n = int(nm.group(1))
            tm = re.search(r"Nat\.testBit\s+(\([^)]+\)|\d+)", stmt)
            t_expr = tm.group(1) if tm else "?"
            tier = "tier1_freeaig" if "FreeAIG" in txt else "tier2_lowerbin_dag"
            gen = "tools/mono7gen.py" if tier == "tier1_freeaig" else "tools/mono7gen.py (via tools/mono7_dag.py)"
            tcred = (
                "GitHub user xyzzyy, merged proof L_meta_91654.lean (PR #88922)"
                if tier == "tier1_freeaig"
                else "Seonglae Cho (GitHub seonglae), merged proof V_meta_94657__k11.lean (PR #92490)"
            )
            entries.append({
                "step": unit,
                "file": arc_path,
                "theorem": thm,
                "family": f"mono{n}",
                "n": n,
                "backend": tier,
                "status": "independent_verified_unsubmitted",
                "priority_note": "Pre-existing upstream PR was already queued in open-goat/pequalnp-proofs; no duplicate PR opened and no discovery priority claimed.",
                "generator": gen,
                "template_credit": tcred,
                "bytes": len(raw),
                "sha256": sha(raw),
                "claim": f"NOT gates save nothing for the {n}-input monotone Boolean function with truth table {t_expr}: every fan-in-2 AND/OR/NOT circuit of size s has a monotone AND/OR circuit of size <= s.",
            })
    return entries, file_map


def main():
    version, repro, out = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    files = {}

    # 1. Accepted proof
    accepted_out = []
    for a in ACCEPTED:
        raw = (L / "proofs/submitted" / Path(a["file"]).name).read_bytes()
        files[a["file"]] = raw
        entry = dict(a)
        entry["bytes"] = len(raw)
        entry["sha256"] = sha(raw)
        accepted_out.append(entry)

    # 2. Brand-new 0-PR verified proofs (awaiting desk unpause)
    zero_pr_out = []
    for z in ZERO_PR_SPECS:
        raw = (L / z["src_rel"]).read_bytes()
        files[z["file"]] = raw
        entry = {k: v for k, v in z.items() if k != "src_rel"}
        entry["bytes"] = len(raw)
        entry["sha256"] = sha(raw)
        zero_pr_out.append(entry)

    # 3. 32 independent verified proofs (pre-existing queued upstream PRs)
    indep_entries, indep_files = parse_independent_proofs()
    files.update(indep_files)

    # 4. Generators & templates
    for rel in BUNDLED_TOOLS:
        files[rel] = (L / rel).read_bytes()

    # 5. License, Notice, docs
    for name in ("LICENSE", "NOTICE"):
        files[name] = (L / name).read_bytes()
    for name in ("README.md", "REPRODUCE.md", "CITATION.cff"):
        files[name] = (L / "publication" / name).read_bytes()

    # 6. Replay evidence
    for name in REPRO_FILES:
        files["evidence/replay/" + name] = (repro / name).read_bytes()

    # 7. collection.json
    collection = {
        "version": version,
        "concept_doi": "10.5281/zenodo.24694734",
        "ledger": "https://github.com/queelius/pequalnp-ledger",
        "upstream_repository": "https://github.com/open-goat/pequalnp-proofs",
        "replay_pinned_commit": UPSTREAM_COMMIT,
        "lean_version": LEAN_VERSION,
        "mathlib_rev": MATHLIB_REV,
        "counts": {
            "accepted_upstream_merged": len(accepted_out),
            "zero_pr_verified_unsubmitted": len(zero_pr_out),
            "independent_verified_unsubmitted": len(indep_entries),
            "total_lean_verified_proofs": len(accepted_out) + len(zero_pr_out) + len(indep_entries),
            "bundled_tool_files": len(BUNDLED_TOOLS),
        },
        "accepted": accepted_out,
        "zero_pr_verified": zero_pr_out,
        "independent_verified": indep_entries,
        "generators": BUNDLED_TOOLS,
    }
    files["collection.json"] = (json.dumps(collection, indent=2) + "\n").encode("utf-8")

    # 8. MANIFEST.json
    manifest = {p: {"bytes": len(b), "sha256": sha(b)} for p, b in sorted(files.items())}
    files["MANIFEST.json"] = (json.dumps(manifest, indent=2) + "\n").encode("utf-8")

    out.mkdir(parents=True, exist_ok=True)
    zpath = out / f"pequalnp-contributions-v{version}.zip"
    root = f"pequalnp-contributions-v{version}/"
    with zipfile.ZipFile(zpath, "w", zipfile.ZIP_DEFLATED) as zf:
        for p in sorted(files):
            info = zipfile.ZipInfo(root + p, EPOCH)
            info.external_attr = 0o644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            zf.writestr(info, files[p])
    print(zpath, zpath.stat().st_size, sha(zpath.read_bytes()))


if __name__ == "__main__":
    main()
