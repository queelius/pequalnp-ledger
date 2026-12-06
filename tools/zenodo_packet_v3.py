"""Build the deterministic Zenodo packet for the pequalnp contributions collection (v3.0.0).

Usage: zenodo_packet_v3.py VERSION V2_REPRO_DIR V3_REPRO_DIR OUT_DIR
Writes OUT_DIR/pequalnp-contributions-vVERSION.zip (fixed timestamps, sorted entries) and
prints its SHA-256. Every file in the ZIP is listed with its SHA-256 in MANIFEST.json.
"""
import glob
import hashlib
import json
import os
import re
import subprocess
import sys
import zipfile
from pathlib import Path

L = Path(__file__).resolve().parent.parent
PROOFS_REPO = L.parent / "pequalnp-proofs"
EPOCH = (2026, 12, 6, 0, 0, 0)

UPSTREAM_COMMIT_V2 = "083ffc8ae0eee960f68c9c8c37dffeac2df0438c"
UPSTREAM_COMMIT_V3 = "147979db20293974e0a776d2b6e1bf9b704b6c2f"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LEAN_VERSION = "4.36.0"

ACCEPTED_BASE = [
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
        "weight": None,
        "generator": "tools/censusgen.py",
        "template_credit": "HatBat, merged proof of L-meta-72710 (PR #88411)",
        "claim": "For the 5x5 bipartite graph A with A(i,j) = bit 5i+j of 24689961, no circuit of at most 10 AND/OR gates of fan-in at most two with ReadsBack 10 represents A.",
    },
    {
        "step": "L-clb-508",
        "file": "proofs/accepted/L_clb_508.lean",
        "theorem": "PEqualNP.Outside.L_clb_508",
        "status": "upstream_merged",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/214871",
        "submitted_at": "2026-12-06T00:30:00Z",
        "merged_at": "2026-12-06T00:52:07Z",
        "merge_commit": "8c4f14afd0142ceb8f93b1871a8005902701a603",
        "upstream_path": "lean/PEqualNP/Outside/L_clb_508.lean",
        "weight": 200,
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "Switched GF(2) equations of at most two unknowns each: unsatisfiability has a monotone fan-in-2 AND/OR circuit of at most 4r + 2(2d+2)^3 clog2(2d+2) + d + 2 gates.",
    },
    {
        "step": "L-clb-516",
        "file": "proofs/accepted/L_clb_516.lean",
        "theorem": "PEqualNP.Outside.L_clb_516",
        "status": "upstream_merged",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/214873",
        "submitted_at": "2026-12-06T00:31:00Z",
        "merged_at": "2026-12-06T00:55:28Z",
        "merge_commit": "7e8a08fae02ca0a704b69af64089266bbfcc41c1",
        "upstream_path": "lean/PEqualNP/Outside/L_clb_516.lean",
        "weight": 200,
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "Implication chain x_1, x_i -> x_(i+1), not x_N: for 2^t <= N over any field F, the constant 1 is no F-linear combination of indicators of sub-cubes fixing <= t bits inside a violated clause.",
    },
    {
        "step": "L-lib-25511",
        "file": "proofs/accepted/L_lib_25511.lean",
        "theorem": "PEqualNP.Outside.L_lib_25511",
        "status": "upstream_merged",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/215022",
        "submitted_at": "2026-12-06T01:46:00Z",
        "merged_at": "2026-12-06T02:15:24Z",
        "merge_commit": "86654c937c4a93daaaaea8a8eef44f4ce31fd3ac",
        "upstream_path": "lean/PEqualNP/Outside/L_lib_25511.lean",
        "weight": 120,
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "At width four the 3-coloring pebble test passes on every triangle-free graph.",
    },
    {
        "step": "L-lib-25512",
        "file": "proofs/accepted/L_lib_25512.lean",
        "theorem": "PEqualNP.Outside.L_lib_25512",
        "status": "upstream_merged",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/215024",
        "submitted_at": "2026-12-06T01:47:00Z",
        "merged_at": "2026-12-06T02:15:24Z",
        "merge_commit": "86654c937c4a93daaaaea8a8eef44f4ce31fd3ac",
        "upstream_path": "lean/PEqualNP/Outside/L_lib_25512.lean",
        "weight": 40,
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "At every size n >= 11, some graph with no proper 3-coloring (Grotzsch graph + isolated vertices) passes the width-4 pebble test.",
    },
    {
        "step": "L-clb-519",
        "file": "proofs/accepted/L_clb_519.lean",
        "theorem": "PEqualNP.Outside.L_clb_519",
        "status": "upstream_merged",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/215087",
        "submitted_at": "2026-12-06T02:15:00Z",
        "merged_at": "2026-12-06T02:38:38Z",
        "merge_commit": "a4ce99aefc0f0c051eb227a1878e042976d7eb32",
        "upstream_path": "lean/PEqualNP/Outside/L_clb_519.lean",
        "weight": 200,
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "Leaf gate on pairs: c^components maps keep a clause monochromatic; rejected maps <= sum over clauses; accepted k-sets <= C(R+1,2) C(q-2,k-2).",
    },
    {
        "step": "L-clb-302",
        "file": "proofs/accepted/L_clb_302.lean",
        "theorem": "PEqualNP.Outside.L_clb_302",
        "status": "upstream_merged",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/215205",
        "submitted_at": "2026-12-06T03:16:00Z",
        "merged_at": "2026-12-06T03:46:37Z",
        "merge_commit": "eb1fdf30276793ee62d4fc9cfff50f96f6bf1a28",
        "upstream_path": "lean/PEqualNP/Outside/L_clb_302.lean",
        "weight": 100,
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "A fixed tripartite suffix embeds each clique edge-count slice on n vertices in the exact half-edge layer on 8n vertices while preserving r-cliques (r >= 4).",
    },
    {
        "step": "L-clb-304",
        "file": "proofs/accepted/L_clb_304.lean",
        "theorem": "PEqualNP.Outside.L_clb_304",
        "status": "upstream_merged",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/215206",
        "submitted_at": "2026-12-06T03:17:00Z",
        "merged_at": "2026-12-06T03:46:37Z",
        "merge_commit": "eb1fdf30276793ee62d4fc9cfff50f96f6bf1a28",
        "upstream_path": "lean/PEqualNP/Outside/L_clb_304.lean",
        "weight": 40,
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "Exact half-edge monotone clique circuits transfer to a fixed edge-count slice with at most two extra constant gates.",
    },
]

RECENT_PR_CANDIDATES = [
    {
        "step": "L-clb-282",
        "mod": "L_clb_282",
        "theorem": "PEqualNP.Outside.L_clb_282",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/215440",
        "submitted_at": "2026-12-06T07:34:00Z",
        "weight": 100,
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "Accepting an entire upper edge layer (b edges, 2b < v, k >= 3, a < b) forces at least 2^b maximal false accepts for k-clique detection among graphs with a < wt <= b.",
    },
    {
        "step": "L-clb-284",
        "mod": "L_clb_284",
        "theorem": "PEqualNP.Outside.L_clb_284",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/215441",
        "submitted_at": "2026-12-06T07:34:27Z",
        "weight": 100,
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "A separator cover rejecting all maximal false accepts of an exact-layer monotone k-clique circuit h extends h to the interval [a, a+w] in at most h.size + sum d.size + ds.length monotone fan-in-2 gates.",
    },
]

ZERO_PR_SPECS = [
    {
        "step": "L-clb-566",
        "src_rel": "proofs/earmark_dec05/L_clb_566.lean",
        "file": "proofs/zero_pr/L_clb_566.lean",
        "theorem": "PEqualNP.Outside.L_clb_566",
        "family": "general_circuit_lower_bounds",
        "status": "verified_zero_pr_earmarked",
        "discussion": "https://github.com/open-goat/pequalnp-proofs/discussions/214808#discussioncomment-20171483",
        "pr_audit_at": "2026-12-06T07:32:00Z",
        "upstream_prs_found": 0,
        "submission_note": "Earmark requested on Discussion #214808 (0 PRs, 0 prior Discussions); awaiting desk reservation. Not yet upstream-accepted.",
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "Large q: monotone g rejecting a q^(-B) share of c-color maps accepts at most 2 C(3B+1,2) units of k-sets containing an accepted sub-clique of 2..l <= c^(1/2-1/N) vertices (N >= 3).",
    },
    {
        "step": "L-lib-25516",
        "src_rel": "proofs/earmark_dec05/L_lib_25516.lean",
        "file": "proofs/zero_pr/L_lib_25516.lean",
        "theorem": "PEqualNP.Outside.L_lib_25516",
        "family": "pebble_games",
        "status": "verified_zero_pr_earmarked",
        "discussion": "https://github.com/open-goat/pequalnp-proofs/discussions/214808",
        "pr_audit_at": "2026-12-06T07:32:00Z",
        "upstream_prs_found": 0,
        "submission_note": "Earmark requested on Discussion #214808 (0 PRs, 0 prior Discussions); awaiting desk reservation. Not yet upstream-accepted.",
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "At width five the 3-coloring pebble test fails on the 11-vertex Grotzsch graph (5-cycle with shadows and an apex).",
    },
    {
        "step": "L-clb-291",
        "src_rel": "proofs/earmark_dec05/L_clb_291.lean",
        "file": "proofs/zero_pr/L_clb_291.lean",
        "theorem": "PEqualNP.Outside.L_clb_291",
        "family": "general_circuit_lower_bounds",
        "status": "verified_zero_pr_earmarked",
        "discussion": "https://github.com/open-goat/pequalnp-proofs/discussions/214808#discussioncomment-20176403",
        "pr_audit_at": "2026-12-06T07:39:25Z",
        "upstream_prs_found": 0,
        "submission_note": "Earmark requested on Discussion #214808 (0 PRs, 0 prior Discussions); awaiting desk reservation. Not yet upstream-accepted.",
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "Assuming the private-block gate bound, any fan-in-2 AND/OR/NOT circuit for the middle k-clique slice on 4r vertices needs at least m + 1 + notCount C gates (121 + notCount C for triangles on 16 vertices).",
    },
    {
        "step": "L-meta-115550",
        "src_rel": "proofs/presolved/L-meta-115550.lean",
        "file": "proofs/zero_pr/L_meta_115550.lean",
        "theorem": "PEqualNP.Outside.L_meta_115550",
        "family": "triangle_4v_mono",
        "status": "verified_zero_pr_unsubmitted",
        "pr_audit_at": "2026-12-01T02:17:27Z",
        "upstream_prs_found": 0,
        "submission_note": "Carried from v2.0.0; 0 PRs at 2026-12-01 audit while desk paused. Not upstream-accepted.",
        "generator": "tools/exact_dag.cpp + tools/exact_template.py",
        "template_credit": "Seonglae Cho (GitHub seonglae), merged proof V_meta_94657__k11.lean (PR #92490)",
        "claim": "No monotone fan-in-2 AND/OR circuit (Monotone2) of at most 8 gates computes 4-vertex triangle detection on 6 edge inputs.",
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
        "submission_note": "Carried from v2.0.0; 0 PRs at 2026-12-01 audit while desk paused. Not upstream-accepted.",
        "generator": "tools/exact_dag.cpp + tools/exact_template.py",
        "template_credit": "Seonglae Cho (GitHub seonglae), merged proof V_meta_94657__k11.lean (PR #92490)",
        "claim": "No fan-in-2 AND/OR/NOT circuit with at most 1 NOT gate and at most 8 total gates computes 4-vertex triangle detection on 6 edge inputs.",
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
        "submission_note": "Carried from v2.0.0; 0 PRs at 2026-12-01 audit while desk paused. Not upstream-accepted.",
        "generator": "standalone Lean 4 adaptation of crown threshold elimination",
        "template_credit": "GitHub user samspineai, merged proof L_meta_18487.lean (PR #23011)",
        "claim": "The 6x6 crown bipartite graph cannot be represented by any monotone fan-in-2 AND/OR circuit of at most 17 gates.",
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
        "submission_note": "Carried from v2.0.0; 0 PRs at 2026-12-01 audit while desk paused. Not upstream-accepted.",
        "generator": "standalone Lean 4 adaptation of crown threshold elimination",
        "template_credit": "GitHub user samspineai, merged proof L_meta_18487.lean (PR #23011)",
        "claim": "The 7x7 crown bipartite graph cannot be represented by any monotone fan-in-2 AND/OR circuit of at most 21 gates.",
    },
]

EXTRA_INDEPENDENT = [
    {
        "step": "L-lib-25649",
        "src_rel": "proofs/earmark_dec05/L_lib_25649.lean",
        "file": "proofs/independent/L_lib_25649.lean",
        "theorem": "PEqualNP.Outside.L_lib_25649",
        "family": "matching_gadgets",
        "status": "independent_verified_unsubmitted",
        "priority_note": "Another contributor reported the predecessor row finished at 2026-12-06T00:36Z; archived strictly as an independent Lean 4 proof and verification with no discovery priority claimed.",
        "generator": "hand-engineered Lean 4 proof (AI-assisted)",
        "claim": "One matching graph recognizes the parity intervals spanned by signed incidence permissions at every degree.",
    }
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

V2_REPRO_FILES = [
    "run_stage1.sh",
    "run_zeropr.sh",
    "run_crown.sh",
    "run_neg19.sh",
    "replay.txt",
    "summary.tsv",
    "negative.tsv",
    "outside_guard.txt",
    "outside_guard_v3.txt",
]

V3_REPRO_FILES = [
    "v3_summary.tsv",
    "v3_negative.tsv",
]


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def check_upstream_landed(mod: str):
    """Return (commit_hash, commit_iso) if lean/PEqualNP/Outside/<mod>.lean is on upstream/main."""
    path = f"lean/PEqualNP/Outside/{mod}.lean"
    rc = subprocess.run(
        ["git", "-C", str(PROOFS_REPO), "cat-file", "-e", f"upstream/main:{path}"],
        capture_output=True,
    ).returncode
    if rc != 0:
        return None
    out = subprocess.check_output(
        ["git", "-C", str(PROOFS_REPO), "log", "upstream/main", "-n", "1", "--format=%H %cI", "--", path]
    ).decode().strip()
    parts = out.split()
    return (parts[0], parts[1]) if len(parts) >= 2 else None


def parse_v2_independent_proofs():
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
                "claim": f"NOT gates save nothing for the {n}-input monotone Boolean function with truth table {t_expr}.",
            })
    return entries, file_map


def main():
    version, v2_repro, v3_repro, out = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4])
    files = {}

    # 1. Upstream-accepted proofs
    accepted_out = []
    for a in ACCEPTED_BASE:
        raw = (L / "proofs/submitted" / Path(a["file"]).name).read_bytes()
        files[a["file"]] = raw
        entry = dict(a)
        entry["bytes"] = len(raw)
        entry["sha256"] = sha(raw)
        accepted_out.append(entry)

    # 1b. Check whether recent reserved PRs (L-clb-282, L-clb-284) landed or remain open PRs
    submitted_open_out = []
    for cand in RECENT_PR_CANDIDATES:
        raw = (L / "proofs/submitted" / f"{cand['mod']}.lean").read_bytes()
        landed = check_upstream_landed(cand["mod"])
        if landed is not None:
            arc = f"proofs/accepted/{cand['mod']}.lean"
            files[arc] = raw
            accepted_out.append({
                "step": cand["step"],
                "file": arc,
                "theorem": cand["theorem"],
                "status": "upstream_merged",
                "pr": cand["pr"],
                "submitted_at": cand["submitted_at"],
                "merged_at": landed[1],
                "merge_commit": landed[0],
                "upstream_path": f"lean/PEqualNP/Outside/{cand['mod']}.lean",
                "weight": cand["weight"],
                "generator": cand["generator"],
                "claim": cand["claim"],
                "bytes": len(raw),
                "sha256": sha(raw),
            })
        else:
            arc = f"proofs/submitted_open_pr/{cand['mod']}.lean"
            files[arc] = raw
            submitted_open_out.append({
                "step": cand["step"],
                "file": arc,
                "theorem": cand["theorem"],
                "status": "submitted_reserved_pr_open",
                "pr": cand["pr"],
                "submitted_at": cand["submitted_at"],
                "weight": cand["weight"],
                "generator": cand["generator"],
                "claim": cand["claim"],
                "bytes": len(raw),
                "sha256": sha(raw),
            })

    # 2. Newly proved 0-PR uncontested / earmarked proofs
    zero_pr_out = []
    for z in ZERO_PR_SPECS:
        raw = (L / z["src_rel"]).read_bytes()
        files[z["file"]] = raw
        entry = {k: v for k, v in z.items() if k != "src_rel"}
        entry["bytes"] = len(raw)
        entry["sha256"] = sha(raw)
        zero_pr_out.append(entry)

    # 3. Independently verified proofs (32 v2 + L-lib-25649)
    indep_entries, indep_files = parse_v2_independent_proofs()
    files.update(indep_files)
    for ex in EXTRA_INDEPENDENT:
        raw = (L / ex["src_rel"]).read_bytes()
        files[ex["file"]] = raw
        entry = {k: v for k, v in ex.items() if k != "src_rel"}
        entry["bytes"] = len(raw)
        entry["sha256"] = sha(raw)
        indep_entries.append(entry)

    # 4. Generators & templates
    for rel in BUNDLED_TOOLS:
        files[rel] = (L / rel).read_bytes()

    # 5. License, Notice, docs
    for name in ("LICENSE", "NOTICE"):
        files[name] = (L / name).read_bytes()
    for name in ("README.md", "REPRODUCE.md", "CITATION.cff"):
        files[name] = (L / "publication" / name).read_bytes()

    # 6. Replay evidence (v2 carried forward + v3 fresh replay)
    for name in V2_REPRO_FILES:
        files["evidence/replay/" + name] = (v2_repro / name).read_bytes()
    for name in V3_REPRO_FILES:
        files["evidence/replay/" + name] = (v3_repro / name).read_bytes()
    files["evidence/replay/run_v3_replay.sh"] = Path("/tmp/pnp-goal/v3_replay/run_v3_replay.sh").read_bytes()

    # 7. collection.json
    total_proofs = len(accepted_out) + len(submitted_open_out) + len(zero_pr_out) + len(indep_entries)
    collection = {
        "version": version,
        "concept_doi": "10.5281/zenodo.24694734",
        "ledger": "https://github.com/queelius/pequalnp-ledger",
        "upstream_repository": "https://github.com/open-goat/pequalnp-proofs",
        "replay_pinned_commit_v2": UPSTREAM_COMMIT_V2,
        "replay_pinned_commit_v3": UPSTREAM_COMMIT_V3,
        "lean_version": LEAN_VERSION,
        "mathlib_rev": MATHLIB_REV,
        "counts": {
            "accepted_upstream_merged": len(accepted_out),
            "submitted_reserved_pr_open": len(submitted_open_out),
            "zero_pr_verified_unsubmitted": len(zero_pr_out),
            "independent_verified_unsubmitted": len(indep_entries),
            "total_lean_verified_proofs": total_proofs,
            "bundled_tool_files": len(BUNDLED_TOOLS),
        },
        "accepted": accepted_out,
        "submitted_open_pr": submitted_open_out,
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
    print(json.dumps({
        "zip": str(zpath),
        "bytes": zpath.stat().st_size,
        "sha256": sha(zpath.read_bytes()),
        "counts": collection["counts"],
        "manifest_entries": len(manifest),
    }, indent=2))


if __name__ == "__main__":
    main()
