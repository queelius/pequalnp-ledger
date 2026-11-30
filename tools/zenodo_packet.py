"""Build the deterministic Zenodo packet for the pequalnp contributions collection.

Usage: zenodo_packet.py VERSION REPRO_DIR OUT_DIR
  REPRO_DIR holds the replay evidence (run.sh, replay.txt, accepted.log, negative.log).
Writes OUT_DIR/pequalnp-contributions-vVERSION.zip (fixed timestamps, sorted entries) and
prints its SHA-256. Every file in the ZIP is listed with its SHA-256 in MANIFEST.json.
"""
import hashlib
import json
import sys
import zipfile
from pathlib import Path

L = Path(__file__).resolve().parent.parent
EPOCH = (2026, 11, 30, 0, 0, 0)

# One entry per accepted proof: (desk step, file name, PR, merge commit, merged at, generator, template)
ACCEPTED = [
    {
        "step": "L-meta-73824",
        "file": "L_meta_73824.lean",
        "pr": "https://github.com/open-goat/pequalnp-proofs/pull/108141",
        "submitted_at": "2026-11-30T09:44:16Z",
        "merged_at": "2026-11-30T16:11:21Z",
        "merge_commit": "780a095a0124ea83063cee96fd248b569ae3ebd1",
        "upstream_path": "lean/PEqualNP/Outside/L_meta_73824.lean",
        "generator": "tools/censusgen.py",
        "template": "tools/templates/L_meta_72710.lean",
        "template_credit": "HatBat, merged proof of L-meta-72710 (PR #88411)",
        "generate": "python3 tools/censusgen.py tools/templates/L_meta_72710.lean L_meta_73824 24689961 10 proofs/L_meta_73824.lean",
        "claim": "For the 5x5 bipartite graph A with A(i,j) = bit 5i+j of 24689961, no circuit of at most 10 "
                 "AND/OR gates of fan-in at most two, each gate reading only earlier wires (ReadsBack 10), "
                 "represents A.",
    },
]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def main():
    version, repro, out = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    files = {}
    for a in ACCEPTED:
        files["proofs/" + a["file"]] = (L / "proofs/submitted" / a["file"]).read_bytes()
        for k in ("generator", "template"):
            files[a[k]] = (L / a[k]).read_bytes()
    for name in ("LICENSE", "NOTICE"):
        files[name] = (L / name).read_bytes()
    for name in ("run.sh", "replay.txt", "accepted.log", "negative.log"):
        files["evidence/replay/" + name] = (repro / name).read_bytes()
    for name in ("README.md", "REPRODUCE.md", "CITATION.cff"):
        files[name] = (L / "publication" / name).read_bytes()
    files["collection.json"] = (json.dumps({"version": version, "accepted": ACCEPTED,
                                            "ledger": "https://github.com/queelius/pequalnp-ledger"},
                                           indent=2) + "\n").encode()
    manifest = {p: {"bytes": len(b), "sha256": sha(b)} for p, b in sorted(files.items())}
    files["MANIFEST.json"] = (json.dumps(manifest, indent=2) + "\n").encode()
    out.mkdir(parents=True, exist_ok=True)
    z = out / f"pequalnp-contributions-v{version}.zip"
    root = f"pequalnp-contributions-v{version}/"
    with zipfile.ZipFile(z, "w", zipfile.ZIP_DEFLATED) as zf:
        for p in sorted(files):
            info = zipfile.ZipInfo(root + p, EPOCH)
            info.external_attr = 0o644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            zf.writestr(info, files[p])
    print(z, z.stat().st_size, sha(z.read_bytes()))


if __name__ == "__main__":
    main()
