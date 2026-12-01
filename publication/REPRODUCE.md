# Reproducing v2.0.0

## 1. Verify archive integrity

Every file in this archive is listed with its exact byte length and SHA-256 hash in `MANIFEST.json`.
From the unpacked archive root:

```sh
python3 -c '
import hashlib, json
from pathlib import Path
m = json.loads(Path("MANIFEST.json").read_text())
for p, info in m.items():
    b = Path(p).read_bytes()
    assert len(b) == info["bytes"] and hashlib.sha256(b).hexdigest() == info["sha256"], p
print(f"OK: {len(m)} files verified")
'
```

## 2. Check all 37 proofs in Lean 4.36.0

Clone `open-goat/pequalnp-proofs` at the pinned commit used for the recorded replay:

```sh
git clone https://github.com/open-goat/pequalnp-proofs && cd pequalnp-proofs
git checkout 083ffc8ae0eee960f68c9c8c37dffeac2df0438c
cd lean && lake exe cache get && lake build PEqualNP.Defs
```

Verify the upstream-merged proof matches upstream byte for byte:

```sh
cmp PEqualNP/Outside/L_meta_73824.lean <archive>/proofs/accepted/L_meta_73824.lean
```

Check any archived proof and print its axioms (replace `<file>` and `<theorem>` from
`<archive>/collection.json`):

```sh
cp <archive>/<file> /tmp/check.lean
printf '\n#print axioms %s\n' '<theorem>' >> /tmp/check.lean
lake env lean -j 1 /tmp/check.lean
```

Expected: exit code `0`, and the `#print axioms` line lists strictly
`[propext, Classical.choice, Quot.sound]`.

Check all 37 proofs against upstream `.github/scripts/outside-guard.mjs` (Node.js 22+):
every proof passes `checkProofFile` (with allowed import `PEqualNP.Defs`), `checkPlain`, and
`MAX_BYTES <= 524288`.

## 3. Negative controls (all 6 must be rejected with non-zero exit code)

1. Census (`L_meta_73824.lean`): change `C.size ≤ 10 ∧` to `C.size ≤ 11 ∧`.
2. Exact size (`V_meta_93936__k8.lean`): change exact size `8` to `7` in the theorem statement.
3. Mono7 Tier-1 (`L_meta_115457.lean`): change `C.size ≤ s ∧` to `C.size ≤ s - 1 ∧`.
4. Mono6 Tier-2 (`L_meta_87861.lean`): change `C.size ≤ s ∧` to `C.size ≤ s - 1 ∧`.
5. Zero-PR 4-vertex triangle (`L_meta_115550.lean`): change `C.size ≤ 8 ∧` to `C.size ≤ 9 ∧`.
6. Zero-PR 6x6 crown (`L_meta_115542.lean`): change `decide (u ≠ v)) 17)` to `decide (u ≠ v)) 19)` (the underlying `ThresholdSix.solution` proves `¬ RepSizeAtMost crown_6 18`, so `19` is rejected by `omega`).

## 4. Regenerate proofs with the bundled generators

Requires Python 3.10+, `g++` (C++20 / C++17), and CaDiCaL (pass `CADICAL=/path/to/cadical`):

- **Census (`censusgen.py`, no C++/SAT needed):**
  ```sh
  python3 tools/censusgen.py tools/templates/L_meta_72710.lean L_meta_73824 24689961 10 \
    proofs/accepted/L_meta_73824.lean > regen_73824.lean
  cmp regen_73824.lean proofs/accepted/L_meta_73824.lean   # expected: byte-identical
  ```
- **Exact circuit size (`exactgen.py` + `exact_dag.cpp`):**
  Extract the `theorem PEqualNP.Outside.V_meta_93936__k8 ... := by` header into `skel.lean` with
  `import PEqualNP.Defs` and `sorry`, then run:
  ```sh
  CADICAL=/path/to/cadical python3 tools/exactgen.py --skeleton skel.lean --out regen_93936.lean
  ```
- **Monotone "NOT saves nothing" (`mono7gen.py` Tier-1 and Tier-2):**
  Extract the theorem header from `L_meta_84355.lean` (Tier-1) or `L_meta_87861.lean` (Tier-2) into
  `skel.lean`, then run:
  ```sh
  CADICAL=/path/to/cadical python3 tools/mono7gen.py skel.lean -o regen.lean --threads 4 --tier 1
  CADICAL=/path/to/cadical python3 tools/mono7gen.py skel.lean -o regen.lean --threads 4 --tier 2
  ```

## 5. Recorded replay evidence

`evidence/replay/` contains the exact scripts executed on SIUE `cn19` (`run_stage1.sh`,
`run_zeropr.sh`, `run_crown.sh`), the full combined log (`replay.txt`), per-proof verification table
with SHA-256 hashes and timings (`summary.tsv`), negative control table (`negative.tsv`), and the
local `outside-guard.mjs` verification log (`outside_guard.txt`).
