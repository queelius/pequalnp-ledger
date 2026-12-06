# Reproducing v3.0.0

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

## 2. Check all 50 proofs in Lean 4.36.0

Clone `open-goat/pequalnp-proofs` at the pinned commit for the v3.0.0 replay (`147979db20293974e0a776d2b6e1bf9b704b6c2f`, or `083ffc8ae0eee960f68c9c8c37dffeac2df0438c` for the carried-forward v2.0.0 finite-table proofs):

```sh
git clone https://github.com/open-goat/pequalnp-proofs && cd pequalnp-proofs
git checkout 147979db20293974e0a776d2b6e1bf9b704b6c2f
cd lean && lake exe cache get && lake build PEqualNP.Defs
```

Verify every upstream-merged proof in `proofs/accepted/` matches upstream byte for byte:

```sh
for f in <archive>/proofs/accepted/*.lean; do
  b=$(basename "$f")
  cmp "PEqualNP/Outside/$b" "$f" && echo "BYTE-IDENTICAL: $b"
done
```

Check any archived proof and print its axioms (replace `<file>` and `<theorem>` from
`<archive>/collection.json`):

```sh
cp <archive>/<file> PEqualNP/Outside/<Mod>.lean
lake build PEqualNP.Outside.<Mod>
lake env lean --stdin <<'LEAN'
import PEqualNP.Outside.<Mod>
#print axioms <theorem>
LEAN
```

Expected: exit code `0`, and the `#print axioms` line lists strictly
`[propext, Classical.choice, Quot.sound]`.

Check all proofs against upstream `.github/scripts/outside-guard.mjs` (Node.js 22+):
every proof passes `checkProofFile` (with allowed import `PEqualNP.Defs`), `checkPlain`, and
`MAX_BYTES <= 524288`.

## 3. Negative controls (all 9 must be rejected with non-zero exit code)

### v3.0.0 general-theorem negative controls (3)
1. `L_clb_282.lean`: strengthen `2^b ≤ Nat.card` to `2^b + 1 ≤ Nat.card`.
2. `L_clb_291.lean`: strengthen `121+PEqualNP` to `122+PEqualNP`.
3. `L_clb_516.lean`: relax premise `2 ^ t ≤ N` to `2 ^ t ≤ N + 1` (breaks tight power-of-2 induction).

### v2.0.0 carried-forward circuit-bound negative controls (6)
4. Census (`L_meta_73824.lean`): change `C.size ≤ 10 ∧` to `C.size ≤ 11 ∧`.
5. Exact size (`V_meta_93936__k8.lean`): change exact size `8` to `7`.
6. Mono7 Tier-1 (`L_meta_115457.lean`): change `C.size ≤ s ∧` to `C.size ≤ s - 1 ∧`.
7. Mono6 Tier-2 (`L_meta_87861.lean`): change `C.size ≤ s ∧` to `C.size ≤ s - 1 ∧`.
8. Zero-PR 4-vertex triangle (`L_meta_115550.lean`): change `C.size ≤ 8 ∧` to `C.size ≤ 9 ∧`.
9. Zero-PR 6x6 crown (`L_meta_115542.lean`): change `decide (u ≠ v)) 17)` to `decide (u ≠ v)) 19)`.

## 4. Regenerate finite-table proofs with the bundled generators

Requires Python 3.10+, `g++` (C++20 / C++17), and CaDiCaL (pass `CADICAL=/path/to/cadical`):

- **Census (`censusgen.py`):**
  ```sh
  python3 tools/censusgen.py tools/templates/L_meta_72710.lean L_meta_73824 24689961 10 \
    proofs/accepted/L_meta_73824.lean > regen_73824.lean
  cmp regen_73824.lean proofs/accepted/L_meta_73824.lean
  ```
- **Exact circuit size (`exactgen.py` + `exact_dag.cpp`):**
  ```sh
  CADICAL=/path/to/cadical python3 tools/exactgen.py --skeleton skel.lean --out regen_93936.lean
  ```
- **Monotone "NOT saves nothing" (`mono7gen.py` Tier-1 and Tier-2):**
  ```sh
  CADICAL=/path/to/cadical python3 tools/mono7gen.py skel.lean -o regen.lean --threads 4 --tier 1
  ```

## 5. Recorded replay evidence

`evidence/replay/` contains:
- **v3.0.0 replay (`v3_summary.tsv`, `v3_negative.tsv`, `outside_guard_v3.txt`, `run_v3_replay.sh`):** fresh Lean 4.36.0 builds, exact `#print axioms` output, 3 rejected negative controls on SIUE `cn19`, and local `outside-guard.mjs` checks for all 13 newly added general theorems.
- **v2.0.0 replay (`summary.tsv`, `negative.tsv`, `outside_guard.txt`, `replay.txt`, `run_*.sh`):** carried-forward verification logs for all 37 v2.0.0 finite-table proofs.
