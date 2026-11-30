# Reproducing v1.0.0

## 1. Regenerate the accepted proof from the template

From the root of this archive (Python 3.10 or later, no packages needed):

```
python3 tools/censusgen.py tools/templates/L_meta_72710.lean L_meta_73824 24689961 10 \
  proofs/L_meta_73824.lean > regen.lean
cmp regen.lean proofs/L_meta_73824.lean     # expected: no output (identical)
```

The last argument is the skeleton. The generator copies the statement from it, and the accepted
file serves as its own skeleton.

## 2. Check the proof in Lean

```
git clone https://github.com/open-goat/pequalnp-proofs && cd pequalnp-proofs
git checkout 780a095a0124ea83063cee96fd248b569ae3ebd1
cd lean && lake exe cache get && lake build PEqualNP.Defs
cmp PEqualNP/Outside/L_meta_73824.lean <archive>/proofs/L_meta_73824.lean
cp <archive>/proofs/L_meta_73824.lean /tmp/check.lean
printf '\n#print axioms PEqualNP.Outside.L_meta_73824\n' >> /tmp/check.lean
lake env lean /tmp/check.lean
```

Expected: exit code 0, and the axioms line lists only `propext`, `Classical.choice` and
`Quot.sound`.

Negative control: change `C.size ≤ 10 ∧` to `C.size ≤ 11 ∧` in the statement. Lean must reject
the file.

`evidence/replay/run.sh` is the script used for the recorded replay, and `replay.txt` is its
output.
