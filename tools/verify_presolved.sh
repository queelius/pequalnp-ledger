#!/usr/bin/env bash
# Batch-verify candidate presolved Lean proofs on cn19 in parallel and promote passing proofs
# into ledger/proofs/presolved/ (ready for unpause_burst.sh).
#
# Usage:
#   verify_presolved.sh <staging_dir> [cpus=24]
#
# Expects <staging_dir> to contain pairs:
#   <stem>.lean       (proof file; no sorry, no native_decide, passes pnp.sh format rules)
#   <stem>.meta.json  ({"unit":"L-meta-...","points":192,"file":"lean/PEqualNP/Outside/...","kind":"value"|"prove"|"refute","value_k":null|<int>})
set -euo pipefail

STAGING="${1:?usage: verify_presolved.sh <staging_dir> [cpus]}"
CPUS="${2:-24}"
BASE="$HOME/github/research/ledgers/pequalnp"
PRESOLVED="$BASE/ledger/proofs/presolved"
mkdir -p "$PRESOLVED"

WORK="/tmp/pnp-swarm/verify_$(date +%s)"
mkdir -p "$WORK/files"

# 1. Local pre-check: size <= 524288, no sorry/native_decide/forbidden tokens, valid meta.json
python3 - "$STAGING" "$WORK" <<'PY'
import glob, json, os, re, shutil, sys

staging, work = sys.argv[1], sys.argv[2]
B, A = r"(?<![A-Za-z0-9_])", r"(?![A-Za-z0-9_])"
LIM = r"set_option (maxRecDepth|maxHeartbeats|synthInstance\.maxSize|synthInstance\.maxHeartbeats) [0-9]+"
FORB = re.compile(
    r'"|[«»]|simproc|builtin_|native|bv_decide|ofReduce|reduceNat|reduceBool|'
    + B + r"(Lean|System|IO|Elab|Meta|Lake|FS|Process|EIO)" + A
    + r"|_root_|RealWorld|BaseIO|include_str|notation|[A-Za-z_][A-Za-z0-9_']*[A-Za-z0-9_']%|polyrith|initialize|run_cmd|run_tac|run_elab|run_meta|by_elab|"
    + B + r"elab|" + B + r"macro|" + B + r"syntax" + A
    + r"|" + B + r"attribute" + A + r"|" + B + r"axiom" + A + r"|" + B + r"opaque" + A
    + r"|unsafe|" + B + r"partial" + A + r"|sorry|" + B + r"admit" + A
    + r"|#[a-z_][a-z_]{2,}|implemented_by|extern|`\([a-z]+\||\$\(|%\[|@\["
    + r"|register_|declare_|lcProof|lcUnreachable|" + B + r"infix|" + B + r"prefix" + A + r"|" + B + r"postfix" + A
    + r"|set_option|binder_predicate|unif_hint|unseal|compile_inductive|irreducible_def|proof_wanted|mk_iff_of_inductive_prop"
)

good = []
for mp in sorted(glob.glob(os.path.join(staging, "*.meta.json"))):
    stem = os.path.basename(mp)[:-len(".meta.json")]
    m = json.load(open(mp, encoding="utf-8"))
    lf = m.get("lean_file") or os.path.join(staging, stem + ".lean")
    if not os.path.isabs(lf):
        lf = os.path.join(staging, lf)
    if not os.path.isfile(lf):
        print(f"PRECHECK FAIL {stem}: missing lean file {lf}")
        continue
    raw = open(lf, "rb").read()
    if not (1 <= len(raw) <= 524288):
        print(f"PRECHECK FAIL {stem}: size {len(raw)} out of range")
        continue
    text = raw.decode("utf-8")
    bad = None
    for idx, line in enumerate(text.splitlines(), 1):
        clean = re.sub(r"@\[(local )?simp\]", "", re.sub(LIM + " in" + A, "", line))
        hit = FORB.search(clean)
        if hit:
            bad = f"line {idx}: forbidden token {hit.group(0)!r}"
            break
    if bad:
        print(f"PRECHECK FAIL {stem}: {bad}")
        continue
    shutil.copy2(lf, os.path.join(work, "files", stem + ".lean"))
    shutil.copy2(mp, os.path.join(work, "files", stem + ".meta.json"))
    good.append(stem)

print(f"PRECHECK OK: {len(good)} files ready for cn19 Lean verification")
open(os.path.join(work, "list.txt"), "w").write("\n".join(good) + ("\n" if good else ""))
PY

if [ ! -s "$WORK/list.txt" ]; then
  echo "No valid files to verify."
  exit 1
fi

cat > "$WORK/run.sh" <<EOF
#!/bin/bash
set +e
export ELAN_HOME=/scratch/atowell/pnp/elan
export PATH="/scratch/atowell/pnp/elan/bin:\$PATH"
WORKDIR="\$PWD"
cd /scratch/atowell/pnp/pequalnp-proofs/lean || exit 1
export LEAN_PATH="\$(lake env printenv LEAN_PATH)"
LEAN_BIN="\$(lake env which lean)"
while read -r stem; do
  [ -n "\$stem" ] || continue
  (
    f="\$WORKDIR/files/\$stem.lean"
    t0=\$(date +%s)
    out=\$(timeout 600 "\$LEAN_BIN" -j 1 "\$f" 2>&1)
    rc=\$?
    dt=\$(( \$(date +%s) - t0 ))
    if [ \$rc -eq 0 ]; then
      echo "LEAN_OK \$stem \${dt}s"
    else
      err=\$(printf '%s\n' "\$out" | grep -m2 'error:' | tr '\n' ' ' | cut -c1-180)
      echo "LEAN_FAIL \$stem rc=\$rc \${dt}s \$err"
    fi
  ) &
  while [ "\$(jobs -r | wc -l)" -ge $CPUS ]; do sleep 1; done
done < "\$WORKDIR/list.txt"
wait
echo "=== VERIFY DONE ==="
EOF
chmod +x "$WORK/run.sh"

JOB=$(cd "$WORK" && clab submit --project pequalnp --node cn19 --cpus "$CPUS" --ram 64 --est 25m --sync --json -- ./run.sh | python3 -c 'import json,sys; print(json.load(sys.stdin)["id"])')
echo "Submitted cn19 verification job: $JOB"

while true; do
  st=$(clab status --json | python3 -c "import json,sys; print(next((j['status'] for j in json.load(sys.stdin)['jobs'] if j['id']=='$JOB'), 'gone'))")
  case "$st" in
    completed|failed|cancelled|gone) break ;;
  esac
  sleep 10
done

clab logs "$JOB" | tee "$WORK/cn19.log" | grep -E "^LEAN_OK|^LEAN_FAIL|=== VERIFY DONE" || true

promoted=0
while read -r _ stem dt; do
  cp "$WORK/files/$stem.lean" "$PRESOLVED/$stem.lean"
  cp "$WORK/files/$stem.meta.json" "$PRESOLVED/$stem.meta.json"
  promoted=$((promoted + 1))
done < <(grep '^LEAN_OK ' "$WORK/cn19.log" || true)

echo "Promoted $promoted verified proofs into $PRESOLVED"
