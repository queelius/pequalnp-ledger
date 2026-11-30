#!/bin/bash
# Draw desk units until one has a statement shape multi.py can solve; release the others.
# Usage: draw.sh [max_draws] [extra next args...]
P=${PNP_CLONE:-$HOME/github/research/pequalnp/pequalnp-proofs}; T=~/github/research/pequalnp/ledger/tools
max=${1:-8}; shift
cd $P
for i in $(seq 1 $max); do
  out=$(timeout 100 tools/pnp.sh next "$@" 2>&1)
  u=$(echo "$out" | grep -oE "^UNIT +[A-Za-z0-9-]+" | awk '{print $2}')
  echo "$out" | grep -E "^UNIT|^TERMS" | cut -c1-200
  if [ -z "$u" ]; then echo "$out" | head -3; sleep 10; continue; fi
  f=lean/PEqualNP/Outside/${u//-/_}.lean
  if python3 -c "import sys;sys.path.insert(0,'$T');import multi;_,s=multi.statement('$f','${u//-/_}');sys.exit(0 if multi.parse(s) else 1)" 2>/dev/null; then
    echo "KEEP $u"; exit 0
  fi
  tools/pnp.sh release $u other >/dev/null 2>&1; rm -f .pnp/$u.json $f
  echo "  released $u"; echo "- $u drawn and released other" >> ~/github/research/pequalnp/ledger/notes/pending-records.txt
  sleep 4
done
exit 1
