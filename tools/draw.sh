#!/bin/bash
# Draw desk units until one has a statement/value shape multi.py can solve; release the others.
# Respects desk pause (exits 2 with "PAUSED <retry_after_s>" immediately instead of hammering /desk/next).
# Usage: draw.sh [max_draws] [extra next args...]
P=${PNP_CLONE:-$HOME/github/research/ledgers/pequalnp/pequalnp-proofs}
T=$HOME/github/research/ledgers/pequalnp/ledger/tools
max=${1:-8}; shift || true
cd "$P"
for i in $(seq 1 "$max"); do
  out=$(timeout 100 tools/pnp.sh next "$@" 2>&1)
  u=$(echo "$out" | grep -oE "^UNIT +[A-Za-z0-9-]+" | awk '{print $2}')
  echo "$out" | grep -E "^UNIT|^TERMS|^VALUE UNIT" | cut -c1-200
  if [ -z "$u" ]; then
    paused_wait=$(python3 -c '
import json, os
p = ".pnp/.last.json"
if os.path.isfile(p):
    d = json.load(open(p))
    if d.get("paused"):
        print(int(d.get("retry_after_s") or 600))
' 2>/dev/null)
    if [ -n "$paused_wait" ]; then
      echo "PAUSED $paused_wait"
      exit 2
    fi
    echo "$out" | head -3
    sleep 10
    continue
  fi
  if python3 - "$T" "$u" <<'PY' 2>/dev/null
import json, os, sys
sys.path.insert(0, sys.argv[1])
import multi
u = sys.argv[2]
d = json.load(open(f".pnp/{u}.json", encoding="utf-8"))
g = d.get("gap") or {}
if g.get("kind") == "value":
    sys.exit(0 if multi.parse_value(g) else 1)
f = g.get("file") or f"lean/PEqualNP/Outside/{u.replace('-', '_')}.lean"
_, s = multi.statement(f, u.replace('-', '_'))
sys.exit(0 if multi.parse(s) else 1)
PY
  then
    echo "KEEP $u"
    exit 0
  fi
  f="lean/PEqualNP/Outside/${u//-/_}.lean"
  tools/pnp.sh release "$u" other >/dev/null 2>&1
  rm -f ".pnp/$u.json" "$f"
  echo "  released $u"
  echo "- $u drawn and released other" >> "$HOME/github/research/ledgers/pequalnp/ledger/notes/pending-records.txt"
  sleep 4
done
exit 1
