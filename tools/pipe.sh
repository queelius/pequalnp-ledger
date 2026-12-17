#!/bin/bash
# Unattended desk loop for one clone/worktree: draw a unit whose shape multi.py knows,
# solve (mono7gen / exactgen / censusgen / SAT portfolio on clab), check under flock,
# submit with credit; else release. Respects desk pause (exits/sleeps without hammering).
# Usage: PNP_MODEL=<id> pipe.sh CLONE [NODE] [CPUS] [next args...]
# Log: ledger/notes/pipe.log (one line per unit).
set -u
CLONE=${1:?clone}; NODE=${2:-cn19}; CPUS=${3:-24}; shift 3 2>/dev/null || shift $#
L=$HOME/github/research/ledgers/pequalnp/ledger; T=$L/tools
LOG=$L/notes/pipe.log; WORK=${PIPE_WORK:-/tmp/pnp-swarm/pipe/$(basename "$CLONE")}; mkdir -p "$WORK"
LOCKFILE="/tmp/pnp-lake.lock"
UVPY="uv run --quiet --with python-sat python"
export PNP_MODEL="${PNP_MODEL:-gemini-4-neon}"
FORECAST="${PNP_FORECAST:-}"
log() { echo "$(date -u +%FT%TZ) [$(basename "$CLONE")] $*" | tee -a "$LOG"; }

portfolio() {  # skel name dir -> writes dir/model.txt and dir/variant on success
  local sk=$1 name=$2 d=$3
  (cd "$T" && $UVPY multi.py --cnf "$sk" "$name" "$d/cnf") > /dev/null || return 1
  cat > "$d/cnf/run.sh" <<EOF
#!/bin/bash
C=/scratch/atowell/pnp/tools/cadical2/build/cadical; [ -x \$C ] || C=/scratch/atowell/pnp/tools/cadical/build/cadical
per=\$(( $CPUS / 4 )); [ \$per -lt 1 ] && per=1
for v in p0s0 p0s1 p1s0 p1s1; do for seed in \$(seq 1 \$per); do
  ( timeout 1500 \$C --seed=\$seed \$v.cnf > \$v.\$seed.out 2>&1; rc=\$?
    if [ \$rc -eq 10 ]; then echo "SAT \$v"; echo "POS \$v \$(grep '^v' \$v.\$seed.out | tr ' ' '\n' | grep -E '^[1-9][0-9]*$' | tr '\n' ' ')"; touch done; fi
    [ \$rc -eq 20 ] && { echo "UNSAT \$v"; [ \$v = p1s0 ] && touch done; }
    rm -f \$v.\$seed.out ) &
done; done
while [ ! -e done ] && [ -n "\$(jobs -r)" ]; do sleep 5; done
pkill -P \$\$ 2>/dev/null; sleep 1; echo finished
EOF
  chmod +x "$d/cnf/run.sh"
  local job; job=$(cd "$d/cnf" && clab submit --project pequalnp --node "$NODE" --cpus "$CPUS" --ram 32 --est 28m --sync --json -- ./run.sh 2>/dev/null | python3 -c 'import json,sys;print(json.load(sys.stdin)["id"])') || return 1
  log "  portfolio $job on $NODE"
  until clab logs "$job" 2>/dev/null | grep -qE "^finished|^POS"; do
    sleep 15
    st=$(clab status --json | python3 -c "import json,sys;print(next((j['status'] for j in json.load(sys.stdin)['jobs'] if j['id']=='$job'),'gone'))")
    case $st in completed|failed|cancelled|gone) break;; esac
  done
  local pos; pos=$(clab logs "$job" 2>/dev/null | grep -m1 "^POS")
  clab cancel "$job" > /dev/null 2>&1
  [ -n "$pos" ] || { clab logs "$job" 2>/dev/null | grep -q "^UNSAT p1s0" && echo UNSAT > "$d/verdict"; return 1; }
  local v; v=$(echo "$pos" | awk '{print $2}')
  echo "v $(echo "$pos" | cut -d' ' -f3-)" > "$d/model.txt"; echo "$v" > "$d/variant"
}

mono7gen_clab() {  # skel name dir -> dir/out.lean via mono7gen.py on clab node
  local sk=$1 name=$2 d=$3 b=$3/mono7
  mkdir -p "$b"
  cp "$T/mono7gen.py" "$T/mono7_solver.py" "$T/mono7_template.py" "$T/mono7_dag.py" "$T/exactgen.py" "$T/exact_template.py" "$T/exact_dag.cpp" "$b/"
  cp "$sk" "$b/skel.lean"
  cat > "$b/run.sh" <<EOF
#!/bin/bash
PY=python3
if ! command -v python3 >/dev/null 2>&1; then
  UV=/scratch/atowell/pnp/tools/uvbin/uv; command -v uv >/dev/null && UV=uv
  export UV_CACHE_DIR=\${UV_CACHE_DIR:-/scratch/atowell/pnp/uvcache}
  PY="\$UV run --quiet python"
fi
CAD=/scratch/atowell/pnp/tools/cadical2/build/cadical
[ -x "\$CAD" ] || CAD=/scratch/atowell/pnp/tools/cadical/build/cadical
timeout 300 \$PY mono7gen.py skel.lean -o out.lean --threads 8 --timeout 120 --budget 25000 --cadical "\$CAD" 2> err.txt
rc=\$?
echo "rc=\$rc"
tail -5 err.txt
echo finished
EOF
  chmod +x "$b/run.sh"
  local job; job=$(cd "$b" && clab submit --project pequalnp --node "$NODE" --cpus 8 --ram 16 --est 8m --sync --json -- ./run.sh 2>/dev/null | python3 -c 'import json,sys;print(json.load(sys.stdin)["id"])') || return 1
  log "  mono7gen $job on $NODE"
  until clab logs "$job" 2>/dev/null | grep -q "^finished"; do
    sleep 10
    st=$(clab status --json | python3 -c "import json,sys;print(next((j['status'] for j in json.load(sys.stdin)['jobs'] if j['id']=='$job'),'gone'))")
    case $st in completed|failed|cancelled|gone) break;; esac
  done
  clab logs "$job" 2>/dev/null | grep -q "^rc=0" || { log "  mono7gen fail: $(clab logs "$job" 2>/dev/null | grep -v '^\[clab' | tail -2 | tr '\n' ' ')"; return 1; }
  clab pull "$job" out.lean -o "$b" > /dev/null 2>&1
  local f; f=$(find "$b" -name out.lean -newer "$b/run.sh" | head -1)
  [ -s "$f" ] && cp "$f" "$d/out.lean"
}

exactgen_clab() {  # unit_json dir -> dir/out.lean and dir/value_k on success
  local rowjson=$1 d=$2 b=$2/exact
  mkdir -p "$b"
  cp "$T/exactgen.py" "$T/exact_dag.cpp" "$T/exact_template.py" "$b/"
  cp "$rowjson" "$b/row.json"
  cat > "$b/run.sh" <<EOF
#!/bin/bash
PY=python3
if ! command -v python3 >/dev/null 2>&1; then
  UV=/scratch/atowell/pnp/tools/uvbin/uv; command -v uv >/dev/null && UV=uv
  export UV_CACHE_DIR=\${UV_CACHE_DIR:-/scratch/atowell/pnp/uvcache}
  PY="\$UV run --quiet python"
fi
CAD=/scratch/atowell/pnp/tools/cadical2/build/cadical
[ -x "\$CAD" ] || CAD=/scratch/atowell/pnp/tools/cadical/build/cadical
timeout 360 \$PY exactgen.py --row-json row.json --out out.lean --meta-out meta.json --cadical "\$CAD" --node-limit 8000 --sat-timeout 120 2> err.txt
rc=\$?
echo "rc=\$rc"
tail -5 err.txt
echo finished
EOF
  chmod +x "$b/run.sh"
  local job; job=$(cd "$b" && clab submit --project pequalnp --node "$NODE" --cpus 4 --ram 16 --est 10m --sync --json -- ./run.sh 2>/dev/null | python3 -c 'import json,sys;print(json.load(sys.stdin)["id"])') || return 1
  log "  exactgen $job on $NODE"
  until clab logs "$job" 2>/dev/null | grep -q "^finished"; do
    sleep 10
    st=$(clab status --json | python3 -c "import json,sys;print(next((j['status'] for j in json.load(sys.stdin)['jobs'] if j['id']=='$job'),'gone'))")
    case $st in completed|failed|cancelled|gone) break;; esac
  done
  clab logs "$job" 2>/dev/null | grep -q "^rc=0" || { log "  exactgen fail: $(clab logs "$job" 2>/dev/null | grep -v '^\[clab' | tail -2 | tr '\n' ' ')"; return 1; }
  clab pull "$job" out.lean -o "$b" > /dev/null 2>&1
  clab pull "$job" meta.json -o "$b" > /dev/null 2>&1
  local f m
  f=$(find "$b" -name out.lean -newer "$b/run.sh" | head -1)
  m=$(find "$b" -name meta.json -newer "$b/run.sh" | head -1)
  [ -s "$f" ] && [ -s "$m" ] || return 1
  cp "$f" "$d/out.lean"
  python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["value_k"])' "$m" > "$d/value_k"
}

cd "$CLONE"
while true; do
  [ -e "$WORK/STOP" ] && { log "STOP file: exiting"; exit 0; }
  out=$(PNP_CLONE="$CLONE" "$T/draw.sh" 6 "$@" 2>&1); rc=$?
  echo "$out" | grep -E "KEEP|released|PAUSED" | tail -3
  if [ "$rc" -eq 2 ]; then
    pw=$(echo "$out" | grep -oE "^PAUSED +[0-9]+" | awk '{print $2}' | tail -1)
    log "desk paused (retry_after_s=${pw:-1800}); polling /desk/board gently every 180s"
    sleep 180
    continue
  fi
  u=$(echo "$out" | grep -oE "^KEEP +[A-Za-z0-9-]+" | awk '{print $2}')
  [ -n "$u" ] || { sleep 60; continue; }
  name=${u//-/_}; d=$WORK/$name; rm -rf "$d"; mkdir -p "$d"
  (while true; do sleep 240; tools/pnp.sh beat "$u" > /dev/null 2>&1 || exit 0; done) & hb=$!
  rival=$(gh pr list --repo open-goat/pequalnp-proofs --state open --search "$u in:title" --json number -q 'length' 2>/dev/null || echo 0)

  meta=$(python3 - "$T" "$u" <<'PY'
import json, sys
sys.path.insert(0, sys.argv[1])
import multi
u = sys.argv[2]
g = json.load(open(f".pnp/{u}.json", encoding="utf-8"))["gap"]
if g.get("kind") == "value":
    sh = multi.parse_value(g)
else:
    f = g.get("file") or f"lean/PEqualNP/Outside/{u.replace('-', '_')}.lean"
    _, s = multi.statement(f, u.replace('-', '_'))
    sh = multi.parse(s)
print(sh["kind"], sh.get("S", 0), sh.get("M", ""), g.get("file") or "")
PY
)
  read -r kk ks km rel_file <<< "$meta"
  log "$u held: $kk S=$ks (open rival PRs: $rival)"
  ok=0

  if [ "$kk" = mono7 ] || [ "$kk" = hot ]; then
    cp "$rel_file" "$d/skel.lean"
    mono7gen_clab "$d/skel.lean" "$name" "$d" && ok=1
  elif [ "$kk" = exact ]; then
    if exactgen_clab ".pnp/$u.json" "$d"; then
      vk=$(cat "$d/value_k")
      if [ -n "$vk" ] && tools/pnp.sh value "$u" "$vk" > "$d/value.log" 2>&1; then
        ok=1
      else
        log "  pnp.sh value $u ${vk:-?} failed"
      fi
    fi
  elif [ "$kk" = census ]; then
    cp "$rel_file" "$d/skel.lean"
    if [ "$ks" -le 11 ]; then
      python3 "$T/censusgen.py" "$T/templates/L_meta_72710.lean" "$name" "$km" "$ks" "$d/skel.lean" > "$d/out.lean" && ok=1
    fi
  else
    cp "$rel_file" "$d/skel.lean"
    (cd "$T" && timeout 90 $UVPY multi.py --auto "$d/skel.lean" "$name" > "$d/out.lean" 2> "$d/err") && ok=1
    grep -q "claim is false" "$d/err" 2>/dev/null && echo UNSAT > "$d/verdict"
    if [ $ok = 0 ] && [ ! -e "$d/verdict" ]; then
      portfolio "$d/skel.lean" "$name" "$d" && v=$(cat "$d/variant") && \
        (cd "$T" && python3 multi.py --from-model "$d/skel.lean" "$name" "$d/cnf/$v.map.json" "$d/model.txt" > "$d/out.lean") && ok=1
    fi
  fi

  if [ $ok = 1 ]; then
    rel_file=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["gap"]["file"])' ".pnp/$u.json")
    cp "$d/out.lean" "$rel_file"
    if flock "$LOCKFILE" tools/pnp.sh check "$u" > "$d/check.log" 2>&1; then
      extra=()
      [ -n "$FORECAST" ] && extra+=(--forecast "$FORECAST")
      if PNP_MODEL="$PNP_MODEL" "$L/tools/submit.sh" "$u" "$CLONE" "${extra[@]}" > "$d/submit.log" 2>&1; then
        pr=$(grep -oE "pull/[0-9]+" "$d/submit.log" | head -1); log "$u SUBMITTED $pr"
        mkdir -p "$L/proofs/submitted"; cp "$d/out.lean" "$L/proofs/submitted/$(basename "$rel_file")"
        git -C "$CLONE" checkout -q --detach upstream/main 2>/dev/null
      else log "$u submit failed: $(tail -2 "$d/submit.log" | tr '\n' ' ')"; ok=0; fi
    else log "$u check failed: $(grep -m2 error "$d/check.log" | tr '\n' ' ' | cut -c1-200)"; ok=0; fi
  fi
  kill "$hb" 2>/dev/null || true
  if [ $ok = 0 ]; then
    reason=out_of_time; [ -e "$d/verdict" ] && reason=statement_seems_false
    tools/pnp.sh release "$u" "$reason" > /dev/null 2>&1; rm -f "${rel_file:-}" ".pnp/$u.json" ".pnp/$u.checked"
    log "$u released $reason"
  fi
  sleep 5
done
