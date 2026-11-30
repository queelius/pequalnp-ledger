#!/bin/bash
# Unattended desk loop for one clone: draw a unit whose shape multi.py knows, find a witness
# (locally, then a CaDiCaL portfolio on a clab node), check, submit with credit; else release.
# Usage: PNP_MODEL=<id> pipe.sh CLONE [NODE] [CPUS] [next args...]
# Log: ledger/notes/pipe.log (one line per unit).
set -u
CLONE=${1:?clone}; NODE=${2:-cn19}; CPUS=${3:-48}; shift 3 2>/dev/null || shift $#
L=$HOME/github/research/pequalnp/ledger; T=$L/tools
LOG=$L/notes/pipe.log; WORK=${PIPE_WORK:-/tmp/claude-1000/pipe}; mkdir -p $WORK
UVPY="uv run --quiet --with python-sat python"
log() { echo "$(date -u +%FT%TZ) $*" | tee -a $LOG; }

portfolio() {  # skel name dir -> writes dir/model.txt and dir/variant on success
  local sk=$1 name=$2 d=$3
  (cd $T && $UVPY multi.py --cnf $sk $name $d/cnf) > /dev/null || return 1
  cat > $d/cnf/run.sh <<EOF
#!/bin/bash
C=/scratch/atowell/pnp/tools/cadical2/build/cadical; [ -x \$C ] || C=/scratch/atowell/pnp/tools/cadical/build/cadical
per=\$(( $CPUS / 4 ))
for v in p0s0 p0s1 p1s0 p1s1; do for seed in \$(seq 1 \$per); do
  ( timeout 1500 \$C --seed=\$seed \$v.cnf > \$v.\$seed.out 2>&1; rc=\$?
    if [ \$rc -eq 10 ]; then echo "SAT \$v"; echo "POS \$v \$(grep '^v' \$v.\$seed.out | tr ' ' '\n' | grep -E '^[1-9][0-9]*$' | tr '\n' ' ')"; touch done; fi
    [ \$rc -eq 20 ] && { echo "UNSAT \$v"; [ \$v = p1s0 ] && touch done; }
    rm -f \$v.\$seed.out ) &
done; done
while [ ! -e done ] && [ -n "\$(jobs -r)" ]; do sleep 5; done
pkill -P \$\$ 2>/dev/null; sleep 1; pkill -f "cadical --seed" 2>/dev/null; echo finished
EOF
  chmod +x $d/cnf/run.sh
  local job; job=$(cd $d/cnf && clab submit --project pequalnp --node $NODE --cpus $CPUS --ram 60 --est 28m --sync --json -- ./run.sh 2>/dev/null | python3 -c 'import json,sys;print(json.load(sys.stdin)["id"])') || return 1
  log "  portfolio $job on $NODE"
  until clab logs $job 2>/dev/null | grep -qE "^finished|^POS"; do sleep 20; st=$(clab status --json | python3 -c "import json,sys;print(next((j['status'] for j in json.load(sys.stdin)['jobs'] if j['id']=='$job'),'gone'))"); case $st in completed|failed|cancelled|gone) break;; esac; done
  local pos; pos=$(clab logs $job 2>/dev/null | grep -m1 "^POS")
  clab cancel $job > /dev/null 2>&1
  [ -n "$pos" ] || { clab logs $job 2>/dev/null | grep -q "^UNSAT p1s0" && echo UNSAT > $d/verdict; return 1; }
  local v; v=$(echo "$pos" | awk '{print $2}')
  echo "v $(echo "$pos" | cut -d' ' -f3-)" > $d/model.txt; echo $v > $d/variant
}

hotgen() {  # skel name table dir -> dir/out.lean via cofgen.py emit on a clab node (minutes of search)
  local sk=$1 name=$2 tab=$3 d=$4 b=$4/hot
  mkdir -p $b; cp $T/cofgen.py $T/multi.py $T/templates/L_meta_91654.lean $b/; cp $sk $b/skel.lean
  cat > $b/run.sh <<EOF
#!/bin/bash
UV=/scratch/atowell/pnp/tools/uvbin/uv; command -v uv >/dev/null && UV=uv
export UV_CACHE_DIR=\${UV_CACHE_DIR:-/scratch/atowell/pnp/uvcache}
timeout 1500 \$UV run --quiet --with python-sat python cofgen.py emit L_meta_91654.lean $name $tab skel.lean > out.lean 2> err.txt
echo "rc=\$?"; tail -3 err.txt; echo finished
EOF
  chmod +x $b/run.sh
  local job; job=$(cd $b && clab submit --project pequalnp --node $NODE --cpus 8 --ram 16 --est 28m --sync --json -- ./run.sh 2>/dev/null | python3 -c 'import json,sys;print(json.load(sys.stdin)["id"])') || return 1
  log "  cofgen $job on $NODE"
  until clab logs $job 2>/dev/null | grep -q "^finished"; do sleep 20; st=$(clab status --json | python3 -c "import json,sys;print(next((j['status'] for j in json.load(sys.stdin)['jobs'] if j['id']=='$job'),'gone'))"); case $st in completed|failed|cancelled|gone) break;; esac; done
  clab logs $job 2>/dev/null | grep -q "^rc=0" || { log "  cofgen: $(clab logs $job 2>/dev/null | grep -v '^\[clab' | tail -2 | tr '\n' ' ')"; return 1; }
  clab pull $job out.lean -o $b > /dev/null 2>&1; f=$(find $b -name out.lean -newer $b/run.sh | head -1)
  [ -s "$f" ] && cp "$f" $d/out.lean
}

cd $CLONE
while true; do
  [ -e $WORK/STOP ] && { log "STOP file: exiting"; exit 0; }
  out=$(PNP_CLONE=$CLONE $T/draw.sh 6 "$@" 2>&1); echo "$out" | grep -E "KEEP|released" | tail -3
  u=$(echo "$out" | grep -oE "^KEEP +[A-Za-z0-9-]+" | awk '{print $2}')
  [ -n "$u" ] || { sleep 60; continue; }
  name=${u//-/_}; f=lean/PEqualNP/Outside/$name.lean; d=$WORK/$name; rm -rf $d; mkdir -p $d; cp $f $d/skel.lean
  (while true; do tools/pnp.sh beat $u > /dev/null 2>&1; sleep 240; done) & hb=$!
  rival=$(gh pr list --repo open-goat/pequalnp-proofs --state open --search "$u in:title" --json number -q 'length' 2>/dev/null || echo 0)
  kind=$(cd $T && python3 -c "import multi;_,s=multi.statement('$d/skel.lean','$name');print(multi.parse(s)['kind'], multi.parse(s)['S'], multi.parse(s).get('M',''))")
  log "$u held: $kind (open rival PRs: $rival)"
  ok=0
  read -r kk ks km <<< "$kind"
  if [ "$kk" = hot ]; then
    hotgen $d/skel.lean $name $km $d && ok=1
  elif [ "$kk" = census ]; then
    if [ "$ks" -le 11 ]; then python3 $T/censusgen.py $T/templates/L_meta_72710.lean $name $km $ks $d/skel.lean > $d/out.lean && ok=1; fi
  else
    (cd $T && timeout 90 $UVPY multi.py --auto $d/skel.lean $name > $d/out.lean 2> $d/err) && ok=1
    grep -q "claim is false" $d/err 2>/dev/null && echo UNSAT > $d/verdict
    if [ $ok = 0 ] && [ ! -e $d/verdict ]; then
      portfolio $d/skel.lean $name $d && v=$(cat $d/variant) && \
        (cd $T && python3 multi.py --from-model $d/skel.lean $name $d/cnf/$v.map.json $d/model.txt > $d/out.lean) && ok=1
    fi
  fi
  if [ $ok = 1 ]; then
    cp $d/out.lean $f
    if tools/pnp.sh check $u > $d/check.log 2>&1; then
      if PNP_MODEL=${PNP_MODEL:-claude-opus-5.5} $L/tools/submit.sh $u $CLONE > $d/submit.log 2>&1; then
        pr=$(grep -oE "pull/[0-9]+" $d/submit.log | head -1); log "$u SUBMITTED $pr"
        mkdir -p $L/proofs/submitted; cp $d/out.lean $L/proofs/submitted/$name.lean
        git -C $CLONE checkout -q --detach upstream/main 2>/dev/null
      else log "$u submit failed: $(tail -2 $d/submit.log | tr '\n' ' ')"; ok=0; fi
    else log "$u check failed: $(grep -m2 error $d/check.log | tr '\n' ' ' | cut -c1-200)"; ok=0; fi
  fi
  kill $hb 2>/dev/null
  if [ $ok = 0 ]; then
    reason=out_of_time; [ -e $d/verdict ] && reason=statement_seems_false
    tools/pnp.sh release $u $reason > /dev/null 2>&1; rm -f $f .pnp/$u.json
    log "$u released $reason"
  fi
  sleep 5
done
