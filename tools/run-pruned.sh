#!/bin/bash
CAD=/scratch/atowell/pnp/tools/cadical2/build/cadical
run() { local f=$1; local t0=$(date +%s); timeout 1740 $CAD $f > $f.out 2>&1; rc=$?; echo "$f rc=$rc $(( $(date +%s)-t0 ))s"; grep '^v' $f.out > $f.model; rm -f $f.out; }
for f in p9 q13 p13 p14 p15; do run $f.cnf & done
wait
