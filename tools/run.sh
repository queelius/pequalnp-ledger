#!/bin/bash
CAD=/scratch/atowell/pnp/tools/cadical2; [ -d $CAD ] && CAD=$(find $CAD -name cadical -type f -perm -u+x | head -1); echo using $CAD
run() { local f=$1; local t0=$(date +%s); timeout 4800 $CAD $f > $f.out 2>&1; rc=$?; echo "$f rc=$rc $(( $(date +%s)-t0 ))s"; grep '^v' $f.out > $f.model; rm -f $f.out; }
for f in s9 c13 c14 s14 s15 s16; do run $f.cnf & done
wait
