#!/bin/bash
# usage: build.sh Module [nlines] -- compiles Module.lean to lib/Module.olean (one Lean run, via leanrun2.sh)
D=<PROOF>/LEAN2/opus/wmain
L=<PROOF>/LEAN2
M=$1
export LEAN_PATH=$D/lib
start=$(date +%s)
$L/leanrun2.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
e=$?
echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
grep -A12 "error" $D/lib/$M.out | head -${2:-80}
exit $e
