#!/bin/bash
# usage: build.sh Module   -- compiles Module.lean to lib/Module.olean (one Lean run, via leanrun.sh)
D=<PROOF>/LEAN2/wave5/A
M=$1
export LEAN_PATH=$D/lib
start=$(date +%s)
<PROOF>/LEAN2/leanrun.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
e=$?
echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
cat $D/lib/$M.out | head -${2:-60}
