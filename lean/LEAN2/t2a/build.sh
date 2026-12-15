#!/bin/bash
# usage: build.sh Module   -- compiles Module.lean to lib/Module.olean (one Lean run, via leanrun.sh)
D=<PROOF>/LEAN2/t2a
M=$1
export LEAN_PATH=<PROOF>/LEAN2/ext/lib:$D/lib
start=$(date +%s)
<PROOF>/LEAN2/leanrun.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
e=$?
echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
head -${2:-80} $D/lib/$M.out
