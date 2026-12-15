#!/bin/bash
# build one module of opus/mixS into opus/mixS/lib (usage: mk.sh Module [lines])
L=<PROOF>/LEAN2
D=$L/opus/mixS
export LEAN_PATH=$D/lib
M=$1
start=$(date +%s)
$L/leanrun2.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
e=$?
echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
head -${2:-60} $D/lib/$M.out
exit $e
