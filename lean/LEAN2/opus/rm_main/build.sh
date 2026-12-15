#!/bin/bash
# rm_main build. usage: build.sh Module [lines]   (one module, through leanrun2.sh shared slots)
L=<PROOF>/LEAN2
D=$L/opus/rm_main
export LEAN_PATH=$D/lib
M=$1
start=$(date +%s)
$L/leanrun2.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
e=$?
echo "$M exit=$e t=$(( $(date +%s)-start ))s $(date)" | tee -a $D/lib/build.log
grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]" $D/lib/$M.out | head -${2:-60}
exit $e
