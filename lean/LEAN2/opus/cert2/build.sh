#!/bin/bash
# opus/cert2 build. usage: build.sh Module   (one module, through leanrun2.sh shared slots)
L=<PROOF>/LEAN2
RAYS=$L/opus/rays
D=$L/opus/cert2
export LEAN_PATH=$RAYS/lib:$D/lib
M=$1
start=$(date +%s)
$L/leanrun2.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
e=$?
echo "$M exit=$e t=$(( $(date +%s)-start ))s $(date)" | tee -a $D/lib/build.log
grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]" $D/lib/$M.out | head -${2:-80}
exit $e
