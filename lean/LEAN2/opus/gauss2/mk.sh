#!/bin/bash
# compile one module of opus/gauss2: mk.sh Name
G=<PROOF>/LEAN2/opus/gauss2
M=$1
start=$(date +%s)
LEAN_PATH=$G/lib <PROOF>/LEAN2/leanrun2.sh --root=$G -o $G/lib/$M.olean $G/$M.lean > $G/lib/$M.out 2>&1
e=$?
echo "$M exit=$e t=$(( $(date +%s)-start ))s"
grep -v "^$" $G/lib/$M.out | head -${2:-60}
exit $e
