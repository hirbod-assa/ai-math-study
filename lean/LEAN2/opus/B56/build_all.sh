#!/bin/bash
# Rebuild ins:prop:B56 (a)+(b) from scratch, in dependency order (each step one Lean run via leanrun2.sh).
# Needs the lead-built external library ext/lib-fpt (harfe/fixed-point-theorems-lean4, Kakutani).
D=<PROOF>/LEAN2/opus/B56
L=<PROOF>/LEAN2
export LEAN_PATH=$L/ext/lib-fpt:$L/ext/lib:$D/lib
mkdir -p $D/lib
rm -f $D/lib/*.olean $D/lib/*.ilean $D/lib/*.out
for M in InsB56a B56Base B56Exist B56NPlayer B56Below ins_prop_B56_full; do
  start=$(date +%s)
  $L/leanrun2.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build_all.log
  grep "depends on axioms" $D/lib/$M.out
  if [ $e -ne 0 ]; then echo "FAILED at $M"; exit $e; fi
done
echo "all ok"
