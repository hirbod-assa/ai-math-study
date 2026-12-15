#!/bin/bash
# clean rebuild of all modules in dependency order (one Lean run at a time, via leanrun2.sh)
D=<PROOF>/LEAN2/opus/rm_reach2
rm -f $D/lib/*.olean $D/lib/*.ilean
for M in R2NoShift R2Fin R2Grid R2Le3 R2Margin R2GridExist R2Layer R2Upwind R2End R2Main; do
  $D/build.sh $M 0 || exit 1
  grep -q "exit=0" <(tail -1 $D/lib/build.log) || { echo "FAILED $M"; exit 1; }
done
grep "axioms" $D/lib/R2Main.out
