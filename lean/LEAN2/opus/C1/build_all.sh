#!/bin/bash
# clean rebuild of eq:ups:C1 (opus/C1), in dependency order; stops at the first failure
D=<PROOF>/LEAN2/opus/C1
rm -f $D/lib/*.olean $D/lib/*.ilean
for M in EqBase C1ab C1W3 C1Core C1iii C1iiiK eq_ups_C1_full; do
  $D/build.sh $M 0 || true
  tail -1 $D/lib/build.log | grep -q "exit=0" || { echo "FAILED at $M"; exit 1; }
done
grep -h "depends on axioms" $D/lib/*.out
