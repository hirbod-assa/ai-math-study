#!/bin/bash
# clean rebuild of eq:ups:C1 (opus/C1): accepted modules (i)-(iii) and the side-remark modules,
# in dependency order; stops at the first failure
D=<PROOF>/LEAN2/opus/C1
rm -f $D/lib/*.olean $D/lib/*.ilean
for M in EqBase C1ab C1W3 C1Core C1iii C1iiiK eq_ups_C1_full C1gen C1slice Wg10 Wg20 CoreWg10 CoreWg20 WgNodes DentWg eq_ups_C1_remarks; do
  $D/build.sh $M 0 || true
  tail -1 $D/lib/build.log | grep -q "exit=0" || { echo "FAILED at $M"; exit 1; }
done
grep -h "depends on axioms" $D/lib/*.out | sort | uniq -c | sort -rn | head -80
