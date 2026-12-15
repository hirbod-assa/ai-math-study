#!/bin/bash
# ins:thm:S open points P1-P3 (opus/insS7).  Build order (needs the olean chain
# haiku/insT0/lib (ins_thm_T, ins_thm_S) -> opus/insS/lib (ins_S_exist, ins_S_kkt) -> opus/insS6/lib (ins_S6)):
#  1. ins_S7_gen.lean   (imports ins_S6)
#  2. ins_S7_C.lean     (imports ins_S7_gen)
#  3. ins_S7_T0.lean    (imports ins_S7_gen)
#  4. ins_S7_T1.lean    (imports ins_S7_T0)
#  5. ins_S7.lean       (imports ins_S7_C, ins_S7_T1)  -- InsS7Final.ins_thm_S_final + #print axioms
D=<PROOF>/LEAN2
H=$D/opus/insS7
export LEAN_PATH=$D/haiku/insT0/lib:$D/opus/insS/lib:$D/opus/insS6/lib:$H/lib
for M in ins_S7_gen ins_S7_C ins_S7_T0 ins_S7_T1 ins_S7; do
  $D/leanrun2.sh --root=$H -o $H/lib/$M.olean $H/$M.lean > $H/build_$M.log 2>&1
  echo "$M exit $?"
done
grep "depends on axioms" $H/build_ins_S7.log
