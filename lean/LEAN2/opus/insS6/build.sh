#!/bin/bash
# Build order (each exit 0 on 11 Dec 2026):
#  1. ins_thm_T_num.lean  (imports Mathlib only)
#  2. ins_S6.lean         (imports ins_S_kkt from opus/insS/lib, base from haiku/insT0/lib)
D=<PROOF>/LEAN2
H=$D/opus/insS6
export LEAN_PATH=$D/haiku/insT0/lib:$D/opus/insS/lib:$H/lib
$D/leanrun2.sh --root=$H -o $H/lib/ins_thm_T_num.olean $H/ins_thm_T_num.lean > $H/build_T_num.log 2>&1; echo "T_num exit $?"
$D/leanrun2.sh --root=$H -o $H/lib/ins_S6.olean $H/ins_S6.lean > $H/build_S6.log 2>&1; echo "S6 exit $?"
