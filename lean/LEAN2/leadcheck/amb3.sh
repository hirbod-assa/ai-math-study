#!/bin/bash
# Lead rebuild of the amb wave-3 module chain from source into a fresh lib (helper's oleans not used).
A=<PROOF>/LEAN2/amb
L=<PROOF>/LEAN2/leadcheck/amblib
R=<PROOF>/LEAN2/leanrun.sh
rm -rf $L; mkdir -p $L; export LEAN_PATH=$L
run(){ b=$1; shift; $R --root=$A "$@" $A/$b.lean > $L/$b.log 2>&1; rc=$?
  ax=$(grep -c 'depends on axioms\|does not depend' $L/$b.log); bad=$(grep -A3 'depends on axioms' $L/$b.log | grep -c 'sorryAx\|ofReduce')
  echo "$b exit=$rc errors=$(grep -c ': error' $L/$b.log) axiomreports=$ax sorryAx=$bad"; }
grep -nwE 'sorry|admit|native_decide|axiom|opaque' $A/amb_thm_band.lean $A/amb_thm_band_pent*.lean $A/amb_thm_dim2.lean $A/amb_thm_three_*.lean $A/amb_thm_cones.lean | cut -c1-140
run amb_thm_band -o $L/amb_thm_band.olean
run amb_thm_band_pentA -o $L/amb_thm_band_pentA.olean
run amb_thm_three_A -o $L/amb_thm_three_A.olean
for b in amb_thm_band_pentB amb_thm_three_B amb_thm_dim2 amb_thm_cones; do run $b; done
echo DONE
