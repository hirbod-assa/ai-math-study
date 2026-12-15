#!/bin/bash
# Clean rebuild of opus/jn from source, in dependency order (LEAN_PATH = opus/jn/lib only).
# Copied unchanged: EqBase (eq/), EqAtomless, EqUniformLaw, EqTK (codex2/A), AtomlessUniform (wave5/B),
# StackMajor, StackBlock, StackCore, StackJack (opus/stack),
# RedBase, RedNest, RedMax, RedApprox, RedDesc, RedConv, RedHull, tk_analytic, eq_ups_red_full (opus/red).
# New: JnTransfer, JnBridge, JnCore, eq_ups_Jn_full, eq_ups_hull_full, eq_ups_O1_full, eq_ups_mix_full.
D=<PROOF>/LEAN2/opus/jn
cd $D || exit 2
rm -f lib/*.olean lib/*.ilean lib/*.out
for M in EqBase EqAtomless EqUniformLaw AtomlessUniform EqTK \
         StackMajor StackBlock StackCore StackJack \
         RedBase RedNest RedMax RedApprox RedDesc RedConv RedHull tk_analytic eq_ups_red_full \
         JnTransfer JnBridge JnCore eq_ups_Jn_full eq_ups_hull_full eq_ups_O1_full eq_ups_mix_full; do
  ./build.sh $M 0 > /dev/null || { echo "FAILED $M"; exit 1; }
  tail -1 lib/build.log
  grep -q "error" lib/$M.out && { echo "ERRORS in $M"; exit 1; }
done
grep -h "axioms" lib/JnTransfer.out lib/JnBridge.out lib/JnCore.out lib/eq_ups_Jn_full.out \
  lib/eq_ups_hull_full.out lib/eq_ups_O1_full.out lib/eq_ups_mix_full.out
