#!/bin/bash
# Fresh rebuild of the eq:ups:red chain, in dependency order (LEAN_PATH = opus/red/lib : eq/lib).
D=<PROOF>/LEAN2/opus/red
cd $D || exit 2
rm -f lib/*.olean lib/*.ilean
for M in RedBase RedNest RedMax RedApprox RedDesc RedConv RedHull tk_analytic eq_ups_red_full; do
  ./build.sh $M 0 || { echo "FAILED $M"; exit 1; }
  grep -q "error" lib/$M.out && { echo "ERRORS in $M"; exit 1; }
done
grep "axioms" lib/eq_ups_red_full.out
