#!/bin/bash
# clean rebuild of all modules of opus/pool in dependency order (one Lean run at a time, via leanrun2.sh)
D=<PROOF>/LEAN2/opus/pool
L=<PROOF>/LEAN2
export LEAN_PATH=$(cd <lake-project> && lake env printenv LEAN_PATH):$D/lib
rm -f $D/lib/*.olean $D/lib/*.ilean
for M in rm_pool_thm_base PoolCore PoolProb; do
  $L/leanrun2.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M exit=$e" | tee -a $D/lib/build.log
  [ $e -eq 0 ] || { echo "FAILED $M"; exit 1; }
done
grep -h "axioms" $D/lib/PoolCore.out $D/lib/PoolProb.out $D/lib/rm_pool_thm_base.out
