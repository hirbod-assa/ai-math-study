#!/bin/bash
# Clean rebuild of all modules of opus/pool2 in dependency order, from source into lib/
# (one Lean run at a time, each through leanrun2.sh).
#   EqAtomless, EqUniformLaw, AtomlessUniform : byte-identical copies of wave5/B (= opus/upsev)
#   PoolCore, PoolProb                        : byte-identical copies of opus/pool
#   PoolRho, PoolPair, PoolJensen, PoolSuff   : sufficiency (v) => (i)
#   PoolRich                                  : proof of Rich on atomless scenario spaces
#   PoolMain                                  : Theorem rm:pool:thm (five-way equivalence)
#   PoolExamples                              : Scen2 is satisfiable; NoAtoms does not give Rich
D=<PROOF>/LEAN2/opus/pool2
L=<PROOF>/LEAN2
export LEAN_PATH=$(cd <lake-project> && lake env printenv LEAN_PATH):$D/lib
mkdir -p $D/lib
rm -f $D/lib/*.olean $D/lib/*.ilean $D/lib/*.out $D/lib/build.log
for M in EqAtomless EqUniformLaw AtomlessUniform PoolCore PoolProb PoolRho PoolPair PoolJensen \
         PoolSuff PoolRich PoolMain PoolExamples; do
  $L/leanrun2.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M exit=$e" | tee -a $D/lib/build.log
  [ $e -eq 0 ] || { echo "FAILED $M"; exit 1; }
done
echo "--- axioms (PoolMain, PoolExamples)"
grep -h "depends on axioms" $D/lib/PoolMain.out $D/lib/PoolExamples.out
echo "--- sorry warnings in any output (expect none)"
grep -l "sorry" $D/lib/*.out
echo "--- banned tokens in sources (expect only '#print axioms' lines)"
grep -n -w -E "sorry|admit|native_decide|axiom|opaque|unsafe|implemented_by|ofReduceBool" $D/*.lean
exit 0
