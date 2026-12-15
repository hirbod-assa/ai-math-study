#!/bin/bash
# opus/mixdecr2 build (dep:mix:decr, FULL). One Lean run at a time, each through leanrun2.sh
# (shared two-slot lock, 7 GB cap, 20 min per file). Everything is rebuilt from source into
# opus/mixdecr2/lib; nothing outside opus/mixdecr2 is written.
# usage: build.sh            -- full chain in dependency order
#        build.sh Module     -- one module
# Sources: own modules in opus/mixdecr2; the unedited dependencies in mixdecr/, mixweak/, wave5/B/.
L=<PROOF>/LEAN2
D=$L/opus/mixdecr2
export LEAN_PATH=$D/lib
mkdir -p $D/lib
one() {
  M=$1
  if [ -f $D/$M.lean ]; then R=$D
  elif [ -f $L/mixdecr/$M.lean ]; then R=$L/mixdecr
  elif [ -f $L/mixweak/$M.lean ]; then R=$L/mixweak
  else R=$L/wave5/B; fi
  start=$(date +%s)
  $L/leanrun2.sh --root=$R -o $D/lib/$M.olean $R/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M (src $R) exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  return $e
}
if [ -n "$1" ]; then one $1; e=$?; head -${2:-80} $D/lib/$1.out; exit $e; fi
rm -f $D/lib/*.olean $D/lib/*.out $D/lib/build.log
for M in EqAtomless EqUniformLaw AtomlessUniform dep_mix_weak MixWeakA MixSys MixQuant \
         DecrBase DecrCoupling DecrRatio DecrLomax DecrRV DecrMain DecrAtom \
         CMClosure CMDiscrete CMJoint CMLattice E2Proof E1Proof DecrFull; do
  one $M || { echo "STOP at $M"; head -80 $D/lib/$M.out; exit 1; }
done
echo "--- axioms of the final file ---"
grep "depends on axioms" $D/lib/DecrFull.out
echo "--- forbidden tokens in own sources (expect none) ---"
grep -nE "sorry|admit|native_decide|^axiom |opaque|unsafe|implemented_by|ofReduceBool" \
  $D/CMClosure.lean $D/CMDiscrete.lean $D/CMJoint.lean $D/CMLattice.lean $D/E2Proof.lean \
  $D/E1Proof.lean $D/DecrFull.lean || echo "none"
