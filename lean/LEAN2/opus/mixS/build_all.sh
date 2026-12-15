#!/bin/bash
# opus/mixS build_all: rebuilds the whole dep:mix:S chain from source into opus/mixS/lib.
# Dependencies of dep:mix:weak are read unedited from wave5/B/ and mixweak/; the copies
# MixSAbsorber.lean, N2Density.lean (haiku/mixS2) and MixSQuant.lean (= haiku/mixS/MixSMain.lean)
# are unchanged copies.  Each file goes through leanrun2.sh (shared 2-slot lock, 7 GB, 20 min).
# usage: build_all.sh            -- full chain, fresh lib
#        build_all.sh Module     -- one module
L=<PROOF>/LEAN2
D=$L/opus/mixS
export LEAN_PATH=$D/lib
mkdir -p $D/lib
src() {
  if [ -f $D/$1.lean ]; then echo $D; elif [ -f $L/mixweak/$1.lean ]; then echo $L/mixweak; else echo $L/wave5/B; fi
}
one() {
  M=$1; R=$(src $M)
  start=$(date +%s)
  $L/leanrun2.sh --root=$R -o $D/lib/$M.olean $R/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M (src $R) exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build_all.log
  return $e
}
CHAIN="EqAtomless EqUniformLaw AtomlessUniform dep_mix_weak MixWeakA MixSys MixSAbsorber N2Density MixSQuant MixSConf MixSWeights MixSSample MixSCount MixSCoreP MixSCore MixSCore2 MixSMainA MixSMainB MixSMainC MixSMainD MixSThresh MixSN1 MixSN2a MixSN2b MixSFull"
if [ -n "$1" ]; then one $1; e=$?; head -${2:-80} $D/lib/$1.out; exit $e; fi
echo "=== build_all $(date)" >> $D/lib/build_all.log
rm -f $D/lib/*.olean $D/lib/*.ilean
for M in $CHAIN; do
  one $M || { echo "STOP at $M"; head -80 $D/lib/$M.out; exit 1; }
done
echo "--- forbidden-token scan of opus/mixS sources"
grep -n "sorry\|admit\|native_decide\|implemented_by\|ofReduceBool\|unsafe\|opaque\|^axiom" $D/*.lean && { echo "FORBIDDEN TOKEN FOUND"; exit 1; }
echo "--- axioms of the final theorems"
grep "depends on axioms" $D/lib/MixSFull.out
exit 0
