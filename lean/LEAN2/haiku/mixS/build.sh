#!/bin/bash
# mixS build: builds the dep:mix:weak module chain (sources read unedited from mixweak/ and wave5/B/)
# into haiku/mixS/lib, so that mixS files can import MixWeakA, MixWeakB, MixSys, ... One Lean run at a time.
# usage: build.sh            -- full chain in dependency order
#        build.sh Module     -- one module
L=<PROOF>/LEAN2
D=$L/haiku/mixS
export LEAN_PATH=$D/lib
mkdir -p $D/lib
one() {
  M=$1
  if [ -f $L/mixweak/$M.lean ]; then R=$L/mixweak; else R=$L/wave5/B; fi
  start=$(date +%s)
  $L/leanrun.sh --root=$R -o $D/lib/$M.olean $R/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M (src $R) exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  return $e
}
if [ -n "$1" ]; then one $1; e=$?; cat $D/lib/$1.out | head -${2:-80}; exit $e; fi
for M in EqAtomless EqUniformLaw AtomlessUniform dep_mix_weak MixWeakA MixSys MixQuant MixTail MixConfig MixWeakB; do
  one $M || { echo "STOP at $M"; cat $D/lib/$M.out | head -80; exit 1; }
done
