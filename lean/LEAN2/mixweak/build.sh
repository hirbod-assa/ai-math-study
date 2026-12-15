#!/bin/bash
# mixweak build (dep:mix:weak). One Lean run at a time, through leanrun.sh (7 GB cap).
# usage: build.sh            -- full chain in dependency order
#        build.sh Module     -- one module (source from mixweak/ if present, else wave5/B/, unedited)
L=<PROOF>/LEAN2
D=$L/mixweak
B=$L/wave5/B
export LEAN_PATH=$D/lib
mkdir -p $D/lib
one() {
  M=$1
  if [ -f $D/$M.lean ]; then R=$D; else R=$B; fi
  start=$(date +%s)
  $L/leanrun.sh --root=$R -o $D/lib/$M.olean $R/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M (src $R) exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  return $e
}
if [ -n "$1" ]; then one $1; e=$?; cat $D/lib/$1.out | head -${2:-80}; exit $e; fi
for M in EqAtomless EqUniformLaw AtomlessUniform dep_mix_weak MixWeakA MixSys MixQuant MixTail MixConfig MixWeakB; do
  [ -f $D/$M.lean ] || [ -f $B/$M.lean ] || { echo "skip $M (no source)"; continue; }
  one $M || { echo "STOP at $M"; cat $D/lib/$M.out | head -80; exit 1; }
done
