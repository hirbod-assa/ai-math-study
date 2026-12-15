#!/bin/bash
# cxweak build (dep:cxmin:weak).
# usage: build.sh            -- the full chain, in dependency order, one Lean run at a time
#        build.sh Module     -- one module (source taken from cxweak/ if present, else from wave5/B/, unedited)
# Every olean goes to cxweak/lib; each run goes through leanrun.sh (7 GB cap).
L=<PROOF>/LEAN2
D=$L/cxweak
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
for M in dep_cxmin_strong EqAtomless AtomlessFinite dep_cxmin_strong_atomless EqUniformLaw \
         AtomlessUniform W1Comonotone CdfTransform dep_cxmin_strong_ii \
         CxwEngine CxwLaws CxwDual CxwData dep_cxmin_weak; do
  one $M || { echo "STOP at $M"; cat $D/lib/$M.out | head -80; exit 1; }
done
