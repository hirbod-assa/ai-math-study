#!/bin/bash
# opus/cxmin3 build (dep:cxmin:rest (iii), exhaustive search certificates).
# usage: ./build.sh            -- everything, in dependency order, one Lean run at a time
#        ./build.sh Module [n] -- one module, show n lines of output
# All oleans go to opus/cxmin3/lib.  Byte-identical copies (not edited):
#   EqAtomless EqUniformLaw AtomlessUniform W1Comonotone CdfTransform  (from wave5/B)
#   CxRestQuant CxRestGlue CxRestGap                                    (from haiku/cxrest)
#   CxLink CxAttain CxMinI CxMinIII                                     (from opus/cxmin)
L=<PROOF>/LEAN2
D=$(cd -- "$(dirname -- "$0")" && pwd) || exit 1
export LEAN_PATH="$D/lib"
mkdir -p "$D/lib" || exit 1
one() {
  local M=$1 start e
  start=$(date +%s)
  "$L/leanrun2.sh" "--root=$D" -o "$D/lib/$M.olean" "$D/$M.lean" > "$D/lib/$M.out" 2>&1
  e=$?
  echo "$M exit=$e t=$(( $(date +%s)-start ))s $(date)" | tee -a "$D/lib/build.log"
  return $e
}
if [ -n "${1:-}" ]; then
  one "$1"
  rc=$?
  head -n "${2:-60}" "$D/lib/$1.out"
  exit "$rc"
fi
PRE="EqAtomless EqUniformLaw AtomlessUniform W1Comonotone CdfTransform CxRestQuant CxRestGlue CxRestGap CxLink CxAttain CxMinI CxMinIII"
MODS=$(cat "$D/modules.txt") || exit 1
T0=$(date +%s)
for M in $PRE $MODS; do
  one "$M" || { echo "STOP at $M"; head -80 "$D/lib/$M.out"; exit 1; }
done
echo "ALL OK total=$(( $(date +%s)-T0 ))s" | tee -a "$D/lib/build.log"
