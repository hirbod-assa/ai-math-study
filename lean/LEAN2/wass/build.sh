#!/bin/bash
# wass build (rm:wass:thm). usage: build.sh [Module]
# Every olean goes to wass/lib; each run goes through leanrun.sh (7 GB cap), one at a time.
L=<PROOF>/LEAN2
D=$L/wass
C=$L/codex2/B
B=$L/wave5/B
export LEAN_PATH=$D/lib
mkdir -p $D/lib
one() {
  M=$1
  if [ -f $D/src/$M.lean ]; then R=$D/src; elif [ -f $C/$M.lean ]; then R=$C; else R=$B; fi
  start=$(date +%s)
  $L/leanrun.sh --root=$R -o $D/lib/$M.olean $R/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M (src $R) exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  return $e
}
if [ -n "$1" ]; then one $1; head -${2:-80} $D/lib/$1.out; exit; fi
for M in rm_wass_parts WassUL WassExp WassA WassScale WassPareto WassExpLam \
         EqAtomless EqUniformLaw AtomlessUniform W1Comonotone CdfTransform WassStepA WassC WassIdent; do
  one $M || { echo "STOP at $M"; head -80 $D/lib/$M.out; exit 1; }
done
