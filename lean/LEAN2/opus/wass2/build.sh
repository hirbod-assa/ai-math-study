#!/bin/bash
# wass2 build (rm:wass:thm, opus worker). usage: build.sh [Module]
# Modules compile against wass/lib (read-only import, nothing in wass/ is modified) plus this
# folder's own lib/. Every olean goes to wass2/lib; each run goes through leanrun2.sh (7 GB cap,
# shared two-slot queue), one at a time, never in parallel.
L=<PROOF>/LEAN2
D=$L/opus/wass2
export LEAN_PATH="$L/wass/lib:$D/lib"
mkdir -p $D/lib
one() {
  M=$1
  start=$(date +%s)
  $L/leanrun2.sh --root=$D/src -o $D/lib/$M.olean $D/src/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  return $e
}
if [ -n "$1" ]; then one $1; head -${2:-150} $D/lib/$1.out; exit; fi
# Build order: GaussQuantile is the only module completed by this worker (see progress.txt for
# what rm:wass:thm (b)/lognormal and the StableHyp removal still need).
for M in GaussQuantile; do
  one $M || { echo "STOP at $M"; head -150 $D/lib/$M.out; exit 1; }
done
