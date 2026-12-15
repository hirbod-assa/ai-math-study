#!/bin/bash
# Rebuild the amb:thm:three (general strictly convex v) chain from source (opus/three, 12 Dec 2026).
# Sources in opus/three, oleans in opus/three/lib, LEAN_PATH=opus/three/lib only.
# Byte-identical copies: amb_thm_band.lean (amb/), amb_thm_cones.lean (amb/),
#   amb_cones_rank.lean (codex2/C/), AmbCEU.lean (cones2/).
# Every compile goes through leanrun2.sh (shared 2-slot lock, 7 GB, 20 min). Stops at the first failure.
R=<PROOF>/LEAN2
D=$R/opus/three
RUN=$R/leanrun2.sh
mkdir -p $D/lib
build() { # build <module>
  local M=$1 start e
  start=$(date +%s)
  LEAN_PATH=$D/lib $RUN --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  if [ $e -ne 0 ]; then head -40 $D/lib/$M.out; exit $e; fi
}
echo "== chain amb:thm:three $(date)" >> $D/lib/build.log
for M in ${MODS:-amb_thm_band amb_thm_cones amb_cones_rank AmbCEU T3Base T3Edge T3Main T3Ex}; do
  build $M
done
