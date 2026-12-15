#!/bin/bash
# Rebuild the amb:thm:dim chain from source (opus/dim, 12 Dec 2026).
# Sources in opus/dim, oleans in opus/dim/lib, LEAN_PATH=opus/dim/lib only.
# Every compile goes through leanrun2.sh (shared 2-slot lock, 7 GB, 20 min). Stops at the first failure.
R=<PROOF>/LEAN2
D=$R/opus/dim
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
echo "== chain amb:thm:dim $(date)" >> $D/lib/build.log
for M in ${MODS:-amb_thm_band amb_thm_dim2 amb_thm_dim_iv_tri amb_dim_poly amb_dim_geom3 amb_dim_v amb_thm_dim_full amb_dim_witness}; do
  build $M
done
