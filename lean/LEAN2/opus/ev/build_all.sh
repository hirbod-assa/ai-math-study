#!/bin/bash
# Rebuild the rdu:ev chain from source (opus/ev). Sources in opus/ev, oleans in opus/ev/lib,
# LEAN_PATH = opus/ev/lib only. Every compile goes through leanrun2.sh (shared 2-slot lock, 7 GB, 20 min).
# Stops at the first failure. Usage: ./build_all.sh [modules...]
R=<PROOF>/LEAN2
D=$R/opus/ev
RUN=$R/leanrun2.sh
mkdir -p $D/lib
build() {
  local M=$1 start e
  start=$(date +%s)
  LEAN_PATH=$D/lib $RUN --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  if [ $e -ne 0 ]; then grep -m 30 -A6 "error" $D/lib/$M.out; exit $e; fi
}
echo "== chain rdu:ev $(date)" >> $D/lib/build.log
MODS_DEFAULT="EvDefs EvNull EvNullData EvNullThm EvBits EvChoq EvSanity EvCapData3 EvCap3 EvCapData4 \
  EvCap4Tmin0 EvCap4Tmin1 EvCap4Tmin2 EvCap4Tmax0 EvCap4Tmax1 EvCap4Tmax2 EvCap4c EvCap4 EvCapCount EvCapEnum \
  rdu_ev_full EvHaikuGrid"
# a clean rebuild of the whole chain when called without arguments
if [ $# -eq 0 ]; then rm -f $D/lib/*.olean $D/lib/*.ilean; fi
for M in ${@:-$MODS_DEFAULT}; do
  build $M
done
if [ $# -eq 0 ]; then grep -h "depends on axioms" $D/lib/*.out; fi
