#!/bin/bash
# Rebuild the rdu:carry chain from source (opus/carry). Sources in opus/carry, oleans in opus/carry/lib,
# LEAN_PATH = opus/carry/lib only. Every compile goes through leanrun2.sh (shared 2-slot lock, 7 GB, 20 min).
# Stops at the first failure. Usage: ./build_all.sh [modules...]
R=<PROOF>/LEAN2
D=$R/opus/carry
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
if [ $# -eq 0 ]; then rm -f $D/lib/*.olean $D/lib/*.ilean; fi   # full chain: clean rebuild
echo "== chain rdu:carry $(date)" >> $D/lib/build.log
MODS_DEFAULT="RduFiniteAdd rdu_thmB rdu_carry CarryBase CarryD CarryB1 CarryB2 CarryB rdu_carry_full"
for M in ${@:-$MODS_DEFAULT}; do
  build $M
done
grep -h "depends on axioms" $D/lib/*.out
