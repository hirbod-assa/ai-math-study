#!/bin/bash
# Rebuild dep:gauss:thm (opus/gauss) from source, in order. Every compile goes through
# leanrun2.sh (shared 2-slot lock, 7 GB, 20 min). LEAN_PATH = opus/gauss/lib only (+ Mathlib via lake env).
# Stops at the first failure; prints axiom lines; checks banned tokens first.
R=<PROOF>/LEAN2
G=$R/opus/gauss
RUN=$R/leanrun2.sh
mkdir -p $G/lib
if grep -nE '\b(sorry|admit|native_decide|axiom|opaque|unsafe|implemented_by|ofReduceBool)\b' $G/*.lean | grep -v '^\S*:[0-9]*:#print axioms' | grep -v -- '--' | grep -v 'axioms:' ; then
  echo "banned token found (check lines above; comments mentioning 'axioms' are fine)"; fi
echo "== build $(date)" >> $G/lib/build.log
for M in DepGaussPhi DepGaussCore DepGaussPartI DepGaussN2 dep_gauss_thm_parts; do
  start=$(date +%s)
  LEAN_PATH=$G/lib $RUN --root=$G -o $G/lib/$M.olean $G/$M.lean > $G/lib/$M.out 2>&1
  e=$?
  echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $G/lib/build.log
  grep -E "error|depends on axioms" $G/lib/$M.out
  if [ $e -ne 0 ]; then head -40 $G/lib/$M.out; exit $e; fi
done
