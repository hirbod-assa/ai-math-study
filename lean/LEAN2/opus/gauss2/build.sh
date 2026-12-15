#!/bin/bash
# Rebuild dep:gauss:thm (opus/gauss2) from source, in order, into opus/gauss2/lib.
# Every compile goes through leanrun2.sh (shared 2-slot lock, 7 GB, 20 min). LEAN_PATH = gauss2/lib.
# Stops at the first failure; prints axiom lines; checks banned tokens first.
# The first five modules are byte-identical copies of opus/gauss (checked below).
R=<PROOF>/LEAN2
G=$R/opus/gauss2
RUN=$R/leanrun2.sh
mkdir -p $G/lib
for f in DepGaussPhi DepGaussCore DepGaussPartI DepGaussN2 dep_gauss_thm_parts; do
  cmp -s $G/$f.lean $R/opus/gauss/$f.lean && echo "copy ok: $f" || echo "COPY DIFFERS: $f"
done
if grep -nE '\b(sorry|admit|native_decide|axiom|opaque|unsafe|implemented_by|ofReduceBool)\b' $G/*.lean | grep -v ':#print axioms' | grep -v -- '--' | grep -v 'axioms' ; then
  echo "banned token found (check lines above)"; exit 3; fi
echo "== build $(date)" >> $G/lib/build.log
T0=$(date +%s)
for M in DepGaussPhi DepGaussCore DepGaussPartI DepGaussN2 dep_gauss_thm_parts \
         DepGaussLaw2 DepGaussTail1D DepGaussBeta DepGaussTail DepGaussCertificate DepGauss2Parts; do
  start=$(date +%s)
  LEAN_PATH=$G/lib $RUN --root=$G -o $G/lib/$M.olean $G/$M.lean > $G/lib/$M.out 2>&1
  e=$?
  echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $G/lib/build.log
  grep -E "error|depends on axioms" $G/lib/$M.out
  if [ $e -ne 0 ]; then head -60 $G/lib/$M.out; exit $e; fi
  if grep 'depends on axioms:' "$G/lib/$M.out" | grep -vE '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
    exit 4
  fi
done
echo "total $(( $(date +%s)-T0 ))s (wall clock, includes waiting for a shared slot)" | tee -a $G/lib/build.log
