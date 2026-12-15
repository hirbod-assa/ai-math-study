#!/bin/bash
# usage: check.sh file.lean ... -- compile through the capped runner, log, scan
D=<PROOF>/LEAN2/rdu
R=<PROOF>/LEAN2/leanrun.sh
for f in "$@"; do
  b=$(basename $f .lean)
  s=$(date +%s); $R $D/$b.lean > $D/logs/$b.out 2>&1; rc=$?; s=$(( $(date +%s)-s ))
  nerr=$(grep -c ": error" $D/logs/$b.out)
  forb=$(grep -nE "\bsorry\b|\badmit\b|native_decide|^\s*axiom |^\s*opaque " $D/$b.lean | grep -v "no native_decide" | wc -l)
  nax=$(grep -c "depends on axioms\|does not depend" $D/logs/$b.out)
  bad=$(grep "depends on axioms" $D/logs/$b.out | grep -v "\[propext, Classical.choice, Quot.sound\]" | grep -v "\[propext\]\|\[propext, Quot.sound\]" | wc -l)
  echo "$b rc=$rc t=${s}s errors=$nerr forbidden=$forb axiom_lines=$nax nonstandard=$bad" | tee -a $D/logs/SUMMARY.out
  grep -A12 ": error" $D/logs/$b.out | head -30
done
