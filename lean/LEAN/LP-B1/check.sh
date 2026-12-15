#!/bin/bash
# LP-B1: compile every result file, log output and exit status, scan for forbidden constructs.
D=<PROOF>/LEAN/LP-B1
mkdir -p $D/logs
cd <lake-project>
for f in $D/LPB1_*.lean; do
  b=$(basename $f .lean)
  lake env lean $f > $D/logs/$b.out 2>&1
  rc=$?
  nerr=$(grep -c "error" $D/logs/$b.out)
  forb=$(grep -nE "\bsorry\b|\badmit\b|native_decide|^\s*axiom |^\s*opaque |set_option" $f | wc -l)
  sorrylog=$(grep -c "sorryAx\|declaration uses 'sorry'" $D/logs/$b.out)
  ax=$(grep "depends on axioms" $D/logs/$b.out | grep -v "\[propext, Classical.choice, Quot.sound\]" | wc -l)
  echo "$b rc=$rc errors=$nerr forbidden_in_source=$forb sorry_in_log=$sorrylog nonstandard_axioms=$ax" | tee -a $D/logs/SUMMARY.out
done
