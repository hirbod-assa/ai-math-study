#!/bin/bash
# Lead rebuild of eq/ module chain from source into a fresh lib (helper's oleans not used).
E=<PROOF>/LEAN2/eq
L=<PROOF>/LEAN2/leadcheck/eqlib
R=<PROOF>/LEAN2/leanrun.sh
rm -rf $L; mkdir -p $L; export LEAN_PATH=$L
run(){ b=$1; shift; $R --root=$E "$@" $E/$b.lean > $L/$b.log 2>&1; rc=$?
  echo "$b exit=$rc errors=$(grep -c ': error' $L/$b.log) axiomreports=$(grep -c 'depends on axioms' $L/$b.log)"; }
grep -nwE 'sorry|admit|native_decide|axiom|opaque' $E/*.lean | cut -c1-140
run EqBase -o $L/EqBase.olean
run EqTK -o $L/EqTK.olean
for f in $E/eq_*.lean; do run $(basename $f .lean); done
for f in $L/*.log; do tr '\n' ' ' < $f | grep -oE "depends on axioms: \[[^]]*\]" | sed 's/  */ /g'; done | sort | uniq -c
echo DONE
