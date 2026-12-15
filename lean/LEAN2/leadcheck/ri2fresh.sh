#!/bin/bash
B=<PROOF>/LEAN2
L=$B/leadcheck/ri2lib; R=$B/leanrun.sh
rm -rf $L; mkdir -p $L; export LEAN_PATH=$L
run(){ f=$1; shift; b=$(basename $f .lean); $R --root=$(dirname $f) "$@" $f > $L/$b.log 2>&1; rc=$?
  echo "$b exit=$rc errors=$(grep -c ': error' $L/$b.log) axiomreports=$(grep -c 'depends on axioms' $L/$b.log)"; }
grep -nwE 'sorry|admit|native_decide|axiom|opaque' $B/ri2/*.lean $B/ri2/lib/*.lean $B/rm/*.lean $B/dep/*.lean | cut -c1-140
for m in RiCore RiT1a RiLog; do run $B/ri2/lib/$m.lean -o $L/$m.olean; done
for f in $B/ri2/*.lean $B/rm/*.lean $B/dep/*.lean; do run $f; done
for f in $L/*.log; do tr '\n' ' ' < $f | grep -oE "depends on axioms: \[[^]]*\]" | sed 's/  */ /g'; done | sort | uniq -c
echo DONE
