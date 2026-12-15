#!/bin/bash
# usage: leadcheck.sh KEY  -- scan for forbidden constructs and recompile every file of one subject
cd "$(dirname "$(readlink -f "$0")")" || exit 2
k=$1; mkdir -p leadcheck
echo "== forbidden-construct hits (comments included)"
grep -nwE 'sorry|admit|native_decide|axiom|opaque|unsafe|implemented_by|extern|ofReduceBool' $k/*.lean | cut -c1-160
for f in $k/*.lean; do
  b=$(basename $f .lean); ./leanrun.sh $PWD/$f > leadcheck/${k//\//_}-$b.log 2>&1; rc=$?
  std=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]\|does not depend on any axioms' leadcheck/${k//\//_}-$b.log)
  all=$(grep -c 'depends on axioms\|does not depend on any axioms' leadcheck/${k//\//_}-$b.log)
  echo "$b exit=$rc errors=$(grep -c ': error' leadcheck/${k//\//_}-$b.log) axiomlines=$all standard=$std"
  grep -A3 'depends on axioms: \[' leadcheck/${k//\//_}-$b.log | grep -E 'sorryAx|ofReduce' 
done
echo DONE
