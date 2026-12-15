#!/bin/bash
# Rebuilds all modules of opus/point2 in order, from source, into lib/ (one Lean run at a time,
# each through leanrun2.sh).  Usage: ./build.sh [first-module]   (default: all)
D=<PROOF>/LEAN2/opus/point2
R=<PROOF>/LEAN2/leanrun2.sh
L=$D/lib
MODS="PointSol CumMap Rotation Pairing Main Countable Level Piece Sharp Cdf StdSpace Remarks DepPointThm"
mkdir -p $L
export LEAN_PATH=$L
start=${1:-PointSol}
go=0
rc_all=0
for M in $MODS; do
  [ "$M" = "$start" ] && go=1
  [ $go -eq 0 ] && continue
  rm -f $L/$M.olean
  $R --root=$D -o $L/$M.olean $D/$M.lean > $L/$M.out 2>&1
  rc=$?
  echo "$M exit=$rc errors=$(grep -c ': error' $L/$M.out)"
  if [ $rc -ne 0 ]; then rc_all=1; break; fi
done
echo "--- axioms"
grep -h "depends on axioms" $L/*.out
echo "--- banned tokens in sources (expect none)"
grep -nw "sorry\|admit\|native_decide\|axiom\|opaque\|unsafe\|implemented_by\|ofReduceBool" $D/*.lean
exit $rc_all
