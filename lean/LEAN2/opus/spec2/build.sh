#!/bin/bash
# Rebuild all modules of opus/spec2 in dependency order into lib/ (via leanrun2.sh,
# which waits for one of the two shared Lean slots; exit 75 = no slot, retried).
D=<PROOF>/LEAN2/opus/spec2
R=<PROOF>/LEAN2/leanrun2.sh
mkdir -p $D/lib
export LEAN_PATH=$D/lib
for m in Core Plq Family Mix MixVar Rho Skeleton Upper LowerBound Final; do
  while true; do
    $R --root=$D -o $D/lib/$m.olean $D/$m.lean > $D/lib/$m.log 2>&1; rc=$?
    [ "$rc" -ne 75 ] && break
  done
  echo "$m exit=$rc errors=$(grep -c ': error' $D/lib/$m.log) sorryAx=$(grep -c 'sorryAx' $D/lib/$m.log)"
done
echo "--- forbidden constructs (grep, comments included):"
grep -nwE 'sorry|admit|native_decide|axiom|opaque|unsafe|implemented_by|ofReduceBool' $D/Core.lean $D/Plq.lean $D/Family.lean $D/Mix.lean $D/MixVar.lean $D/Rho.lean $D/Skeleton.lean $D/Upper.lean $D/LowerBound.lean $D/Final.lean | cut -c1-160
echo "--- axioms of the main theorems:"
grep -h "depends on axioms" $D/lib/Final.log $D/lib/LowerBound.log
echo DONE
