#!/bin/bash
# Rebuild all modules of opus/spec3 in dependency order into lib/ (via leanrun2.sh,
# which waits for one of the two shared Lean slots; exit 75 = no slot, retried).
# Needs the prebuilt Brouwer fixed-point library ext/lib-fpt (rebuild it with ext/build_fpt.sh).
D=<PROOF>/LEAN2/opus/spec3
F=<PROOF>/LEAN2/ext/lib-fpt
R=<PROOF>/LEAN2/leanrun2.sh
MODS="Core Plq Family Mix MixVar Rho NoInj Skeleton Upper LowerBound Final"
mkdir -p $D/lib
export LEAN_PATH=$D/lib:$F
for m in $MODS; do
  while true; do
    $R --root=$D -o $D/lib/$m.olean $D/$m.lean > $D/lib/$m.log 2>&1; rc=$?
    [ "$rc" -ne 75 ] && break
  done
  echo "$m exit=$rc errors=$(grep -c ': error' $D/lib/$m.log) sorryAx=$(grep -c 'sorryAx' $D/lib/$m.log)"
done
echo "--- forbidden constructs (grep, comments included):"
for m in $MODS; do grep -nwE 'sorry|admit|native_decide|axiom|opaque|unsafe|implemented_by|ofReduceBool' $D/$m.lean | sed "s|^|$m.lean:|" | cut -c1-160; done
echo "--- axioms of the main theorems:"
grep -h "depends on axioms" $D/lib/NoInj.log $D/lib/LowerBound.log $D/lib/Final.log
echo DONE
