#!/bin/bash
# Build the external fixed-point-theorems-lean4 (harfe, MIT, commit 93a3eed) module chain with our Lean/Mathlib, from source.
S=<PROOF>/LEAN2/ext/fpt-src
L=<PROOF>/LEAN2/ext/lib-fpt
R=<PROOF>/LEAN2/leanrun2.sh
mkdir -p $L/FixedPointTheorems; export LEAN_PATH=$L
for m in cubical_sperner_prep cubical_sperner apply_cubical_sperner convex_homeos brouwer kakutani; do
  $R --root=$S -o $L/FixedPointTheorems/$m.olean $S/FixedPointTheorems/$m.lean > $L/$m.log 2>&1; rc=$?
  echo "$m exit=$rc errors=$(grep -c ': error' $L/$m.log)"
done
$R $S/scripts/AxiomAudit.lean > $L/AxiomAudit.log 2>&1; echo "audit exit=$?"
tr '\n' ' ' < $L/AxiomAudit.log | grep -oE "'[^']+' depends on axioms: \[[^]]*\]" | sed 's/  */ /g'
echo DONE
