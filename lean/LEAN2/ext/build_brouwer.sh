#!/bin/bash
# Build the external Gametheory (math-xmum/Brouwer, MIT) module chain with our Lean/Mathlib, from source.
S=<PROOF>/LEAN2/ext/Brouwer-src
L=<PROOF>/LEAN2/ext/lib
R=<PROOF>/LEAN2/leanrun.sh
mkdir -p $L/Gametheory; export LEAN_PATH=$L
for m in Simplex Scarf PathComponents ScarfPath Brouwer Brouwer_product Nash Primitive AxiomAudit; do
  /usr/bin/time -f "%es %MKB" $R --root=$S -o $L/Gametheory/$m.olean $S/Gametheory/$m.lean > $L/$m.log 2>$L/$m.time; rc=$?
  echo "$m exit=$rc errors=$(grep -c ': error' $L/$m.log) $(tail -1 $L/$m.time)"
done
tr '\n' ' ' < $L/AxiomAudit.log | grep -oE "'[^']+' depends on axioms: \[[^]]*\]" | sed 's/  */ /g'
echo DONE
