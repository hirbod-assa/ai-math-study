#!/bin/bash
# Rebuild the whole eq:layer:main chain from source into opus/layer/lib.
# usage: build_all.sh [first_module]   (optional: start at that module, earlier oleans reused)
D=<PROOF>/LEAN2/opus/layer
R=<PROOF>/LEAN2/leanrun2.sh
export LEAN_PATH=$D/lib
MODS="EqBase EqAtomless LayerRoundA LayerRoundB LayerLimit LayerShape LayerPeel LayerLower LayerChain LayerSelect LayerUpper eq_layer_main_full"
started=0; [ -z "$1" ] && started=1
for m in $MODS; do
  [ "$m" = "$1" ] && started=1
  [ $started -eq 1 ] || continue
  start=$(date +%s)
  $R --root=$D -o $D/lib/$m.olean $D/$m.lean > $D/lib/$m.out 2>&1
  e=$?
  echo "$m exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  [ $e -eq 0 ] || { head -60 $D/lib/$m.out; exit $e; }
done
