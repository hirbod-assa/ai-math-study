#!/bin/bash
# Fresh rebuild of opus/dom from source, in dependency order (LEAN_PATH = opus/dom/lib only).
D=<PROOF>/LEAN2/opus/dom
cd $D || exit 2
rm -f lib/*.olean lib/*.ilean
MODS="EqBase EqAtomless StackMajor StackBlock StackCore StackJack CentreEx eq_ups_centre_full \
QBase QConvexW QTransfer QParts QCX eq_ups_dom eq_ups_L eq_ups_env \
DomEnvBase eq_ups_dom_full eq_ups_L_full eq_ups_env_full"
for M in ${1:-$MODS}; do
  ./build.sh $M 0 || { echo "FAILED $M"; exit 1; }
  grep -q "error" lib/$M.out && { echo "ERRORS in $M"; exit 1; }
done
for M in eq_ups_dom_full eq_ups_L_full eq_ups_env_full; do echo "== $M"; grep -A3 "axioms" lib/$M.out; done
