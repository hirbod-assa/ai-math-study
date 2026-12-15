#!/bin/bash
# Rebuild all modules from source in dependency order. Existing outputs are replaced
# by the compiler, and a failure stops the build before any dependent module runs.
#
# Two chains:
#  (1) EqBase .. eq_ups_ev_full: part (a)/(b)/(c)/(d) of Example eq:ups:ev (gamma(w) >= 1/3,
#      the 44 recorded w, the mixed stacking bound, the w_T positive control).
#  (2) CentreEx .. UpsEvLBridge: the eq:ups:L bridge, extending part (a) to gamma(w) >= 1/n for
#      the weight shape (L,1,...,1) (opus/dom's Theorem eq:ups:L, copied unchanged, plus its
#      dependency chain CentreEx/eq_ups_centre_full (opus/stack) and QBase/QConvexW/QTransfer/
#      QParts (opus/Q) needed only to satisfy DomEnvBase's import). UpsEvLBridge needs UpsEvCor
#      (chain (1)), so it is placed after UpsEvList; eq_ups_ev_full itself does not depend on
#      chain (2), so the two can be built in either relative order once UpsEvCor exists.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p lib
: > lib/build.log
for module in EqBase EqAtomless EqUniformLaw AtomlessUniform StackMajor StackBlock StackCore StackJack \
              RedBase RedDesc JnTransfer JnBridge JnCore eq_ups_ev UpsEvCor UpsEvPL \
              UpsEvInstA UpsEvInstB UpsEvInstC UpsEvInstC2 UpsEvInstD UpsEvInstD2 UpsEvInstE UpsEvList \
              CentreEx eq_ups_centre_full QBase QConvexW QTransfer QParts DomEnvBase eq_ups_L \
              eq_ups_L_full UpsEvLBridge eq_ups_ev_full; do
  if ! ./build1.sh "$module" 0; then
    cat "lib/$module.out"
    exit 1
  fi
done
grep -h 'depends on axioms:' lib/eq_ups_ev_full.out lib/UpsEvLBridge.out
