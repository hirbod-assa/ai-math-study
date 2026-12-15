#!/bin/bash
# Build chain for PROOF/LEAN2/spread (run from anywhere; one Lean process at a time).
set -e
D=<PROOF>/LEAN2/spread
W=<PROOF>/LEAN2/wave5/B
R=<PROOF>/LEAN2/leanrun.sh
mkdir -p $D/lib
LEAN_PATH=$D/lib $R --root=$W -o $D/lib/EqAtomless.olean $W/EqAtomless.lean
LEAN_PATH=$D/lib $R --root=$W -o $D/lib/EqUniformLaw.olean $W/EqUniformLaw.lean
LEAN_PATH=$D/lib $R --root=$D/src -o $D/lib/SpreadAnalytic.olean $D/src/SpreadAnalytic.lean
LEAN_PATH=$D/lib $R --root=$D/src -o $D/lib/SpreadCoupling.olean $D/src/SpreadCoupling.lean
LEAN_PATH=$D/lib $R --root=$D/src -o $D/lib/SpreadCx.olean $D/src/SpreadCx.lean
LEAN_PATH=$D/lib $R $D/dep_spread_thm.lean
