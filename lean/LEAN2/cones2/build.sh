#!/bin/bash
# Build chain for amb:thm:cones (ii).  One Lean process at a time, via leanrun.sh (7 GB cap).
# Dependencies (read-only sources, compiled unchanged into cones2/lib):
#   amb/amb_thm_band.lean        -> lib/amb_thm_band.olean      (import Mathlib)
#   amb/amb_thm_cones.lean       -> lib/amb_thm_cones.olean     (import amb_thm_band)
#   codex2/C/amb_cones_rank.lean -> lib/amb_cones_rank.olean    (import amb_thm_cones)
#   amb/amb_thm_dim2.lean        -> lib/amb_thm_dim2.olean      (import amb_thm_band)
# then the new files of this folder.
set -e
J=<PROOF>/LEAN2
L=$J/cones2/lib
mkdir -p $L
run() { echo "== $*"; LEAN_PATH=$L $J/leanrun.sh "$@"; echo "exit $?"; }
if [ "$1" != "skipdeps" ]; then
run --root=$J/amb      -o $L/amb_thm_band.olean   $J/amb/amb_thm_band.lean
run --root=$J/amb      -o $L/amb_thm_cones.olean  $J/amb/amb_thm_cones.lean
run --root=$J/codex2/C -o $L/amb_cones_rank.olean $J/codex2/C/amb_cones_rank.lean
run --root=$J/amb      -o $L/amb_thm_dim2.olean   $J/amb/amb_thm_dim2.lean
fi
run --root=$J/cones2   -o $L/AmbCEU.olean         $J/cones2/AmbCEU.lean
run $J/cones2/amb_thm_cones_ii.lean
