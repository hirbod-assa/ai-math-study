#!/bin/bash
# Build chain for eq:layer:cex (ii).  One Lean run at a time, via leanrun.sh.
# usage: build.sh            -- builds everything in order
D=<PROOF>/LEAN2/layercex
R=<PROOF>/LEAN2/leanrun.sh
C=<PROOF>/LEAN2/codex2/A
export LEAN_PATH=$D/lib
step() { # src_root module
  start=$(date +%s)
  $R --root=$1 -o $D/lib/$2.olean $1/$2.lean > $D/lib/$2.out 2>&1
  e=$?
  echo "$2 exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  [ $e -eq 0 ] || { cat $D/lib/$2.out | head -80; exit $e; }
}
step $C EqBase                 # shared rho / surv / IsAlloc (codex2/A, unchanged)
step $D LayerCexII             # part (ii): general theorem, every n >= 2
step $D LayerCexCos            # part (ii): the cosine example
