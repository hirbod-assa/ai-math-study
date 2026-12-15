#!/bin/bash
# usage: build.sh Module  -- compiles Module.lean to lib/Module.olean (one Lean run, via leanrun2.sh)
# LEAN_PATH = opus/dom/lib only: every module (incl. EqBase) is compiled here from source.
D=<PROOF>/LEAN2/opus/dom
L=<PROOF>/LEAN2
M=$1
export LEAN_PATH=$D/lib
start=$(date +%s)
$L/leanrun2.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
e=$?
echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
head -${2:-80} $D/lib/$M.out
exit $e
