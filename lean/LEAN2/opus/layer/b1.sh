#!/bin/bash
# build one module: b1.sh Module
D=<PROOF>/LEAN2/opus/layer
start=$(date +%s)
LEAN_PATH=$D/lib <PROOF>/LEAN2/leanrun2.sh --root=$D -o $D/lib/$1.olean $D/$1.lean > $D/lib/$1.out 2>&1
e=$?; echo "$1 exit=$e t=$(( $(date +%s)-start ))s"; <PROOF>/LEAN2/opus/layer/errs.sh $1 ${2:-60}
