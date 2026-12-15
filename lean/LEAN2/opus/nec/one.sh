#!/bin/bash
# DEV ONLY: compile one module of opus/nec into opus/nec/lib (falls back to opus/layer/lib for the unchanged copies)
D=<PROOF>/LEAN2/../PROOF/LEAN2/opus/nec
export LEAN_PATH=$D/lib:<PROOF>/LEAN2/../PROOF/LEAN2/opus/layer/lib
start=$(date +%s)
<PROOF>/LEAN2/../PROOF/LEAN2/leanrun2.sh --root=$D -o $D/lib/$1.olean $D/$1.lean > $D/lib/$1.out 2>&1
e=$?
echo "$1 exit=$e t=$(( $(date +%s)-start ))s"
head -80 $D/lib/$1.out
