#!/bin/bash
# usage: runlib.sh Name [importing]  -- compile ri2/lib/Name.lean to ri2/lib/Name.olean (LEAN_PATH=ri2/lib)
D=<PROOF>/LEAN2/ri2
export LEAN_PATH=$D/lib
f=$D/lib/$1.lean; o=$D/lib/$1.out; s=$(date +%s)
<PROOF>/LEAN2/leanrun.sh --root=$D/lib -o $D/lib/$1.olean "$f" > "$o" 2>&1; rc=$?
echo "exit=$rc time=$(( $(date +%s)-s ))s" >> "$o"
echo "exit=$rc errors=$(grep -c ': error' $o) time=$(( $(date +%s)-s ))s"
