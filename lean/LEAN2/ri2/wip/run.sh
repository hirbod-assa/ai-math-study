#!/bin/bash
# usage: run.sh /abs/file.lean  -> writes file.out with exit code and timing
f=$1; o=${f%.lean}.out
s=$(date +%s)
<PROOF>/LEAN2/leanrun.sh "$f" > "$o" 2>&1; rc=$?
echo "exit=$rc time=$(( $(date +%s)-s ))s" >> "$o"
echo "exit=$rc errors=$(grep -c ': error' $o) time=$(( $(date +%s)-s ))s"
