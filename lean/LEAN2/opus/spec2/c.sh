#!/bin/bash
# usage: c.sh Module   -- compile one module of opus/spec2 into lib/ (waits for a shared slot; retries on exit 75)
D=<PROOF>/LEAN2/opus/spec2
M=$1
while true; do
  LEAN_PATH=$D/lib $D/../../leanrun2.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.log 2>&1
  rc=$?
  if [ "$rc" -ne 75 ]; then echo "exit=$rc" >> $D/lib/$M.log; break; fi
done
