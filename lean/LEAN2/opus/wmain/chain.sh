#!/bin/bash
# build modules in order, stop at first failure
D=<PROOF>/LEAN2/opus/wmain
for M in "$@"; do
  $D/build.sh $M 60 || { echo "CHAIN STOP at $M"; exit 1; }
done
echo CHAIN OK
