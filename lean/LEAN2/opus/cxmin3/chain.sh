#!/bin/bash
# helper: build the given modules in order, stop at first failure
D=<PROOF>/LEAN2/opus/cxmin3
for M in "$@"; do
  $D/build.sh $M 40 || exit 1
done
