#!/bin/bash
# retry mk.sh while the shared runner reports "no slot" (exit 75)
G=<PROOF>/LEAN2/opus/gauss2
while true; do
  $G/mk.sh "$@"; e=$?
  [ $e -ne 75 ] && exit $e
done
