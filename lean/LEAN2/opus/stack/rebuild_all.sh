#!/bin/bash
# clean rebuild of opus/stack in dependency order
D=<PROOF>/LEAN2/opus/stack
cd $D
rm -f lib/*.olean lib/*.ilean
for M in StackMajor StackBlock StackCore StackJack CentreEx eq_ups_stack_full eq_ups_RA2_full eq_ups_centre_full eq_ups_aw_full; do
  ./build.sh $M 0 > /dev/null
  tail -1 lib/build.log
  grep -h "error" lib/$M.out | head -3
  grep -h "axioms" lib/$M.out
done
