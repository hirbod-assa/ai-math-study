#!/bin/bash
D=<PROOF>/LEAN2
H=$D/opus/insS7
export LEAN_PATH=$D/haiku/insT0/lib:$D/opus/insS/lib:$D/opus/insS6/lib:$H/lib
$D/leanrun2.sh --root=$H -o $H/lib/$1.olean $H/$1.lean > $H/build_$1.log 2>&1; echo "$1 exit $?"
