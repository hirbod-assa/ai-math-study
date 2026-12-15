#!/bin/bash
# usage: run.sh file.lean [outname]  -- compile one file with leanrun, LEAN_PATH=haiku/layermain/lib
L=<PROOF>/LEAN2/haiku/layermain
f=$1; out=${2:-$(basename $f .lean)}
LEAN_PATH=$L/lib <PROOF>/LEAN2/leanrun.sh --root=$L "$f" > $L/lib/$out.out 2>&1
rc=$?
echo "exit $rc"; grep -n "error" $L/lib/$out.out | head -40
