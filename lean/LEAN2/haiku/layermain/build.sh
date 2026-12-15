#!/bin/bash
# usage: build.sh Module  -- compile haiku/layermain/Module.lean into lib/Module.olean (LEAN_PATH=lib)
L=<PROOF>/LEAN2/haiku/layermain
m=$1
LEAN_PATH=$L/lib <PROOF>/LEAN2/leanrun.sh --root=$L -o $L/lib/$m.olean $L/$m.lean > $L/lib/$m.out 2>&1
rc=$?; echo "build $m exit $rc"; grep -n "error" $L/lib/$m.out | head -20
