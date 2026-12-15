#!/bin/bash
# usage: run.sh base            -- compile EqBase.lean to lib/EqBase.olean
#        run.sh <file.lean>     -- compile one claim file against lib/ (via leanrun.sh, 7 GB cap)
E=<PROOF>/LEAN2/eq
R=<PROOF>/LEAN2/leanrun.sh
export LEAN_PATH=$E/lib
if [ "$1" = tk ]; then
  exec $R --root=$E -o $E/lib/EqTK.olean $E/EqTK.lean
fi
if [ "$1" = base ]; then
  exec $R --root=$E -o $E/lib/EqBase.olean $E/EqBase.lean
else
  f=$1; case $f in /*) ;; *) f=$E/$f;; esac
  exec $R $f
fi
