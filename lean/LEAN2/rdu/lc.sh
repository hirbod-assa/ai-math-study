#!/bin/bash
# usage: lc.sh file.lean [lines] -- compile one file through the capped runner; errors and rc only
R=<PROOF>/LEAN2/leanrun.sh
D=<PROOF>/LEAN2/rdu
out=$(LEAN_PATH=$D/wip/olib $R "$1" 2>&1); rc=$?
echo "$out" | awk '/^\/.*: (error|info)/{p=1} /^\/.*: warning/{p=0} /depends on axioms|^rc/{p=1} p' | head -${2:-60}
echo "rc=$rc"
