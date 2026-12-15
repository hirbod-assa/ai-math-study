#!/bin/bash
# build wip/dev.lean from fragments given as arguments
D=<PROOF>/LEAN2/rdu
(echo 'import Mathlib'; echo; echo 'open Finset'; sed '1,/^open Finset/d' $D/src/00_Defs.lean; for f in "$@"; do cat $D/src/$f; done) > $D/wip/dev.lean
