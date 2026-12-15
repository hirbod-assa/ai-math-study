#!/bin/bash
# usage: mod.sh Name "imports" frag... -- build module wip/olib/Name.olean from src fragments
D=<PROOF>/LEAN2/rdu
R=<PROOF>/LEAN2/leanrun.sh
N=$1; I=$2; shift 2
mkdir -p $D/wip/olib
F=$D/wip/olib/$N.lean
{ echo "import Mathlib"; for i in $I; do echo "import $i"; done; echo; echo 'open Finset'
  for f in "$@"; do sed -e '/^import /d' -e '/^open Finset$/d' $D/src/$f; done; } > $F
out=$(LEAN_PATH=$D/wip/olib $R $F -R $D/wip/olib -o $D/wip/olib/$N.olean 2>&1); rc=$?
echo "$out" | awk '/^\/.*: (error|info)/{p=1} /^\/.*: warning/{p=0} p' | cut -c1-300 | head -40
echo "rc=$rc"
