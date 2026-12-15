#!/bin/bash
# seek3 build: compiles the two read-only source files (unedited, in place) into seek3/lib as modules
# eq_seek_reduce and eq_seek2.  usage: build.sh [eq_seek_reduce|eq_seek2]
L=<PROOF>/LEAN2
D=$L/haiku/seek3
export LEAN_PATH=$L/eq/lib:$D/lib
mkdir -p $D/lib
one() {
  M=$1; R=$2
  start=$(date +%s)
  $L/leanrun2.sh --root=$R -o $D/lib/$M.olean $R/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M (src $R) exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  return $e
}
case "$1" in
  eq_seek_reduce) one eq_seek_reduce $L/haiku/seekR ;;
  eq_seek2) one eq_seek2 $L/haiku/seek2 ;;
  *) one eq_seek_reduce $L/haiku/seekR && one eq_seek2 $L/haiku/seek2 ;;
esac
