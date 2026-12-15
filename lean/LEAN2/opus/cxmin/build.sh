#!/bin/bash
# opus/cxmin build: one module per call, in dependency order:
#   CxLink CxAttain CxMinI CxMinII CxMinIII CxSpace CxMinMain
# Prerequisite (not rebuilt here): haiku/cxrest/lib oleans EqAtomless EqUniformLaw
#   AtomlessUniform W1Comonotone CdfTransform CxRestQuant CxRestGlue CxRestGap
#   (built by haiku/cxrest/build.sh).  CxAttain.lean is a verbatim copy of
#   haiku/cxattain/dep_cxmin_attain.lean.  usage: ./build.sh Module [lines-of-output]
L=<PROOF>/LEAN2
D=$L/opus/cxmin
export LEAN_PATH=$D/lib:$L/haiku/cxrest/lib
M=$1
start=$(date +%s)
$L/leanrun2.sh --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
e=$?
echo "$M exit=$e t=$(( $(date +%s)-start ))s $(date)" | tee -a $D/lib/build.log
head -${2:-60} $D/lib/$M.out
exit $e
