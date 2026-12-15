#!/bin/bash
# Sequentially build the n=7 distinctness parts + combination + final summary.
# (Run only after FanDistinct6 has finished, to respect "never run Lean in parallel".)
D=<PROOF>/LEAN2/opus/cert2
cd $D
MODS="FanDistinct7_0 FanDistinct7_1 FanDistinct7_2 FanDistinct7_3 FanDistinct7_4 FanDistinct7_5 FanDistinct7 AmbCert2Main"
for M in $MODS; do
  s0=$(date +%s); ./build.sh $M 0 > /dev/null; e=$?
  echo "$M exit=$e errors=$(grep -c ' error' lib/$M.out) t=$(( $(date +%s)-s0 ))s"
  if [ $e -ne 0 ]; then
    grep -n "error" lib/$M.out | head -60
    echo "BUILD_N7_FAILED at $M"
    exit 1
  fi
done
echo "BUILD_N7_OK"
