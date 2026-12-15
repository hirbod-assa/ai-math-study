#!/bin/bash
# opus/rays: full rebuild in dependency order (through leanrun2.sh shared slots)
D=<PROOF>/LEAN2/opus/rays
cd $D
rm -f lib/*.olean lib/*.ilean
MODS="FanDefs FanBridge FanCheck FanList FanDecomp AmbSuff FanPT FanCert FanCertBase"
for n in 1 2 3 4 5; do
  MODS="$MODS FanData$n $(ls FanTree${n}_*.lean | sed 's/.lean//' | sort -V | tr '\n' ' ') FanRays$n"
done
MODS="$MODS FanEnum"
for n in 3 4 5; do MODS="$MODS $(ls FanCert${n}_*.lean | sed 's/.lean//' | sort -V | tr '\n' ' ') FanCertAll$n"; done
MODS="$MODS FanCertMain FanData6 $(ls FanCert6_*.lean | sed 's/.lean//' | sort -V | tr '\n' ' ') FanCertAll6"
MODS="$MODS FanData7 $(ls FanData7L_*.lean | sed 's/.lean//' | sort -V | tr '\n' ' ') FanData7S $(ls FanCert7_*.lean | sed 's/.lean//' | sort -V | tr '\n' ' ') FanCertAll7"
MODS="$MODS FanDropBase FanDrop3 FanDrop4 FanDrop5 FanDrop6 FanRandBase"
for n in 3 4 5; do MODS="$MODS $(ls FanRand${n}_*.lean | sed 's/.lean//' | sort -V | tr '\n' ' ') FanRandAll$n"; done
MODS="$MODS FanMain"
for M in $MODS; do
  s0=$(date +%s); ./build.sh $M 0 > /dev/null; e=$?
  echo "$M exit=$e errors=$(grep -c ' error' lib/$M.out) t=$(( $(date +%s)-s0 ))s"
  [ $e -eq 0 ] || { grep -n "error" lib/$M.out | head; exit 1; }
done
echo "--- axioms (FanMain) ---"
grep "axioms" lib/FanMain.out
echo "--- forbidden tokens in sources ---"
grep -nE "\bsorry\b|\badmit\b|native_decide|^\s*axiom |\bopaque\b|\bunsafe\b|implemented_by|ofReduceBool" Fan*.lean AmbSuff.lean || echo none
