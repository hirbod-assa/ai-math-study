#!/bin/bash
# opus/cert2: full rebuild in dependency order (through leanrun2.sh shared slots).
# Does NOT touch opus/rays; only compiles modules local to opus/cert2, which import
# opus/rays modules (already built, on LEAN_PATH) read-only.
D=<PROOF>/LEAN2/opus/cert2
cd $D
rm -f lib/*.olean lib/*.ilean
MODS="FanDistinct6_0 FanDistinct6"
MODS="$MODS $(ls FanDistinct7_*.lean | sed 's/.lean//' | sort -V | tr '\n' ' ') FanDistinct7"
MODS="$MODS AmbCert2Main"
for M in $MODS; do
  s0=$(date +%s); ./build.sh $M 0 > /dev/null; e=$?
  echo "$M exit=$e errors=$(grep -c ' error' lib/$M.out) t=$(( $(date +%s)-s0 ))s"
  [ $e -eq 0 ] || { grep -n "error" lib/$M.out | head -40; exit 1; }
done
echo "--- axioms (AmbCert2Main) ---"
grep "axioms" lib/AmbCert2Main.out
echo "--- forbidden tokens in sources ---"
grep -nE "\bsorry\b|\badmit\b|native_decide|^\s*axiom |\bopaque\b|\bunsafe\b|implemented_by|ofReduceBool" *.lean || echo none
echo build_all exit=0
