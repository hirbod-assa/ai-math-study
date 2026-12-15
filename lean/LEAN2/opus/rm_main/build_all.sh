#!/bin/bash
# rm_main: full rebuild in dependency order (through leanrun2.sh shared slots)
D=<PROOF>/LEAN2/opus/rm_main
cd $D
rm -f lib/*.olean lib/*.ilean
for M in RmPrudExFull2 RmMainBasic RmMainSep RmMainOnlyIf RmMainHconv RmMainDisc RmMainGrid \
         RmMainStepA RmMainStepB RmMainPath RmMainReg RmMainIf RmMainThm; do
  ./build.sh $M 0 > /dev/null; e=$?
  echo "$M exit=$e errors=$(grep -c ' error' lib/$M.out)"
  [ $e -eq 0 ] || { grep -n "error" lib/$M.out | head; exit 1; }
done
echo "--- axioms of RmMainThm ---"
grep "axioms" lib/RmMainThm.out
echo "--- forbidden tokens in sources ---"
grep -nE "\bsorry\b|\badmit\b|native_decide|^\s*axiom |\bopaque\b|\bunsafe\b|implemented_by|ofReduceBool" RmMain*.lean RmPrudExFull2.lean || echo none
