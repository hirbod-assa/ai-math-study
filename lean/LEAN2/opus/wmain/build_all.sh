#!/bin/bash
# clean rebuild of rdu:wmain (opus/wmain) from source into opus/wmain/lib, in dependency order;
# stops at the first failure.  Each module is one Lean run via leanrun2.sh (shared slots).
D=<PROOF>/LEAN2/opus/wmain
rm -f $D/lib/*.olean $D/lib/*.ilean
for M in WBase WCore1 WCore2 WSplit1 WSplit2 WSplit3 WSplit4 WSplit5 WSplit6 WTransfer \
         WPL WData WCheck WWalk WFamBase WFamIt WFamII WFamIV WFamH0 \
         WCertIt WCertII WCertH0 WCertIV_0 WCertIV_1 WCertIV_2 WCertIV_3 WCertIV_4 WCertIV_5 \
         WCertIV_6 WCertIV_7 WCertIV_8 WCertIV_9 WCertIV_10 WCertIV_11 WCertIV WMainThm; do
  $D/build.sh $M 40 || { echo "FAILED at $M"; exit 1; }
done
grep -h "depends on axioms" $D/lib/WMainThm.out
