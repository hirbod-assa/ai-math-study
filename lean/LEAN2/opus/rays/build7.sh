#!/bin/bash
cd <PROOF>/LEAN2/opus/rays
for M in FanData7 $(ls FanData7L_*.lean | sed 's/.lean//' | sort -V) FanData7S $(ls FanCert7_*.lean | sed 's/.lean//' | sort -V) FanCertAll7; do ./build.sh $M 20 || { echo "$M failed"; break; }; done
echo done
