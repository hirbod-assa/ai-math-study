#!/bin/bash
# Rebuild both glue chains from source (opus/glue, 12 Dec 2026).
# usage: build_all.sh [cortk|ins|all]   (default all)
# Chain 1 (eq:rdu:cortk): sources in opus/glue, oleans in opus/glue/lib, LEAN_PATH=opus/glue/lib only.
# Chain 2 (ins:cor:W):    sources in opus/glue/ins, oleans in opus/glue/ins/lib, LEAN_PATH=opus/glue/ins/lib only.
# Every compile goes through leanrun2.sh (shared 2-slot lock, 7 GB, 20 min). Stops at the first failure.
R=<PROOF>/LEAN2
G=$R/opus/glue
RUN=$R/leanrun2.sh
WHICH=${1:-all}

build() { # build <dir> <module>
  local D=$1 M=$2 start e
  start=$(date +%s)
  LEAN_PATH=$D/lib $RUN --root=$D -o $D/lib/$M.olean $D/$M.lean > $D/lib/$M.out 2>&1
  e=$?
  echo "$M exit=$e t=$(( $(date +%s)-start ))s" | tee -a $D/lib/build.log
  if [ $e -ne 0 ]; then head -40 $D/lib/$M.out; exit $e; fi
}

if [ "$WHICH" = all ] || [ "$WHICH" = cortk ]; then
  echo "== chain 1 (eq:rdu:cortk) $(date)" >> $G/lib/build.log
  for M in EqBase EqAtomless EqTK D437_LemmaS EqUniformLaw EqQuantile eq_rdu_sing_fix EqCheapest \
           eq_rdu_price_full eq_rdu_sing_full eq_rdu_cor eq_rdu_gamma_a eq_rdu_gamma_bc EqEnvelope \
           eq_rdu_gamma_crit eq_rdu_cor_iii eq_rdu_cortk eq_rdu_cortk_shape eq_rdu_tk_shape \
           eq_rdu_cortk_full; do
    build $G $M
  done
fi

if [ "$WHICH" = all ] || [ "$WHICH" = ins ]; then
  echo "== chain 2 (ins:cor:W) $(date)" >> $G/ins/lib/build.log
  for M in ins_thm_T ins_thm_S ins_S_exist ins_S_kkt ins_cor_W ins_cor_W_full; do
    build $G/ins $M
  done
fi
