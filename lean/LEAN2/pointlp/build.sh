#!/bin/bash
# Builds the module chain for dep_point_lp_iff.lean into pointlp/lib (one Lean run at a time).
D=<PROOF>/LEAN2
L=$D/pointlp/lib
R=$D/leanrun.sh
mkdir -p $L; export LEAN_PATH=$L
$R --root=$D/codex2/B -o $L/dep_point_lp.olean $D/codex2/B/dep_point_lp.lean > $L/dep_point_lp.out 2>&1; echo "dep_point_lp exit=$?"
$R --root=$D/pointlp -o $L/dep_point_lp_exist.olean $D/pointlp/dep_point_lp_exist.lean > $L/dep_point_lp_exist.out 2>&1; echo "dep_point_lp_exist exit=$?"
$R $D/pointlp/dep_point_lp_iff.lean > $L/dep_point_lp_iff.out 2>&1; echo "dep_point_lp_iff exit=$?"
grep -h "depends on axioms\|error" $L/*.out
