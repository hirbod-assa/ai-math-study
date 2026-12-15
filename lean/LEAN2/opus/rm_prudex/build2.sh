#!/bin/bash
cd <PROOF>/LEAN2/opus/rm_prudex
{ cat <<'IMP'
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
IMP
cat rm_prud_ex_full.lean new_part2.lean; } > rm_prud_ex_full2.lean
