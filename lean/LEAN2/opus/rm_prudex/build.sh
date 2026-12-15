#!/bin/bash
cd <PROOF>/LEAN2/opus/rm_prudex
{ cat <<'IMP'
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
IMP
cat base.lean new_part.lean; } > rm_prud_ex_full.lean
