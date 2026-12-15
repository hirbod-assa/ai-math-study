LP-B1 report: Lean check of the positive results in CREDIT Part B §2.1, "Support-size bounds for WRA in RDU"

All five priority items are Lean-checked in FULL. The one exception is the parenthetical clause of Thm 2.11, noted below. Every file compiles with exit 0. No file contains sorry, admit, native_decide, axiom/opaque or set_option. Every main theorem has `#print axioms` = [propext, Classical.choice, Quot.sound].

Folder: <PROOF>/LEAN/LP-B1/
Check command (run per file): `cd <lake-project> && lake env lean <PROOF>/LEAN/LP-B1/<file>`. Exit status 0 for all 7 files (logs/*.out, logs/SUMMARY.out; check.sh reruns everything in about 1 minute).

**How the files are built.** Each result file is standalone. It starts with the BRIEF header docstring and contains a verbatim copy of the shared definitions file. The files are generated from src/*.lean fragments by assemble.py. LPB1_All.lean holds everything in one file.

**Definitions file: LPB1_Defs.lean**
- Core objects:
  - `Lottery`: finite support, masses > 0, total mass 1; `InI a b` says all values lie in [a,b].
  - Levels `S t = P(X≥t)` and `Sgt t = P(X>t)`.
  - `V u h X = Σ_x [h(P(X≥x)) − h(P(X>x))] u(x)`, `gap`, `IsUtility`, `IsWeighting`, `WRA`, `kWRA`, and `map` (the law of f(X)).
- Fidelity bridge to CREDIT's indexed formulas (partB l.17):
  - `V_eq_credit`: for any strictly increasing enumeration x_1<…<x_n of the values, V = Σ_i [h(S_i)−h(S_{i+1})]u(x_i), E X = Σ p_i x_i, and the number of values is n.
  - `exists_enum`, `ofCredit`, `V_ofCredit`: every lottery has such an enumeration, and CREDIT data define a lottery.
  - So "for every lottery" quantifies over the same objects as in CREDIT.
- Toolkit, all proved: `V_map` (V of a monotone image, the note's Lemma lem:ties), layer form `V_layer`, `V_mono_h`, `gap_affine`, tail telescoping.

**Per item**

1. **Lemma 2.10 (cut), FULL.** File LPB1_Lem2_10_Cut.lean; theorems `cut_lemma` (the CREDIT identity) and `cut_lemma_gap` (the note's gap identity). Only h(0)=0 and h(1)=1 are used; u is arbitrary and c is any real.

2. **Lemma 2.8, parts (i) and (ii), FULL.** File LPB1_Lem2_08_MergeSplit.lean.
   - `merge_lemma` (i): mean kept, gap does not drop, the support is described exactly, and the merged value lies strictly between xi and xj.
   - `split_lemma` (ii): uses HasDerivAt u d x with d > 0. The result lies in I, has the same mean, one more value, and a strictly larger gap.

3. **Thm 2.7, FULL.** File LPB1_Thm2_07_ConvexRegions.lean.
   - Theorems: `thmA_a` (main statement, plus the note's extra: values outside O are old values or breakpoints), `thmA_b` (the note's part b), and `thmA_WRA_iff` (the "Consequently" iff).
   - Core lemmas `coreA`, `coreB`, `pair_move` work for any family of convex regions.
   - Proof difference: the note's polytope-vertex argument is replaced by an equivalent pairwise convex move, with strong induction on the number of values in O.
   - The shape hypothesis "convex or concave on each region" is stated as in CREDIT but is not needed by the proof. u can be any function.

4. **Thm 2.9, FULL.** File LPB1_Thm2_09_ThreeOutcomes.lean.
   - Theorems: `thmB` (support reduction with groups G1, G2, G3), `thmB_3WRA` (3-WRA implies WRA), and `thmB_S` / `thmB_RS` (the S-shaped and reverse-S special cases).
   - Star shape at 0 and at 1 are stated literally as MonotoneOn on (0,1] and [0,1), each assumed only under its condition.

5. **Thm 2.11 (smoothing), FULL except the parenthetical.** File LPB1_Thm2_11_Smoothing.lean.
   - Theorems: `smoothing` (exact CREDIT hypotheses) and `smoothing_general`. Main lemmas: `ramp_kWRA` (note Lemma S1) and `hc_WRA` (note Lemma S3).
   - The conclusion is ContinuousOn and StrictMonoOn on [0,1], plus IsWeighting, k-WRA and not WRA.
   - NOT covered: "piecewise linear if h is a step function".
   - Proof difference: note Lemma S2 (ramps after the jumps) is replaced by a moving average.
   - The status line says "k-WRA of h' for k≥3 only sampled". k-WRA is now Lean-checked for the h' built here, which is not the note's min-ramp h'.

**Bonus (k-WRA halves of Thms 2.1–2.3): NOT DONE.** They rest on Lemma 2.4, which is "claimed, unrefereed" in partB and the triage, so it is outside the brief.

**Disagreements with CREDIT.** None found; no statement or proof turned out wrong. Several hypotheses turned out to be unnecessary, so the Lean versions are stronger:
- Thm 2.11 does not need h to be right-continuous or to have finitely many discontinuities. Any weighting that is constant on [τ,1) works.
- Thm 2.7 needs no condition on u and does not use the convex-or-concave shape hypothesis.
- Lemma 2.10 holds for any u and any c.
- Lemma 2.8(ii) needs neither u nor h to be monotone.

The write-up might mention these.

**Suggested next steps**
1. Prove that h' is piecewise linear for a step h, or formalise the note's min-ramp construction, to close the remaining clause of Thm 2.11.
2. Once Lemma 2.4 is refereed, formalise it on these definitions (`V_map` and the layer form are ready). The k-WRA halves of 2.1–2.3 would then reduce to finite enumerations.
3. Cor 2.12 becomes checkable by combining `smoothing` with the instance files, after checking bi-Lipschitz and constancy on [t_{J−1},1) for each instance.
4. Lemma 2.5 is a short algebraic identity, but it is unrefereed.
