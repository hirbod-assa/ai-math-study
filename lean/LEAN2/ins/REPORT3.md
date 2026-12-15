INS wave 3 report. 2 claims upgraded to FULL (C2, B), 1 to SPECIALISED (T, part (ii) core), 9 still NOT-DONE. All files are in <PROOF>/LEAN2/ins/ and each compiled with exit 0 via leanrun.sh. grep finds no sorry, admit, native_decide, axiom or opaque in the three new files. `#print axioms` on the main theorems gives only [propext, Classical.choice, Quot.sound]. The files use `import Mathlib`, not narrow imports. I did not re-run the older files. progress.txt has one new line per claim.

FINDINGS
- No statement was refuted and no new missing hypothesis turned up.
- Mathlib in <lake-project> now has `AbsolutelyContinuousOnInterval`, with the fundamental theorem of calculus and integration by parts for absolutely continuous functions. The wave-2 note that this infrastructure was missing is out of date.
- The Fubini step on N(z) is not needed. N is itself absolutely continuous, and integration by parts gives ∫φ(H−G) = ∫N(H'−G') directly.
- In ins:prop:B the competitor H only needs H' ≥ 0. The bound H' ≤ m is used only to keep wealth positive.

PER CLAIM
1. **ins:thm:C2: PARTIAL → FULL.** File: insthmC2b.lean. It copies insthmC2.lean and adds the new material at the end.
   - (e): `part_e`. "Nonincreasing" is read as s_i ≤ s_j → h_j ≤ h_i for h = f/g and h = r/g. The set {t: Π(t) > 0} is assumed nonempty and θ1 > θmin.
   - Example (2): `ex2_unique` and `ex2_inefficient`. The unique SPNE is (10/13, 10/13). Its social cost is 32/9, and the minimum over all splits is 191/54 < 32/9, so every SPNE is inefficient.
   - Split-cede in example (1): `ex1_cede_none` shows there is no SPNE. With the existing `ex1_unique`, `tie_rule_matters` shows an SPNE exists under split-retain and none under split-cede.
   - Differences from the document: only the split-retain and split-cede responses are formalised. The referee's remark that these are the unique SPNE "under any insurer response" is not formalised. Part (d) is witnessed by example (1) only.

2. **ins:prop:B: NOT-DONE → FULL.** File: inspropB.lean, in namespace InsB.
   - Theorems: `propB_optimal`, `propB_unique`, `propB_shape`. Supporting results: `suff`, `ibp`, `T_le_L`, `Fam.N_le`, `Fam.NG`, `Fam.Gs_adm`.
   - The sufficiency of the sign rule is proved for absolutely continuous G with 0 ≤ G'. The sign rule for the explicit G* is proved in full: N ≤ 0 everywhere and N = 0 on [s0,a]. The tangent-point inequality uses the mean value theorem on [a,b] and convexity of T on [b,1].
   - `propB_optimal`: G* maximises U over all admissible H with ∫H ≥ ∫G*.
   - `propB_unique`: any admissible H with that budget and value at least U(G*) equals G*.
   - `propB_shape`: if (H) is strict on a set of positive measure, G* is not of the form G' = m·1_{(z1,z2)}, which is the G-form of a deductible or threefold contract.
   - Differences from the document:
     - The statement is at the level of problem (eqP). The reduction from contracts I and the premium constraint to (eqP) is not formalised. Condition (eq4) enters as the hypothesis M < w.
     - The arc Ĝ is any absolutely continuous function with u'(w−Ĝ)T' = u'(w)T'(s0) and Ĝ(s0) = 0, which determines it uniquely. The document builds it from (u')⁻¹. Absolute continuity of Ĝ, wealth positivity on the arc and (H) are hypotheses. Monotonicity Ĝ' ≥ 0 is proved, not assumed.
     - The tangent point a is a hypothesis, with T'(a)(1−a) = 1−T(a) and a < b.
     - u is given by u', which is positive, strictly decreasing and continuous on (0,∞), with u' the derivative of u. Strict concavity is not assumed separately.

3. **ins:thm:T: NOT-DONE → SPECIALISED (part (ii) core only).** File: insthmT.lean. It contains all of inspropB.lean plus `T_ii_core`.
   - For exponential utility, if A_T ≤ α·m on (s0,a), the arc is α⁻¹ln(T'(s0)/T'(z)), independent of w. G* is then the unique optimum for the budget Δ(s0) = α⁻¹[∫_{s0}^a ln(T'(s0)/T'(z)) dz + (1−a) ln(T'(s0)/T'(a))]. That formula is proved.
   - Not done: part (i); the bijection s0 → Δ(s0) (IVT), so that every Δ in (0,Δ(c)] is reached; the c = 0 limit; the closed-form optimal value; the numerical α_a = 1.7032849… .

LEFT, WITH REASONS (all NOT-DONE)
- **ins:thm:S and ins:cor:W.** Theorem S needs a long case analysis (Steps 1–6 of the proof), taking existence of the optimum and the multiplier as hypotheses. Only the sufficiency half is now available (the Prop B machinery). Corollary W is proved from S, and T(i) from W.
- **ins:thm:no, ins:ex:AB, ins:thm:K, ins:prop:D.** Prop B and the exponential-utility core are now available to instantiate. What is missing is certified analysis and numerics:
  - T_{4/5} and T_{1/2}: the sign change of T'', the tangent point as a root, and (H) as an interval inequality;
  - the quantiles of the truncated-exponential and piecewise-linear losses;
  - for prop:D, a two-equation root.
- **ins:prop:A3, ins:prop:B56, ins:ex:A6.** Not started (finite-support convex subdifferential, Hoeffding plus Kakutani, and a Choquet-core argument with a logarithmic f respectively).
