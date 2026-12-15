/-
dep:spread:thm (APPROACH/claims/dep.tex, l. 102; proof APPROACH/proofs/dep.tex, §depP:spread).

(a) Statement in words. X_1, X_2 have the same law with quantile function Q and finite
mean. Sp^VaR_q = sup VaR_q(X_1+X_2) − inf VaR_q(X_1+X_2) and
Sp^ES_q = 2 ES_q(X_1) − inf ES_q(X_1+X_2), sup/inf over all couplings. "If the law has a
non-increasing density on its support, then Sp^VaR_q ≥ C(q)·Sp^ES_q with
C(q) = (1+√(1−q+q²))/(2q), and C(q) is sharp for every q ∈ (0,1). Since C(q) < 1/q, the
bound 1/q fails at every level; qC(q) ≥ 0.933. Example: q = 0.2, Q(u) = εu + (u−0.05)_+
gives q·Sp^VaR_q − Sp^ES_q = −0.006875."

(b) Lean definitions against the document (details in src/SpreadCoupling.lean and
src/SpreadAnalytic.lean).
  * `VaR q ν = sInf {x | q ≤ ν(−∞,x]}`  = document's VaR_q (l. 15).
  * `ES q ν = 1/(1−q) ∫_q^1 VaR v ν dv`   = document's ES_q (l. 15).
  * `Couplings μ` = probability measures on ℝ² with both marginals μ; `sumLaw π` = law
    of X_1+X_2.
  * `SpVaR q μ`, `SpES q μ` = the document's two spreads (l. 98), with `sSup`/`sInf`.
  * `lawQ Q` = law of Q(U), U uniform on (0,1): the law with quantile function Q.
  * `HypD Q` = Q convex and non-decreasing on [0,1), integrable on (0,1). This is the
    proof's assumption (D) ("equivalently, Q convex and strictly increasing on [0,1)"),
    the document's own reformulation of "non-increasing density on its support", with
    "strictly increasing" weakened to "non-decreasing" (so the bound is proved for a
    LARGER class), plus finite mean (part of the document's definitions).
  * `Cq q` = C(q); `hinge ε k u = εu + max(u − k, 0)`; `kstar q = 1 − √(1−q+q²)`.
  * `counterCoupling Q` = law of (Q(U), Q(1−U)) (the counter-monotonic coupling).

(c) Differences / status. FULL: no hypothesis beyond the class `HypD`.
  * The document's "External result (classical)" (counter-monotonic coupling minimises
    ES_q of the sum) is PROVED here as `counter_ES_min` (src/SpreadCx.lean) for this
    setting, by a different route: quantile representation of the law of the sum
    (wave5/B `EqUniformLaw.quantile_map`), the Rockafellar–Uryasev identity at
    t₀ = VaR_q, and an explicit dual potential psi(x) = (x−β)_+ − (α−x)_+ giving
    E(X_1+X_2−t)_+ ≥ 2E psi(X) for every coupling. It is not the general convex-order
    theorem, only what the claim needs (two copies of one law, Q convex non-decreasing).
  * `VaR_sum_intervalIntegrable`: for every coupling the ES integrand is integrable, so
    every ES value is a genuine finite integral (no Lean junk value).
  * Closed forms of Lemma L1 (sup VaR, inf VaR, ES_q(X_1), inf ES) are all proved over
    genuine couplings (`dep_spread_closed_forms`).
  * The analytic step does not use the document's Choquet/hinge mixture
    (Lemma L2 / mixture (depP:spread:mix)); it uses chord and secant bounds that reduce
    to the same one-variable inequality (Lemma L3), with the same minimiser k*.
  * The law is specified through its quantile function (as in the document's proof);
    the density hypothesis is taken in the document's own quantile form (D), with
    "strictly increasing" weakened to "non-decreasing" (larger class). The equivalence
    "non-increasing density ⇔ convex quantile" itself is not formalised.
  * Sharpness witnesses are the document's Q_ε(u) = εu + (u − k*)_+; "sharp" is stated as:
    for every C' > C(q) some Q_ε in the class has Sp^VaR < C'·Sp^ES.
-/
import SpreadCx

open Set MeasureTheory

namespace Spread

lemma HypD.closed {Q : ℝ → ℝ} (h : HypD Q) {q : ℝ} (hq1 : q < 1) :
    ConvexOn ℝ (Icc 0 ((1 + q) / 2)) Q ∧ MonotoneOn Q (Icc 0 ((1 + q) / 2)) := by
  have hs : Icc (0:ℝ) ((1 + q) / 2) ⊆ Ico 0 1 := Icc_subset_Ico_right (by linarith)
  exact ⟨h.conv.subset hs (convex_Icc _ _), h.mono.mono hs⟩

lemma hypD_hinge {ε : ℝ} (hε : 0 < ε) (k : ℝ) : HypD (hinge ε k) :=
  ⟨(hinge_convex ε k).subset (subset_univ _) (convex_Ico 0 1),
    (hinge_strictMono hε k).monotone.monotoneOn _,
    (hinge_continuous ε k).integrableOn_Icc.mono_set Ioo_subset_Icc_self⟩

/-- **The bound** `Sp^VaR_q ≥ C(q)·Sp^ES_q` (unconditional). -/
theorem dep_spread_bound {Q : ℝ → ℝ} (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Cq q * SpES q (lawQ Q) ≤ SpVaR q (lawQ Q) := by
  rw [SpVaR_eq h hq0 hq1]
  obtain ⟨hc, hm⟩ := h.closed hq1
  calc Cq q * SpES q (lawQ Q) ≤ Cq q * spESf Q q :=
        mul_le_mul_of_nonneg_left
          (SpES_le_spESf h hq0 hq1 fun π hπ => counter_ES_min h hq0 hq1 hπ) (Cq_pos hq0 hq1).le
    _ ≤ spVaRf Q q := spread_closed_form_bound hq0 hq1 hc hm

/-- The two closed forms of Lemma L1, over all couplings. -/
theorem dep_spread_closed_forms {Q : ℝ → ℝ} (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    SpVaR q (lawQ Q) = 2 * Q ((1 + q) / 2) - Q q - Q 0 ∧
      SpES q (lawQ Q) = 2 / (1 - q) * ∫ v in (0:ℝ)..((1 - q) / 2), (Q (q + v) - Q v) :=
  ⟨SpVaR_eq h hq0 hq1, le_antisymm
    (SpES_le_spESf h hq0 hq1 fun π hπ => counter_ES_min h hq0 hq1 hπ) (spESf_le_SpES h hq0 hq1)⟩

/-- The classical external result of the document's proof, now a theorem here. -/
theorem dep_spread_counter_min {Q : ℝ → ℝ} (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ π ∈ Couplings (lawQ Q), ES q (sumLaw (counterCoupling Q)) ≤ ES q (sumLaw π) :=
  fun _ hπ => counter_ES_min h hq0 hq1 hπ

/-- **Sharpness** (unconditional): for every `C' > C(q)` a law of the class (the document's
`Q_ε(u) = εu + (u − k*)_+`) has `Sp^VaR_q < C'·Sp^ES_q`. -/
theorem dep_spread_sharp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {C' : ℝ} (hC' : Cq q < C') :
    ∃ ε > 0, HypD (hinge ε (kstar q)) ∧
      SpVaR q (lawQ (hinge ε (kstar q))) < C' * SpES q (lawQ (hinge ε (kstar q))) := by
  obtain ⟨ε, hε, hlt⟩ := spread_sharp_closed hq0 hq1 hC'
  have hD := hypD_hinge hε (kstar q)
  refine ⟨ε, hε, hD, ?_⟩
  rw [SpVaR_eq hD hq0 hq1]
  have hC'0 : 0 ≤ C' := by linarith [Cq_pos hq0 hq1]
  calc spVaRf (hinge ε (kstar q)) q < C' * spESf (hinge ε (kstar q)) q := hlt
    _ ≤ C' * SpES q (lawQ (hinge ε (kstar q))) :=
      mul_le_mul_of_nonneg_left (spESf_le_SpES hD hq0 hq1) hC'0

/-- The constant: `C(q) < 1/q` and `q·C(q) ≥ 0.933`. -/
theorem dep_spread_coefficient {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Cq q < 1 / q ∧ (933 : ℝ) / 1000 ≤ q * Cq q :=
  coefficient_facts hq0 hq1

/-- **The bound `1/q` fails at every level** (unconditional). -/
theorem dep_spread_one_over_q_fails {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ Q : ℝ → ℝ, HypD Q ∧ q * SpVaR q (lawQ Q) - SpES q (lawQ Q) < 0 := by
  obtain ⟨ε, -, hD, hlt⟩ := dep_spread_sharp hq0 hq1 (coefficient_facts hq0 hq1).1
  refine ⟨_, hD, ?_⟩
  have := mul_lt_mul_of_pos_left hlt hq0
  rw [← mul_assoc, mul_one_div_cancel hq0.ne', one_mul] at this
  linarith

/-- The example, unconditional half: `q = 0.2`, `Q(u) = εu + (u − 0.05)_+`, `ε > 0`:
`Sp^VaR = 0.95 + ε`, `Sp^ES ≥ 0.196875 + 0.2ε`, so `q·Sp^VaR − Sp^ES ≤ −0.006875`. -/
theorem dep_spread_example_le {ε : ℝ} (hε : 0 < ε) :
    HypD (hinge ε (1 / 20)) ∧
      SpVaR (1 / 5) (lawQ (hinge ε (1 / 20))) = 19 / 20 + ε ∧
      315 / 1600 + ε / 5 ≤ SpES (1 / 5) (lawQ (hinge ε (1 / 20))) ∧
      (1 / 5) * SpVaR (1 / 5) (lawQ (hinge ε (1 / 20))) - SpES (1 / 5) (lawQ (hinge ε (1 / 20)))
        ≤ -(6875 : ℝ) / 1000000 := by
  have hD := hypD_hinge hε (1 / 20)
  obtain ⟨hV, hE, -⟩ := example_value ε
  have h1 := SpVaR_eq hD (q := 1 / 5) (by norm_num) (by norm_num)
  have h2 := spESf_le_SpES hD (q := 1 / 5) (by norm_num) (by norm_num)
  rw [hV] at h1; rw [hE] at h2
  refine ⟨hD, h1, h2, ?_⟩
  rw [h1]; linarith

/-- The example, exact value: `q·Sp^VaR − Sp^ES = −0.006875` for every `ε > 0`. -/
theorem dep_spread_example_eq {ε : ℝ} (hε : 0 < ε) :
    (1 / 5) * SpVaR (1 / 5) (lawQ (hinge ε (1 / 20))) - SpES (1 / 5) (lawQ (hinge ε (1 / 20)))
      = -(6875 : ℝ) / 1000000 := by
  have hD := hypD_hinge hε (1 / 20)
  obtain ⟨hV, hE, hval⟩ := example_value ε
  rw [(dep_spread_closed_forms hD (by norm_num) (by norm_num)).1,
    (dep_spread_closed_forms hD (q := 1 / 5) (by norm_num) (by norm_num)).2]
  rw [← spESf, ← spVaRf]
  exact hval

end Spread

#print axioms Spread.dep_spread_bound
#print axioms Spread.dep_spread_closed_forms
#print axioms Spread.dep_spread_sharp
#print axioms Spread.dep_spread_coefficient
#print axioms Spread.dep_spread_one_over_q_fails
#print axioms Spread.dep_spread_example_le
#print axioms Spread.dep_spread_example_eq
#print axioms Spread.spread_closed_form_bound
#print axioms Spread.VaR_sum_intervalIntegrable
#print axioms Spread.dep_spread_counter_min
#print axioms Spread.counter_ES_min
#print axioms Spread.RU_identity
