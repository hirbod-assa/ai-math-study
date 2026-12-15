import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Measure.Continuity

/-
eq:seek:cex, the two remaining parts (worker haiku, seek2).  Standalone (Mathlib only).

Claim (APPROACH/claims/eq.tex, eq:seek:cex): "U satisfies all hypotheses above, ... There is also a
two-agent example with three outcomes and no equilibrium."  (The n-agent part, none for n = 3 and
"none iff n ≥ 3, 7 ∤ n", is in haiku/seekR/eq_seek_reduce.lean.)

PART A (hypotheses of Section eq:seek), namespace `EqSeekHyp`, on an arbitrary probability space:
* `hyps_generic` : for u1, u2 continuous, convex on ℝ, strictly increasing on [0,∞),
  U = max(E u1(Y), E u2(Y)) is `LawInvariant`, `BddAsContinuous` (Y_n → Y a.s., |Y_n| ≤ M ⇒
  U(Y_n) → U(Y)), `StrictFSD` (Y' dominates Y in FSD and the laws differ ⇒ U(Y) < U(Y')) and
  `StronglyRiskSeeking` (Y ≤_cx Y' ⇒ U(Y) ≤ U(Y')); payoffs range over `BddNN` (bounded,
  nonnegative, measurable random variables);
* `claim_U_hyps` : the four hypotheses for `Ut P Y = max(E[Y²], E[Y²/4 + 5Y/4])` (same definition
  as `EqSeekMkt.Ut` of the base file);
* `two_agent_hyps` : the four hypotheses for both agents of Part B.
Proof of StrictFSD: layer-cake formula on [0,M], a strict survival point (laws differ, via
`Measure.ext_of_Iic`), right-continuity of the survival function, transfer of FSD to u(Y) - u(0)
by the intermediate value theorem.

PART B (two agents, three outcomes):
* `EqSeekTwo.no_eq2` : the reduced economy of eqP:seek (X ∈ {1,2,3}, the table of affine pieces and
  endowments e1 = (1/2,1/4,3/4), e2 = (1/2,3/4,1/4)) has no equilibrium at any price in ℝ³₊ \ {0}.
  Instead of the 95-box branch and bound: prices are positive, budgets bind, each agent maximises
  its active affine piece (exchange inequalities g_k π_l ≤ g_l π_k), and the 4 × 27 cases (active
  pieces × each coordinate of agent 1's bundle = 0 / in (0,1) / = 1) are closed exactly: 104 by
  `linarith` (infeasible linear systems in (π, π_j t)), 4 by one explicit affordable bundle that
  an inactive piece strictly prefers (one of them after a linear cut on prices).  The case list and
  the linear certificates were found by exact rational computation (scripts/), but the Lean proof
  re-derives everything; no numerical certificate is trusted.
* `EqSeekTwoMkt.reduce3` : Lemma eqP:seek:R for the market `Setup3` (X ∈ {1,2,3} with probabilities
  (100/111, 10/111, 1/111), ER variable U uniform and independent of X), agents
  U_1 = max(E uA, E uB), U_2 = max(E uC, E uD), endowments ξ_i = e_i(X) X: a competitive equilibrium
  `IsCompEq2` gives an equilibrium `IsEq2` of the reduced economy (prices π_k = x_k E[ψ 1{X = x_k}],
  bundles the profiles).  Same route as the base file (cheap sets from ER bands, chord bound,
  band approximation of reduced bundles, budgets bind by clearing).
* `EqSeekTwoMkt.market_no_eq2` : the market has no competitive equilibrium.
The utilities uA, uB, uC, uD are the piecewise-linear interpolations of (0,c), (x_k, c + γ_k/P_k)
(`pl`), continuous, convex, strictly increasing (not strictly convex: strict convexity is not
among the hypotheses of the section).

Not formalised: existence of a probability space satisfying `Setup3` (non-vacuity; the base file
has the same gap for its `Setup`).
-/

/-! ## Part B, reduced economy: two agents, three goods, no equilibrium

Data of APPROACH/proofs/eq.tex, subsection eqP:seek, "Two agents, three outcomes":
agent 1: `V1 = max(4/5 + (13/20, 9/5, 13/20)·p, 3/4 + (21/20, 11/20, 21/20)·p)`, `e1 = (1/2, 1/4, 3/4)`;
agent 2: `V2 = max(9/20 + (2/5, 23/20, 11/10)·p, 7/10 + (3/4, 5/4, 1/2)·p)`, `e2 = (1/2, 3/4, 1/4)`.
The reduced economy `E` (eqP:seek): prices `π ∈ ℝ³₊ \ {0}`, consumption set `[0,1]³`, budget
`π·p ≤ π·e_i`, bundles optimal, `p_1 + p_2 = 1`.  Everything is written with real coordinates.

Proof (replaces the 95-box branch and bound by an exact case analysis, found and checked in exact
rational arithmetic):  prices are positive (a free good is taken whole by both agents); budgets bind;
each agent maximises the affine piece active at its bundle, which gives the exchange inequalities
`g_k π_l ≤ g_l π_k` whenever `p_k < 1 < ...`, `p_l > 0`; splitting every coordinate of agent 1's
bundle into `= 0`, `∈ (0,1)`, `= 1` and the two active pieces gives 108 cases; 104 of them are
infeasible linear systems in `(π, π_j t)` (closed by `linarith`), the remaining four are closed by one
explicit affordable bundle that the inactive piece of one agent strictly prefers (one of the four
cases is split once more by a linear cut on prices). -/

namespace EqSeekTwo

/-- `(a0,a1,a2)` is optimal for `F` over `{r ∈ [0,1]³ : u·r ≤ W}`, and is itself in that set. -/
def Opt (u0 u1 u2 W : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (a0 a1 a2 : ℝ) : Prop :=
  (0 ≤ a0 ∧ a0 ≤ 1 ∧ 0 ≤ a1 ∧ a1 ≤ 1 ∧ 0 ≤ a2 ∧ a2 ≤ 1) ∧ u0*a0 + u1*a1 + u2*a2 ≤ W ∧
  ∀ r0 r1 r2 : ℝ, 0 ≤ r0 → r0 ≤ 1 → 0 ≤ r1 → r1 ≤ 1 → 0 ≤ r2 → r2 ≤ 1 →
    u0*r0 + u1*r1 + u2*r2 ≤ W → F r0 r1 r2 ≤ F a0 a1 a2

/-- reduced utility of agent 1. -/
noncomputable def V1 (r0 r1 r2 : ℝ) : ℝ :=
  max (4/5 + 13/20*r0 + 9/5*r1 + 13/20*r2) (3/4 + 21/20*r0 + 11/20*r1 + 21/20*r2)

/-- reduced utility of agent 2. -/
noncomputable def V2 (r0 r1 r2 : ℝ) : ℝ :=
  max (9/20 + 2/5*r0 + 23/20*r1 + 11/10*r2) (7/10 + 3/4*r0 + 5/4*r1 + 1/2*r2)

/-- equilibrium of the reduced economy: prices `(π0,π1,π2) ≥ 0`, not all zero, agent 1 takes
`(a0,a1,a2)` (endowment `(1/2,1/4,3/4)`), agent 2 takes `(b0,b1,b2)` (endowment `(1/2,3/4,1/4)`),
both optimal, markets clear. -/
def IsEq2 (π0 π1 π2 a0 a1 a2 b0 b1 b2 : ℝ) : Prop :=
  0 ≤ π0 ∧ 0 ≤ π1 ∧ 0 ≤ π2 ∧ 0 < π0 + π1 + π2 ∧
  Opt π0 π1 π2 (π0*(1/2) + π1*(1/4) + π2*(3/4)) V1 a0 a1 a2 ∧
  Opt π0 π1 π2 (π0*(1/2) + π1*(3/4) + π2*(1/4)) V2 b0 b1 b2 ∧
  a0 + b0 = 1 ∧ a1 + b1 = 1 ∧ a2 + b2 = 1

section Lemmas

variable {u0 u1 u2 W : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {a0 a1 a2 c g0 g1 g2 : ℝ}

/-- moving along a budget-neutral direction cannot raise the active affine piece. -/
lemma exch_gen (hO : Opt u0 u1 u2 W F a0 a1 a2)
    (hle : ∀ r0 r1 r2, c + g0*r0 + g1*r1 + g2*r2 ≤ F r0 r1 r2)
    (heq : F a0 a1 a2 = c + g0*a0 + g1*a1 + g2*a2)
    (d0 d1 d2 τ : ℝ) (hτ : 0 < τ) (hd : u0*d0 + u1*d1 + u2*d2 = 0)
    (h0 : 0 ≤ a0 + τ*d0) (h0' : a0 + τ*d0 ≤ 1) (h1 : 0 ≤ a1 + τ*d1) (h1' : a1 + τ*d1 ≤ 1)
    (h2 : 0 ≤ a2 + τ*d2) (h2' : a2 + τ*d2 ≤ 1) :
    g0*d0 + g1*d1 + g2*d2 ≤ 0 := by
  have hb := hO.2.1
  have hbud : u0*(a0 + τ*d0) + u1*(a1 + τ*d1) + u2*(a2 + τ*d2) ≤ W := by
    have e : u0*(a0 + τ*d0) + u1*(a1 + τ*d1) + u2*(a2 + τ*d2)
        = u0*a0 + u1*a1 + u2*a2 + τ*(u0*d0 + u1*d1 + u2*d2) := by ring
    rw [e, hd]; linarith
  have key := hO.2.2 (a0 + τ*d0) (a1 + τ*d1) (a2 + τ*d2) h0 h0' h1 h1' h2 h2' hbud
  have h3 := hle (a0 + τ*d0) (a1 + τ*d1) (a2 + τ*d2)
  have h4 : τ * (g0*d0 + g1*d1 + g2*d2) ≤ 0 := by
    have e : c + g0*(a0 + τ*d0) + g1*(a1 + τ*d1) + g2*(a2 + τ*d2)
        = (c + g0*a0 + g1*a1 + g2*a2) + τ * (g0*d0 + g1*d1 + g2*d2) := by ring
    rw [e] at h3; linarith
  by_contra hc
  push_neg at hc
  have := mul_pos hτ hc
  linarith

lemma tau_ok {ak al uk ul : ℝ} (huk : 0 < uk) (hul : 0 < ul) (hak : ak < 1) (hal : 0 < al) :
    ∃ τ : ℝ, 0 < τ ∧ τ * ul ≤ 1 - ak ∧ τ * uk ≤ al := by
  refine ⟨min ((1 - ak)/ul) (al/uk), lt_min (div_pos (by linarith) hul) (div_pos hal huk), ?_, ?_⟩
  · calc min ((1 - ak)/ul) (al/uk) * ul ≤ (1 - ak)/ul * ul :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hul.le
      _ = 1 - ak := div_mul_cancel₀ _ hul.ne'
  · calc min ((1 - ak)/ul) (al/uk) * uk ≤ al/uk * uk :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) huk.le
      _ = al := div_mul_cancel₀ _ huk.ne'

variable (hO : Opt u0 u1 u2 W F a0 a1 a2)
    (hle : ∀ r0 r1 r2, c + g0*r0 + g1*r1 + g2*r2 ≤ F r0 r1 r2)
    (heq : F a0 a1 a2 = c + g0*a0 + g1*a1 + g2*a2)
include hO hle heq

lemma ex01 (hu0 : 0 < u0) (hu1 : 0 < u1) (hk : a0 < 1) (hl : 0 < a1) : g0 * u1 ≤ g1 * u0 := by
  obtain ⟨τ, hτ, h1, h2⟩ := tau_ok hu0 hu1 hk hl
  obtain ⟨b0, b0', b1, b1', b2, b2'⟩ := hO.1
  have := exch_gen hO hle heq u1 (-u0) 0 τ hτ (by ring) (by nlinarith) (by linarith) (by linarith)
    (by nlinarith) (by linarith) (by linarith)
  linarith

lemma ex02 (hu0 : 0 < u0) (hu2 : 0 < u2) (hk : a0 < 1) (hl : 0 < a2) : g0 * u2 ≤ g2 * u0 := by
  obtain ⟨τ, hτ, h1, h2⟩ := tau_ok hu0 hu2 hk hl
  obtain ⟨b0, b0', b1, b1', b2, b2'⟩ := hO.1
  have := exch_gen hO hle heq u2 0 (-u0) τ hτ (by ring) (by nlinarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by nlinarith)
  linarith

lemma ex10 (hu1 : 0 < u1) (hu0 : 0 < u0) (hk : a1 < 1) (hl : 0 < a0) : g1 * u0 ≤ g0 * u1 := by
  obtain ⟨τ, hτ, h1, h2⟩ := tau_ok hu1 hu0 hk hl
  obtain ⟨b0, b0', b1, b1', b2, b2'⟩ := hO.1
  have := exch_gen hO hle heq (-u1) u0 0 τ hτ (by ring) (by linarith) (by nlinarith) (by nlinarith)
    (by linarith) (by linarith) (by linarith)
  linarith

lemma ex12 (hu1 : 0 < u1) (hu2 : 0 < u2) (hk : a1 < 1) (hl : 0 < a2) : g1 * u2 ≤ g2 * u1 := by
  obtain ⟨τ, hτ, h1, h2⟩ := tau_ok hu1 hu2 hk hl
  obtain ⟨b0, b0', b1, b1', b2, b2'⟩ := hO.1
  have := exch_gen hO hle heq 0 u2 (-u1) τ hτ (by ring) (by linarith) (by linarith) (by nlinarith)
    (by linarith) (by linarith) (by nlinarith)
  linarith

lemma ex20 (hu2 : 0 < u2) (hu0 : 0 < u0) (hk : a2 < 1) (hl : 0 < a0) : g2 * u0 ≤ g0 * u2 := by
  obtain ⟨τ, hτ, h1, h2⟩ := tau_ok hu2 hu0 hk hl
  obtain ⟨b0, b0', b1, b1', b2, b2'⟩ := hO.1
  have := exch_gen hO hle heq (-u2) 0 u0 τ hτ (by ring) (by linarith) (by nlinarith) (by linarith)
    (by linarith) (by nlinarith) (by linarith)
  linarith

lemma ex21 (hu2 : 0 < u2) (hu1 : 0 < u1) (hk : a2 < 1) (hl : 0 < a1) : g2 * u1 ≤ g1 * u2 := by
  obtain ⟨τ, hτ, h1, h2⟩ := tau_ok hu2 hu1 hk hl
  obtain ⟨b0, b0', b1, b1', b2, b2'⟩ := hO.1
  have := exch_gen hO hle heq 0 (-u2) u1 τ hτ (by ring) (by linarith) (by linarith) (by linarith)
    (by nlinarith) (by nlinarith) (by linarith)
  linarith

/-- a free good with positive marginal value is taken whole. -/
lemma free0 (hg : 0 < g0) (hu : u0 = 0) : a0 = 1 := by
  obtain ⟨b0, b0', b1, b1', b2, b2'⟩ := hO.1
  by_contra hne
  have hlt : a0 < 1 := lt_of_le_of_ne b0' hne
  have := exch_gen hO hle heq 1 0 0 (1 - a0) (by linarith) (by rw [hu]; ring) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

lemma free1 (hg : 0 < g1) (hu : u1 = 0) : a1 = 1 := by
  obtain ⟨b0, b0', b1, b1', b2, b2'⟩ := hO.1
  by_contra hne
  have hlt : a1 < 1 := lt_of_le_of_ne b1' hne
  have := exch_gen hO hle heq 0 1 0 (1 - a1) (by linarith) (by rw [hu]; ring) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

lemma free2 (hg : 0 < g2) (hu : u2 = 0) : a2 = 1 := by
  obtain ⟨b0, b0', b1, b1', b2, b2'⟩ := hO.1
  by_contra hne
  have hlt : a2 < 1 := lt_of_le_of_ne b2' hne
  have := exch_gen hO hle heq 0 0 1 (1 - a2) (by linarith) (by rw [hu]; ring) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

end Lemmas

lemma tri {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : a = 0 ∨ (0 < a ∧ a < 1) ∨ a = 1 := by
  rcases h0.lt_or_eq with h | h
  · rcases h1.lt_or_eq with h' | h'
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr h')
  · exact Or.inl h.symm

lemma mk_s {p : ℝ} (L : ℝ) (hp : 0 < p) : ∃ s : ℝ, p * s = L :=
  ⟨L / p, by field_simp⟩

lemma lb_of_mul {a x L σ : ℝ} (ha : 0 < a) (hx : a * x = L) (h : σ * a ≤ L) : σ ≤ x := by
  by_contra hc
  push_neg at hc
  have := mul_lt_mul_of_pos_left hc ha
  linarith

lemma ub_of_mul {a x L σ : ℝ} (ha : 0 < a) (hx : a * x = L) (h : L ≤ σ * a) : x ≤ σ := by
  by_contra hc
  push_neg at hc
  have := mul_lt_mul_of_pos_left hc ha
  linarith

set_option maxHeartbeats 1000000 in
/-- **Two agents, three outcomes: the reduced economy has no equilibrium.** -/
theorem no_eq2 : ¬ ∃ π0 π1 π2 a0 a1 a2 b0 b1 b2 : ℝ, IsEq2 π0 π1 π2 a0 a1 a2 b0 b1 b2 := by
  rintro ⟨π0, π1, π2, a0, a1, a2, b0, b1, b2, hq0, hq1, hq2, hqs, hO1, hO2, hs0, hs1, hs2⟩
  obtain rfl : b0 = 1 - a0 := by linarith
  obtain rfl : b1 = 1 - a1 := by linarith
  obtain rfl : b2 = 1 - a2 := by linarith
  have hA : ∀ r0 r1 r2 : ℝ, 4/5 + 13/20*r0 + 9/5*r1 + 13/20*r2 ≤ V1 r0 r1 r2 :=
    fun _ _ _ => le_max_left _ _
  have hB : ∀ r0 r1 r2 : ℝ, 3/4 + 21/20*r0 + 11/20*r1 + 21/20*r2 ≤ V1 r0 r1 r2 :=
    fun _ _ _ => le_max_right _ _
  have hC : ∀ r0 r1 r2 : ℝ, 9/20 + 2/5*r0 + 23/20*r1 + 11/10*r2 ≤ V2 r0 r1 r2 :=
    fun _ _ _ => le_max_left _ _
  have hD : ∀ r0 r1 r2 : ℝ, 7/10 + 3/4*r0 + 5/4*r1 + 1/2*r2 ≤ V2 r0 r1 r2 :=
    fun _ _ _ => le_max_right _ _
  have act1 : (V1 a0 a1 a2 = 4/5 + 13/20*a0 + 9/5*a1 + 13/20*a2 ∧
        3/4 + 21/20*a0 + 11/20*a1 + 21/20*a2 ≤ 4/5 + 13/20*a0 + 9/5*a1 + 13/20*a2) ∨
      (V1 a0 a1 a2 = 3/4 + 21/20*a0 + 11/20*a1 + 21/20*a2 ∧
        4/5 + 13/20*a0 + 9/5*a1 + 13/20*a2 ≤ 3/4 + 21/20*a0 + 11/20*a1 + 21/20*a2) := by
    unfold V1
    rcases le_total (3/4 + 21/20*a0 + 11/20*a1 + 21/20*a2)
      (4/5 + 13/20*a0 + 9/5*a1 + 13/20*a2) with h | h
    · exact Or.inl ⟨max_eq_left h, h⟩
    · exact Or.inr ⟨max_eq_right h, h⟩
  have act2 : (V2 (1-a0) (1-a1) (1-a2) = 9/20 + 2/5*(1-a0) + 23/20*(1-a1) + 11/10*(1-a2) ∧
        7/10 + 3/4*(1-a0) + 5/4*(1-a1) + 1/2*(1-a2)
          ≤ 9/20 + 2/5*(1-a0) + 23/20*(1-a1) + 11/10*(1-a2)) ∨
      (V2 (1-a0) (1-a1) (1-a2) = 7/10 + 3/4*(1-a0) + 5/4*(1-a1) + 1/2*(1-a2) ∧
        9/20 + 2/5*(1-a0) + 23/20*(1-a1) + 11/10*(1-a2)
          ≤ 7/10 + 3/4*(1-a0) + 5/4*(1-a1) + 1/2*(1-a2)) := by
    unfold V2
    rcases le_total (7/10 + 3/4*(1-a0) + 5/4*(1-a1) + 1/2*(1-a2))
      (9/20 + 2/5*(1-a0) + 23/20*(1-a1) + 11/10*(1-a2)) with h | h
    · exact Or.inl ⟨max_eq_left h, h⟩
    · exact Or.inr ⟨max_eq_right h, h⟩
  -- all prices are positive
  have hp0 : 0 < π0 := by
    rcases hq0.lt_or_eq with h | h
    · exact h
    exfalso
    have e1 : a0 = 1 := by
      rcases act1 with ⟨he, -⟩ | ⟨he, -⟩
      · exact free0 hO1 hA he (by norm_num) h.symm
      · exact free0 hO1 hB he (by norm_num) h.symm
    have e2 : 1 - a0 = 1 := by
      rcases act2 with ⟨he, -⟩ | ⟨he, -⟩
      · exact free0 hO2 hC he (by norm_num) h.symm
      · exact free0 hO2 hD he (by norm_num) h.symm
    linarith
  have hp1 : 0 < π1 := by
    rcases hq1.lt_or_eq with h | h
    · exact h
    exfalso
    have e1 : a1 = 1 := by
      rcases act1 with ⟨he, -⟩ | ⟨he, -⟩
      · exact free1 hO1 hA he (by norm_num) h.symm
      · exact free1 hO1 hB he (by norm_num) h.symm
    have e2 : 1 - a1 = 1 := by
      rcases act2 with ⟨he, -⟩ | ⟨he, -⟩
      · exact free1 hO2 hC he (by norm_num) h.symm
      · exact free1 hO2 hD he (by norm_num) h.symm
    linarith
  have hp2 : 0 < π2 := by
    rcases hq2.lt_or_eq with h | h
    · exact h
    exfalso
    have e1 : a2 = 1 := by
      rcases act1 with ⟨he, -⟩ | ⟨he, -⟩
      · exact free2 hO1 hA he (by norm_num) h.symm
      · exact free2 hO1 hB he (by norm_num) h.symm
    have e2 : 1 - a2 = 1 := by
      rcases act2 with ⟨he, -⟩ | ⟨he, -⟩
      · exact free2 hO2 hC he (by norm_num) h.symm
      · exact free2 hO2 hD he (by norm_num) h.symm
    linarith
  -- budgets bind
  have hbud : π0*a0 + π1*a1 + π2*a2 = π0*(1/2) + π1*(1/4) + π2*(3/4) := by
    have h1 := hO1.2.1
    have h2 := hO2.2.1
    linarith
  -- the endowments are affordable
  have ir1 : 3/4 + 21/20*(1/2) + 11/20*(1/4) + 21/20*(3/4) ≤ V1 a0 a1 a2 :=
    le_trans (hB _ _ _) (hO1.2.2 (1/2) (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (le_refl _))
  have ir2 : 7/10 + 3/4*(1/2) + 5/4*(3/4) + 1/2*(1/4) ≤ V2 (1-a0) (1-a1) (1-a2) :=
    le_trans (hD _ _ _) (hO2.2.2 (1/2) (3/4) (1/4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (le_refl _))
  obtain ⟨hx0, hx0', hx1, hx1', hx2, hx2'⟩ := hO1.1
  rcases act1 with ⟨he1, hact1⟩ | ⟨he1, hact1⟩
  · rw [he1] at ir1
    rcases act2 with ⟨he2, hact2⟩ | ⟨he2, hact2⟩
    · rw [he2] at ir2
      rcases tri hx0 hx0' with rfl | ⟨h0, h0'⟩ | rfl
      · -- a0 = 0
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO1 hA he1 hp0 hp2 zero_lt_one h2, ex12 hO1 hA he1 hp1 hp2 zero_lt_one h2, ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO1 hA he1 hp0 hp2 zero_lt_one zero_lt_one, ex12 hO1 hA he1 hp1 hp2 zero_lt_one zero_lt_one, ex20 hO2 hC he2 hp2 hp0 (by norm_num) (by norm_num), ex21 hO2 hC he2 hp2 hp1 (by norm_num) (by norm_num)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one h1, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex21 hO1 hA he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one h1, ex02 hO1 hA he1 hp0 hp2 zero_lt_one h2, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO1 hA he1 hp1 hp2 h1' h2, ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO1 hA he1 hp2 hp1 h2' h1, ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one h1, ex02 hO1 hA he1 hp0 hp2 zero_lt_one zero_lt_one, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO1 hA he1 hp1 hp2 h1' zero_lt_one, ex20 hO2 hC he2 hp2 hp0 (by norm_num) (by norm_num), ex21 hO2 hC he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one zero_lt_one, ex10 hO2 hC he2 hp1 hp0 (by norm_num) (by norm_num), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (by norm_num), ex21 hO1 hA he1 hp2 hp1 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one zero_lt_one, ex02 hO1 hA he1 hp0 hp2 zero_lt_one h2, ex10 hO2 hC he2 hp1 hp0 (by norm_num) (by norm_num), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO1 hA he1 hp2 hp1 h2' zero_lt_one, h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one zero_lt_one, ex02 hO1 hA he1 hp0 hp2 zero_lt_one zero_lt_one, ex10 hO2 hC he2 hp1 hp0 (by norm_num) (by norm_num), ex20 hO2 hC he2 hp2 hp0 (by norm_num) (by norm_num)]
      · -- a0 in (0,1)
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO1 hA he1 hp1 hp0 zero_lt_one h0, ex20 hO1 hA he1 hp2 hp0 zero_lt_one h0, h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO1 hA he1 hp0 hp2 h0' h2, ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO1 hA he1 hp1 hp0 zero_lt_one h0, ex12 hO1 hA he1 hp1 hp2 zero_lt_one h2, ex20 hO1 hA he1 hp2 hp0 h2' h0, ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h0, h0', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO1 hA he1 hp0 hp2 h0' zero_lt_one, ex10 hO1 hA he1 hp1 hp0 zero_lt_one h0, ex12 hO1 hA he1 hp1 hp2 zero_lt_one zero_lt_one, ex20 hO2 hC he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), ex21 hO2 hC he2 hp2 hp1 (by norm_num) (by norm_num), h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' h1, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO1 hA he1 hp1 hp0 h1' h0, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex20 hO1 hA he1 hp2 hp0 zero_lt_one h0, ex21 hO1 hA he1 hp2 hp1 zero_lt_one h1, h0, h0', h1, h1']
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' h1, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO1 hA he1 hp0 hp2 h0' h2, ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO1 hA he1 hp1 hp0 h1' h0, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO1 hA he1 hp1 hp2 h1' h2, ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO1 hA he1 hp2 hp0 h2' h0, ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO1 hA he1 hp2 hp1 h2' h1, ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h0, h0', h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' h1, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO1 hA he1 hp0 hp2 h0' zero_lt_one, ex10 hO1 hA he1 hp1 hp0 h1' h0, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO1 hA he1 hp1 hp2 h1' zero_lt_one, ex20 hO2 hC he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), ex21 hO2 hC he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h0, h0', h1, h1']
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' zero_lt_one, ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO2 hC he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (by norm_num), ex20 hO1 hA he1 hp2 hp0 zero_lt_one h0, ex21 hO1 hA he1 hp2 hp1 zero_lt_one zero_lt_one, h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' zero_lt_one, ex02 hO1 hA he1 hp0 hp2 h0' h2, ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO2 hC he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO1 hA he1 hp2 hp0 h2' h0, ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO1 hA he1 hp2 hp1 h2' zero_lt_one, h0, h0', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' zero_lt_one, ex02 hO1 hA he1 hp0 hp2 h0' zero_lt_one, ex10 hO2 hC he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex20 hO2 hC he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
      · -- a0 = 1
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (by norm_num), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (by norm_num), ex10 hO1 hA he1 hp1 hp0 zero_lt_one zero_lt_one, ex20 hO1 hA he1 hp2 hp0 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (by norm_num), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex10 hO1 hA he1 hp1 hp0 zero_lt_one zero_lt_one, ex12 hO1 hA he1 hp1 hp2 zero_lt_one h2, ex20 hO1 hA he1 hp2 hp0 h2' zero_lt_one, ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (by norm_num), ex10 hO1 hA he1 hp1 hp0 zero_lt_one zero_lt_one, ex12 hO1 hA he1 hp1 hp2 zero_lt_one zero_lt_one, ex21 hO2 hC he2 hp2 hp1 (by norm_num) (by norm_num)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            -- case a = (1,t,0), pieces A and C: agent 1's piece B prefers (1,0,s)
            obtain ⟨s, hs⟩ := mk_s (-π0/2 + π1/4 + 3/4*π2) hp2
            have hsl : (4/5:ℝ) ≤ s := lb_of_mul hp2 hs (by linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (by norm_num), ex10 hO1 hA he1 hp1 hp0 h1' zero_lt_one, ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex20 hO1 hA he1 hp2 hp0 zero_lt_one zero_lt_one, ex21 hO1 hA he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)])
            have hsu : s ≤ 1 := ub_of_mul hp2 hs (by linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (by norm_num), ex10 hO1 hA he1 hp1 hp0 h1' zero_lt_one, ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex20 hO1 hA he1 hp2 hp0 zero_lt_one zero_lt_one, ex21 hO1 hA he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)])
            have htu : a1 ≤ 1/2 := ub_of_mul hp1 (show π1 * a1 = -π0/2 + π1/4 + 3/4*π2 by linarith)
              (by linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (by norm_num), ex10 hO1 hA he1 hp1 hp0 h1' zero_lt_one, ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex20 hO1 hA he1 hp2 hp0 zero_lt_one zero_lt_one, ex21 hO1 hA he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)])
            have key := hO1.2.2 1 0 s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) hsu (by linarith)
            have := hB 1 0 s
            rw [he1] at key
            linarith
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex10 hO1 hA he1 hp1 hp0 h1' zero_lt_one, ex12 hO1 hA he1 hp1 hp2 h1' h2, ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO1 hA he1 hp2 hp0 h2' zero_lt_one, ex21 hO1 hA he1 hp2 hp1 h2' h1, ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex10 hO1 hA he1 hp1 hp0 h1' zero_lt_one, ex12 hO1 hA he1 hp1 hp2 h1' zero_lt_one, ex21 hO2 hC he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO2 hC he2 hp0 hp2 (by norm_num) (by norm_num), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (by norm_num), ex20 hO1 hA he1 hp2 hp0 zero_lt_one zero_lt_one, ex21 hO1 hA he1 hp2 hp1 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO2 hC he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO1 hA he1 hp2 hp0 h2' zero_lt_one, ex21 hO1 hA he1 hp2 hp1 h2' zero_lt_one, h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2]
    · rw [he2] at ir2
      rcases tri hx0 hx0' with rfl | ⟨h0, h0'⟩ | rfl
      · -- a0 = 0
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO1 hA he1 hp0 hp2 zero_lt_one h2, ex12 hO1 hA he1 hp1 hp2 zero_lt_one h2, ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO1 hA he1 hp0 hp2 zero_lt_one zero_lt_one, ex12 hO1 hA he1 hp1 hp2 zero_lt_one zero_lt_one, ex20 hO2 hD he2 hp2 hp0 (by norm_num) (by norm_num), ex21 hO2 hD he2 hp2 hp1 (by norm_num) (by norm_num)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            -- case a = (0,t,0), pieces A and D: agent 1's piece B prefers (s,0,1)
            obtain ⟨s, hs⟩ := mk_s (π0/2 + π1/4 - π2/4) hp0
            have hsl : (7/10:ℝ) ≤ s := lb_of_mul hp0 hs (by linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one h1, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex21 hO1 hA he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)])
            have hsu : s ≤ 1 := ub_of_mul hp0 hs (by linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one h1, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex21 hO1 hA he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)])
            have htu : a1 ≤ 9/10 := ub_of_mul hp1 (show π1 * a1 = π0/2 + π1/4 + 3/4*π2 by linarith)
              (by linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one h1, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex21 hO1 hA he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)])
            have key := hO1.2.2 s 0 1 (by linarith) hsu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
            have := hB s 0 1
            rw [he1] at key
            linarith
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one h1, ex02 hO1 hA he1 hp0 hp2 zero_lt_one h2, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO1 hA he1 hp1 hp2 h1' h2, ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO1 hA he1 hp2 hp1 h2' h1, ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one h1, ex02 hO1 hA he1 hp0 hp2 zero_lt_one zero_lt_one, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO1 hA he1 hp1 hp2 h1' zero_lt_one, ex20 hO2 hD he2 hp2 hp0 (by norm_num) (by norm_num), ex21 hO2 hD he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one zero_lt_one, ex10 hO2 hD he2 hp1 hp0 (by norm_num) (by norm_num), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (by norm_num), ex21 hO1 hA he1 hp2 hp1 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one zero_lt_one, ex02 hO1 hA he1 hp0 hp2 zero_lt_one h2, ex10 hO2 hD he2 hp1 hp0 (by norm_num) (by norm_num), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO1 hA he1 hp2 hp1 h2' zero_lt_one, h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 zero_lt_one zero_lt_one, ex02 hO1 hA he1 hp0 hp2 zero_lt_one zero_lt_one, ex10 hO2 hD he2 hp1 hp0 (by norm_num) (by norm_num), ex20 hO2 hD he2 hp2 hp0 (by norm_num) (by norm_num)]
      · -- a0 in (0,1)
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO1 hA he1 hp1 hp0 zero_lt_one h0, ex20 hO1 hA he1 hp2 hp0 zero_lt_one h0, h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO1 hA he1 hp0 hp2 h0' h2, ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO1 hA he1 hp1 hp0 zero_lt_one h0, ex12 hO1 hA he1 hp1 hp2 zero_lt_one h2, ex20 hO1 hA he1 hp2 hp0 h2' h0, ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h0, h0', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO1 hA he1 hp0 hp2 h0' zero_lt_one, ex10 hO1 hA he1 hp1 hp0 zero_lt_one h0, ex12 hO1 hA he1 hp1 hp2 zero_lt_one zero_lt_one, ex20 hO2 hD he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), ex21 hO2 hD he2 hp2 hp1 (by norm_num) (by norm_num), h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' h1, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO1 hA he1 hp1 hp0 h1' h0, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex20 hO1 hA he1 hp2 hp0 zero_lt_one h0, ex21 hO1 hA he1 hp2 hp1 zero_lt_one h1, h0, h0', h1, h1']
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' h1, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO1 hA he1 hp0 hp2 h0' h2, ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO1 hA he1 hp1 hp0 h1' h0, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO1 hA he1 hp1 hp2 h1' h2, ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO1 hA he1 hp2 hp0 h2' h0, ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO1 hA he1 hp2 hp1 h2' h1, ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h0, h0', h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' h1, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO1 hA he1 hp0 hp2 h0' zero_lt_one, ex10 hO1 hA he1 hp1 hp0 h1' h0, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO1 hA he1 hp1 hp2 h1' zero_lt_one, ex20 hO2 hD he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), ex21 hO2 hD he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h0, h0', h1, h1']
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' zero_lt_one, ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO2 hD he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (by norm_num), ex20 hO1 hA he1 hp2 hp0 zero_lt_one h0, ex21 hO1 hA he1 hp2 hp1 zero_lt_one zero_lt_one, h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' zero_lt_one, ex02 hO1 hA he1 hp0 hp2 h0' h2, ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO2 hD he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO1 hA he1 hp2 hp0 h2' h0, ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO1 hA he1 hp2 hp1 h2' zero_lt_one, h0, h0', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hA he1 hp0 hp1 h0' zero_lt_one, ex02 hO1 hA he1 hp0 hp2 h0' zero_lt_one, ex10 hO2 hD he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex20 hO2 hD he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
      · -- a0 = 1
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (by norm_num), ex02 hO2 hD he2 hp0 hp2 (by norm_num) (by norm_num), ex10 hO1 hA he1 hp1 hp0 zero_lt_one zero_lt_one, ex20 hO1 hA he1 hp2 hp0 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (by norm_num), ex02 hO2 hD he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex10 hO1 hA he1 hp1 hp0 zero_lt_one zero_lt_one, ex12 hO1 hA he1 hp1 hp2 zero_lt_one h2, ex20 hO1 hA he1 hp2 hp0 h2' zero_lt_one, ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (by norm_num), ex10 hO1 hA he1 hp1 hp0 zero_lt_one zero_lt_one, ex12 hO1 hA he1 hp1 hp2 zero_lt_one zero_lt_one, ex21 hO2 hD he2 hp2 hp1 (by norm_num) (by norm_num)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex02 hO2 hD he2 hp0 hp2 (by norm_num) (by norm_num), ex10 hO1 hA he1 hp1 hp0 h1' zero_lt_one, ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex20 hO1 hA he1 hp2 hp0 zero_lt_one zero_lt_one, ex21 hO1 hA he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex02 hO2 hD he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex10 hO1 hA he1 hp1 hp0 h1' zero_lt_one, ex12 hO1 hA he1 hp1 hp2 h1' h2, ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO1 hA he1 hp2 hp0 h2' zero_lt_one, ex21 hO1 hA he1 hp2 hp1 h2' h1, ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex10 hO1 hA he1 hp1 hp0 h1' zero_lt_one, ex12 hO1 hA he1 hp1 hp2 h1' zero_lt_one, ex21 hO2 hD he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO2 hD he2 hp0 hp2 (by norm_num) (by norm_num), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (by norm_num), ex20 hO1 hA he1 hp2 hp0 zero_lt_one zero_lt_one, ex21 hO1 hA he1 hp2 hp1 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO2 hD he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO1 hA he1 hp2 hp0 h2' zero_lt_one, ex21 hO1 hA he1 hp2 hp1 h2' zero_lt_one, h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2]
  · rw [he1] at ir1
    rcases act2 with ⟨he2, hact2⟩ | ⟨he2, hact2⟩
    · rw [he2] at ir2
      rcases tri hx0 hx0' with rfl | ⟨h0, h0'⟩ | rfl
      · -- a0 = 0
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO1 hB he1 hp0 hp2 zero_lt_one h2, ex12 hO1 hB he1 hp1 hp2 zero_lt_one h2, ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO1 hB he1 hp0 hp2 zero_lt_one zero_lt_one, ex12 hO1 hB he1 hp1 hp2 zero_lt_one zero_lt_one, ex20 hO2 hC he2 hp2 hp0 (by norm_num) (by norm_num), ex21 hO2 hC he2 hp2 hp1 (by norm_num) (by norm_num)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one h1, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex21 hO1 hB he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one h1, ex02 hO1 hB he1 hp0 hp2 zero_lt_one h2, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO1 hB he1 hp1 hp2 h1' h2, ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO1 hB he1 hp2 hp1 h2' h1, ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one h1, ex02 hO1 hB he1 hp0 hp2 zero_lt_one zero_lt_one, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO1 hB he1 hp1 hp2 h1' zero_lt_one, ex20 hO2 hC he2 hp2 hp0 (by norm_num) (by norm_num), ex21 hO2 hC he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one zero_lt_one, ex10 hO2 hC he2 hp1 hp0 (by norm_num) (by norm_num), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (by norm_num), ex21 hO1 hB he1 hp2 hp1 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one zero_lt_one, ex02 hO1 hB he1 hp0 hp2 zero_lt_one h2, ex10 hO2 hC he2 hp1 hp0 (by norm_num) (by norm_num), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO1 hB he1 hp2 hp1 h2' zero_lt_one, h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one zero_lt_one, ex02 hO1 hB he1 hp0 hp2 zero_lt_one zero_lt_one, ex10 hO2 hC he2 hp1 hp0 (by norm_num) (by norm_num), ex20 hO2 hC he2 hp2 hp0 (by norm_num) (by norm_num)]
      · -- a0 in (0,1)
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO1 hB he1 hp1 hp0 zero_lt_one h0, ex20 hO1 hB he1 hp2 hp0 zero_lt_one h0, h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO1 hB he1 hp0 hp2 h0' h2, ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO1 hB he1 hp1 hp0 zero_lt_one h0, ex12 hO1 hB he1 hp1 hp2 zero_lt_one h2, ex20 hO1 hB he1 hp2 hp0 h2' h0, ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h0, h0', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO1 hB he1 hp0 hp2 h0' zero_lt_one, ex10 hO1 hB he1 hp1 hp0 zero_lt_one h0, ex12 hO1 hB he1 hp1 hp2 zero_lt_one zero_lt_one, ex20 hO2 hC he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), ex21 hO2 hC he2 hp2 hp1 (by norm_num) (by norm_num), h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' h1, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO1 hB he1 hp1 hp0 h1' h0, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex20 hO1 hB he1 hp2 hp0 zero_lt_one h0, ex21 hO1 hB he1 hp2 hp1 zero_lt_one h1, h0, h0', h1, h1']
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' h1, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO1 hB he1 hp0 hp2 h0' h2, ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO1 hB he1 hp1 hp0 h1' h0, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO1 hB he1 hp1 hp2 h1' h2, ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO1 hB he1 hp2 hp0 h2' h0, ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO1 hB he1 hp2 hp1 h2' h1, ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h0, h0', h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' h1, ex01 hO2 hC he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO1 hB he1 hp0 hp2 h0' zero_lt_one, ex10 hO1 hB he1 hp1 hp0 h1' h0, ex10 hO2 hC he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO1 hB he1 hp1 hp2 h1' zero_lt_one, ex20 hO2 hC he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), ex21 hO2 hC he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h0, h0', h1, h1']
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' zero_lt_one, ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO2 hC he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (by norm_num), ex20 hO1 hB he1 hp2 hp0 zero_lt_one h0, ex21 hO1 hB he1 hp2 hp1 zero_lt_one zero_lt_one, h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' zero_lt_one, ex02 hO1 hB he1 hp0 hp2 h0' h2, ex02 hO2 hC he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO2 hC he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO1 hB he1 hp2 hp0 h2' h0, ex20 hO2 hC he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO1 hB he1 hp2 hp1 h2' zero_lt_one, h0, h0', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' zero_lt_one, ex02 hO1 hB he1 hp0 hp2 h0' zero_lt_one, ex10 hO2 hC he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex20 hO2 hC he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
      · -- a0 = 1
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (by norm_num), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (by norm_num), ex10 hO1 hB he1 hp1 hp0 zero_lt_one zero_lt_one, ex20 hO1 hB he1 hp2 hp0 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            -- case a = (1,0,t), pieces B and C: agent 1's piece A prefers (0,1,0)
            have htu : a2 ≤ 1/2 := ub_of_mul hp2 (show π2 * a2 = -π0/2 + π1/4 + 3/4*π2 by linarith)
              (by linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (by norm_num), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex10 hO1 hB he1 hp1 hp0 zero_lt_one zero_lt_one, ex12 hO1 hB he1 hp1 hp2 zero_lt_one h2, ex20 hO1 hB he1 hp2 hp0 h2' zero_lt_one, ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)])
            have key := hO1.2.2 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (by norm_num), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex10 hO1 hB he1 hp1 hp0 zero_lt_one zero_lt_one, ex12 hO1 hB he1 hp1 hp2 zero_lt_one h2, ex20 hO1 hB he1 hp2 hp0 h2' zero_lt_one, ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)])
            have := hA 0 1 0
            rw [he1] at key
            linarith
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (by norm_num), ex10 hO1 hB he1 hp1 hp0 zero_lt_one zero_lt_one, ex12 hO1 hB he1 hp1 hp2 zero_lt_one zero_lt_one, ex21 hO2 hC he2 hp2 hp1 (by norm_num) (by norm_num)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (by norm_num), ex10 hO1 hB he1 hp1 hp0 h1' zero_lt_one, ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex20 hO1 hB he1 hp2 hp0 zero_lt_one zero_lt_one, ex21 hO1 hB he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex02 hO2 hC he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex10 hO1 hB he1 hp1 hp0 h1' zero_lt_one, ex12 hO1 hB he1 hp1 hp2 h1' h2, ex12 hO2 hC he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO1 hB he1 hp2 hp0 h2' zero_lt_one, ex21 hO1 hB he1 hp2 hp1 h2' h1, ex21 hO2 hC he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hC he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex10 hO1 hB he1 hp1 hp0 h1' zero_lt_one, ex12 hO1 hB he1 hp1 hp2 h1' zero_lt_one, ex21 hO2 hC he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO2 hC he2 hp0 hp2 (by norm_num) (by norm_num), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (by norm_num), ex20 hO1 hB he1 hp2 hp0 zero_lt_one zero_lt_one, ex21 hO1 hB he1 hp2 hp1 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO2 hC he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex12 hO2 hC he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO1 hB he1 hp2 hp0 h2' zero_lt_one, ex21 hO1 hB he1 hp2 hp1 h2' zero_lt_one, h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2]
    · rw [he2] at ir2
      rcases tri hx0 hx0' with rfl | ⟨h0, h0'⟩ | rfl
      · -- a0 = 0
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO1 hB he1 hp0 hp2 zero_lt_one h2, ex12 hO1 hB he1 hp1 hp2 zero_lt_one h2, ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO1 hB he1 hp0 hp2 zero_lt_one zero_lt_one, ex12 hO1 hB he1 hp1 hp2 zero_lt_one zero_lt_one, ex20 hO2 hD he2 hp2 hp0 (by norm_num) (by norm_num), ex21 hO2 hD he2 hp2 hp1 (by norm_num) (by norm_num)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one h1, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex21 hO1 hB he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one h1, ex02 hO1 hB he1 hp0 hp2 zero_lt_one h2, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO1 hB he1 hp1 hp2 h1' h2, ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO1 hB he1 hp2 hp1 h2' h1, ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one h1, ex02 hO1 hB he1 hp0 hp2 zero_lt_one zero_lt_one, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (by norm_num), ex12 hO1 hB he1 hp1 hp2 h1' zero_lt_one, ex20 hO2 hD he2 hp2 hp0 (by norm_num) (by norm_num), ex21 hO2 hD he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one zero_lt_one, ex10 hO2 hD he2 hp1 hp0 (by norm_num) (by norm_num), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (by norm_num), ex21 hO1 hB he1 hp2 hp1 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one zero_lt_one, ex02 hO1 hB he1 hp0 hp2 zero_lt_one h2, ex10 hO2 hD he2 hp1 hp0 (by norm_num) (by norm_num), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (by norm_num), ex21 hO1 hB he1 hp2 hp1 h2' zero_lt_one, h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 zero_lt_one zero_lt_one, ex02 hO1 hB he1 hp0 hp2 zero_lt_one zero_lt_one, ex10 hO2 hD he2 hp1 hp0 (by norm_num) (by norm_num), ex20 hO2 hD he2 hp2 hp0 (by norm_num) (by norm_num)]
      · -- a0 in (0,1)
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO1 hB he1 hp1 hp0 zero_lt_one h0, ex20 hO1 hB he1 hp2 hp0 zero_lt_one h0, h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO1 hB he1 hp0 hp2 h0' h2, ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO1 hB he1 hp1 hp0 zero_lt_one h0, ex12 hO1 hB he1 hp1 hp2 zero_lt_one h2, ex20 hO1 hB he1 hp2 hp0 h2' h0, ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h0, h0', h2, h2']
          · -- a2 = 1
            -- case a = (t,0,1), pieces B and D: split on the price of good 1
            rcases le_or_gt π1 (π0*(1/2) + π1*(1/4) + π2*(3/4)) with hc | hc
            · -- (0,1,0) affordable: agent 1's piece A prefers it
              have key := hO1.2.2 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
              have := hA 0 1 0
              rw [he1] at key
              linarith
            · -- good 1 expensive: agent 2's piece C prefers (0,s,1)
              obtain ⟨s, hs⟩ := mk_s (π0/2 + 3/4*π1 - 3/4*π2) hp1
              have hsl : (3/5:ℝ) ≤ s := lb_of_mul hp1 hs (by linarith only [hc, hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO1 hB he1 hp0 hp2 h0' zero_lt_one, ex10 hO1 hB he1 hp1 hp0 zero_lt_one h0, ex12 hO1 hB he1 hp1 hp2 zero_lt_one zero_lt_one, ex20 hO2 hD he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), ex21 hO2 hD he2 hp2 hp1 (by norm_num) (by norm_num), h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)])
              have hsu : s ≤ 1 := ub_of_mul hp1 hs (by linarith only [hc, hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO1 hB he1 hp0 hp2 h0' zero_lt_one, ex10 hO1 hB he1 hp1 hp0 zero_lt_one h0, ex12 hO1 hB he1 hp1 hp2 zero_lt_one zero_lt_one, ex20 hO2 hD he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), ex21 hO2 hD he2 hp2 hp1 (by norm_num) (by norm_num), h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)])
              have htl : (2/3:ℝ) ≤ a0 := lb_of_mul hp0 (show π0 * a0 = π0/2 + π1/4 - π2/4 by linarith)
                (by linarith only [hc, hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (by norm_num), ex02 hO1 hB he1 hp0 hp2 h0' zero_lt_one, ex10 hO1 hB he1 hp1 hp0 zero_lt_one h0, ex12 hO1 hB he1 hp1 hp2 zero_lt_one zero_lt_one, ex20 hO2 hD he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), ex21 hO2 hD he2 hp2 hp1 (by norm_num) (by norm_num), h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)])
              have key := hO2.2.2 0 s 1 (by norm_num) (by norm_num) (by linarith) hsu (by norm_num) (by norm_num) (by linarith)
              have := hC 0 s 1
              rw [he2] at key
              linarith
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' h1, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO1 hB he1 hp1 hp0 h1' h0, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex20 hO1 hB he1 hp2 hp0 zero_lt_one h0, ex21 hO1 hB he1 hp2 hp1 zero_lt_one h1, h0, h0', h1, h1']
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' h1, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO1 hB he1 hp0 hp2 h0' h2, ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO1 hB he1 hp1 hp0 h1' h0, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO1 hB he1 hp1 hp2 h1' h2, ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO1 hB he1 hp2 hp0 h2' h0, ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO1 hB he1 hp2 hp1 h2' h1, ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h0, h0', h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' h1, ex01 hO2 hD he2 hp0 hp1 (sub_lt_self 1 h0) (sub_pos.2 h1'), ex02 hO1 hB he1 hp0 hp2 h0' zero_lt_one, ex10 hO1 hB he1 hp1 hp0 h1' h0, ex10 hO2 hD he2 hp1 hp0 (sub_lt_self 1 h1) (sub_pos.2 h0'), ex12 hO1 hB he1 hp1 hp2 h1' zero_lt_one, ex20 hO2 hD he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), ex21 hO2 hD he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h0, h0', h1, h1']
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' zero_lt_one, ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (by norm_num), ex10 hO2 hD he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (by norm_num), ex20 hO1 hB he1 hp2 hp0 zero_lt_one h0, ex21 hO1 hB he1 hp2 hp1 zero_lt_one zero_lt_one, h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' zero_lt_one, ex02 hO1 hB he1 hp0 hp2 h0' h2, ex02 hO2 hD he2 hp0 hp2 (sub_lt_self 1 h0) (sub_pos.2 h2'), ex10 hO2 hD he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO1 hB he1 hp2 hp0 h2' h0, ex20 hO2 hD he2 hp2 hp0 (sub_lt_self 1 h2) (sub_pos.2 h0'), ex21 hO1 hB he1 hp2 hp1 h2' zero_lt_one, h0, h0', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO1 hB he1 hp0 hp1 h0' zero_lt_one, ex02 hO1 hB he1 hp0 hp2 h0' zero_lt_one, ex10 hO2 hD he2 hp1 hp0 (by norm_num) (sub_pos.2 h0'), ex20 hO2 hD he2 hp2 hp0 (by norm_num) (sub_pos.2 h0'), h0, h0', mul_pos hp0 h0, mul_pos hp0 (sub_pos.2 h0'), mul_nonneg hp0.le (sub_nonneg.2 ir1), mul_nonneg hp0.le (sub_nonneg.2 ir2), mul_nonneg hp0.le (sub_nonneg.2 hact1), mul_nonneg hp0.le (sub_nonneg.2 hact2)]
      · -- a0 = 1
        rcases tri hx1 hx1' with rfl | ⟨h1, h1'⟩ | rfl
        · -- a1 = 0
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (by norm_num), ex02 hO2 hD he2 hp0 hp2 (by norm_num) (by norm_num), ex10 hO1 hB he1 hp1 hp0 zero_lt_one zero_lt_one, ex20 hO1 hB he1 hp2 hp0 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (by norm_num), ex02 hO2 hD he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex10 hO1 hB he1 hp1 hp0 zero_lt_one zero_lt_one, ex12 hO1 hB he1 hp1 hp2 zero_lt_one h2, ex20 hO1 hB he1 hp2 hp0 h2' zero_lt_one, ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (by norm_num), h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (by norm_num), ex10 hO1 hB he1 hp1 hp0 zero_lt_one zero_lt_one, ex12 hO1 hB he1 hp1 hp2 zero_lt_one zero_lt_one, ex21 hO2 hD he2 hp2 hp1 (by norm_num) (by norm_num)]
        · -- a1 in (0,1)
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex02 hO2 hD he2 hp0 hp2 (by norm_num) (by norm_num), ex10 hO1 hB he1 hp1 hp0 h1' zero_lt_one, ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (by norm_num), ex20 hO1 hB he1 hp2 hp0 zero_lt_one zero_lt_one, ex21 hO1 hB he1 hp2 hp1 zero_lt_one h1, h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex02 hO2 hD he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex10 hO1 hB he1 hp1 hp0 h1' zero_lt_one, ex12 hO1 hB he1 hp1 hp2 h1' h2, ex12 hO2 hD he2 hp1 hp2 (sub_lt_self 1 h1) (sub_pos.2 h2'), ex20 hO1 hB he1 hp2 hp0 h2' zero_lt_one, ex21 hO1 hB he1 hp2 hp1 h2' h1, ex21 hO2 hD he2 hp2 hp1 (sub_lt_self 1 h2) (sub_pos.2 h1'), h1, h1', h2, h2']
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex01 hO2 hD he2 hp0 hp1 (by norm_num) (sub_pos.2 h1'), ex10 hO1 hB he1 hp1 hp0 h1' zero_lt_one, ex12 hO1 hB he1 hp1 hp2 h1' zero_lt_one, ex21 hO2 hD he2 hp2 hp1 (by norm_num) (sub_pos.2 h1'), h1, h1', mul_pos hp1 h1, mul_pos hp1 (sub_pos.2 h1'), mul_nonneg hp1.le (sub_nonneg.2 ir1), mul_nonneg hp1.le (sub_nonneg.2 ir2), mul_nonneg hp1.le (sub_nonneg.2 hact1), mul_nonneg hp1.le (sub_nonneg.2 hact2)]
        · -- a1 = 1
          rcases tri hx2 hx2' with rfl | ⟨h2, h2'⟩ | rfl
          · -- a2 = 0
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO2 hD he2 hp0 hp2 (by norm_num) (by norm_num), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (by norm_num), ex20 hO1 hB he1 hp2 hp0 zero_lt_one zero_lt_one, ex21 hO1 hB he1 hp2 hp1 zero_lt_one zero_lt_one]
          · -- a2 in (0,1)
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2, ex02 hO2 hD he2 hp0 hp2 (by norm_num) (sub_pos.2 h2'), ex12 hO2 hD he2 hp1 hp2 (by norm_num) (sub_pos.2 h2'), ex20 hO1 hB he1 hp2 hp0 h2' zero_lt_one, ex21 hO1 hB he1 hp2 hp1 h2' zero_lt_one, h2, h2', mul_pos hp2 h2, mul_pos hp2 (sub_pos.2 h2'), mul_nonneg hp2.le (sub_nonneg.2 ir1), mul_nonneg hp2.le (sub_nonneg.2 ir2), mul_nonneg hp2.le (sub_nonneg.2 hact1), mul_nonneg hp2.le (sub_nonneg.2 hact2)]
          · -- a2 = 1
            linarith only [hp0, hp1, hp2, hbud, ir1, ir2, hact1, hact2]

end EqSeekTwo

/-! ## Part B, market level: three atoms, two agents

Market model (as in haiku/seekR/eq_seek_reduce.lean, with three atoms and two different agents):
`X ∈ {1,2,3}` with probabilities `(100/111, 10/111, 1/111)`, `U` uniform on `[0,1]` and
independent of `X` (ER), agent `i` has `U_i(Y) = max(E u_i(Y), E u_i'(Y))` with the
piecewise-linear convex utilities through `(0,c), (x_k, c + γ_k/P_k)` of the table in eqP:seek
(`uA, uB` for agent 1, `uC, uD` for agent 2), endowments `ξ_i = e_i(X) X`.
`reduce3` is Lemma eqP:seek:R for this market (same route as the base file: cheap sets from the
ER bands, approximation of reduced bundles by band payoffs, budgets bind by clearing);
`market_no_eq2` is the market-level non-existence. -/

namespace EqSeekTwoMkt

open MeasureTheory Finset EqSeekTwo

section Defs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Three-valued total wealth with ER variable `U` (uniform on `[0,1]`, independent of `X`). -/
structure Setup3 (P : Measure Ω) (X U : Ω → ℝ) : Prop where
  Xmeas : Measurable X
  Umeas : Measurable U
  Xval : ∀ ω, X ω = 1 ∨ X ω = 2 ∨ X ω = 3
  Xlaw1 : P.real {ω | X ω = 1} = 100/111
  Xlaw2 : P.real {ω | X ω = 2} = 10/111
  Xlaw3 : P.real {ω | X ω = 3} = 1/111
  Uunif : ∀ᵐ ω ∂P, U ω ∈ Set.Icc (0:ℝ) 1
  Uind : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ,
    P.real ({ω | U ω ≤ t} ∩ {ω | X ω = x}) = t * P.real {ω | X ω = x}

/-- Choice set `{Z : 0 ≤ Z ≤ X}`. -/
def Choice (P : Measure Ω) (X Z : Ω → ℝ) : Prop :=
  Measurable Z ∧ ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ X ω

/-- Price `Q = ψ·P`. -/
def IsDensity (P : Measure Ω) (ψ : Ω → ℝ) : Prop :=
  Measurable ψ ∧ (∀ᵐ ω ∂P, 0 ≤ ψ ω) ∧ ∫ ω, ψ ω ∂P = 1

/-- maximum of two expected utilities. -/
noncomputable def UU (P : Measure Ω) (f g : ℝ → ℝ) (Y : Ω → ℝ) : ℝ :=
  max (∫ ω, f (Y ω) ∂P) (∫ ω, g (Y ω) ∂P)

end Defs

/-- piecewise-linear interpolation of `(0,c), (1,v1), (2,v2), (3,v3)` (convex when the slopes
increase), extended affinely outside `[0,3]`. -/
noncomputable def pl (c v1 v2 v3 y : ℝ) : ℝ :=
  max (max (c + (v1 - c) * y) (v1 + (v2 - v1) * (y - 1))) (v2 + (v3 - v2) * (y - 2))

/-- agent 1, first piece: `u(0) = 4/5`, `u(x_k) = 4/5 + γ_k/P_k`, `γ = (13/20, 9/5, 13/20)`. -/
noncomputable def uA : ℝ → ℝ := pl (4/5) (4/5 + 1443/2000) (4/5 + 999/50) (4/5 + 1443/20)
/-- agent 1, second piece: `c = 3/4`, `γ = (21/20, 11/20, 21/20)`. -/
noncomputable def uB : ℝ → ℝ := pl (3/4) (3/4 + 2331/2000) (3/4 + 1221/200) (3/4 + 2331/20)
/-- agent 2, first piece: `c = 9/20`, `γ = (2/5, 23/20, 11/10)`. -/
noncomputable def uC : ℝ → ℝ := pl (9/20) (9/20 + 111/250) (9/20 + 2553/200) (9/20 + 1221/10)
/-- agent 2, second piece: `c = 7/10`, `γ = (3/4, 5/4, 1/2)`. -/
noncomputable def uD : ℝ → ℝ := pl (7/10) (7/10 + 333/400) (7/10 + 111/8) (7/10 + 111/2)

/-- endowment of agent 1 as a function of `X`: `ξ_1 = e_1(X) X`, `e_1 = (1/2, 1/4, 3/4)`. -/
noncomputable def xi1 (x : ℝ) : ℝ := if x = 1 then 1/2 else if x = 2 then 1/2 else 9/4
/-- endowment of agent 2: `ξ_2 = X - ξ_1`, i.e. `e_2 = (1/2, 3/4, 1/4)`. -/
noncomputable def xi2 (x : ℝ) : ℝ := x - xi1 x

section Defs2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Competitive equilibrium of the two-agent market: price `ψ·P`, allocation `(Y1, Y2)` of `X`,
each `Y_i` maximises `U_i` over `{0 ≤ Z ≤ X}` subject to `E_Q Z ≤ E_Q ξ_i`. -/
def IsCompEq2 (P : Measure Ω) (X Y1 Y2 ψ : Ω → ℝ) : Prop :=
  IsDensity P ψ ∧ Measurable Y1 ∧ Measurable Y2 ∧
  (∀ᵐ ω ∂P, 0 ≤ Y1 ω ∧ 0 ≤ Y2 ω ∧ Y1 ω + Y2 ω = X ω) ∧
  (∫ ω, ψ ω * Y1 ω ∂P ≤ ∫ ω, ψ ω * xi1 (X ω) ∂P ∧
    ∀ Z : Ω → ℝ, Choice P X Z → ∫ ω, ψ ω * Z ω ∂P ≤ ∫ ω, ψ ω * xi1 (X ω) ∂P →
      UU P uA uB Z ≤ UU P uA uB Y1) ∧
  (∫ ω, ψ ω * Y2 ω ∂P ≤ ∫ ω, ψ ω * xi2 (X ω) ∂P ∧
    ∀ Z : Ω → ℝ, Choice P X Z → ∫ ω, ψ ω * Z ω ∂P ≤ ∫ ω, ψ ω * xi2 (X ω) ∂P →
      UU P uC uD Z ≤ UU P uC uD Y2)

end Defs2

/-! ### The piecewise-linear utilities -/

section PL

variable {c v1 v2 v3 : ℝ}

lemma pl_at0 (h12 : v1 - c ≤ v2 - v1) (h23 : v2 - v1 ≤ v3 - v2) : pl c v1 v2 v3 0 = c := by
  unfold pl
  apply le_antisymm
  · exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  · exact le_trans (by linarith) (le_max_of_le_left (le_max_left _ _))

lemma pl_at1 (h12 : v1 - c ≤ v2 - v1) (h23 : v2 - v1 ≤ v3 - v2) : pl c v1 v2 v3 1 = v1 := by
  unfold pl
  apply le_antisymm
  · exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  · exact le_trans (by linarith) (le_max_of_le_left (le_max_right _ _))

lemma pl_at2 (h12 : v1 - c ≤ v2 - v1) (h23 : v2 - v1 ≤ v3 - v2) : pl c v1 v2 v3 2 = v2 := by
  unfold pl
  apply le_antisymm
  · exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  · exact le_trans (by linarith) (le_max_right _ _)

lemma pl_at3 (h12 : v1 - c ≤ v2 - v1) (h23 : v2 - v1 ≤ v3 - v2) : pl c v1 v2 v3 3 = v3 := by
  unfold pl
  apply le_antisymm
  · exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  · exact le_trans (by linarith) (le_max_right _ _)

lemma pl_continuous : Continuous (pl c v1 v2 v3) := by
  unfold pl
  exact ((continuous_const.add (continuous_const.mul continuous_id)).max
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))).max
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))

lemma pl_convex : ConvexOn ℝ Set.univ (pl c v1 v2 v3) := by
  have hl : ∀ a b : ℝ, ConvexOn ℝ Set.univ (fun y : ℝ => a + b * y) := fun a b =>
    ⟨convex_univ, fun x _ y _ s t hs ht hst => by
      have e : a + b * (s • x + t • y) = s • (a + b * x) + t • (a + b * y) := by
        simp only [smul_eq_mul]
        have : a = (s + t) * a := by rw [hst, one_mul]
        linear_combination this
      exact le_of_eq e⟩
  have h2 : ConvexOn ℝ Set.univ (fun y : ℝ => v1 + (v2 - v1) * (y - 1)) := by
    have := hl (v1 - (v2 - v1)) (v2 - v1)
    refine this.congr (fun y _ => by dsimp only; ring)
  have h3 : ConvexOn ℝ Set.univ (fun y : ℝ => v2 + (v3 - v2) * (y - 2)) := by
    have := hl (v2 - 2 * (v3 - v2)) (v3 - v2)
    refine this.congr (fun y _ => by dsimp only; ring)
  exact ((hl c (v1 - c)).sup h2).sup h3

lemma pl_strictMono (h1 : 0 < v1 - c) (h2 : 0 < v2 - v1) (h3 : 0 < v3 - v2) :
    StrictMono (pl c v1 v2 v3) := by
  intro x y hxy
  unfold pl
  have a1 : c + (v1 - c) * x < c + (v1 - c) * y := by nlinarith
  have a2 : v1 + (v2 - v1) * (x - 1) < v1 + (v2 - v1) * (y - 1) := by nlinarith
  have a3 : v2 + (v3 - v2) * (x - 2) < v2 + (v3 - v2) * (y - 2) := by nlinarith
  exact max_lt (max_lt (lt_max_of_lt_left (lt_max_of_lt_left a1))
    (lt_max_of_lt_left (lt_max_of_lt_right a2))) (lt_max_of_lt_right a3)

end PL

lemma uA0 : uA 0 = 4/5 := pl_at0 (by norm_num) (by norm_num)
lemma uA1 : uA 1 = 4/5 + 1443/2000 := pl_at1 (by norm_num) (by norm_num)
lemma uA2 : uA 2 = 4/5 + 999/50 := pl_at2 (by norm_num) (by norm_num)
lemma uA3 : uA 3 = 4/5 + 1443/20 := pl_at3 (by norm_num) (by norm_num)
lemma uB0 : uB 0 = 3/4 := pl_at0 (by norm_num) (by norm_num)
lemma uB1 : uB 1 = 3/4 + 2331/2000 := pl_at1 (by norm_num) (by norm_num)
lemma uB2 : uB 2 = 3/4 + 1221/200 := pl_at2 (by norm_num) (by norm_num)
lemma uB3 : uB 3 = 3/4 + 2331/20 := pl_at3 (by norm_num) (by norm_num)
lemma uC0 : uC 0 = 9/20 := pl_at0 (by norm_num) (by norm_num)
lemma uC1 : uC 1 = 9/20 + 111/250 := pl_at1 (by norm_num) (by norm_num)
lemma uC2 : uC 2 = 9/20 + 2553/200 := pl_at2 (by norm_num) (by norm_num)
lemma uC3 : uC 3 = 9/20 + 1221/10 := pl_at3 (by norm_num) (by norm_num)
lemma uD0 : uD 0 = 7/10 := pl_at0 (by norm_num) (by norm_num)
lemma uD1 : uD 1 = 7/10 + 333/400 := pl_at1 (by norm_num) (by norm_num)
lemma uD2 : uD 2 = 7/10 + 111/8 := pl_at2 (by norm_num) (by norm_num)
lemma uD3 : uD 3 = 7/10 + 111/2 := pl_at3 (by norm_num) (by norm_num)

/-- chord property of a utility on the three atoms. -/
def Chord (u : ℝ → ℝ) : Prop :=
  (∀ y, 0 ≤ y → y ≤ 1 → u y ≤ u 0 + (u 1 - u 0) * y) ∧
  (∀ y, 0 ≤ y → y ≤ 2 → u y ≤ u 0 + (u 2 - u 0) / 2 * y) ∧
  (∀ y, 0 ≤ y → y ≤ 3 → u y ≤ u 0 + (u 3 - u 0) / 3 * y)

lemma chord_uA : Chord uA := by
  refine ⟨fun y h0 h1 => ?_, fun y h0 h1 => ?_, fun y h0 h1 => ?_⟩ <;>
  · simp only [uA0, uA1, uA2, uA3]; unfold uA pl
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)

lemma chord_uB : Chord uB := by
  refine ⟨fun y h0 h1 => ?_, fun y h0 h1 => ?_, fun y h0 h1 => ?_⟩ <;>
  · simp only [uB0, uB1, uB2, uB3]; unfold uB pl
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)

lemma chord_uC : Chord uC := by
  refine ⟨fun y h0 h1 => ?_, fun y h0 h1 => ?_, fun y h0 h1 => ?_⟩ <;>
  · simp only [uC0, uC1, uC2, uC3]; unfold uC pl
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)

lemma chord_uD : Chord uD := by
  refine ⟨fun y h0 h1 => ?_, fun y h0 h1 => ?_, fun y h0 h1 => ?_⟩ <;>
  · simp only [uD0, uD1, uD2, uD3]; unfold uD pl
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)

/-! ### Cheap sets from the ER bands (copied from haiku/seekR, `Setup` replaced by `Setup3`) -/

section Bands

variable {Ω : Type*} [MeasurableSpace Ω]

lemma tile_unique (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (ha : ∀ j, 0 ≤ a j)
    (hsum : ∑ k ∈ range n, a k = 1) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃! i, i < n ∧ ∑ k ∈ range i, a k < u ∧ u ≤ ∑ k ∈ range (i+1), a k := by
  classical
  have hmono : ∀ i i', i ≤ i' → ∑ k ∈ range i, a k ≤ ∑ k ∈ range i', a k := fun i i' h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun k _ _ => ha k)
  have hHL : ∀ i i', i < i' → ∑ k ∈ range (i+1), a k ≤ ∑ k ∈ range i', a k := fun i i' h =>
    hmono _ _ h
  have hpn : u ≤ ∑ k ∈ range (n-1+1), a k := by
    have e : n - 1 + 1 = n := by omega
    rw [e, hsum]; exact hu1
  have hex : ∃ i, u ≤ ∑ k ∈ range (i+1), a k := ⟨n-1, hpn⟩
  have key : ∃ m, m < n ∧ u ≤ ∑ k ∈ range (m+1), a k ∧
      ∀ k < m, ¬ u ≤ ∑ k' ∈ range (k+1), a k' := by
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have := Nat.find_min' hex hpn
    omega
  obtain ⟨m, hmn, hm, hmin⟩ := key
  have hlow : ∑ k ∈ range m, a k < u := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]; simpa using hu0
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hnot := hmin k (by omega)
      rw [hk]
      exact not_le.mp hnot
  refine ⟨m, ⟨hmn, hlow, hm⟩, ?_⟩
  rintro i ⟨hin, hi1, hi2⟩
  rcases lt_trichotomy i m with h | h | h
  · exfalso; have := hHL i m h; linarith
  · exact h
  · exfalso; have := hHL m i h; linarith

lemma mass_B (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup3 P X U)
    (a : ℕ → ℝ) (n : ℕ) (ha : ∀ j, 0 ≤ a j) (hsum : ∑ k ∈ range n, a k = 1)
    (x : ℝ) (i : ℕ) (hi : i < n) :
    P.real ({ω | ∑ k ∈ range i, a k < U ω ∧ U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x})
      = a i * P.real {ω | X ω = x} := by
  have hA : MeasurableSet {ω | X ω = x} := hS.Xmeas (measurableSet_singleton x)
  have hHa : ∑ k ∈ range (i+1), a k = ∑ k ∈ range i, a k + a i := Finset.sum_range_succ _ _
  have hL0 : 0 ≤ ∑ k ∈ range i, a k := Finset.sum_nonneg (fun k _ => ha k)
  have hH1 : ∑ k ∈ range (i+1), a k ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show i + 1 ≤ n from hi))
      (fun k _ _ => ha k)
  have hLH : ∑ k ∈ range i, a k ≤ ∑ k ∈ range (i+1), a k := by
    rw [hHa]; linarith [ha i]
  have hsub : {ω | U ω ≤ ∑ k ∈ range i, a k} ∩ {ω | X ω = x} ⊆
      {ω | U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x} := fun ω hω =>
    ⟨le_trans hω.1 hLH, hω.2⟩
  have hMeasL : MeasurableSet ({ω | U ω ≤ ∑ k ∈ range i, a k} ∩ {ω | X ω = x}) :=
    (measurableSet_le hS.Umeas measurable_const).inter hA
  have hT : {ω | ∑ k ∈ range i, a k < U ω ∧ U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x}
      = ({ω | U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x}) \
        ({ω | U ω ≤ ∑ k ∈ range i, a k} ∩ {ω | X ω = x}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_diff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, fun h => absurd h.1 (not_le.mpr h1)⟩
    · rintro ⟨⟨h2, h3⟩, h⟩
      exact ⟨⟨not_le.mp (fun hh => h ⟨hh, h3⟩), h2⟩, h3⟩
  have e1 := hS.Uind _ ⟨le_trans hL0 hLH, hH1⟩ x
  have e0 := hS.Uind _ ⟨hL0, le_trans hLH hH1⟩ x
  rw [hT, measureReal_sdiff hsub hMeasL, e1, e0, hHa]
  ring

lemma cheap_subset (f : ℕ → ℝ) : ∀ (k : ℕ) (s : Finset ℕ), s.card = k → ∀ m ≤ k,
    ∃ S ⊆ s, S.card = m ∧ (k:ℝ) * ∑ j ∈ S, f j ≤ m * ∑ j ∈ s, f j := by
  intro k
  induction k with
  | zero =>
    intro s hs m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ k ih =>
    intro s hs m hm
    rcases Nat.lt_or_ge m (k+1) with hlt | hge
    · have hne : s.Nonempty := by rw [← Finset.card_pos, hs]; omega
      obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image s f hne
      have hcard : (s.erase a).card = k := by rw [Finset.card_erase_of_mem ha, hs]; rfl
      obtain ⟨S, hS, hSc, hSle⟩ := ih (s.erase a) hcard m (by omega)
      refine ⟨S, hS.trans (Finset.erase_subset a s), hSc, ?_⟩
      have hsum : ∑ j ∈ s, f j = f a + ∑ j ∈ s.erase a, f j := (Finset.add_sum_erase s f ha).symm
      have hSa : ∑ j ∈ S, f j ≤ S.card • f a :=
        Finset.sum_le_card_nsmul S f (f a) (fun j hj => hamax j (Finset.mem_of_mem_erase (hS hj)))
      rw [hSc, nsmul_eq_mul] at hSa
      rw [hsum]; push_cast
      nlinarith
    · have hm' : m = k+1 := by omega
      subst hm'
      exact ⟨s, subset_refl _, hs, le_refl _⟩

lemma cheap_set (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup3 P X U)
    {ψ : Ω → ℝ} (hψi : Integrable ψ P) (hψ0 : ∀ᵐ ω ∂P, 0 ≤ ψ ω) (x : ℝ)
    (N m : ℕ) (hN : 1 ≤ N) (hm : m ≤ N) :
    ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ {ω | X ω = x} ∧
      P.real G = (m:ℝ) / N * P.real {ω | X ω = x} ∧
      ∫ ω in G, ψ ω ∂P ≤ (m:ℝ) / N * ∫ ω in {ω | X ω = x}, ψ ω ∂P := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  set a : ℕ → ℝ := fun _ => 1 / (N:ℝ) with ha_def
  have ha0 : ∀ j, 0 ≤ a j := fun j => by simp only [ha_def]; positivity
  have hsum : ∑ k ∈ range N, a k = 1 := by
    simp only [ha_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  set B : ℕ → Set Ω := fun j =>
    {ω | ∑ k ∈ range j, a k < U ω ∧ U ω ≤ ∑ k ∈ range (j+1), a k} ∩ {ω | X ω = x} with hB
  have hA : MeasurableSet {ω | X ω = x} := hS.Xmeas (measurableSet_singleton x)
  have hBm : ∀ j, MeasurableSet (B j) := fun j =>
    ((measurableSet_lt measurable_const hS.Umeas).inter
      (measurableSet_le hS.Umeas measurable_const)).inter hA
  have hBsub : ∀ j, B j ⊆ {ω | X ω = x} := fun j => Set.inter_subset_right
  have hBmass : ∀ j < N, P.real (B j) = 1 / (N:ℝ) * P.real {ω | X ω = x} := fun j hj =>
    mass_B P hS a N ha0 hsum x j hj
  have hdisj : Set.Pairwise (↑(range N) : Set ℕ) (Function.onFun Disjoint B) := by
    intro j hj j' hj' hne
    show Disjoint (B j) (B j')
    rw [Set.disjoint_left]
    intro ω h1 h2
    have hjN : j < N := by simpa using hj
    have hj'N : j' < N := by simpa using hj'
    have h1' : ∑ k ∈ range j, a k < U ω ∧ U ω ≤ ∑ k ∈ range (j+1), a k := h1.1
    have h2' : ∑ k ∈ range j', a k < U ω ∧ U ω ≤ ∑ k ∈ range (j'+1), a k := h2.1
    have hlo : 0 ≤ ∑ k ∈ range j, a k := Finset.sum_nonneg (fun k _ => ha0 k)
    have hhi : ∑ k ∈ range (j+1), a k ≤ 1 := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun k _ _ => ha0 k)
    obtain ⟨i, _, hu⟩ := tile_unique a N hN ha0 hsum (U ω) (by linarith [h1'.1])
      (by linarith [h1'.2])
    exact hne ((hu j ⟨hjN, h1'.1, h1'.2⟩).trans (hu j' ⟨hj'N, h2'.1, h2'.2⟩).symm)
  have hIO : ∀ s, IntegrableOn ψ s P := fun s => hψi.integrableOn
  have htot : ∑ j ∈ range N, ∫ ω in B j, ψ ω ∂P ≤ ∫ ω in {ω | X ω = x}, ψ ω ∂P := by
    rw [← integral_biUnion_finset (range N) (fun j _ => hBm j) hdisj (fun j _ => hIO _)]
    apply setIntegral_mono_set (hIO _) (ae_restrict_of_ae hψ0)
    exact ae_of_all _ (fun ω hω => by
      simp only [Set.mem_iUnion] at hω
      obtain ⟨j, _, hj⟩ := hω
      exact hBsub j hj)
  obtain ⟨S, hSsub, hScard, hSle⟩ :=
    cheap_subset (fun j => ∫ ω in B j, ψ ω ∂P) N (range N) (Finset.card_range N) m hm
  have hdisjS : Set.Pairwise (↑S : Set ℕ) (Function.onFun Disjoint B) :=
    hdisj.mono (Finset.coe_subset.mpr hSsub)
  refine ⟨⋃ j ∈ S, B j, Finset.measurableSet_biUnion S (fun j _ => hBm j),
    Set.iUnion₂_subset (fun j _ => hBsub j), ?_, ?_⟩
  · rw [measureReal_biUnion_finset hdisjS (fun j _ => hBm j) (fun j _ => measure_ne_top P _)]
    rw [Finset.sum_congr rfl (fun j hj => hBmass j (Finset.mem_range.mp (hSsub hj))),
      Finset.sum_const, hScard, nsmul_eq_mul]
    ring
  · rw [integral_biUnion_finset S (fun j _ => hBm j) hdisjS (fun j _ => hIO _)]
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h2 := mul_le_mul_of_nonneg_left htot hm0
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    nlinarith

end Bands

/-! ### Chord bound and reachability for one agent -/

section Agent

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `M_k(Z) = E[Z 1{X = k}]`. -/
noncomputable def Mk (P : Measure Ω) (X Z : Ω → ℝ) (k : ℝ) : ℝ :=
  ∫ ω, {ω | X ω = k}.indicator Z ω ∂P

lemma choice_int (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : ∀ ω, X ω = 1 ∨ X ω = 2 ∨ X ω = 3) (hZ : Choice P X Z) : Integrable Z P :=
  Integrable.of_bound hZ.1.aestronglyMeasurable 3 (by
    filter_upwards [hZ.2] with ω hω
    have hx : X ω ≤ 3 := by rcases hX ω with h | h | h <;> linarith
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2])

lemma comp_int (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : ∀ ω, X ω = 1 ∨ X ω = 2 ∨ X ω = 3) (hZ : Choice P X Z) {u : ℝ → ℝ}
    (hu : Continuous u) : Integrable (fun ω => u (Z ω)) P := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 3)).exists_bound_of_continuousOn
    hu.continuousOn
  refine Integrable.of_bound (hu.measurable.comp hZ.1).aestronglyMeasurable C ?_
  filter_upwards [hZ.2] with ω hω
  have hx : X ω ≤ 3 := by rcases hX ω with h | h | h <;> linarith
  exact hC (Z ω) ⟨hω.1, by linarith [hω.2]⟩

lemma Mk_bounds (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hX : ∀ ω, X ω = 1 ∨ X ω = 2 ∨ X ω = 3) (hZ : Choice P X Z) (k : ℝ) :
    0 ≤ Mk P X Z k ∧ Mk P X Z k ≤ k * P.real {ω | X ω = k} := by
  have hA : MeasurableSet {ω | X ω = k} := hXm (measurableSet_singleton k)
  have hZi := choice_int P hX hZ
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hZ.2] with ω hω
    by_cases h : ω ∈ {ω | X ω = k}
    · rw [Set.indicator_of_mem h]; exact hω.1
    · rw [Set.indicator_of_notMem h]; simp
  · have h := integral_mono_ae (hZi.indicator hA) ((integrable_const k).indicator hA)
      (show (fun ω => {ω | X ω = k}.indicator Z ω) ≤ᵐ[P]
          (fun ω => {ω | X ω = k}.indicator (fun _ => k) ω) from by
        filter_upwards [hZ.2] with ω hω
        by_cases h : ω ∈ {ω | X ω = k}
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          have : X ω = k := h
          linarith [hω.2]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h])
    rw [integral_indicator_const k hA, smul_eq_mul, mul_comm] at h
    exact h

lemma integral_add3 (P : Measure Ω) {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hh : Integrable h P) :
    ∫ ω, (f ω + g ω + h ω) ∂P = ∫ ω, f ω ∂P + ∫ ω, g ω ∂P + ∫ ω, h ω ∂P := by
  have hfg : Integrable (fun ω => f ω + g ω) P := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

/-- the chord bound: `E u(Z) ≤ u(0) + Σ_k (u(k) - u(0))/k · E[Z 1{X=k}]`. -/
lemma chord_int (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hX : ∀ ω, X ω = 1 ∨ X ω = 2 ∨ X ω = 3) (hZ : Choice P X Z) {u : ℝ → ℝ}
    (hu : Continuous u) (hc : Chord u) :
    ∫ ω, u (Z ω) ∂P ≤ u 0 + (u 1 - u 0) * Mk P X Z 1 + (u 2 - u 0) / 2 * Mk P X Z 2
      + (u 3 - u 0) / 3 * Mk P X Z 3 := by
  have hA1 : MeasurableSet {ω | X ω = 1} := hXm (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hXm (measurableSet_singleton 2)
  have hA3 : MeasurableSet {ω | X ω = 3} := hXm (measurableSet_singleton 3)
  have hZi := choice_int P hX hZ
  have i1 := (hZi.indicator hA1).const_mul (u 1 - u 0)
  have i2 := (hZi.indicator hA2).const_mul ((u 2 - u 0) / 2)
  have i3 := (hZi.indicator hA3).const_mul ((u 3 - u 0) / 3)
  have i123 : Integrable (fun ω => (u 1 - u 0) * {ω | X ω = 1}.indicator Z ω
      + (u 2 - u 0) / 2 * {ω | X ω = 2}.indicator Z ω
      + (u 3 - u 0) / 3 * {ω | X ω = 3}.indicator Z ω) P := (i1.add i2).add i3
  have hR : Integrable (fun ω => u 0 + ((u 1 - u 0) * {ω | X ω = 1}.indicator Z ω
      + (u 2 - u 0) / 2 * {ω | X ω = 2}.indicator Z ω
      + (u 3 - u 0) / 3 * {ω | X ω = 3}.indicator Z ω)) P :=
    (integrable_const _).add i123
  have hle := integral_mono_ae (comp_int P hX hZ hu) hR (by
    filter_upwards [hZ.2] with ω hω
    obtain ⟨c1, c2, c3⟩ := hc
    rcases hX ω with h | h | h
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h]
      norm_num
      have := c1 (Z ω) hω.1 (by linarith [hω.2])
      linarith
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h]
      norm_num
      have := c2 (Z ω) hω.1 (by linarith [hω.2])
      linarith
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h]
      norm_num
      have := c3 (Z ω) hω.1 (by linarith [hω.2])
      linarith)
  rw [integral_add (integrable_const _) i123, integral_add3 P i1 i2 i3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const] at hle
  simp only [probReal_univ, one_smul] at hle
  unfold Mk
  linarith

lemma three_ind (G1 G2 G3 : Set Ω) (h12 : ∀ ω, ω ∈ G1 → ω ∉ G2) (h13 : ∀ ω, ω ∈ G1 → ω ∉ G3)
    (h23 : ∀ ω, ω ∈ G2 → ω ∉ G3) (f : ℝ → ℝ) (ω : Ω) :
    f (G1.indicator (fun _ => (1:ℝ)) ω + G2.indicator (fun _ => (2:ℝ)) ω
        + G3.indicator (fun _ => (3:ℝ)) ω)
      = f 0 + (G1.indicator (fun _ => f 1 - f 0) ω + G2.indicator (fun _ => f 2 - f 0) ω
        + G3.indicator (fun _ => f 3 - f 0) ω) := by
  by_cases g1 : ω ∈ G1
  · simp [Set.indicator_of_mem g1, Set.indicator_of_notMem (h12 ω g1),
      Set.indicator_of_notMem (h13 ω g1)]
  · by_cases g2 : ω ∈ G2
    · simp [Set.indicator_of_mem g2, Set.indicator_of_notMem g1,
        Set.indicator_of_notMem (h23 ω g2)]
    · by_cases g3 : ω ∈ G3
      · simp [Set.indicator_of_mem g3, Set.indicator_of_notMem g1, Set.indicator_of_notMem g2]
      · simp [Set.indicator_of_notMem g1, Set.indicator_of_notMem g2, Set.indicator_of_notMem g3]

lemma three_psi (G1 G2 G3 : Set Ω) (h12 : ∀ ω, ω ∈ G1 → ω ∉ G2) (h13 : ∀ ω, ω ∈ G1 → ω ∉ G3)
    (h23 : ∀ ω, ω ∈ G2 → ω ∉ G3) (ψ : Ω → ℝ) (ω : Ω) :
    ψ ω * (G1.indicator (fun _ => (1:ℝ)) ω + G2.indicator (fun _ => (2:ℝ)) ω
        + G3.indicator (fun _ => (3:ℝ)) ω)
      = G1.indicator ψ ω + G2.indicator (fun ω => 2 * ψ ω) ω
        + G3.indicator (fun ω => 3 * ψ ω) ω := by
  by_cases g1 : ω ∈ G1
  · simp [Set.indicator_of_mem g1, Set.indicator_of_notMem (h12 ω g1),
      Set.indicator_of_notMem (h13 ω g1)]
  · by_cases g2 : ω ∈ G2
    · simp [Set.indicator_of_mem g2, Set.indicator_of_notMem g1,
        Set.indicator_of_notMem (h23 ω g2)]; ring
    · by_cases g3 : ω ∈ G3
      · simp [Set.indicator_of_mem g3, Set.indicator_of_notMem g1, Set.indicator_of_notMem g2]
        ring
      · simp [Set.indicator_of_notMem g1, Set.indicator_of_notMem g2, Set.indicator_of_notMem g3]

set_option maxHeartbeats 2000000 in
/-- reachability: every reduced bundle `q` affordable at the reduced prices
`(I1, 2 I2, 3 I3)` (`I_k = ∫_{X=k} ψ`) has reduced value at most the market optimum `W`. -/
lemma reach3 (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup3 P X U)
    {ψ : Ω → ℝ} (hψi : Integrable ψ P) (hψ0 : ∀ᵐ ω ∂P, 0 ≤ ψ ω) {f g : ℝ → ℝ}
    (hf1 : f 0 ≤ f 1) (hf2 : f 0 ≤ f 2) (hf3 : f 0 ≤ f 3)
    (hg1 : g 0 ≤ g 1) (hg2 : g 0 ≤ g 2) (hg3 : g 0 ≤ g 3) {b W : ℝ}
    (hW : ∀ Z : Ω → ℝ, Choice P X Z → ∫ ω, ψ ω * Z ω ∂P ≤ b → UU P f g Z ≤ W)
    (q0 q1 q2 : ℝ) (hq0 : 0 ≤ q0) (hq0' : q0 ≤ 1) (hq1 : 0 ≤ q1) (hq1' : q1 ≤ 1)
    (hq2 : 0 ≤ q2) (hq2' : q2 ≤ 1)
    (hb : (∫ ω in {ω | X ω = 1}, ψ ω ∂P) * q0 + (2 * ∫ ω in {ω | X ω = 2}, ψ ω ∂P) * q1
      + (3 * ∫ ω in {ω | X ω = 3}, ψ ω ∂P) * q2 ≤ b) :
    max (f 0 + (f 1 - f 0) * (100/111) * q0 + (f 2 - f 0) * (10/111) * q1
          + (f 3 - f 0) * (1/111) * q2)
        (g 0 + (g 1 - g 0) * (100/111) * q0 + (g 2 - g 0) * (10/111) * q1
          + (g 3 - g 0) * (1/111) * q2) ≤ W := by
  set I1 := ∫ ω in {ω | X ω = 1}, ψ ω ∂P with hI1
  set I2 := ∫ ω in {ω | X ω = 2}, ψ ω ∂P with hI2
  set I3 := ∫ ω in {ω | X ω = 3}, ψ ω ∂P with hI3
  have hI1n : 0 ≤ I1 := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hI2n : 0 ≤ I2 := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hI3n : 0 ≤ I3 := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  set K : ℝ := (f 1 - f 0) * (100/111) + (f 2 - f 0) * (10/111) + (f 3 - f 0) * (1/111)
    + ((g 1 - g 0) * (100/111) + (g 2 - g 0) * (10/111) + (g 3 - g 0) * (1/111)) + 1 with hK
  have hKpos : 0 < K := by rw [hK]; linarith
  by_contra hcon
  push_neg at hcon
  set V := max (f 0 + (f 1 - f 0) * (100/111) * q0 + (f 2 - f 0) * (10/111) * q1
          + (f 3 - f 0) * (1/111) * q2)
        (g 0 + (g 1 - g 0) * (100/111) * q0 + (g 2 - g 0) * (10/111) * q1
          + (g 3 - g 0) * (1/111) * q2) with hV
  set d := V - W with hd
  have hdpos : 0 < d := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (K / d)
  have hNpos : (0:ℝ) < N := lt_trans (div_pos hKpos hdpos) hN
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hNpos; simp at hNpos
    · exact h
  set e : ℝ := 1 / (N:ℝ) with he
  have he0 : 0 < e := by rw [he]; positivity
  have hNe : (N:ℝ) * e = 1 := by rw [he]; field_simp
  have hKe : K * e < d := by
    have : K < N * d := (div_lt_iff₀ hdpos).mp hN
    nlinarith
  -- floors
  set m0 := ⌊q0 * N⌋₊ with hm0
  set m1 := ⌊q1 * N⌋₊ with hm1
  set m2 := ⌊q2 * N⌋₊ with hm2
  have hf0' : (m0:ℝ) ≤ q0 * N := Nat.floor_le (mul_nonneg hq0 hNpos.le)
  have hf1' : (m1:ℝ) ≤ q1 * N := Nat.floor_le (mul_nonneg hq1 hNpos.le)
  have hf2' : (m2:ℝ) ≤ q2 * N := Nat.floor_le (mul_nonneg hq2 hNpos.le)
  have hg0' : q0 * N < m0 + 1 := Nat.lt_floor_add_one _
  have hg1' : q1 * N < m1 + 1 := Nat.lt_floor_add_one _
  have hg2' : q2 * N < m2 + 1 := Nat.lt_floor_add_one _
  have hm0N : m0 ≤ N := by
    have := mul_le_mul_of_nonneg_right hq0' hNpos.le
    have : (m0:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hm1N : m1 ≤ N := by
    have := mul_le_mul_of_nonneg_right hq1' hNpos.le
    have : (m1:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hm2N : m2 ≤ N := by
    have := mul_le_mul_of_nonneg_right hq2' hNpos.le
    have : (m2:ℝ) ≤ N := by linarith
    exact_mod_cast this
  set r0 : ℝ := (m0:ℝ) * e with hr0
  set r1 : ℝ := (m1:ℝ) * e with hr1
  set r2 : ℝ := (m2:ℝ) * e with hr2
  have hr0d : (m0:ℝ) / N = r0 := by rw [hr0, he]; ring
  have hr1d : (m1:ℝ) / N = r1 := by rw [hr1, he]; ring
  have hr2d : (m2:ℝ) / N = r2 := by rw [hr2, he]; ring
  have hq0r : q0 * N * e = q0 := by rw [mul_assoc, hNe, mul_one]
  have hq1r : q1 * N * e = q1 := by rw [mul_assoc, hNe, mul_one]
  have hq2r : q2 * N * e = q2 := by rw [mul_assoc, hNe, mul_one]
  have hr0le : r0 ≤ q0 := by
    have := mul_le_mul_of_nonneg_right hf0' he0.le; rw [hq0r] at this; exact this
  have hr1le : r1 ≤ q1 := by
    have := mul_le_mul_of_nonneg_right hf1' he0.le; rw [hq1r] at this; exact this
  have hr2le : r2 ≤ q2 := by
    have := mul_le_mul_of_nonneg_right hf2' he0.le; rw [hq2r] at this; exact this
  have hr0lt : q0 < r0 + e := by
    have := mul_lt_mul_of_pos_right hg0' he0; rw [hq0r] at this; linarith
  have hr1lt : q1 < r1 + e := by
    have := mul_lt_mul_of_pos_right hg1' he0; rw [hq1r] at this; linarith
  have hr2lt : q2 < r2 + e := by
    have := mul_lt_mul_of_pos_right hg2' he0; rw [hq2r] at this; linarith
  obtain ⟨G1, hG1m, hG1s, hG1P, hG1c⟩ := cheap_set P hS hψi hψ0 1 N m0 hN1 hm0N
  obtain ⟨G2, hG2m, hG2s, hG2P, hG2c⟩ := cheap_set P hS hψi hψ0 2 N m1 hN1 hm1N
  obtain ⟨G3, hG3m, hG3s, hG3P, hG3c⟩ := cheap_set P hS hψi hψ0 3 N m2 hN1 hm2N
  rw [hr0d, hS.Xlaw1] at hG1P
  rw [hr1d, hS.Xlaw2] at hG2P
  rw [hr2d, hS.Xlaw3] at hG3P
  rw [hr0d] at hG1c
  rw [hr1d] at hG2c
  rw [hr2d] at hG3c
  have h12 : ∀ ω, ω ∈ G1 → ω ∉ G2 := by
    intro ω h1 h2
    have e1 : X ω = 1 := hG1s h1
    have e2 : X ω = 2 := hG2s h2
    rw [e1] at e2; norm_num at e2
  have h13 : ∀ ω, ω ∈ G1 → ω ∉ G3 := by
    intro ω h1 h2
    have e1 : X ω = 1 := hG1s h1
    have e2 : X ω = 3 := hG3s h2
    rw [e1] at e2; norm_num at e2
  have h23 : ∀ ω, ω ∈ G2 → ω ∉ G3 := by
    intro ω h1 h2
    have e1 : X ω = 2 := hG2s h1
    have e2 : X ω = 3 := hG3s h2
    rw [e1] at e2; norm_num at e2
  set Z : Ω → ℝ := fun ω => G1.indicator (fun _ => (1:ℝ)) ω + G2.indicator (fun _ => (2:ℝ)) ω
    + G3.indicator (fun _ => (3:ℝ)) ω with hZ
  have hZch : Choice P X Z := by
    refine ⟨((measurable_const.indicator hG1m).add (measurable_const.indicator hG2m)).add
      (measurable_const.indicator hG3m), ae_of_all _ (fun ω => ?_)⟩
    simp only [hZ]
    by_cases g1 : ω ∈ G1
    · have e1 : X ω = 1 := hG1s g1
      simp [Set.indicator_of_mem g1, Set.indicator_of_notMem (h12 ω g1),
        Set.indicator_of_notMem (h13 ω g1), e1]
    · by_cases g2 : ω ∈ G2
      · have e2 : X ω = 2 := hG2s g2
        simp [Set.indicator_of_mem g2, Set.indicator_of_notMem g1,
          Set.indicator_of_notMem (h23 ω g2), e2]
      · by_cases g3 : ω ∈ G3
        · have e3 : X ω = 3 := hG3s g3
          simp [Set.indicator_of_mem g3, Set.indicator_of_notMem g1,
            Set.indicator_of_notMem g2, e3]
        · simp [Set.indicator_of_notMem g1, Set.indicator_of_notMem g2,
            Set.indicator_of_notMem g3]
          rcases hS.Xval ω with h | h | h <;> rw [h] <;> norm_num
  have hcost : ∫ ω, ψ ω * Z ω ∂P
      = ∫ ω in G1, ψ ω ∂P + 2 * ∫ ω in G2, ψ ω ∂P + 3 * ∫ ω in G3, ψ ω ∂P := by
    rw [integral_congr_ae (ae_of_all _ (fun ω => three_psi G1 G2 G3 h12 h13 h23 ψ ω)),
      integral_add3 P (hψi.indicator hG1m) ((hψi.const_mul 2).indicator hG2m)
        ((hψi.const_mul 3).indicator hG3m),
      integral_indicator hG1m, integral_indicator hG2m, integral_indicator hG3m,
      integral_const_mul, integral_const_mul]
  have hbudZ : ∫ ω, ψ ω * Z ω ∂P ≤ b := by
    rw [hcost]
    have k1 : r0 * I1 ≤ q0 * I1 := mul_le_mul_of_nonneg_right hr0le hI1n
    have k2 : r1 * I2 ≤ q1 * I2 := mul_le_mul_of_nonneg_right hr1le hI2n
    have k3 : r2 * I3 ≤ q2 * I3 := mul_le_mul_of_nonneg_right hr2le hI3n
    linarith
  have hUZ := hW Z hZch hbudZ
  have hint : ∀ h : ℝ → ℝ, ∫ ω, h (Z ω) ∂P
      = h 0 + ((h 1 - h 0) * P.real G1 + (h 2 - h 0) * P.real G2 + (h 3 - h 0) * P.real G3) := by
    intro h
    have j1 : Integrable (G1.indicator (fun _ => h 1 - h 0)) P := (integrable_const _).indicator hG1m
    have j2 : Integrable (G2.indicator (fun _ => h 2 - h 0)) P := (integrable_const _).indicator hG2m
    have j3 : Integrable (G3.indicator (fun _ => h 3 - h 0)) P := (integrable_const _).indicator hG3m
    have j123 : Integrable (fun ω => G1.indicator (fun _ => h 1 - h 0) ω
        + G2.indicator (fun _ => h 2 - h 0) ω + G3.indicator (fun _ => h 3 - h 0) ω) P :=
      (j1.add j2).add j3
    rw [integral_congr_ae (ae_of_all _ (fun ω => three_ind G1 G2 G3 h12 h13 h23 h ω)),
      integral_add (integrable_const _) j123, integral_add3 P j1 j2 j3,
      integral_indicator_const _ hG1m, integral_indicator_const _ hG2m,
      integral_indicator_const _ hG3m, integral_const]
    simp only [probReal_univ, one_smul, smul_eq_mul]
    ring
  have hUt : UU P f g Z = max (f 0 + ((f 1 - f 0) * (r0 * (100/111)) + (f 2 - f 0) * (r1 * (10/111))
        + (f 3 - f 0) * (r2 * (1/111))))
      (g 0 + ((g 1 - g 0) * (r0 * (100/111)) + (g 2 - g 0) * (r1 * (10/111))
        + (g 3 - g 0) * (r2 * (1/111)))) := by
    unfold UU; rw [hint f, hint g, hG1P, hG2P, hG3P]
  rw [hUt] at hUZ
  have hA := le_max_left (f 0 + ((f 1 - f 0) * (r0 * (100/111)) + (f 2 - f 0) * (r1 * (10/111))
        + (f 3 - f 0) * (r2 * (1/111))))
      (g 0 + ((g 1 - g 0) * (r0 * (100/111)) + (g 2 - g 0) * (r1 * (10/111))
        + (g 3 - g 0) * (r2 * (1/111))))
  have hB := le_max_right (f 0 + ((f 1 - f 0) * (r0 * (100/111)) + (f 2 - f 0) * (r1 * (10/111))
        + (f 3 - f 0) * (r2 * (1/111))))
      (g 0 + ((g 1 - g 0) * (r0 * (100/111)) + (g 2 - g 0) * (r1 * (10/111))
        + (g 3 - g 0) * (r2 * (1/111))))
  have e0 : q0 - r0 ≤ e := by linarith
  have e1 : q1 - r1 ≤ e := by linarith
  have e2 : q2 - r2 ≤ e := by linarith
  have pf : (f 1 - f 0) * (q0 - r0) + (f 2 - f 0) * (q1 - r1) * (1/10) + (f 3 - f 0) * (q2 - r2) * (1/100)
      ≤ ((f 1 - f 0) + (f 2 - f 0) * (1/10) + (f 3 - f 0) * (1/100)) * e := by
    have := mul_le_mul_of_nonneg_left e0 (sub_nonneg.2 hf1)
    have := mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 hf2)
    have := mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 hf3)
    linarith
  have pg : (g 1 - g 0) * (q0 - r0) + (g 2 - g 0) * (q1 - r1) * (1/10) + (g 3 - g 0) * (q2 - r2) * (1/100)
      ≤ ((g 1 - g 0) + (g 2 - g 0) * (1/10) + (g 3 - g 0) * (1/100)) * e := by
    have := mul_le_mul_of_nonneg_left e0 (sub_nonneg.2 hg1)
    have := mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 hg2)
    have := mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 hg3)
    linarith
  have hfe : 0 ≤ ((f 1 - f 0) + (f 2 - f 0) * (1/10) + (f 3 - f 0) * (1/100)) * e := by
    apply mul_nonneg _ he0.le; linarith
  have hge : 0 ≤ ((g 1 - g 0) + (g 2 - g 0) * (1/10) + (g 3 - g 0) * (1/100)) * e := by
    apply mul_nonneg _ he0.le; linarith
  have hKe' : (100/111) * (((f 1 - f 0) + (f 2 - f 0) * (1/10) + (f 3 - f 0) * (1/100)) * e)
      + (100/111) * (((g 1 - g 0) + (g 2 - g 0) * (1/10) + (g 3 - g 0) * (1/100)) * e) ≤ K * e := by
    rw [hK]; linarith
  have hVlt : V < W + d := by
    rw [hV]
    apply max_lt
    · linarith
    · linarith
  linarith

/-- an optimal reduced bundle cannot leave budget slack (the utility increases in every
coordinate and the full bundle costs at least the budget). -/
lemma no_slack {u0 u1 u2 W : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {a0 a1 a2 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hW : W ≤ u0 + u1 + u2)
    (ha0 : 0 ≤ a0) (ha0' : a0 ≤ 1) (ha1 : 0 ≤ a1) (ha1' : a1 ≤ 1) (ha2 : 0 ≤ a2) (ha2' : a2 ≤ 1)
    (hs : u0*a0 + u1*a1 + u2*a2 < W)
    (hopt : ∀ r0 r1 r2 : ℝ, 0 ≤ r0 → r0 ≤ 1 → 0 ≤ r1 → r1 ≤ 1 → 0 ≤ r2 → r2 ≤ 1 →
      u0*r0 + u1*r1 + u2*r2 ≤ W → F r0 r1 r2 ≤ F a0 a1 a2)
    (hm0 : ∀ x y z ε, 0 < ε → F x y z < F (x + ε) y z)
    (hm1 : ∀ x y z ε, 0 < ε → F x y z < F x (y + ε) z)
    (hm2 : ∀ x y z ε, 0 < ε → F x y z < F x y (z + ε)) : False := by
  set s := W - (u0*a0 + u1*a1 + u2*a2) with hsd
  have hs0 : 0 < s := by linarith
  have e0 : a0 = 1 := by
    by_contra hne
    have hlt : a0 < 1 := lt_of_le_of_ne ha0' hne
    set ε := min (1 - a0) (s / (u0 + 1)) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (div_pos hs0 (by linarith))
    have hεa : ε ≤ 1 - a0 := min_le_left _ _
    have hεb : (u0 + 1) * ε ≤ (u0 + 1) * (s / (u0 + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have hss : (u0 + 1) * (s / (u0 + 1)) = s := by field_simp
    have := hopt (a0 + ε) a1 a2 (by linarith) (by linarith) ha1 ha1' ha2 ha2' (by nlinarith)
    have := hm0 a0 a1 a2 ε hε0
    linarith
  have e1 : a1 = 1 := by
    by_contra hne
    have hlt : a1 < 1 := lt_of_le_of_ne ha1' hne
    set ε := min (1 - a1) (s / (u1 + 1)) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (div_pos hs0 (by linarith))
    have hεa : ε ≤ 1 - a1 := min_le_left _ _
    have hεb : (u1 + 1) * ε ≤ (u1 + 1) * (s / (u1 + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have hss : (u1 + 1) * (s / (u1 + 1)) = s := by field_simp
    have := hopt a0 (a1 + ε) a2 ha0 ha0' (by linarith) (by linarith) ha2 ha2' (by nlinarith)
    have := hm1 a0 a1 a2 ε hε0
    linarith
  have e2 : a2 = 1 := by
    by_contra hne
    have hlt : a2 < 1 := lt_of_le_of_ne ha2' hne
    set ε := min (1 - a2) (s / (u2 + 1)) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (div_pos hs0 (by linarith))
    have hεa : ε ≤ 1 - a2 := min_le_left _ _
    have hεb : (u2 + 1) * ε ≤ (u2 + 1) * (s / (u2 + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have hss : (u2 + 1) * (s / (u2 + 1)) = s := by field_simp
    have := hopt a0 a1 (a2 + ε) ha0 ha0' ha1 ha1' (by linarith) (by linarith) (by nlinarith)
    have := hm2 a0 a1 a2 ε hε0
    linarith
  rw [e0, e1, e2] at hs
  linarith

end Agent

/-! ### The reduction and market-level non-existence -/

section Reduce

variable {Ω : Type*} [MeasurableSpace Ω]

lemma max_lt_max3 {a b a' b' : ℝ} (h1 : a < a') (h2 : b < b') : max a b < max a' b' :=
  max_lt (lt_max_of_lt_left h1) (lt_max_of_lt_right h2)

lemma Xind (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) (k : ℝ) :
    ∫ ω, {ω | X ω = k}.indicator X ω ∂P = k * P.real {ω | X ω = k} := by
  have hA : MeasurableSet {ω | X ω = k} := hXm (measurableSet_singleton k)
  have : ∀ ω, {ω | X ω = k}.indicator X ω = {ω | X ω = k}.indicator (fun _ => k) ω := by
    intro ω; by_cases hω : ω ∈ {ω | X ω = k}
    · simp only [Set.indicator_of_mem hω]; exact hω
    · simp only [Set.indicator_of_notMem hω]
  rw [integral_congr_ae (ae_of_all _ this), integral_indicator_const _ hA, smul_eq_mul, mul_comm]

lemma psi_xi (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X)
    (hXv : ∀ ω, X ω = 1 ∨ X ω = 2 ∨ X ω = 3) {ψ : Ω → ℝ} (hψi : Integrable ψ P)
    (h : ℝ → ℝ) :
    ∫ ω, ψ ω * h (X ω) ∂P = h 1 * ∫ ω in {ω | X ω = 1}, ψ ω ∂P
      + h 2 * ∫ ω in {ω | X ω = 2}, ψ ω ∂P + h 3 * ∫ ω in {ω | X ω = 3}, ψ ω ∂P := by
  have hA1 : MeasurableSet {ω | X ω = 1} := hXm (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hXm (measurableSet_singleton 2)
  have hA3 : MeasurableSet {ω | X ω = 3} := hXm (measurableSet_singleton 3)
  have e : ∀ ω, ψ ω * h (X ω) = {ω | X ω = 1}.indicator (fun ω => h 1 * ψ ω) ω
      + {ω | X ω = 2}.indicator (fun ω => h 2 * ψ ω) ω
      + {ω | X ω = 3}.indicator (fun ω => h 3 * ψ ω) ω := by
    intro ω
    rcases hXv ω with hx | hx | hx <;> simp [Set.indicator_apply, hx] <;> ring
  rw [integral_congr_ae (ae_of_all _ e),
    integral_add3 P ((hψi.const_mul _).indicator hA1) ((hψi.const_mul _).indicator hA2)
      ((hψi.const_mul _).indicator hA3),
    integral_indicator hA1, integral_indicator hA2, integral_indicator hA3,
    integral_const_mul, integral_const_mul, integral_const_mul]

lemma sum_ind2 (A : Set Ω) (Y1 Y2 X : Ω → ℝ) (ω : Ω) (h : Y1 ω + Y2 ω = X ω) :
    A.indicator Y1 ω + A.indicator Y2 ω = A.indicator X ω := by
  by_cases hA : ω ∈ A
  · simp only [Set.indicator_of_mem hA]; exact h
  · simp [Set.indicator_of_notMem hA]

set_option maxHeartbeats 2000000 in
/-- **Reduction lemma** (eqP:seek:R) for the two-agent three-atom market: a competitive
equilibrium gives an equilibrium of the reduced economy of `EqSeekTwo`, with prices
`π_k = x_k E[ψ 1{X = x_k}]` and bundles the profiles of `Y1`, `Y2`. -/
theorem reduce3 (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup3 P X U)
    {Y1 Y2 ψ : Ω → ℝ} (h : IsCompEq2 P X Y1 Y2 ψ) :
    ∃ π0 π1 π2 a0 a1 a2 b0 b1 b2 : ℝ, IsEq2 π0 π1 π2 a0 a1 a2 b0 b1 b2 := by
  obtain ⟨⟨hψm, hψ0, hψ1⟩, hY1m, hY2m, hYae, ⟨-, hopt1⟩, ⟨-, hopt2⟩⟩ := h
  have hψi : Integrable ψ P := Integrable.of_integral_ne_zero (by rw [hψ1]; norm_num)
  have hXv := hS.Xval
  have hXm := hS.Xmeas
  have hA1 : MeasurableSet {ω | X ω = 1} := hXm (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hXm (measurableSet_singleton 2)
  have hA3 : MeasurableSet {ω | X ω = 3} := hXm (measurableSet_singleton 3)
  obtain ⟨I1, hI1⟩ : ∃ I : ℝ, ∫ ω in {ω | X ω = 1}, ψ ω ∂P = I := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I : ℝ, ∫ ω in {ω | X ω = 2}, ψ ω ∂P = I := ⟨_, rfl⟩
  obtain ⟨I3, hI3⟩ : ∃ I : ℝ, ∫ ω in {ω | X ω = 3}, ψ ω ∂P = I := ⟨_, rfl⟩
  have hI1n : 0 ≤ I1 := hI1 ▸ integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hI2n : 0 ≤ I2 := hI2 ▸ integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hI3n : 0 ≤ I3 := hI3 ▸ integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hIsum : I1 + I2 + I3 = 1 := by
    have := psi_xi P hXm hXv hψi (fun _ => 1)
    simp only [mul_one, one_mul] at this
    rw [hψ1, hI1, hI2, hI3] at this
    linarith
  -- budgets
  have hW1 : ∫ ω, ψ ω * xi1 (X ω) ∂P = I1 * (1/2) + (2 * I2) * (1/4) + (3 * I3) * (3/4) := by
    rw [psi_xi P hXm hXv hψi xi1, hI1, hI2, hI3]
    norm_num [xi1]
    try ring
  have hW2 : ∫ ω, ψ ω * xi2 (X ω) ∂P = I1 * (1/2) + (2 * I2) * (3/4) + (3 * I3) * (1/4) := by
    rw [psi_xi P hXm hXv hψi xi2, hI1, hI2, hI3]
    norm_num [xi2, xi1]
    try ring
  -- choices
  have hch1 : Choice P X Y1 := ⟨hY1m, by
    filter_upwards [hYae] with ω ⟨h1, h2, hs⟩
    exact ⟨h1, by linarith⟩⟩
  have hch2 : Choice P X Y2 := ⟨hY2m, by
    filter_upwards [hYae] with ω ⟨h1, h2, hs⟩
    exact ⟨h2, by linarith⟩⟩
  -- profiles
  obtain ⟨a0, ha0⟩ : ∃ a : ℝ, a = 111/100 * Mk P X Y1 1 := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a : ℝ, a = 111/20 * Mk P X Y1 2 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a : ℝ, a = 111/3 * Mk P X Y1 3 := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ a : ℝ, a = 111/100 * Mk P X Y2 1 := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ a : ℝ, a = 111/20 * Mk P X Y2 2 := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ a : ℝ, a = 111/3 * Mk P X Y2 3 := ⟨_, rfl⟩
  have B11 := Mk_bounds P hXm hXv hch1 1
  have B12 := Mk_bounds P hXm hXv hch1 2
  have B13 := Mk_bounds P hXm hXv hch1 3
  have B21 := Mk_bounds P hXm hXv hch2 1
  have B22 := Mk_bounds P hXm hXv hch2 2
  have B23 := Mk_bounds P hXm hXv hch2 3
  rw [hS.Xlaw1] at B11 B21
  rw [hS.Xlaw2] at B12 B22
  rw [hS.Xlaw3] at B13 B23
  obtain ⟨B11l, B11u⟩ := B11
  obtain ⟨B12l, B12u⟩ := B12
  obtain ⟨B13l, B13u⟩ := B13
  obtain ⟨B21l, B21u⟩ := B21
  obtain ⟨B22l, B22u⟩ := B22
  obtain ⟨B23l, B23u⟩ := B23
  -- chord bounds: U_i(Y_i) ≤ V_i(profile)
  have hc1 : UU P uA uB Y1 ≤ V1 a0 a1 a2 := by
    have cA := chord_int (u := uA) P hXm hXv hch1 pl_continuous chord_uA
    have cB := chord_int (u := uB) P hXm hXv hch1 pl_continuous chord_uB
    rw [uA0, uA1, uA2, uA3] at cA
    rw [uB0, uB1, uB2, uB3] at cB
    unfold UU V1
    exact max_le_max (by rw [ha0, ha1, ha2]; linarith) (by rw [ha0, ha1, ha2]; linarith)
  have hc2 : UU P uC uD Y2 ≤ V2 b0 b1 b2 := by
    have cC := chord_int (u := uC) P hXm hXv hch2 pl_continuous chord_uC
    have cD := chord_int (u := uD) P hXm hXv hch2 pl_continuous chord_uD
    rw [uC0, uC1, uC2, uC3] at cC
    rw [uD0, uD1, uD2, uD3] at cD
    unfold UU V2
    exact max_le_max (by rw [hb0, hb1, hb2]; linarith) (by rw [hb0, hb1, hb2]; linarith)
  -- reachability: affordable reduced bundles are dominated
  have hkey1 : ∀ r0 r1 r2 : ℝ, 0 ≤ r0 → r0 ≤ 1 → 0 ≤ r1 → r1 ≤ 1 → 0 ≤ r2 → r2 ≤ 1 →
      I1*r0 + (2*I2)*r1 + (3*I3)*r2 ≤ I1 * (1/2) + (2 * I2) * (1/4) + (3 * I3) * (3/4) →
      V1 r0 r1 r2 ≤ V1 a0 a1 a2 := by
    intro r0 r1 r2 h0 h0' h1 h1' h2 h2' hb
    have hW : ∀ Z : Ω → ℝ, Choice P X Z →
        ∫ ω, ψ ω * Z ω ∂P ≤ ∫ ω, ψ ω * xi1 (X ω) ∂P → UU P uA uB Z ≤ UU P uA uB Y1 :=
      fun Z hZ hZb => hopt1 Z hZ hZb
    have hr := reach3 P hS hψi hψ0 (f := uA) (g := uB)
      (by rw [uA0, uA1]; norm_num) (by rw [uA0, uA2]; norm_num) (by rw [uA0, uA3]; norm_num)
      (by rw [uB0, uB1]; norm_num) (by rw [uB0, uB2]; norm_num) (by rw [uB0, uB3]; norm_num)
      hW r0 r1 r2 h0 h0' h1 h1' h2 h2' (by rw [hW1, hI1, hI2, hI3]; exact hb)
    rw [uA0, uA1, uA2, uA3, uB0, uB1, uB2, uB3] at hr
    refine le_trans ?_ (le_trans hr hc1)
    unfold V1
    exact max_le_max (by linarith) (by linarith)
  have hkey2 : ∀ r0 r1 r2 : ℝ, 0 ≤ r0 → r0 ≤ 1 → 0 ≤ r1 → r1 ≤ 1 → 0 ≤ r2 → r2 ≤ 1 →
      I1*r0 + (2*I2)*r1 + (3*I3)*r2 ≤ I1 * (1/2) + (2 * I2) * (3/4) + (3 * I3) * (1/4) →
      V2 r0 r1 r2 ≤ V2 b0 b1 b2 := by
    intro r0 r1 r2 h0 h0' h1 h1' h2 h2' hb
    have hW : ∀ Z : Ω → ℝ, Choice P X Z →
        ∫ ω, ψ ω * Z ω ∂P ≤ ∫ ω, ψ ω * xi2 (X ω) ∂P → UU P uC uD Z ≤ UU P uC uD Y2 :=
      fun Z hZ hZb => hopt2 Z hZ hZb
    have hr := reach3 P hS hψi hψ0 (f := uC) (g := uD)
      (by rw [uC0, uC1]; norm_num) (by rw [uC0, uC2]; norm_num) (by rw [uC0, uC3]; norm_num)
      (by rw [uD0, uD1]; norm_num) (by rw [uD0, uD2]; norm_num) (by rw [uD0, uD3]; norm_num)
      hW r0 r1 r2 h0 h0' h1 h1' h2 h2' (by rw [hW2, hI1, hI2, hI3]; exact hb)
    rw [uC0, uC1, uC2, uC3, uD0, uD1, uD2, uD3] at hr
    refine le_trans ?_ (le_trans hr hc2)
    unfold V2
    exact max_le_max (by linarith) (by linarith)
  -- clearing
  have hY1i := choice_int P hXv hch1
  have hY2i := choice_int P hXv hch2
  have hclear : ∀ k : ℝ, Mk P X Y1 k + Mk P X Y2 k = k * P.real {ω | X ω = k} := by
    intro k
    have hA : MeasurableSet {ω | X ω = k} := hXm (measurableSet_singleton k)
    unfold Mk
    rw [← integral_add (hY1i.indicator hA) (hY2i.indicator hA), ← Xind P hXm k]
    apply integral_congr_ae
    filter_upwards [hYae] with ω ⟨_, _, hs⟩
    exact sum_ind2 _ Y1 Y2 X ω hs
  have hcl1 := hclear 1
  have hcl2 := hclear 2
  have hcl3 := hclear 3
  rw [hS.Xlaw1] at hcl1
  rw [hS.Xlaw2] at hcl2
  rw [hS.Xlaw3] at hcl3
  have hs0 : a0 + b0 = 1 := by rw [ha0, hb0]; linarith
  have hs1 : a1 + b1 = 1 := by rw [ha1, hb1]; linarith
  have hs2 : a2 + b2 = 1 := by rw [ha2, hb2]; linarith
  -- boxes
  have bxa : 0 ≤ a0 ∧ a0 ≤ 1 ∧ 0 ≤ a1 ∧ a1 ≤ 1 ∧ 0 ≤ a2 ∧ a2 ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have bxb : 0 ≤ b0 ∧ b0 ≤ 1 ∧ 0 ≤ b1 ∧ b1 ≤ 1 ∧ 0 ≤ b2 ∧ b2 ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨xa0, xa0', xa1, xa1', xa2, xa2'⟩ := bxa
  obtain ⟨xb0, xb0', xb1, xb1', xb2, xb2'⟩ := bxb
  -- budgets bind
  have hm1 : ∀ x y z ε : ℝ, 0 < ε → V1 x y z < V1 (x + ε) y z := fun x y z ε he => by
    unfold V1; exact max_lt_max3 (by linarith) (by linarith)
  have hm1' : ∀ x y z ε : ℝ, 0 < ε → V1 x y z < V1 x (y + ε) z := fun x y z ε he => by
    unfold V1; exact max_lt_max3 (by linarith) (by linarith)
  have hm1'' : ∀ x y z ε : ℝ, 0 < ε → V1 x y z < V1 x y (z + ε) := fun x y z ε he => by
    unfold V1; exact max_lt_max3 (by linarith) (by linarith)
  have hm2 : ∀ x y z ε : ℝ, 0 < ε → V2 x y z < V2 (x + ε) y z := fun x y z ε he => by
    unfold V2; exact max_lt_max3 (by linarith) (by linarith)
  have hm2' : ∀ x y z ε : ℝ, 0 < ε → V2 x y z < V2 x (y + ε) z := fun x y z ε he => by
    unfold V2; exact max_lt_max3 (by linarith) (by linarith)
  have hm2'' : ∀ x y z ε : ℝ, 0 < ε → V2 x y z < V2 x y (z + ε) := fun x y z ε he => by
    unfold V2; exact max_lt_max3 (by linarith) (by linarith)
  have hlow1 : I1 * (1/2) + (2 * I2) * (1/4) + (3 * I3) * (3/4) ≤ I1*a0 + (2*I2)*a1 + (3*I3)*a2 := by
    by_contra hlt
    push_neg at hlt
    exact no_slack hI1n (by linarith) (by linarith) (by linarith) xa0 xa0' xa1 xa1' xa2 xa2' hlt
      hkey1 hm1 hm1' hm1''
  have hlow2 : I1 * (1/2) + (2 * I2) * (3/4) + (3 * I3) * (1/4) ≤ I1*b0 + (2*I2)*b1 + (3*I3)*b2 := by
    by_contra hlt
    push_neg at hlt
    exact no_slack hI1n (by linarith) (by linarith) (by linarith) xb0 xb0' xb1 xb1' xb2 xb2' hlt
      hkey2 hm2 hm2' hm2''
  have hsumc : (I1*a0 + (2*I2)*a1 + (3*I3)*a2) + (I1*b0 + (2*I2)*b1 + (3*I3)*b2)
      = I1 + 2*I2 + 3*I3 := by
    have e0 : b0 = 1 - a0 := by linarith
    have e1 : b1 = 1 - a1 := by linarith
    have e2 : b2 = 1 - a2 := by linarith
    rw [e0, e1, e2]; ring
  refine ⟨I1, 2*I2, 3*I3, a0, a1, a2, b0, b1, b2, hI1n, by linarith, by linarith, by linarith,
    ⟨⟨xa0, xa0', xa1, xa1', xa2, xa2'⟩, by linarith, hkey1⟩,
    ⟨⟨xb0, xb0', xb1, xb1', xb2, xb2'⟩, by linarith, hkey2⟩, hs0, hs1, hs2⟩

/-- **Market-level non-existence (two agents, three outcomes)**: the market with
`X ∈ {1,2,3}` w.p. `(100/111, 10/111, 1/111)`, agents `U_1 = max(E uA, E uB)`,
`U_2 = max(E uC, E uD)` and endowments `ξ_i = e_i(X) X` has no competitive equilibrium. -/
theorem market_no_eq2 (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ}
    (hS : Setup3 P X U) : ¬ ∃ Y1 Y2 ψ : Ω → ℝ, IsCompEq2 P X Y1 Y2 ψ := by
  rintro ⟨Y1, Y2, ψ, h⟩
  exact no_eq2 (reduce3 P hS h)

end Reduce

end EqSeekTwoMkt

/-! ## Part A: the hypotheses of Section eq:seek for `U = max(E u1(Y), E u2(Y))`

claims/eq.tex, Section eq:seek, Definitions: `U_i` is law-invariant, continuous under bounded almost
sure convergence, strictly increasing in first-order stochastic dominance ("if `Y'` dominates `Y`
and the laws differ, `U_i(Y') > U_i(Y)`"), and strongly risk seeking (`U_i(Y') ≥ U_i(Y)` whenever
`Y ≤_cx Y'`, i.e. `E φ(Y) ≤ E φ(Y')` for all convex `φ`).  Formalisation on an arbitrary
probability space (in particular the market model of the base file and of Part B), for payoffs in
the domain `BddNN` = bounded nonnegative random variables (the setting of Section eq:notation,
where survival functions are defined for bounded `Y ≥ 0` and the choice set is `0 ≤ Y ≤ X`):
* `LawInvariant`     : equal laws (`P.map Y = P.map Y'`) give equal values;
* `BddAsContinuous`  : `Y_n → Y` a.s. with `|Y_n| ≤ M` a.s. for all `n` gives `U(Y_n) → U(Y)`
                       (no sign or measurability condition on the limit is needed);
* `StrictFSD`        : `FSD P Y Y'` (`P(Y > t) ≤ P(Y' > t)` for all `t`) and `P.map Y ≠ P.map Y'`
                       give `U Y < U Y'`;
* `StronglyRiskSeeking` : `CxLe P Y Y'` gives `U Y ≤ U Y'`.
`hyps_generic` proves all four for `u1, u2` continuous, convex on `ℝ`, strictly increasing on
`[0,∞)`; `claim_U_hyps` instantiates it for `U(Y) = max(E[Y²], E[Y²/4 + 5Y/4])` (the `Ut` of the
base file), `two_agent_hyps` for the two agents of Part B. -/

namespace EqSeekHyp

open MeasureTheory Filter Topology Set

section Hyp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- domain: bounded nonnegative random variables. -/
def BddNN (P : Measure Ω) (Y : Ω → ℝ) : Prop :=
  Measurable Y ∧ ∃ M : ℝ, ∀ᵐ ω ∂P, 0 ≤ Y ω ∧ Y ω ≤ M

/-- the utility of the claim (identical to `EqSeekMkt.Ut` of the base file). -/
noncomputable def Ut (P : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  max (∫ ω, Y ω ^ 2 ∂P) (∫ ω, (1/4 * Y ω ^ 2 + 5/4 * Y ω) ∂P)

def LawInvariant (P : Measure Ω) (V : (Ω → ℝ) → ℝ) : Prop :=
  ∀ Y Y' : Ω → ℝ, BddNN P Y → BddNN P Y' → P.map Y = P.map Y' → V Y = V Y'

def BddAsContinuous (P : Measure Ω) (V : (Ω → ℝ) → ℝ) : Prop :=
  ∀ (Yn : ℕ → Ω → ℝ) (Y : Ω → ℝ) (M : ℝ), (∀ n, Measurable (Yn n)) →
    (∀ n, ∀ᵐ ω ∂P, |Yn n ω| ≤ M) → (∀ᵐ ω ∂P, Tendsto (fun n => Yn n ω) atTop (𝓝 (Y ω))) →
    Tendsto (fun n => V (Yn n)) atTop (𝓝 (V Y))

/-- survival function `S_Y(t) = P(Y > t)`. -/
noncomputable def surv (P : Measure Ω) (Y : Ω → ℝ) (t : ℝ) : ℝ := P.real {ω | t < Y ω}

/-- `Y'` dominates `Y` in first-order stochastic dominance. -/
def FSD (P : Measure Ω) (Y Y' : Ω → ℝ) : Prop := ∀ t : ℝ, surv P Y t ≤ surv P Y' t

def StrictFSD (P : Measure Ω) (V : (Ω → ℝ) → ℝ) : Prop :=
  ∀ Y Y' : Ω → ℝ, BddNN P Y → BddNN P Y' → FSD P Y Y' → P.map Y ≠ P.map Y' → V Y < V Y'

/-- convex order `Y ≤_cx Y'`: `E φ(Y) ≤ E φ(Y')` for every convex `φ`. -/
def CxLe (P : Measure Ω) (Y Y' : Ω → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → ∫ ω, φ (Y ω) ∂P ≤ ∫ ω, φ (Y' ω) ∂P

def StronglyRiskSeeking (P : Measure Ω) (V : (Ω → ℝ) → ℝ) : Prop :=
  ∀ Y Y' : Ω → ℝ, BddNN P Y → BddNN P Y' → CxLe P Y Y' → V Y ≤ V Y'

variable {P : Measure Ω} [IsProbabilityMeasure P]

lemma surv_nonneg (Y : Ω → ℝ) (t : ℝ) : 0 ≤ surv P Y t := measureReal_nonneg

lemma surv_le_one (Y : Ω → ℝ) (t : ℝ) : surv P Y t ≤ 1 := measureReal_le_one

lemma surv_antitone (Y : Ω → ℝ) : Antitone (surv P Y) := by
  intro s t hst
  unfold surv
  exact measureReal_mono (fun ω (hω : t < Y ω) => lt_of_le_of_lt hst hω)

lemma surv_eq_one_of_neg {Y : Ω → ℝ} (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω) {t : ℝ} (ht : t < 0) :
    surv P Y t = 1 := by
  unfold surv
  rw [measureReal_congr (show {ω | t < Y ω} =ᵐ[P] (univ : Set Ω) from
    eventuallyEqSet_iff.mpr (by
      filter_upwards [hY0] with ω hω
      simp only [mem_univ, iff_true]
      show t < Y ω
      linarith))]
  simp

lemma surv_eq_zero_of_ge {Y : Ω → ℝ} {M : ℝ} (hYM : ∀ᵐ ω ∂P, Y ω ≤ M) {t : ℝ} (ht : M ≤ t) :
    surv P Y t = 0 := by
  unfold surv
  rw [measureReal_congr (show {ω | t < Y ω} =ᵐ[P] (∅ : Set Ω) from
    eventuallyEqSet_iff.mpr (by
      filter_upwards [hYM] with ω hω
      simp only [mem_empty_iff_false, iff_false]
      show ¬ (t < Y ω)
      linarith))]
  simp

/-- layer-cake formula for `0 ≤ Y ≤ M` a.s. -/
lemma layer {Y : Ω → ℝ} {M : ℝ} (hYm : Measurable Y) (hb : ∀ᵐ ω ∂P, 0 ≤ Y ω ∧ Y ω ≤ M)
    (hM : 0 ≤ M) : ∫ ω, Y ω ∂P = ∫ t in (0:ℝ)..M, surv P Y t := by
  have hi : Integrable Y P := Integrable.of_bound hYm.aestronglyMeasurable M (by
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  rw [hi.integral_eq_integral_meas_lt (by filter_upwards [hb] with ω hω; exact hω.1),
    intervalIntegral.integral_of_le hM,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self]
  · rfl
  refine Filter.Eventually.of_forall (fun t ht => ?_)
  have htM : M < t := by
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
    exact ht.2 ht.1
  exact surv_eq_zero_of_ge (by filter_upwards [hb] with ω hω; exact hω.2) htM.le

/-- strict comparison of means from first-order dominance with a strict point. -/
lemma strict_mean {Z Z' : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hZm : Measurable Z) (hZ'm : Measurable Z')
    (hZb : ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ M) (hZ'b : ∀ᵐ ω ∂P, 0 ≤ Z' ω ∧ Z' ω ≤ M)
    (hf : ∀ t, surv P Z t ≤ surv P Z' t) {t0 : ℝ} (ht0 : surv P Z t0 < surv P Z' t0) :
    ∫ ω, Z ω ∂P < ∫ ω, Z' ω ∂P := by
  rw [layer hZm hZb hM, layer hZ'm hZ'b hM]
  have hZ'M : ∀ᵐ ω ∂P, Z' ω ≤ M := by filter_upwards [hZ'b] with ω hω; exact hω.2
  have h0 : 0 ≤ t0 := by
    by_contra h
    push_neg at h
    have := surv_eq_one_of_neg (P := P) (Y := Z) (by filter_upwards [hZb] with ω hω; exact hω.1) h
    have := surv_le_one (P := P) Z' t0
    linarith
  -- right continuity of `S_{Z'}` at `t0`
  obtain ⟨δ, hδ, hδM, hη⟩ : ∃ δ : ℝ, 0 < δ ∧ t0 + δ ≤ M ∧ surv P Z t0 < surv P Z' (t0 + δ) := by
    by_contra hne
    push_neg at hne
    set s : ℕ → Set Ω := fun n => {ω | t0 + 1/((n:ℝ)+1) < Z' ω} with hs
    have hmono : Monotone s := by
      intro n m hnm ω hω
      have hω' : t0 + 1/((n:ℝ)+1) < Z' ω := hω
      show t0 + 1/((m:ℝ)+1) < Z' ω
      have hnm' : (n:ℝ) + 1 ≤ (m:ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
      have : 1/((m:ℝ)+1) ≤ 1/((n:ℝ)+1) := one_div_le_one_div_of_le (by positivity) hnm'
      linarith
    have hU : (⋃ n, s n) = {ω | t0 < Z' ω} := by
      ext ω
      simp only [hs, mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩
        have hn' : t0 + 1/((n:ℝ)+1) < Z' ω := hn
        have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
        show t0 < Z' ω
        linarith
      · intro h
        have h' : t0 < Z' ω := h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h')
        exact ⟨n, show t0 + 1/((n:ℝ)+1) < Z' ω by linarith⟩
    have hle : ∀ n, P (s n) ≤ ENNReal.ofReal (surv P Z t0) := by
      intro n
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (s n))]
      apply ENNReal.ofReal_le_ofReal
      show surv P Z' (t0 + 1/((n:ℝ)+1)) ≤ surv P Z t0
      by_cases hn : t0 + 1/((n:ℝ)+1) ≤ M
      · exact hne _ (by positivity) hn
      · push_neg at hn
        rw [surv_eq_zero_of_ge hZ'M hn.le]
        exact surv_nonneg Z t0
    have hP : P {ω | t0 < Z' ω} ≤ ENNReal.ofReal (surv P Z t0) := by
      rw [← hU, hmono.measure_iUnion]
      exact iSup_le hle
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    rw [ENNReal.toReal_ofReal (surv_nonneg Z t0)] at this
    have h2 : surv P Z' t0 ≤ surv P Z t0 := this
    linarith
  set t1 := t0 + δ with ht1
  have hgi : ∀ a b : ℝ, IntervalIntegrable (fun t => surv P Z' t - surv P Z t)
      MeasureTheory.volume a b := fun a b =>
    ((surv_antitone (P := P) Z').intervalIntegrable).sub
      ((surv_antitone (P := P) Z).intervalIntegrable)
  have hdiff : (∫ t in (0:ℝ)..M, surv P Z' t) - (∫ t in (0:ℝ)..M, surv P Z t)
      = ∫ t in (0:ℝ)..M, (surv P Z' t - surv P Z t) :=
    (intervalIntegral.integral_sub ((surv_antitone (P := P) Z').intervalIntegrable)
      ((surv_antitone (P := P) Z).intervalIntegrable)).symm
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hgi 0 t0) (hgi t0 t1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hgi 0 t1) (hgi t1 M)
  have n1 : 0 ≤ ∫ t in (0:ℝ)..t0, (surv P Z' t - surv P Z t) :=
    intervalIntegral.integral_nonneg h0 (fun u _ => sub_nonneg.2 (hf u))
  have n3 : 0 ≤ ∫ t in t1..M, (surv P Z' t - surv P Z t) :=
    intervalIntegral.integral_nonneg hδM (fun u _ => sub_nonneg.2 (hf u))
  have n2 : (t1 - t0) * (surv P Z' t1 - surv P Z t0) ≤ ∫ t in t0..t1, (surv P Z' t - surv P Z t) := by
    have hc := intervalIntegral.integral_const (a := t0) (b := t1) (surv P Z' t1 - surv P Z t0)
    rw [smul_eq_mul] at hc
    rw [← hc]
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hgi t0 t1)
    intro t ht
    have a1 := surv_antitone (P := P) Z' ht.2
    have a2 := surv_antitone (P := P) Z ht.1
    linarith
  have hpos : 0 < (t1 - t0) * (surv P Z' t1 - surv P Z t0) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- laws differ and `Y'` dominates `Y`: some survival value is strictly larger. -/
lemma exists_strict {Y Y' : Ω → ℝ} (hYm : Measurable Y) (hY'm : Measurable Y')
    (hf : FSD P Y Y') (hne : P.map Y ≠ P.map Y') : ∃ t, surv P Y t < surv P Y' t := by
  by_contra hcon
  push_neg at hcon
  apply hne
  have heq : ∀ t, surv P Y t = surv P Y' t := fun t => le_antisymm (hf t) (hcon t)
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hYm measurableSet_Iic, Measure.map_apply hY'm measurableSet_Iic]
  have h1 : Y ⁻¹' Iic t = {ω | t < Y ω}ᶜ := by
    ext ω; simp [not_lt]
  have h2 : Y' ⁻¹' Iic t = {ω | t < Y' ω}ᶜ := by
    ext ω; simp [not_lt]
  rw [h1, h2, measure_compl (measurableSet_lt measurable_const hYm) (measure_ne_top _ _),
    measure_compl (measurableSet_lt measurable_const hY'm) (measure_ne_top _ _)]
  congr 1
  have := heq t
  unfold surv at this
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp this

/-- first-order dominance passes to `u(Y) - u(0)` for `u` continuous, strictly increasing on
`[0,∞)`, `Y, Y' ≥ 0`. -/
lemma fsd_transfer {Y Y' : Ω → ℝ} {u : ℝ → ℝ} (hu : Continuous u) (hm : StrictMonoOn u (Ici 0))
    (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hY'0 : ∀ᵐ ω ∂P, 0 ≤ Y' ω) (hf : FSD P Y Y') :
    FSD P (fun ω => u (Y ω) - u 0) (fun ω => u (Y' ω) - u 0) := by
  intro s
  unfold surv
  rcases lt_or_ge s 0 with hs | hs
  · have h1 : P.real {ω | s < u (Y' ω) - u 0} = 1 := by
      rw [measureReal_congr (show {ω | s < u (Y' ω) - u 0} =ᵐ[P] (univ : Set Ω) from
        eventuallyEqSet_iff.mpr (by
          filter_upwards [hY'0] with ω hω
          simp only [mem_univ, iff_true]
          show s < u (Y' ω) - u 0
          have := hm.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hω) hω
          linarith))]
      simp
    rw [h1]
    exact measureReal_le_one
  · by_cases hex : ∃ y, 0 ≤ y ∧ s < u y - u 0
    · obtain ⟨y, hy0, hy⟩ := hex
      obtain ⟨a, ⟨ha0, _⟩, hua⟩ := intermediate_value_Icc hy0 hu.continuousOn
        (show s + u 0 ∈ Icc (u 0) (u y) from ⟨by linarith, by linarith⟩)
      have key : ∀ z, 0 ≤ z → (s < u z - u 0 ↔ a < z) := by
        intro z hz
        rw [show (s < u z - u 0) ↔ u a < u z from by
          constructor <;> intro h <;> linarith]
        exact hm.lt_iff_lt (mem_Ici.2 ha0) (mem_Ici.2 hz)
      have e : ∀ W : Ω → ℝ, (∀ᵐ ω ∂P, 0 ≤ W ω) →
          P.real {ω | s < u (W ω) - u 0} = P.real {ω | a < W ω} := by
        intro W hW
        apply measureReal_congr
        exact eventuallyEqSet_iff.mpr (by
          filter_upwards [hW] with ω hω
          exact key (W ω) hω)
      rw [e Y hY0, e Y' hY'0]
      exact hf a
    · push_neg at hex
      have h0 : P.real {ω | s < u (Y ω) - u 0} = 0 := by
        rw [measureReal_congr (show {ω | s < u (Y ω) - u 0} =ᵐ[P] (∅ : Set Ω) from
          eventuallyEqSet_iff.mpr (by
            filter_upwards [hY0] with ω hω
            simp only [mem_empty_iff_false, iff_false]
            show ¬ (s < u (Y ω) - u 0)
            exact not_lt.2 (hex _ hω)))]
        simp
      rw [h0]
      exact measureReal_nonneg

lemma strict_transfer {Y Y' : Ω → ℝ} {u : ℝ → ℝ} (hm : StrictMonoOn u (Ici 0))
    (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hY'0 : ∀ᵐ ω ∂P, 0 ≤ Y' ω) {t0 : ℝ}
    (ht : surv P Y t0 < surv P Y' t0) :
    surv P (fun ω => u (Y ω) - u 0) (u t0 - u 0) < surv P (fun ω => u (Y' ω) - u 0) (u t0 - u 0) := by
  have h0 : 0 ≤ t0 := by
    by_contra h
    push_neg at h
    have := surv_eq_one_of_neg (P := P) hY0 h
    have := surv_le_one (P := P) Y' t0
    linarith
  have key : ∀ z, 0 ≤ z → (u t0 - u 0 < u z - u 0 ↔ t0 < z) := by
    intro z hz
    rw [show (u t0 - u 0 < u z - u 0) ↔ u t0 < u z from by constructor <;> intro h <;> linarith]
    exact hm.lt_iff_lt (mem_Ici.2 h0) (mem_Ici.2 hz)
  have e : ∀ W : Ω → ℝ, (∀ᵐ ω ∂P, 0 ≤ W ω) →
      surv P (fun ω => u (W ω) - u 0) (u t0 - u 0) = surv P W t0 := by
    intro W hW
    unfold surv
    apply measureReal_congr
    exact eventuallyEqSet_iff.mpr (by
      filter_upwards [hW] with ω hω
      exact key (W ω) hω)
  rw [e Y hY0, e Y' hY'0]
  exact ht

lemma max_lt_max4 {a b a' b' : ℝ} (h1 : a < a') (h2 : b < b') : max a b < max a' b' :=
  max_lt (lt_max_of_lt_left h1) (lt_max_of_lt_right h2)

/-- **The four hypotheses** for `U = max(E u1(Y), E u2(Y))`. -/
theorem hyps_generic {u1 u2 : ℝ → ℝ} (hc1 : Continuous u1) (hc2 : Continuous u2)
    (hv1 : ConvexOn ℝ univ u1) (hv2 : ConvexOn ℝ univ u2)
    (hm1 : StrictMonoOn u1 (Ici 0)) (hm2 : StrictMonoOn u2 (Ici 0)) :
    LawInvariant P (EqSeekTwoMkt.UU P u1 u2) ∧ BddAsContinuous P (EqSeekTwoMkt.UU P u1 u2) ∧
      StrictFSD P (EqSeekTwoMkt.UU P u1 u2) ∧ StronglyRiskSeeking P (EqSeekTwoMkt.UU P u1 u2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- law invariance
    intro Y Y' hY hY' hmap
    have e : ∀ u : ℝ → ℝ, Continuous u → ∀ Z : Ω → ℝ, Measurable Z →
        ∫ ω, u (Z ω) ∂P = ∫ y, u y ∂(P.map Z) := fun u hu Z hZ =>
      (integral_map hZ.aemeasurable hu.aestronglyMeasurable).symm
    unfold EqSeekTwoMkt.UU
    rw [e u1 hc1 Y hY.1, e u2 hc2 Y hY.1, e u1 hc1 Y' hY'.1, e u2 hc2 Y' hY'.1, hmap]
  · -- continuity under bounded a.s. convergence
    intro Yn Y M hm hb hlim
    have key : ∀ u : ℝ → ℝ, Continuous u →
        Tendsto (fun n => ∫ ω, u (Yn n ω) ∂P) atTop (𝓝 (∫ ω, u (Y ω) ∂P)) := by
      intro u hu
      obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-M) M)).exists_bound_of_continuousOn
        hu.continuousOn
      refine tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => (hu.measurable.comp (hm n)).aestronglyMeasurable) (integrable_const C)
        (fun n => ?_) ?_
      · filter_upwards [hb n] with ω hω
        exact hC _ ⟨by linarith [neg_abs_le (Yn n ω)], by linarith [le_abs_self (Yn n ω)]⟩
      · filter_upwards [hlim] with ω hω
        exact (hu.tendsto _).comp hω
    unfold EqSeekTwoMkt.UU
    exact (key u1 hc1).max (key u2 hc2)
  · -- strict monotonicity in first-order dominance
    intro Y Y' hY hY' hf hne
    obtain ⟨hYm, M1, hb1⟩ := hY
    obtain ⟨hY'm, M2, hb2⟩ := hY'
    set M := max (max M1 M2) 0 with hMdef
    have hM0 : 0 ≤ M := le_max_right _ _
    have hM1 : M1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM2 : M2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hbY : ∀ᵐ ω ∂P, 0 ≤ Y ω ∧ Y ω ≤ M := by
      filter_upwards [hb1] with ω hω; exact ⟨hω.1, by linarith [hω.2]⟩
    have hbY' : ∀ᵐ ω ∂P, 0 ≤ Y' ω ∧ Y' ω ≤ M := by
      filter_upwards [hb2] with ω hω; exact ⟨hω.1, by linarith [hω.2]⟩
    have hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω := by filter_upwards [hbY] with ω hω; exact hω.1
    have hY'0 : ∀ᵐ ω ∂P, 0 ≤ Y' ω := by filter_upwards [hbY'] with ω hω; exact hω.1
    obtain ⟨t0, ht0⟩ := exists_strict hYm hY'm hf hne
    have key : ∀ u : ℝ → ℝ, Continuous u → StrictMonoOn u (Ici 0) →
        ∫ ω, u (Y ω) ∂P < ∫ ω, u (Y' ω) ∂P := by
      intro u hu hm
      have bnd : ∀ W : Ω → ℝ, (∀ᵐ ω ∂P, 0 ≤ W ω ∧ W ω ≤ M) →
          ∀ᵐ ω ∂P, 0 ≤ u (W ω) - u 0 ∧ u (W ω) - u 0 ≤ u M - u 0 := by
        intro W hW
        filter_upwards [hW] with ω hω
        exact ⟨sub_nonneg.2 (hm.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hω.1) hω.1),
          by linarith [hm.monotoneOn (mem_Ici.2 hω.1) (mem_Ici.2 hM0) hω.2]⟩
      have hint : ∀ W : Ω → ℝ, Measurable W → (∀ᵐ ω ∂P, 0 ≤ W ω ∧ W ω ≤ M) →
          ∫ ω, (u (W ω) - u 0) ∂P = ∫ ω, u (W ω) ∂P - u 0 := by
        intro W hWm hW
        have hi : Integrable (fun ω => u (W ω)) P := by
          obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) M)).exists_bound_of_continuousOn
            hu.continuousOn
          refine Integrable.of_bound (hu.measurable.comp hWm).aestronglyMeasurable C ?_
          filter_upwards [hW] with ω hω
          exact hC _ ⟨hω.1, hω.2⟩
        rw [integral_sub hi (integrable_const _), integral_const]
        simp
      have hMu : 0 ≤ u M - u 0 := by
        have := hm.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hM0) hM0
        linarith
      have hlt := strict_mean (P := P) (Z := fun ω => u (Y ω) - u 0)
        (Z' := fun ω => u (Y' ω) - u 0) hMu
        ((hu.measurable.comp hYm).sub measurable_const)
        ((hu.measurable.comp hY'm).sub measurable_const) (bnd Y hbY) (bnd Y' hbY')
        (fsd_transfer hu hm hY0 hY'0 hf) (strict_transfer hm hY0 hY'0 ht0)
      rw [hint Y hYm hbY, hint Y' hY'm hbY'] at hlt
      linarith
    unfold EqSeekTwoMkt.UU
    exact max_lt_max4 (key u1 hc1 hm1) (key u2 hc2 hm2)
  · -- strongly risk seeking
    intro Y Y' _ _ hcx
    unfold EqSeekTwoMkt.UU
    exact max_le_max (hcx u1 hv1) (hcx u2 hv2)

lemma convex_quad (α β : ℝ) (hα : 0 ≤ α) : ConvexOn ℝ univ (fun y : ℝ => α * y ^ 2 + β * y) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg hα (mul_nonneg ha hb)) (sq_nonneg (x - y))]

/-- **Part A for the claim's utility** `U(Y) = max(E[Y²], E[Y²/4 + 5Y/4])`. -/
theorem claim_U_hyps :
    LawInvariant P (Ut P) ∧ BddAsContinuous P (Ut P) ∧ StrictFSD P (Ut P) ∧
      StronglyRiskSeeking P (Ut P) := by
  have hU : Ut P = EqSeekTwoMkt.UU P (fun y => 1 * y ^ 2 + 0 * y) (fun y => 1/4 * y ^ 2 + 5/4 * y) := by
    funext Y
    unfold Ut EqSeekTwoMkt.UU
    congr 1
    congr 1
    funext ω
    ring
  rw [hU]
  refine hyps_generic (by fun_prop) (by fun_prop) (convex_quad 1 0 (by norm_num))
    (convex_quad (1/4) (5/4) (by norm_num)) ?_ ?_
  · intro x hx y hy hxy
    have hx' : 0 ≤ x := hx
    simp only
    nlinarith
  · intro x hx y hy hxy
    have hx' : 0 ≤ x := hx
    simp only
    nlinarith

/-- **Part A for the two agents of Part B** (`U_1 = max(E uA, E uB)`, `U_2 = max(E uC, E uD)`). -/
theorem two_agent_hyps :
    (LawInvariant P (EqSeekTwoMkt.UU P EqSeekTwoMkt.uA EqSeekTwoMkt.uB) ∧
      BddAsContinuous P (EqSeekTwoMkt.UU P EqSeekTwoMkt.uA EqSeekTwoMkt.uB) ∧
      StrictFSD P (EqSeekTwoMkt.UU P EqSeekTwoMkt.uA EqSeekTwoMkt.uB) ∧
      StronglyRiskSeeking P (EqSeekTwoMkt.UU P EqSeekTwoMkt.uA EqSeekTwoMkt.uB)) ∧
    (LawInvariant P (EqSeekTwoMkt.UU P EqSeekTwoMkt.uC EqSeekTwoMkt.uD) ∧
      BddAsContinuous P (EqSeekTwoMkt.UU P EqSeekTwoMkt.uC EqSeekTwoMkt.uD) ∧
      StrictFSD P (EqSeekTwoMkt.UU P EqSeekTwoMkt.uC EqSeekTwoMkt.uD) ∧
      StronglyRiskSeeking P (EqSeekTwoMkt.UU P EqSeekTwoMkt.uC EqSeekTwoMkt.uD)) := by
  refine ⟨hyps_generic EqSeekTwoMkt.pl_continuous EqSeekTwoMkt.pl_continuous
      EqSeekTwoMkt.pl_convex EqSeekTwoMkt.pl_convex
      ((EqSeekTwoMkt.pl_strictMono (by norm_num) (by norm_num) (by norm_num)).strictMonoOn _)
      ((EqSeekTwoMkt.pl_strictMono (by norm_num) (by norm_num) (by norm_num)).strictMonoOn _),
    hyps_generic EqSeekTwoMkt.pl_continuous EqSeekTwoMkt.pl_continuous
      EqSeekTwoMkt.pl_convex EqSeekTwoMkt.pl_convex
      ((EqSeekTwoMkt.pl_strictMono (by norm_num) (by norm_num) (by norm_num)).strictMonoOn _)
      ((EqSeekTwoMkt.pl_strictMono (by norm_num) (by norm_num) (by norm_num)).strictMonoOn _)⟩

end Hyp

end EqSeekHyp

#print axioms EqSeekTwo.no_eq2
#print axioms EqSeekTwoMkt.reduce3
#print axioms EqSeekTwoMkt.market_no_eq2
#print axioms EqSeekHyp.hyps_generic
#print axioms EqSeekHyp.claim_U_hyps
#print axioms EqSeekHyp.two_agent_hyps
