/-
dep:par1:thm  (APPROACH/claims/dep.tex, line ~116; proof APPROACH/proofs/dep.tex, depP:par1)

(a) LABEL AND STATEMENT IN WORDS.  Let X >= 0 have survival function Fbar(x) = Prob(X > x) and
h(x) = x Fbar(x).  If X is not almost surely constant and satisfies the midpoint inequality
(Prob((X1+X2)/2 > t) >= Fbar(t) for all t >= 0, X1,X2 i.i.d. copies of X), then
liminf_{x->infinity} h(x) > 0.  In particular this holds under WUVS (Prob(theta X1 + (1-theta) X2 > t)
>= Fbar(t) for all t and all theta in (0,1)).  Quantitatively: if Fbar(0.035 s0) <= 1/4 then
h(x) >= (s0/22)(1 - exp(-11 Fbar(e s0))) exp(-0.84 - 11 c0) for all x >= e s0, c0 = ln(1.2/0.035).

(b) LEAN DEFINITIONS AGAINST THE DOCUMENT.
  Fb mu x := mu.real (Ioi x)                 Fbar(x) = Prob(X > x), mu = law of X
  Midpoint mu := forall t >= 0, Fb mu t <= (mu.prod mu).real {p | t < (p.1+p.2)/2}
                                             (mu.prod mu = joint law of the i.i.d. pair)
  WUVS mu := forall theta in (0,1), forall t in R,
             Fb mu t <= (mu.prod mu).real {p | t < theta*p.1 + (1-theta)*p.2}
  h(x) := x * Fb mu x                        (document's h)
  c0 := Real.log (1.2 / 0.035)               (document's c_0)
  NOT a.s. constant := forall c, mu {c} <> 1 (equivalent for probability measures)
  X >= 0 a.s. := mu (Iio 0) = 0              (document's standing hypothesis)
  liminf := Filter.liminf in EReal of x |-> x * Fb mu x  at atTop
  Auxiliary chain objects (not in the document as Lean objects): etaj j = 1/(4(j+1)^2),
  Tseq s j (t_j), phi mu u = Fb mu (exp u) (phi(r) = Fbar(e^r)), bwin s j (window ends).

(c) DIFFERENCES FROM THE DOCUMENT (none in the statements except where listed).
  1. X and the copies X1, X2 are replaced by the law mu and the product measure mu.prod mu
     (all statements depend only on the joint law).
  2. liminf is taken in EReal (in R, the liminf of an unbounded-above h is not meaningful).
  3. Non-constancy is mu {c} <> 1 for every c.
  4. Lemma L1 (finite mean forces a constant) is proved for bounded X (which is all the
     theorem needs: F(e s0) = 0 means X bounded) by a second-moment argument instead of the
     strong law of large numbers.  Lean: bounded_dirac.
  5. The chain constants: sum_{j} eta_j <= 5/12 (document: pi^2/24 < 0.42, same use, weaker
     constant, elementary), and 1.25^j/(j+1)^2 >= 7/100 (document: > 0.073).  2/11 <= ln(6/5)
     (document: 2/ln 1.2 <= 11, same).
  6. The integration step uses an antitone function M(u) = exp(-11 W(u)) + 11 kappa e^{-u} with
     W(u) = int_u^R k, instead of differentiating g = exp(-11 psi) almost everywhere; same
     inequality.  Lean: ode_comparison.
  7. The sign/nonnegativity of phi and kappa >= 0 are the only extra facts used; no extra
     hypothesis is added beyond the document's standing assumption X >= 0.
Verdict and the remaining gaps are in progress.txt.
-/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real


/-
dep:par1:thm, part A: numerical constants used in the chain.

Document (APPROACH/proofs/dep.tex, Lemma depP:par1:L4 and its proof):
  (A1) sum_{j>=0} eta_j <= 0.42 where eta_j = 1/(4 (j+1)^2)  [document: pi^2/24 < 0.42].
       Here proved elementarily: sum_{j<k} 1/(j+1)^2 <= 5/3 (no pi needed), so
       sum_{j<k} eta_j <= 5/12 < 0.42.
  (A2) 1.25^j/(j+1)^2 >= 0.07 for all j (document: min_j 1.25^j/(j+1)^2 > 0.073 at j=8,
       we prove >= 0.07 = 2 c* with c* = 0.035).
  (A3) 2/ln(1.2) <= 11, i.e. 2/11 <= ln(1.2) (document uses ln 1.2 in the window length).
Differences: none in content; (A1) uses 5/3 in place of pi^2/6 (weaker but elementary).
-/

namespace Par1

lemma sum_inv_sq_aux (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 5 / 3 - 2 / (2 * (k : ℝ) + 3) := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2
        ≤ 2 / (2 * (n : ℝ) + 3) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 3) := by
      push_cast
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have e : (2 : ℝ) / (2 * (n : ℝ) + 3) - 2 / (2 * ((n : ℝ) + 1) + 3)
          = 4 / ((2 * (n : ℝ) + 3) * (2 * ((n : ℝ) + 1) + 3)) := by
        field_simp
        ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_inv_sq_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 5 / 3 := by
  cases k with
  | zero => norm_num
  | succ m =>
    have := sum_inv_sq_aux m
    have h2 : (0 : ℝ) ≤ 2 / (2 * (m : ℝ) + 3) := by positivity
    linarith

/-- eta_j = 1/(4 (j+1)^2); partial sums are at most 5/12 < 0.42. -/
lemma sum_eta_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / (4 * ((j : ℝ) + 1) ^ 2) ≤ 5 / 12 := by
  have h := sum_inv_sq_le k
  have e : ∑ j ∈ Finset.range k, (1 : ℝ) / (4 * ((j : ℝ) + 1) ^ 2)
      = (1 / 4) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e]
  linarith

/-- 1.25^j / (j+1)^2 >= 0.07 for every j. -/
lemma ratio_ge_aux (n : ℕ) :
    (7 / 100 : ℝ) ≤ (5 / 4 : ℝ) ^ (8 + n) / (((8 + n : ℕ) : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hstep : (5 / 4 : ℝ) ^ (8 + m) / (((8 + m : ℕ) : ℝ) + 1) ^ 2
        ≤ (5 / 4 : ℝ) ^ (8 + (m + 1)) / (((8 + (m + 1) : ℕ) : ℝ) + 1) ^ 2 := by
      have e1 : (8 + (m + 1) : ℕ) = (8 + m) + 1 := by ring
      rw [e1]
      push_cast
      have hp : (5 / 4 : ℝ) ^ (8 + m + 1) = (5 / 4 : ℝ) ^ (8 + m) * (5 / 4) := pow_succ _ _
      rw [hp, div_le_div_iff₀ (by positivity) (by positivity)]
      have hq : (0 : ℝ) < (5 / 4 : ℝ) ^ (8 + m) := by positivity
      have key : ((8 : ℝ) + (m : ℝ) + 1 + 1) ^ 2 ≤ (5 / 4) * ((8 : ℝ) + (m : ℝ) + 1) ^ 2 := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left key hq.le]
    linarith

lemma ratio_ge (j : ℕ) : (7 / 100 : ℝ) ≤ (5 / 4 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 := by
  rcases Nat.lt_or_ge j 8 with hj | hj
  · interval_cases j <;> norm_num
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h := ratio_ge_aux n
    rw [Nat.add_comm] at h ⊢
    exact h

/-- ln(6/5) >= 2/11, so 2/ln(6/5) <= 11 (used with the window length ln 1.2). -/
lemma log_six_fifths_ge : (2 / 11 : ℝ) ≤ Real.log (6 / 5) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound (x := 2 / 11) (n := 4) (by norm_num [abs_of_pos]) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  have := (abs_le.mp h).2
  linarith

end Par1


/-
dep:par1:thm, part B: the one-step bound (document: Lemmas depP:par1:L2 and depP:par1:L3).

Setting (faithful to the document, Section dep:par1 "Definitions"):
  * mu : Measure R is the law of X (a probability measure).  The i.i.d. pair (X1,X2)
    is modelled by the product measure mu.prod mu on R x R (the statements only depend
    on the joint law).
  * Fb mu x := mu.real (Ioi x) is the survival function Fbar(x) = Prob(X > x).
  * Midpoint mu := for all t >= 0, Fbar(t) <= Prob((X1+X2)/2 > t)  (document: "Midpoint inequality").
  * h(x) = x * Fbar(x).

Document's step (L2+L3): for t > 0, eta in (0,1/4], q = Fbar(2 eta t), lambda = 2(1-eta):
  Prob(X1+X2 > 2t) <= 2 Fbar(lambda t) + 2 q (Fbar(t) - Fbar(lambda t))      (L2)
  h(t) <= h(lambda t) exp(2 eta + 2 q)  when q <= 1/4                          (L3)

Lean proof of L2: sum_bound_prod (event split into four product sets; the probability
of a product set is the product of the marginal probabilities by measureReal_prod_prod).
dep_par1_step is the algebra of L3 (copied verbatim from codex2/B/dep_par1_thm.lean, where
it was already checked).  step_prod combines them under the midpoint hypothesis at t.
Differences: none in content.  The copies X1,X2 are replaced by the coordinate maps of
mu.prod mu.
-/

open MeasureTheory Set

namespace Par1

/-- Survival function Fbar(x) = Prob(X > x) for the law mu. -/
noncomputable def Fb (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Ioi x)

/-- Midpoint inequality, with (X1,X2) i.i.d. modelled by mu.prod mu. -/
def Midpoint (μ : Measure ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → Fb μ t ≤ (μ.prod μ).real {p : ℝ × ℝ | t < (p.1 + p.2) / 2}

theorem dep_par1_step (t eta q A B : ℝ) (ht : 0 ≤ t)
    (he : 0 ≤ eta) (he' : eta ≤ 1 / 4)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 4) (hB : 0 ≤ B)
    (mid : A ≤ 2 * B + 2 * q * (A - B)) :
    t * A ≤ (2 * (1 - eta) * t * B) * Real.exp (2 * eta + 2 * q) := by
  have hden : 0 < 1 - 2*q := by linarith
  have heta : 0 < 1 - eta := by linarith
  have e1 : 1 ≤ (1 - eta) * Real.exp (2 * eta) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * eta)) heta.le
    nlinarith [mul_nonneg he (show 0 ≤ 1 - 2 * eta by linarith)]
  have e2 : 1 - q ≤ (1 - 2*q) * Real.exp (2*q) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * q)) hden.le
    nlinarith [mul_nonneg hq (show 0 ≤ 1 - 4 * q by linarith)]
  have hmid : A * (1 - 2*q) ≤ 2 * B * (1 - q) := by linarith
  have hmul := mul_le_mul e2 e1 (by norm_num : (0 : ℝ) ≤ 1)
    (mul_nonneg hden.le (Real.exp_pos _).le)
  apply le_of_mul_le_mul_right _ hden
  calc
    t * A * (1 - 2*q) = t * (A * (1 - 2*q)) := by ring
    _ ≤ t * (2 * B * (1 - q)) := mul_le_mul_of_nonneg_left hmid ht
    _ ≤ (t * (2 * B)) * (((1 - 2*q) * Real.exp (2*q)) * ((1 - eta) * Real.exp (2*eta))) := by
      simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hmul
        (mul_nonneg ht (mul_nonneg (by norm_num) hB))
    _ = (2 * (1 - eta) * t * B) * Real.exp (2 * eta + 2 * q) * (1 - 2*q) := by
      rw [Real.exp_add]
      ring

/-- Lemma L2 (event envelope) for the product measure. -/
theorem sum_bound_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] {t r : ℝ} (htr : t ≤ r) :
    (μ.prod μ).real {p : ℝ × ℝ | 2 * t < p.1 + p.2} ≤
      2 * μ.real (Ioi r) + 2 * μ.real (Ioi (2 * t - r)) * (μ.real (Ioi t) - μ.real (Ioi r)) := by
  have hsub : {p : ℝ × ℝ | 2 * t < p.1 + p.2} ⊆
      ((Ioi r ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ Ioi r)) ∪
        ((Ioc t r ×ˢ Ioi (2 * t - r)) ∪ (Ioi (2 * t - r) ×ˢ Ioc t r)) := by
    rintro ⟨x, y⟩ hp
    change 2 * t < x + y at hp
    by_cases hxr : r < x
    · exact Or.inl (Or.inl ⟨hxr, mem_univ _⟩)
    by_cases hyr : r < y
    · exact Or.inl (Or.inr ⟨mem_univ _, hyr⟩)
    have hx' : x ≤ r := le_of_not_gt hxr
    have hy' : y ≤ r := le_of_not_gt hyr
    by_cases hxt : t < x
    · have hYtail : 2 * t - r < y := by linarith
      exact Or.inr (Or.inl ⟨⟨hxt, hx'⟩, hYtail⟩)
    · have hXtail : 2 * t - r < x := by linarith
      have hYtail : t < y := by linarith [le_of_not_gt hxt]
      exact Or.inr (Or.inr ⟨hXtail, ⟨hYtail, hy'⟩⟩)
  have hIoc : μ.real (Ioc t r) = μ.real (Ioi t) - μ.real (Ioi r) := by
    rw [show Ioc t r = Ioi t \ Ioi r by ext; simp [and_comm]]
    exact measureReal_sdiff (Ioi_subset_Ioi htr) measurableSet_Ioi
  calc
    (μ.prod μ).real {p : ℝ × ℝ | 2 * t < p.1 + p.2}
        ≤ (μ.prod μ).real (((Ioi r ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ Ioi r)) ∪
            ((Ioc t r ×ˢ Ioi (2 * t - r)) ∪ (Ioi (2 * t - r) ×ˢ Ioc t r))) :=
          measureReal_mono hsub
    _ ≤ ((μ.prod μ).real (Ioi r ×ˢ (univ : Set ℝ)) + (μ.prod μ).real ((univ : Set ℝ) ×ˢ Ioi r))
          + ((μ.prod μ).real (Ioc t r ×ˢ Ioi (2 * t - r))
              + (μ.prod μ).real (Ioi (2 * t - r) ×ˢ Ioc t r)) :=
          (measureReal_union_le _ _).trans
            (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ = 2 * μ.real (Ioi r) + 2 * μ.real (Ioi (2 * t - r)) * (μ.real (Ioi t) - μ.real (Ioi r)) := by
      rw [measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod,
        measureReal_prod_prod, probReal_univ, hIoc]
      ring

/-- Lemma L3 (one step in terms of h) under the midpoint inequality at t. -/
theorem step_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] {t η : ℝ} (ht : 0 < t)
    (he : 0 ≤ η) (he' : η ≤ 1 / 4) (hq' : Fb μ (2 * η * t) ≤ 1 / 4)
    (mid : Fb μ t ≤ (μ.prod μ).real {p : ℝ × ℝ | t < (p.1 + p.2) / 2}) :
    t * Fb μ t ≤ (2 * (1 - η) * t * Fb μ (2 * (1 - η) * t)) *
      Real.exp (2 * η + 2 * Fb μ (2 * η * t)) := by
  have hr : 2 * t - 2 * (1 - η) * t = 2 * η * t := by ring
  have htr : t ≤ 2 * (1 - η) * t := by nlinarith
  have hb := sum_bound_prod μ htr
  rw [hr] at hb
  have hincl : (μ.prod μ).real {p : ℝ × ℝ | t < (p.1 + p.2) / 2} ≤
      (μ.prod μ).real {p : ℝ × ℝ | 2 * t < p.1 + p.2} := by
    refine measureReal_mono (fun p hp => ?_)
    change t < (p.1 + p.2) / 2 at hp
    change 2 * t < p.1 + p.2
    linarith
  have hmid : Fb μ t ≤ 2 * Fb μ (2 * (1 - η) * t) +
      2 * Fb μ (2 * η * t) * (Fb μ t - Fb μ (2 * (1 - η) * t)) := by
    unfold Fb at *
    linarith
  exact dep_par1_step t η (Fb μ (2 * η * t)) (Fb μ t) (Fb μ (2 * (1 - η) * t)) ht.le he he'
    measureReal_nonneg hq' measureReal_nonneg hmid

end Par1


/-
dep:par1:thm, part C: the chain (document: Lemma depP:par1:L4, "Chain", and the sums).

Document (proofs/dep.tex, depP:par1:L4):  with c* = 0.035, s0 with Fbar(c* s0) <= 1/4,
c0 = ln(1.2/c*), phi(r) = Fbar(e^r), for all x > s >= s0:
    h(s) <= 2 h(x) exp(0.84 + 11 * int_{ln s - c0}^{ln x} phi(u) du).

Lean objects:
  * c0 := Real.log (1.2 / 0.035)                      (document: c_0 = ln(1.2/0.035))
  * etaj j := 1 / (4 (j+1)^2)                          (document: eta_j = 1/(4(j+1)^2))
  * Tseq s 0 = s, Tseq s (j+1) = 2 (1 - etaj j) Tseq s j   (document: t_0 = s, t_{j+1} = lambda_j t_j)
  * phi mu u := Fb mu (exp u)                          (document: phi(r) = Fbar(e^r))
  * bwin s j := ln s - c0 + j ln(6/5)                  (window endpoints a_j, the
    document's windows [a_j - ln 1.2, a_j] with a_j = ln(c* s) + j ln 1.2)
  * k := the first index with t_k >= x (document: "let k be the first index with t_k >= x").
Document facts reproduced in Lean:
  - t_j >= s (3/2)^j (from eta_j <= 1/4);  2 eta_j t_j >= 0.035 s 1.2^j (uses 1.25^j/(j+1)^2 >= 0.07, part A).
  - q_j := Fbar(2 eta_j t_j) <= Fbar(0.035 s0) <= 1/4 for all j (so the step applies for all j).
  - the one-step bound (part B) at each j; iteration (dep_par1_iterate, copied).
  - sum of eta_j <= 5/12 (document: pi^2/24 < 0.42; here elementary, part A).  So 2 sum eta <= 5/6 <= 0.84.
  - q_j <= phi(a_j) = phi(b_{j+1}); the windows [b_j, b_{j+1}] are adjacent, so
    ln(6/5) * sum_{j<k} q_j <= int_{b_0}^{b_k} phi <= int_{ln s - c0}^{ln x} phi, and
    2/ln(6/5) <= 11 (part A: 2/11 <= ln(6/5)).  Document's constant 11 is this.
  - b_k <= ln x: exp(b_k) = 0.035 s (6/5)^{k-1} <= s (3/2)^{k-1} <= t_{k-1} < x.
Differences from the document: none in the statement.  The document's window bound
"int_{a_j - ln1.2}^{a_j} phi >= ln1.2 phi(a_j)" is used in the same form.  The
document's "1/ln 1.2 <= ..." is replaced by 2/11 <= ln(6/5) (proved by exp_bound).
-/

open MeasureTheory Set Filter Topology

namespace Par1

/-- c0 = ln(1.2 / 0.035). -/
noncomputable def c0 : ℝ := Real.log (1.2 / 0.035)

/-- eta_j = 1 / (4 (j+1)^2). -/
noncomputable def etaj (j : ℕ) : ℝ := 1 / (4 * ((j : ℝ) + 1) ^ 2)

/-- t_0 = s, t_{j+1} = 2 (1 - eta_j) t_j. -/
noncomputable def Tseq (s : ℝ) : ℕ → ℝ
  | 0 => s
  | (j + 1) => 2 * (1 - etaj j) * Tseq s j

/-- phi(u) = Fbar(e^u). -/
noncomputable def phi (μ : Measure ℝ) (u : ℝ) : ℝ := Fb μ (Real.exp u)

/-- Window endpoints b_j = ln s - c0 + j ln(6/5). -/
noncomputable def bwin (s : ℝ) (j : ℕ) : ℝ := Real.log s - c0 + (j : ℝ) * Real.log (6 / 5)

lemma etaj_bounds (j : ℕ) : 0 ≤ etaj j ∧ etaj j ≤ 1 / 4 := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hN : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
  unfold etaj
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

lemma Tseq_lower {s : ℝ} (hs : 0 < s) (j : ℕ) : s * (3 / 2 : ℝ) ^ j ≤ Tseq s j := by
  induction j with
  | zero => simp [Tseq]
  | succ j ih =>
    have hη := etaj_bounds j
    have hT : 0 ≤ Tseq s j := le_trans (by positivity) ih
    show s * (3 / 2 : ℝ) ^ (j + 1) ≤ 2 * (1 - etaj j) * Tseq s j
    have h2 : (3 / 2 : ℝ) ≤ 2 * (1 - etaj j) := by linarith [hη.2]
    rw [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hT]

lemma Tseq_pos {s : ℝ} (hs : 0 < s) (j : ℕ) : 0 < Tseq s j :=
  lt_of_lt_of_le (by positivity) (Tseq_lower hs j)

/-- 2 eta_j t_j >= 0.035 s 1.2^j  (uses 1.25^j / (j+1)^2 >= 0.07). -/
lemma eta_T_lower {s0 s : ℝ} (hs0 : 0 < s0) (hss0 : s0 ≤ s) (j : ℕ) :
    (0.035 : ℝ) * s * (6 / 5 : ℝ) ^ j ≤ 2 * etaj j * Tseq s j := by
  have hs : 0 < s := lt_of_lt_of_le hs0 hss0
  have hT := Tseq_lower hs j
  have hN : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
  have hq : (7 / 100 : ℝ) * ((j : ℝ) + 1) ^ 2 ≤ (5 / 4 : ℝ) ^ j :=
    (le_div_iff₀ hN).mp (ratio_ge j)
  have h32 : (3 / 2 : ℝ) ^ j = (6 / 5 : ℝ) ^ j * (5 / 4 : ℝ) ^ j := by
    rw [← mul_pow]; norm_num
  rw [h32] at hT
  have e : 2 * etaj j * Tseq s j = Tseq s j / (2 * ((j : ℝ) + 1) ^ 2) := by
    unfold etaj
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  have hp : 0 ≤ s * (6 / 5 : ℝ) ^ j := by positivity
  have key := mul_le_mul_of_nonneg_left hq hp
  have h35 : (0.035 : ℝ) = 7 / 200 := by norm_num
  rw [h35]
  nlinarith [key, hT]

lemma eta_q_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {s0 s : ℝ} (hs0 : 0 < s0)
    (hF : Fb μ (0.035 * s0) ≤ 1 / 4) (hss0 : s0 ≤ s) (j : ℕ) :
    Fb μ (2 * etaj j * Tseq s j) ≤ 1 / 4 := by
  have h1 := eta_T_lower hs0 hss0 j
  have hs : 0 ≤ s := by linarith
  have h2 : (0.035 : ℝ) * s0 ≤ 2 * etaj j * Tseq s j := by
    have h6 : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h7 : (0.035 : ℝ) * s0 ≤ 0.035 * s := by nlinarith
    have h8 : (0.035 : ℝ) * s ≤ 0.035 * s * (6 / 5 : ℝ) ^ j := by
      nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 0.035 * s)]
    linarith
  calc Fb μ (2 * etaj j * Tseq s j) ≤ Fb μ (0.035 * s0) :=
        measureReal_mono (Ioi_subset_Ioi h2)
    _ ≤ 1 / 4 := hF

/-- One step of the chain in terms of h (Lemma L3 applied at t_j with eta_j). -/
lemma step_fun {μ : Measure ℝ} [IsProbabilityMeasure μ] (hmid : Midpoint μ)
    {s0 s : ℝ} (hs0 : 0 < s0) (hF : Fb μ (0.035 * s0) ≤ 1 / 4) (hss0 : s0 ≤ s) (j : ℕ) :
    Tseq s j * Fb μ (Tseq s j) ≤
      (Tseq s (j + 1) * Fb μ (Tseq s (j + 1))) *
        Real.exp (2 * etaj j + 2 * Fb μ (2 * etaj j * Tseq s j)) := by
  have hs : 0 < s := lt_of_lt_of_le hs0 hss0
  have hpos := Tseq_pos hs j
  have hstep := step_prod μ hpos (etaj_bounds j).1 (etaj_bounds j).2
    (eta_q_le hs0 hF hss0 j) (hmid _ hpos.le)
  exact hstep

/-- Iteration (copied from codex2/B/dep_par1_thm.lean, dep_par1_iterate). -/
lemma iter_gen (h loss : ℕ → ℝ)
    (step : ∀ j, h j ≤ h (j + 1) * Real.exp (loss j)) (k : ℕ) :
    h 0 ≤ h k * Real.exp (∑ j ∈ Finset.range k, loss j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    have hk := mul_le_mul_of_nonneg_right (step k)
      (Real.exp_pos (∑ j ∈ Finset.range k, loss j)).le
    rw [Finset.sum_range_succ, Real.exp_add]
    convert hk using 1 <;> ring

lemma phi_antitone (μ : Measure ℝ) [IsProbabilityMeasure μ] : Antitone (phi μ) := by
  intro u v huv
  exact measureReal_mono (Ioi_subset_Ioi (Real.exp_le_exp.mpr huv))

lemma phi_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) : 0 ≤ phi μ u :=
  measureReal_nonneg

/-- Monotonicity of the window endpoints. -/
lemma bwin_mono (s : ℝ) {j k : ℕ} (h : j ≤ k) : bwin s j ≤ bwin s k := by
  unfold bwin
  have hL : 0 ≤ Real.log (6 / 5) := Real.log_nonneg (by norm_num)
  have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
  nlinarith

/-- exp(b_j) = s (7/240) (6/5)^j. -/
lemma exp_bwin {s : ℝ} (hs : 0 < s) (j : ℕ) :
    Real.exp (bwin s j) = s * (7 / 240) * (6 / 5 : ℝ) ^ j := by
  unfold bwin c0
  rw [show Real.log s - Real.log (1.2 / 0.035) + (j : ℝ) * Real.log (6 / 5)
      = Real.log s + -Real.log (1.2 / 0.035) + (j : ℝ) * Real.log (6 / 5) by ring]
  rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hs, Real.exp_nat_mul,
    Real.exp_log (show (0 : ℝ) < 6 / 5 by norm_num),
    Real.exp_log (show (0 : ℝ) < 1.2 / 0.035 by norm_num)]
  have h : (1.2 / 0.035 : ℝ)⁻¹ = 7 / 240 := by norm_num
  rw [h]

lemma exp_bwin_succ {s : ℝ} (hs : 0 < s) (j : ℕ) :
    Real.exp (bwin s (j + 1)) = (0.035 : ℝ) * s * (6 / 5 : ℝ) ^ j := by
  rw [exp_bwin hs, pow_succ]
  have h : (0.035 : ℝ) = 7 / 240 * (6 / 5) := by norm_num
  rw [h]
  ring

/-- q_j <= phi(b_{j+1}). -/
lemma q_le_phi {μ : Measure ℝ} [IsProbabilityMeasure μ] {s0 s : ℝ} (hs0 : 0 < s0)
    (hss0 : s0 ≤ s) (j : ℕ) :
    Fb μ (2 * etaj j * Tseq s j) ≤ phi μ (bwin s (j + 1)) := by
  have hs : 0 < s := lt_of_lt_of_le hs0 hss0
  unfold phi
  rw [exp_bwin_succ hs j]
  exact measureReal_mono (Ioi_subset_Ioi (eta_T_lower hs0 hss0 j))

/-- L * phi(b_{j+1}) <= int over the window [b_j, b_{j+1}] of phi, where L = ln(6/5). -/
lemma window_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (j : ℕ) :
    Real.log (6 / 5) * phi μ (bwin s (j + 1)) ≤
      ∫ u in bwin s j..bwin s (j + 1), phi μ u := by
  have hab : bwin s j ≤ bwin s (j + 1) := bwin_mono s (Nat.le_succ j)
  have hlen : bwin s (j + 1) - bwin s j = Real.log (6 / 5) := by
    unfold bwin
    push_cast
    ring
  have hint : IntervalIntegrable (phi μ) volume (bwin s j) (bwin s (j + 1)) :=
    (phi_antitone μ).intervalIntegrable
  have hmono : ∫ _u in bwin s j..bwin s (j + 1), phi μ (bwin s (j + 1))
      ≤ ∫ u in bwin s j..bwin s (j + 1), phi μ u := by
    have hc : IntervalIntegrable (fun _ : ℝ => phi μ (bwin s (j + 1))) volume
        (bwin s j) (bwin s (j + 1)) := intervalIntegrable_const
    exact intervalIntegral.integral_mono_on hab hc hint (fun u hu => phi_antitone μ hu.2)
  rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at hmono
  exact hmono

lemma sum_windows (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, ∫ u in bwin s j..bwin s (j + 1), phi μ u
      = ∫ u in bwin s 0..bwin s k, phi μ u :=
  intervalIntegral.sum_integral_adjacent_intervals (a := bwin s)
    (fun j _ => (phi_antitone μ).intervalIntegrable)

/-- Lemma L4 (document "Chain"): the quantitative chain bound. -/
theorem chain_L4 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hmid : Midpoint μ)
    {s0 : ℝ} (hs0 : 0 < s0) (hF : Fb μ (0.035 * s0) ≤ 1 / 4) {s x : ℝ}
    (hss0 : s0 ≤ s) (hsx : s < x) :
    s * Fb μ s ≤ 2 * (x * Fb μ x) *
      Real.exp (0.84 + 11 * ∫ u in (Real.log s - c0)..(Real.log x), phi μ u) := by
  classical
  have hs : 0 < s := lt_of_lt_of_le hs0 hss0
  have hx : 0 < x := hs.trans hsx
  -- an index with x <= t_j
  have hex : ∃ j : ℕ, x ≤ Tseq s j := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).eventually_ge_atTop
      (x / s)
    obtain ⟨j, hj⟩ := ht.exists
    refine ⟨j, ?_⟩
    have h1 := Tseq_lower hs j
    have h2 : x / s * s ≤ (3 / 2 : ℝ) ^ j * s := mul_le_mul_of_nonneg_right hj hs.le
    rw [div_mul_cancel₀ x hs.ne'] at h2
    nlinarith
  obtain ⟨k, hk, hkmin⟩ : ∃ k : ℕ, x ≤ Tseq s k ∧ ∀ m < k, Tseq s m < x :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => lt_of_not_ge (Nat.find_min hex hm)⟩
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp [Tseq] at hk
      linarith
    · exact h0
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hTm : Tseq s m < x := hkmin m (by omega)
  -- h at t_{m+1} is at most 2 h(x)
  have hTk2 : Tseq s (m + 1) < 2 * x := by
    show 2 * (1 - etaj m) * Tseq s m < 2 * x
    have hpos := Tseq_pos hs m
    have hη0 := (etaj_bounds m).1
    nlinarith [mul_nonneg hη0 hpos.le]
  have hhk : Tseq s (m + 1) * Fb μ (Tseq s (m + 1)) ≤ 2 * (x * Fb μ x) := by
    have hF1 : Fb μ (Tseq s (m + 1)) ≤ Fb μ x := measureReal_mono (Ioi_subset_Ioi hk)
    have hFT : 0 ≤ Fb μ (Tseq s (m + 1)) := measureReal_nonneg
    have hTpos : 0 ≤ Tseq s (m + 1) := (Tseq_pos hs (m + 1)).le
    calc Tseq s (m + 1) * Fb μ (Tseq s (m + 1)) ≤ (2 * x) * Fb μ (Tseq s (m + 1)) :=
          mul_le_mul_of_nonneg_right hTk2.le hFT
      _ ≤ (2 * x) * Fb μ x := mul_le_mul_of_nonneg_left hF1 (by positivity)
      _ = 2 * (x * Fb μ x) := by ring
  -- iterate the one-step bound
  set loss : ℕ → ℝ := fun j => 2 * etaj j + 2 * Fb μ (2 * etaj j * Tseq s j) with hloss
  set hh : ℕ → ℝ := fun j => Tseq s j * Fb μ (Tseq s j) with hhdef
  have hstep : ∀ j, hh j ≤ hh (j + 1) * Real.exp (loss j) :=
    fun j => step_fun hmid hs0 hF hss0 j
  have hiter := iter_gen hh loss hstep (m + 1)
  have hh0 : hh 0 = s * Fb μ s := by simp [hh, Tseq]
  -- sums
  have hsumη : ∑ j ∈ Finset.range (m + 1), etaj j ≤ 5 / 12 := sum_eta_le (m + 1)
  have hsumq_nonneg : 0 ≤ ∑ j ∈ Finset.range (m + 1), Fb μ (2 * etaj j * Tseq s j) :=
    Finset.sum_nonneg (fun j _ => measureReal_nonneg)
  have hL : (2 / 11 : ℝ) ≤ Real.log (6 / 5) := log_six_fifths_ge
  -- the windows
  have hwin : Real.log (6 / 5) * ∑ j ∈ Finset.range (m + 1), Fb μ (2 * etaj j * Tseq s j)
      ≤ ∫ u in bwin s 0..bwin s (m + 1), phi μ u := by
    rw [Finset.mul_sum, ← sum_windows μ s (m + 1)]
    apply Finset.sum_le_sum
    intro j _
    have hL0 : 0 ≤ Real.log (6 / 5) := Real.log_nonneg (by norm_num)
    exact (mul_le_mul_of_nonneg_left (q_le_phi hs0 hss0 j) hL0).trans (window_bound μ s j)
  -- the upper endpoint b_{m+1} <= ln x
  have hbm : bwin s (m + 1) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx, exp_bwin_succ hs m]
    have h1 : (6 / 5 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h2 := Tseq_lower hs m
    have h35 : (0.035 : ℝ) = 7 / 200 := by norm_num
    have h3 : (0.035 : ℝ) * s * (6 / 5 : ℝ) ^ m ≤ s * (3 / 2 : ℝ) ^ m := by
      have hp : 0 ≤ s * (6 / 5 : ℝ) ^ m := by positivity
      rw [h35]
      nlinarith [mul_le_mul_of_nonneg_left h1 hs.le, mul_nonneg hp (by norm_num : (0:ℝ) ≤ 1 - 7 / 200)]
    linarith
  have hb0 : bwin s 0 = Real.log s - c0 := by simp [bwin]
  have hbnd : Real.log s - c0 ≤ Real.log x := by
    rw [← hb0]
    exact (bwin_mono s (Nat.zero_le _)).trans hbm
  have hI : ∫ u in bwin s 0..bwin s (m + 1), phi μ u
      ≤ ∫ u in (Real.log s - c0)..(Real.log x), phi μ u := by
    rw [← hb0]
    exact intervalIntegral.integral_mono_interval le_rfl
      (bwin_mono s (Nat.zero_le _)) hbm (ae_of_all _ (fun u => phi_nonneg μ u))
      (phi_antitone μ).intervalIntegrable
  have hI0 : 0 ≤ ∫ u in (Real.log s - c0)..(Real.log x), phi μ u :=
    intervalIntegral.integral_nonneg hbnd (fun u _ => phi_nonneg μ u)
  -- 2 sum q_j <= 11 I
  have hq2 : 2 * ∑ j ∈ Finset.range (m + 1), Fb μ (2 * etaj j * Tseq s j)
      ≤ 11 * ∫ u in (Real.log s - c0)..(Real.log x), phi μ u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) hsumq_nonneg]
  -- the sum of losses
  have hsl : ∑ j ∈ Finset.range (m + 1), loss j
      = 2 * (∑ j ∈ Finset.range (m + 1), etaj j)
        + 2 * ∑ j ∈ Finset.range (m + 1), Fb μ (2 * etaj j * Tseq s j) := by
    simp only [hloss, Finset.sum_add_distrib, Finset.mul_sum]
  have h84 : (0.84 : ℝ) = 84 / 100 := by norm_num
  have hlossB : ∑ j ∈ Finset.range (m + 1), loss j
      ≤ 0.84 + 11 * ∫ u in (Real.log s - c0)..(Real.log x), phi μ u := by
    rw [hsl, h84]
    linarith
  have hexp := Real.exp_le_exp.mpr hlossB
  have hhnn : 0 ≤ hh (m + 1) := mul_nonneg (Tseq_pos hs (m + 1)).le measureReal_nonneg
  calc s * Fb μ s = hh 0 := hh0.symm
    _ ≤ hh (m + 1) * Real.exp (∑ j ∈ Finset.range (m + 1), loss j) := hiter
    _ ≤ hh (m + 1) * Real.exp (0.84 + 11 * ∫ u in (Real.log s - c0)..(Real.log x), phi μ u) :=
        mul_le_mul_of_nonneg_left hexp hhnn
    _ ≤ (2 * (x * Fb μ x)) * Real.exp (0.84 + 11 * ∫ u in (Real.log s - c0)..(Real.log x), phi μ u) :=
        mul_le_mul_of_nonneg_right hhk (Real.exp_pos _).le

end Par1


/-
dep:par1:thm, part D: the integration step (document: proof of Theorem dep:par1:thm, the
"Let g = exp(-11 psi)" argument).

Document: phi is non-increasing, psi(r) = int_r^R phi, and for r in [r0, R)
  phi(r) <= kappa e^{-r} e^{11 psi(r)}   (kappa = 2 h(x) e^{0.84+11 c0}),
then  g = e^{-11 psi} is absolutely continuous with g' = 11 phi g <= 11 kappa e^{-r},
g(R) = 1, and integrating over [r0,R] gives 1 - g(r0) <= 11 kappa e^{-r0}.

Lean version (no derivative of psi is needed): with W(u) = int_u^R k, k(v) = kappa e^{-v} e^{11 psi(v)}
(continuous), the function M(u) = exp(-11 W(u)) + 11 kappa e^{-u} is antitone on [r0,R],
because M'(u) = 11 kappa e^{-u} (exp(11 psi(u) - 11 W(u)) - 1) <= 0 (psi <= W).  Then
M(r0) >= M(R) >= 1 and psi(r0) <= W(r0) give 1 - exp(-11 psi(r0)) <= 11 kappa e^{-r0}.
Differences from the document: the document differentiates g almost everywhere; here the
same inequality is obtained from the antitone function M, which needs only W' = -k.
Hypotheses: phi antitone and nonnegative (document: phi non-increasing, 0 <= phi);
kappa >= 0; the one-step bound is required for r in [r0, R) only (as in the document).
-/

open MeasureTheory Set Filter Topology

namespace Par1

theorem ode_comparison (φ : ℝ → ℝ) (hφ : Antitone φ) (hφ0 : ∀ u, 0 ≤ φ u)
    {r0 R κ : ℝ} (hr : r0 ≤ R) (hκ : 0 ≤ κ)
    (hbound : ∀ u, r0 ≤ u → u < R →
      φ u ≤ κ * Real.exp (-u) * Real.exp (11 * ∫ v in u..R, φ v)) :
    1 - Real.exp (-(11 * ∫ v in r0..R, φ v)) ≤ 11 * κ * Real.exp (-r0) := by
  have hint : ∀ a b, IntervalIntegrable φ volume a b := fun a b => hφ.intervalIntegrable
  -- psi and its continuity
  set ψ : ℝ → ℝ := fun u => ∫ v in u..R, φ v with hψdef
  have hψcont : Continuous ψ := by
    have hfun : ψ = fun u => -(∫ v in R..u, φ v) := by
      funext u
      show (∫ v in u..R, φ v) = -(∫ v in R..u, φ v)
      rw [intervalIntegral.integral_symm R u]
    rw [hfun]
    exact (intervalIntegral.continuous_primitive hint R).neg
  -- k and its continuity
  set k : ℝ → ℝ := fun v => κ * Real.exp (-v) * Real.exp (11 * ψ v) with hkdef
  have hkcont : Continuous k := by
    rw [hkdef]
    fun_prop
  -- W(u) = int_u^R k and its derivative -k(u)
  set W : ℝ → ℝ := fun u => ∫ v in u..R, k v with hWdef
  have hWderiv : ∀ u, HasDerivAt W (-k u) u := by
    have hfun : W = fun u => -(∫ v in R..u, k v) := by
      funext u
      show (∫ v in u..R, k v) = -(∫ v in R..u, k v)
      rw [intervalIntegral.integral_symm R u]
    intro u
    rw [hfun]
    exact ((hkcont.integral_hasStrictDerivAt R u).hasDerivAt).neg
  -- psi <= W on [r0, R]
  have hψW : ∀ u, r0 ≤ u → u ≤ R → ψ u ≤ W u := by
    intro u hu1 hu2
    have hab : u ≤ R := hu2
    have hae : φ ≤ᵐ[volume.restrict (Icc u R)] k := by
      have hne : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ R :=
        (Set.countable_singleton R).ae_notMem volume |>.mono fun v hv => hv
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne] with v hv hvI
      have hvR : v < R := lt_of_le_of_ne hvI.2 hv
      exact hbound v (le_trans hu1 hvI.1) hvR
    exact intervalIntegral.integral_mono_ae_restrict hab (hint u R) (hkcont.intervalIntegrable _ _) hae
  -- M(u) = exp(-11 W(u)) + 11 kappa exp(-u)
  set M : ℝ → ℝ := fun u => Real.exp (-(11 * W u)) + 11 * κ * Real.exp (-u) with hMdef
  have hMderiv : ∀ u, HasDerivAt M
      (Real.exp (-(11 * W u)) * (11 * k u) + 11 * κ * (Real.exp (-u) * (-1))) u := by
    intro u
    have h1 : HasDerivAt (fun u => -(11 * W u)) (-(11 * (-k u))) u :=
      ((hWderiv u).const_mul 11).neg
    have h2 : HasDerivAt (fun u => Real.exp (-(11 * W u)))
        (Real.exp (-(11 * W u)) * (-(11 * (-k u)))) u := h1.exp
    have h3 : HasDerivAt (fun u => Real.exp (-u)) (Real.exp (-u) * (-1)) u := by
      have := (hasDerivAt_neg u).exp
      simpa using this
    have h4 := (h3.const_mul (11 * κ))
    have h5 := h2.add h4
    convert h5 using 1
    ring
  have hMcont : Continuous M := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (hMderiv u).continuousAt
  -- M is antitone on [r0, R]
  have hanti : AntitoneOn M (Icc r0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc r0 R) hMcont.continuousOn
    · intro u _
      exact (hMderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hMderiv u).deriv]
      have hpsi := hψW u hu.1.le hu.2.le
      have hAB : Real.exp (11 * ψ u) * Real.exp (-(11 * W u)) ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      have hpos : 0 ≤ κ * Real.exp (-u) := by positivity
      have hk : k u = κ * Real.exp (-u) * Real.exp (11 * ψ u) := rfl
      rw [hk]
      nlinarith [mul_nonneg hpos (sub_nonneg.mpr hAB)]
  -- conclude
  have hMR : M R ≤ M r0 := hanti ⟨le_refl r0, hr⟩ ⟨hr, le_refl R⟩ hr
  have hWR : W R = 0 := by
    show (∫ v in R..R, k v) = 0
    exact intervalIntegral.integral_same
  have hMR' : M R = 1 + 11 * κ * Real.exp (-R) := by
    show Real.exp (-(11 * W R)) + 11 * κ * Real.exp (-R) = _
    rw [hWR]
    simp
  have hMr0 : M r0 = Real.exp (-(11 * W r0)) + 11 * κ * Real.exp (-r0) := rfl
  have hlow : 1 - 11 * κ * Real.exp (-r0) ≤ Real.exp (-(11 * W r0)) := by
    have hpos : 0 ≤ κ * Real.exp (-R) := by positivity
    nlinarith
  have hψr0 : ψ r0 ≤ W r0 := hψW r0 le_rfl hr
  have hexp : Real.exp (-(11 * W r0)) ≤ Real.exp (-(11 * ψ r0)) :=
    Real.exp_le_exp.mpr (by linarith)
  show 1 - Real.exp (-(11 * ψ r0)) ≤ 11 * κ * Real.exp (-r0)
  linarith

end Par1


/-
dep:par1:thm, part E: a bounded non-negative law satisfying the midpoint inequality is a point mass.
(Document: Lemma depP:par1:L1 "A finite mean forces a constant", which uses the strong law of
large numbers.  Here a second-moment argument replaces the LLN.)

Document's statement: if the midpoint inequality holds and E X < infinity, then X is a.s. constant.
Lean statement (bounded_dirac): for a probability law mu on R with mu(Iio 0)=0 (X >= 0 a.s.),
mu(Ioi M)=0 for some M (X bounded above a.s., which is what F_bar(e s0)=0 gives), and the
midpoint inequality, there is c with mu {c} = 1 (X a.s. constant).

Proof (Lean):  Let m1 = E X, m2 = E X^2, Y = (X1+X2)/2 with (X1,X2) ~ mu.prod mu.
 (a) layer cake (Mathlib lintegral_eq_lintegral_meas_lt) and the pointwise tail comparison
     mu(X^2 > t) <= P(Y^2 > t) for t > 0, which follows from the midpoint inequality at sqrt t
     and mu(X < 0) = 0.  Hence m2 <= E Y^2.
 (b) E Y^2 = (m2 + m1^2)/2 by independence (integral_prod_mul).  So m2 <= m1^2.
 (c) E (X - m1)^2 = m2 - m1^2 <= 0, so (X - m1)^2 = 0 a.s., so X = m1 a.s.
Differences from the document: second moments instead of the LLN (same conclusion, same
hypotheses; the bounded case is all that is needed in dep:par1:thm).
-/

open MeasureTheory Set

namespace Par1

lemma sq_tail_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (hmid : Midpoint μ) {t : ℝ} (ht : 0 < t) :
    μ {a : ℝ | t < a ^ 2} ≤ (μ.prod μ) {p : ℝ × ℝ | t < ((p.1 + p.2) / 2) ^ 2} := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h1 : μ {a : ℝ | t < a ^ 2} ≤ μ (Ioi (Real.sqrt t)) := by
    calc μ {a : ℝ | t < a ^ 2} ≤ μ (Ioi (Real.sqrt t) ∪ Iio 0) := by
          apply measure_mono
          intro a ha
          change t < a ^ 2 at ha
          by_cases hpos : 0 ≤ a
          · left
            show Real.sqrt t < a
            by_contra hcon
            push_neg at hcon
            nlinarith [mul_le_mul hcon hcon hpos hs.le]
          · right
            exact lt_of_not_ge hpos
      _ ≤ μ (Ioi (Real.sqrt t)) + μ (Iio 0) := measure_union_le _ _
      _ = μ (Ioi (Real.sqrt t)) := by rw [h0, add_zero]
  have h2 : μ (Ioi (Real.sqrt t)) ≤ (μ.prod μ) {p : ℝ × ℝ | Real.sqrt t < (p.1 + p.2) / 2} := by
    have hreal := hmid (Real.sqrt t) hs.le
    unfold Fb at hreal
    simp only [measureReal_def] at hreal
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have h3 : (μ.prod μ) {p : ℝ × ℝ | Real.sqrt t < (p.1 + p.2) / 2}
      ≤ (μ.prod μ) {p : ℝ × ℝ | t < ((p.1 + p.2) / 2) ^ 2} := by
    apply measure_mono
    intro p hp
    change Real.sqrt t < (p.1 + p.2) / 2 at hp
    change t < ((p.1 + p.2) / 2) ^ 2
    have hY : 0 < (p.1 + p.2) / 2 + Real.sqrt t := by linarith
    nlinarith [mul_pos (sub_pos.mpr hp) hY]
  exact h1.trans (h2.trans h3)

lemma second_moment_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (hmid : Midpoint μ) (hI1 : Integrable (fun x : ℝ => x ^ 2) μ)
    (hY2 : Integrable (fun p : ℝ × ℝ => ((p.1 + p.2) / 2) ^ 2) (μ.prod μ)) :
    ∫ x, x ^ 2 ∂μ ≤ ∫ p, ((p.1 + p.2) / 2) ^ 2 ∂(μ.prod μ) := by
  have hnn1 : 0 ≤ᵐ[μ] (fun x : ℝ => x ^ 2) := Filter.Eventually.of_forall fun x => sq_nonneg x
  have hnn2 : 0 ≤ᵐ[(μ.prod μ)] (fun p : ℝ × ℝ => ((p.1 + p.2) / 2) ^ 2) :=
    Filter.Eventually.of_forall fun p => sq_nonneg _
  have L1 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ = ∫⁻ t in Ioi 0, μ {a : ℝ | t < a ^ 2} :=
    lintegral_eq_lintegral_meas_lt μ hnn1 ((continuous_pow 2).measurable.aemeasurable)
  have L2 : ∫⁻ p, ENNReal.ofReal (((p.1 + p.2) / 2) ^ 2) ∂(μ.prod μ)
      = ∫⁻ t in Ioi 0, (μ.prod μ) {p : ℝ × ℝ | t < ((p.1 + p.2) / 2) ^ 2} :=
    lintegral_eq_lintegral_meas_lt (μ.prod μ) hnn2
      ((continuous_pow 2).measurable.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + p.2) / 2).measurable).aemeasurable
  have hmono : ∫⁻ t in Ioi 0, μ {a : ℝ | t < a ^ 2}
      ≤ ∫⁻ t in Ioi 0, (μ.prod μ) {p : ℝ × ℝ | t < ((p.1 + p.2) / 2) ^ 2} :=
    setLIntegral_mono' measurableSet_Ioi (fun t ht => sq_tail_le μ h0 hmid ht)
  have key : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ
      ≤ ∫⁻ p, ENNReal.ofReal (((p.1 + p.2) / 2) ^ 2) ∂(μ.prod μ) := by
    rw [L1, L2]
    exact hmono
  rw [← ofReal_integral_eq_lintegral_ofReal hI1 hnn1,
    ← ofReal_integral_eq_lintegral_ofReal hY2 hnn2] at key
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p => sq_nonneg _)).mp key

/-- Integrability of x and x^2 for a law carried by [0, M] (up to null sets). -/
lemma bounded_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (M : ℝ) (hM : μ (Ioi M) = 0) :
    Integrable (fun x : ℝ => x) μ ∧ Integrable (fun x : ℝ => x ^ 2) μ := by
  have hb : ∀ᵐ x ∂μ, |x| ≤ |M| := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h0 hM)
    change ¬ |x| ≤ |M| at hx
    by_cases hxneg : x < 0
    · exact Or.inl hxneg
    · right
      push_neg at hxneg
      rw [abs_of_nonneg hxneg] at hx
      push_neg at hx
      exact lt_of_le_of_lt (le_abs_self M) hx
  constructor
  · refine Integrable.of_bound (measurable_id.aestronglyMeasurable) |M| ?_
    exact hb.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx
  · refine Integrable.of_bound ((continuous_pow 2).measurable.aestronglyMeasurable) (|M| ^ 2) ?_
    refine hb.mono fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ |M| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2

lemma moment_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hI0 : Integrable (fun x : ℝ => x) μ) (hI1 : Integrable (fun x : ℝ => x ^ 2) μ) :
    ∫ p, ((p.1 + p.2) / 2) ^ 2 ∂(μ.prod μ)
      = ((∫ x, x ^ 2 ∂μ) + (∫ x, x ∂μ) ^ 2) / 2 := by
  have J1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (μ.prod μ) := by
    have := Integrable.mul_prod hI1 (integrable_const (1 : ℝ) (μ := μ))
    simpa using this
  have J2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) (μ.prod μ) := by
    have := Integrable.mul_prod (integrable_const (1 : ℝ) (μ := μ)) hI1
    simpa using this
  have J3 : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (μ.prod μ) :=
    Integrable.mul_prod hI0 hI0
  have e : (fun p : ℝ × ℝ => ((p.1 + p.2) / 2) ^ 2)
      = fun p => (1 / 4 : ℝ) * p.1 ^ 2 + (1 / 4 : ℝ) * p.2 ^ 2 + (1 / 2 : ℝ) * (p.1 * p.2) := by
    funext p
    ring
  have c1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μ.prod μ) = ∫ x, x ^ 2 ∂μ := by
    have := integral_fun_fst (μ := μ) (ν := μ) (fun x : ℝ => x ^ 2)
    simpa [probReal_univ] using this
  have c2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ.prod μ) = ∫ x, x ^ 2 ∂μ := by
    have := integral_fun_snd (μ := μ) (ν := μ) (fun x : ℝ => x ^ 2)
    simpa [probReal_univ] using this
  have c3 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μ.prod μ) = (∫ x, x ∂μ) * (∫ x, x ∂μ) := by
    have := integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ => x) (fun x : ℝ => x)
    simpa using this
  have I_a : Integrable (fun p : ℝ × ℝ => (1 / 4 : ℝ) * p.1 ^ 2) (μ.prod μ) := J1.const_mul _
  have I_b : Integrable (fun p : ℝ × ℝ => (1 / 4 : ℝ) * p.2 ^ 2) (μ.prod μ) := J2.const_mul _
  have I_c : Integrable (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (p.1 * p.2)) (μ.prod μ) :=
    J3.const_mul _
  have I_ab : Integrable (fun p : ℝ × ℝ => (1 / 4 : ℝ) * p.1 ^ 2 + (1 / 4 : ℝ) * p.2 ^ 2)
      (μ.prod μ) := I_a.add I_b
  rw [e, integral_add I_ab I_c, integral_add I_a I_b, integral_const_mul, integral_const_mul,
    integral_const_mul, c1, c2, c3]
  ring

lemma dirac_of_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hI0 : Integrable (fun x : ℝ => x) μ) (hI1 : Integrable (fun x : ℝ => x ^ 2) μ)
    (hle : ∫ x, x ^ 2 ∂μ ≤ (∫ x, x ∂μ) ^ 2) : ∃ c : ℝ, μ {c} = 1 := by
  set m1 := ∫ x, x ∂μ with hm1
  set m2 := ∫ x, x ^ 2 ∂μ with hm2
  have hA : Integrable (fun x : ℝ => x ^ 2 - 2 * m1 * x) μ := hI1.sub (hI0.const_mul _)
  have hfun : (fun x : ℝ => (x - m1) ^ 2) = fun x => (x ^ 2 - 2 * m1 * x) + m1 ^ 2 := by
    funext x
    ring
  have hint : Integrable (fun x : ℝ => (x - m1) ^ 2) μ := by
    rw [hfun]
    exact hA.add (integrable_const _)
  have hg : ∫ x, (x - m1) ^ 2 ∂μ = m2 - m1 ^ 2 := by
    rw [hfun, integral_add hA (integrable_const _), integral_sub hI1 (hI0.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul, hm1, hm2]
    ring
  have hzero : ∫ x, (x - m1) ^ 2 ∂μ = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun x => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (x - m1)) hint).mp hzero
  have hae2 : ∀ᵐ x ∂μ, x = m1 := by
    filter_upwards [hae] with x hx
    have h' : (x - m1) ^ 2 = 0 := hx
    have : x - m1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h'
    linarith
  have hcompl : μ {m1}ᶜ = 0 := by
    have := ae_iff.mp hae2
    exact this
  exact ⟨m1, (prob_compl_eq_zero_iff (measurableSet_singleton m1)).mp hcompl⟩

/-- Lemma E (bounded case): a bounded non-negative law with the midpoint inequality is a point mass. -/
theorem bounded_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (hmid : Midpoint μ) (M : ℝ) (hM : μ (Ioi M) = 0) : ∃ c : ℝ, μ {c} = 1 := by
  obtain ⟨hI0, hI1⟩ := bounded_integrable μ h0 M hM
  have hY2 : Integrable (fun p : ℝ × ℝ => ((p.1 + p.2) / 2) ^ 2) (μ.prod μ) := by
    have J1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (μ.prod μ) := by
      have := Integrable.mul_prod hI1 (integrable_const (1 : ℝ) (μ := μ))
      simpa using this
    have J2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) (μ.prod μ) := by
      have := Integrable.mul_prod (integrable_const (1 : ℝ) (μ := μ)) hI1
      simpa using this
    have J3 : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (μ.prod μ) :=
      Integrable.mul_prod hI0 hI0
    have e : (fun p : ℝ × ℝ => ((p.1 + p.2) / 2) ^ 2)
        = fun p => (1 / 4 : ℝ) * p.1 ^ 2 + (1 / 4 : ℝ) * p.2 ^ 2 + (1 / 2 : ℝ) * (p.1 * p.2) := by
      funext p
      ring
    rw [e]
    exact ((J1.const_mul _).add (J2.const_mul _)).add (J3.const_mul _)
  have hsec := second_moment_le μ h0 hmid hI1 hY2
  rw [moment_identity μ hI0 hI1] at hsec
  exact dirac_of_moment μ hI0 hI1 (by linarith)

end Par1


/-
dep:par1:thm, part F: assembly.  Statements to be checked against APPROACH/claims/dep.tex, label dep:par1:thm.

Document (dep.tex, Theorem dep:par1:thm):  X >= 0 i.i.d. copies, Fbar(x) = Prob(X > x), h(x) = x Fbar(x).
 (i)  If X is not a.s. constant and satisfies the midpoint inequality, then liminf_{x->inf} h(x) > 0.
 (ii) In particular this holds under WUVS (weak uniform VaR superadditivity):
      Prob(theta X1 + (1-theta) X2 > t) >= Fbar(t) for all t and all theta in (0,1).
 (iii) Quantitatively: if Fbar(0.035 s0) <= 1/4 then
      h(x) >= (s0/22)(1 - exp(-11 Fbar(e s0))) exp(-0.84 - 11 c0)  for all x >= e s0,
      with c0 = ln(1.2/0.035).

Lean objects (see parts A-E for the lemmas):
 * the law of X is a probability measure mu on R with mu(Iio 0) = 0 (X >= 0 a.s.);
 * (X1, X2) i.i.d. is modelled by mu.prod mu (only the joint law matters);
 * Fb mu x = mu.real (Ioi x) = Fbar(x);  Midpoint mu = midpoint inequality (for t >= 0);
 * "X not a.s. constant" = forall c, mu {c} <> 1;
 * WUVS mu = forall theta in (0,1), forall t in R, Fb mu t <= (mu.prod mu).real {p | t < theta p.1 + (1-theta) p.2};
 * liminf is taken in EReal (the real-valued liminf is not meaningful for an unbounded-above h).
Differences from the document: (a) X is replaced by its law mu, X1, X2 by coordinates of mu.prod mu
(same statements); (b) the liminf is in EReal; (c) "X not a.s. constant" is stated as mu {c} <> 1
for all c (equivalent for probability measures); (d) WUVS is stated for all t in R, as in the
document ("for all t").  No hypothesis is added beyond X >= 0 a.s., which the document assumes
as a standing hypothesis.
-/

open MeasureTheory Set Filter Topology

namespace Par1

lemma Fb_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : 0 ≤ Fb μ x :=
  measureReal_nonneg

lemma Fb_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : Fb μ x ≤ 1 :=
  measureReal_le_one

/-- Quantitative bound (document: the last display of Theorem dep:par1:thm). -/
theorem dep_par1_quant (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (hmid : Midpoint μ) {s0 : ℝ} (hs0 : 0 < s0) (hF : Fb μ (0.035 * s0) ≤ 1 / 4) :
    ∀ x : ℝ, Real.exp 1 * s0 ≤ x →
      s0 / 22 * (1 - Real.exp (-(11 * Fb μ (Real.exp 1 * s0)))) * Real.exp (-0.84 - 11 * c0)
        ≤ x * Fb μ x := by
  intro x hx
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hexs : 0 < Real.exp 1 * s0 := by positivity
  have hxpos : 0 < x := lt_of_lt_of_le hexs hx
  have hs0x : s0 ≤ x := by nlinarith
  have hxF : 0 ≤ x * Fb μ x := mul_nonneg hxpos.le (Fb_nonneg μ x)
  set E : ℝ := Real.exp (0.84 + 11 * c0) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  set κ : ℝ := 2 * (x * Fb μ x) * E with hκdef
  have hκ : 0 ≤ κ := mul_nonneg (mul_nonneg (by norm_num) hxF) hEpos.le
  have hc0 : 0 ≤ c0 := by
    unfold c0
    apply Real.log_nonneg
    norm_num
  -- the one-step bound for the integrand phi
  have hbound : ∀ u, Real.log s0 ≤ u → u < Real.log x →
      phi μ u ≤ κ * Real.exp (-u) * Real.exp (11 * ∫ v in u..Real.log x, phi μ v) := by
    intro u hu1 hu2
    have hss0 : s0 ≤ Real.exp u := by
      calc s0 = Real.exp (Real.log s0) := (Real.exp_log hs0).symm
        _ ≤ Real.exp u := Real.exp_le_exp.mpr hu1
    have hsx : Real.exp u < x := by
      calc Real.exp u < Real.exp (Real.log x) := Real.exp_lt_exp.mpr hu2
        _ = x := Real.exp_log hxpos
    have hch := chain_L4 hmid hs0 hF hss0 hsx
    rw [Real.log_exp] at hch
    have hint : ∀ a b : ℝ, IntervalIntegrable (phi μ) volume a b :=
      fun a b => (phi_antitone μ).intervalIntegrable
    have hsplit : ∫ v in (u - c0)..Real.log x, phi μ v
        = (∫ v in (u - c0)..u, phi μ v) + ∫ v in u..Real.log x, phi μ v :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    have hcross : ∫ v in (u - c0)..u, phi μ v ≤ c0 := by
      have h1 : ∫ v in (u - c0)..u, phi μ v ≤ ∫ _v in (u - c0)..u, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) (hint _ _)
          intervalIntegrable_const (fun v _ => Fb_le_one μ (Real.exp v))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have hpsi0 : 0 ≤ ∫ v in u..Real.log x, phi μ v :=
      intervalIntegral.integral_nonneg (by linarith [hu2]) (fun v _ => phi_nonneg μ v)
    -- chain inequality with the split integral
    have hmono : Real.exp (0.84 + 11 * (∫ v in (u - c0)..Real.log x, phi μ v))
        ≤ Real.exp (0.84 + 11 * c0 + 11 * ∫ v in u..Real.log x, phi μ v) := by
      apply Real.exp_le_exp.mpr
      rw [hsplit]
      linarith
    have hA : Real.exp u * phi μ u ≤ κ * Real.exp (11 * ∫ v in u..Real.log x, phi μ v) := by
      have e1 : Real.exp u * phi μ u = Real.exp u * Fb μ (Real.exp u) := rfl
      have e2 : κ * Real.exp (11 * ∫ v in u..Real.log x, phi μ v)
          = 2 * (x * Fb μ x) * Real.exp (0.84 + 11 * c0 + 11 * ∫ v in u..Real.log x, phi μ v) := by
        rw [hκdef, hEdef, Real.exp_add (0.84 + 11 * c0) (11 * ∫ v in u..Real.log x, phi μ v)]
        ring
      rw [e1, e2]
      have hs_eq : Real.exp u * Fb μ (Real.exp u) = Real.exp u * Fb μ (Real.exp u) := rfl
      have hch' : Real.exp u * Fb μ (Real.exp u)
          ≤ 2 * (x * Fb μ x) * Real.exp (0.84 + 11 * (∫ v in (u - c0)..Real.log x, phi μ v)) := hch
      have hm2 : 2 * (x * Fb μ x) * Real.exp (0.84 + 11 * (∫ v in (u - c0)..Real.log x, phi μ v))
          ≤ 2 * (x * Fb μ x) * Real.exp (0.84 + 11 * c0 + 11 * ∫ v in u..Real.log x, phi μ v) :=
        mul_le_mul_of_nonneg_left hmono (by positivity [hxF])
      exact hch'.trans hm2
    calc phi μ u = Real.exp (-u) * (Real.exp u * phi μ u) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-u) * (κ * Real.exp (11 * ∫ v in u..Real.log x, phi μ v)) :=
          mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
      _ = κ * Real.exp (-u) * Real.exp (11 * ∫ v in u..Real.log x, phi μ v) := by ring
  -- integrate (Lemma: ode_comparison)
  have hr : Real.log s0 ≤ Real.log x := Real.log_le_log hs0 hs0x
  have hode := ode_comparison (phi μ) (phi_antitone μ) (phi_nonneg μ) hr hκ hbound
  have hexpr0 : Real.exp (-Real.log s0) = s0⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hs0]
  -- lower bound for the integral over [log s0, log x]
  have hR1 : Real.log s0 + 1 ≤ Real.log x := by
    have h := Real.log_le_log hexs hx
    rw [Real.log_mul (Real.exp_pos 1).ne' hs0.ne', Real.log_exp] at h
    linarith
  have hpsi : Fb μ (Real.exp 1 * s0) ≤ ∫ v in Real.log s0..Real.log x, phi μ v := by
    have hint : ∀ a b : ℝ, IntervalIntegrable (phi μ) volume a b :=
      fun a b => (phi_antitone μ).intervalIntegrable
    have hval : Fb μ (Real.exp 1 * s0) = phi μ (Real.log s0 + 1) := by
      unfold phi
      rw [Real.exp_add, Real.exp_log hs0, mul_comm]
    calc Fb μ (Real.exp 1 * s0) = phi μ (Real.log s0 + 1) := hval
      _ = ∫ _v in Real.log s0..(Real.log s0 + 1), phi μ (Real.log s0 + 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ ∫ v in Real.log s0..(Real.log s0 + 1), phi μ v :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hint _ _) (fun v hv => phi_antitone μ hv.2)
      _ ≤ ∫ v in Real.log s0..Real.log x, phi μ v :=
          intervalIntegral.integral_mono_interval le_rfl (by linarith) hR1
            (ae_of_all _ fun v => phi_nonneg μ v) (hint _ _)
  have hexp11 : Real.exp (-(11 * ∫ v in Real.log s0..Real.log x, phi μ v))
      ≤ Real.exp (-(11 * Fb μ (Real.exp 1 * s0))) :=
    Real.exp_le_exp.mpr (by linarith)
  -- 1 - exp(-11 psi0) <= 11 kappa / s0
  have hstep : 1 - Real.exp (-(11 * Fb μ (Real.exp 1 * s0))) ≤ 11 * κ * s0⁻¹ := by
    have h1 := hode
    rw [hexpr0] at h1
    linarith
  -- conclude
  have hEinv : Real.exp (-0.84 - 11 * c0) = E⁻¹ := by
    rw [hEdef, ← Real.exp_neg]
    congr 1
    ring
  rw [hEinv]
  have hs0inv : s0 * s0⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
  have key : s0 / 22 * (1 - Real.exp (-(11 * Fb μ (Real.exp 1 * s0)))) ≤ x * Fb μ x * E := by
    have h2 := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ s0 / 22)
    have e3 : s0 / 22 * (11 * κ * s0⁻¹) = x * Fb μ x * E := by
      rw [hκdef]
      field_simp
      ring
    linarith
  calc s0 / 22 * (1 - Real.exp (-(11 * Fb μ (Real.exp 1 * s0)))) * E⁻¹
      ≤ x * Fb μ x * E * E⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.mpr hEpos.le)
    _ = x * Fb μ x := by field_simp

end Par1


/-
dep:par1:thm, part G: the liminf statement and the WUVS corollary.

Document: (i) X not a.s. constant + midpoint inequality  =>  liminf_{x->inf} h(x) > 0;
(ii) WUVS implies the midpoint inequality (theta = 1/2), hence (i) holds under WUVS.
Lean statements: dep_par1_main (i) and dep_par1_wuvs (ii), with the definitions as in part F
(Fb, Midpoint, WUVS, liminf in EReal, "not a.s. constant" = forall c, mu {c} <> 1).
-/

open MeasureTheory Set Filter Topology

namespace Par1

/-- Some s0 > 0 with Fbar(0.035 s0) <= 1/4 (Fbar tends to 0 at infinity). -/
lemma exists_s0 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ s0 : ℝ, 0 < s0 ∧ Fb μ (0.035 * s0) ≤ 1 / 4 := by
  have h1 : Tendsto (fun y : ℝ => μ.real (Iic y)) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (tendsto_measure_Iic_atTop μ)
    simp only [measure_univ, ENNReal.toReal_one] at h
    exact h
  have h2 : Tendsto (fun y : ℝ => 1 - μ.real (Iic y)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hT : Tendsto (fun y : ℝ => Fb μ y) atTop (𝓝 0) := by
    refine Tendsto.congr (fun y => ?_) h2
    unfold Fb
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  obtain ⟨y, hy1, hy2⟩ :=
    ((hT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨y / 0.035, by positivity, ?_⟩
  have e : (0.035 : ℝ) * (y / 0.035) = y := by
    field_simp
  rw [e]
  exact hy1.le

/-- Main statement (document: Theorem dep:par1:thm, first assertion). -/
theorem dep_par1_main (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (hnc : ∀ c : ℝ, μ {c} ≠ 1) (hmid : Midpoint μ) :
    0 < Filter.liminf (fun x : ℝ => ((x * Fb μ x : ℝ) : EReal)) Filter.atTop := by
  obtain ⟨s0, hs0, hF⟩ := exists_s0 μ
  have hpos : 0 < Fb μ (Real.exp 1 * s0) := by
    rcases (Fb_nonneg μ (Real.exp 1 * s0)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hM : μ (Ioi (Real.exp 1 * s0)) = 0 := (measureReal_eq_zero_iff).mp h.symm
      obtain ⟨c, hc⟩ := bounded_dirac μ h0 hmid (Real.exp 1 * s0) hM
      exact hnc c hc
  have hcpos : 0 < s0 / 22 * (1 - Real.exp (-(11 * Fb μ (Real.exp 1 * s0))))
      * Real.exp (-0.84 - 11 * c0) := by
    have hlt : Real.exp (-(11 * Fb μ (Real.exp 1 * s0))) < 1 := by
      have := Real.exp_lt_exp.mpr (show -(11 * Fb μ (Real.exp 1 * s0)) < 0 by linarith)
      rwa [Real.exp_zero] at this
    apply mul_pos (mul_pos (by positivity) (by linarith)) (Real.exp_pos _)
  have hev : ∀ᶠ x in atTop, s0 / 22 * (1 - Real.exp (-(11 * Fb μ (Real.exp 1 * s0))))
      * Real.exp (-0.84 - 11 * c0) ≤ x * Fb μ x := by
    filter_upwards [eventually_ge_atTop (Real.exp 1 * s0)] with x hx
    exact dep_par1_quant μ h0 hmid hs0 hF x hx
  have hlim : ((s0 / 22 * (1 - Real.exp (-(11 * Fb μ (Real.exp 1 * s0))))
      * Real.exp (-0.84 - 11 * c0) : ℝ) : EReal)
      ≤ Filter.liminf (fun x : ℝ => ((x * Fb μ x : ℝ) : EReal)) atTop := by
    have hev' : ∀ᶠ x in atTop, ((s0 / 22 * (1 - Real.exp (-(11 * Fb μ (Real.exp 1 * s0))))
        * Real.exp (-0.84 - 11 * c0) : ℝ) : EReal) ≤ ((x * Fb μ x : ℝ) : EReal) :=
      hev.mono fun x hx => EReal.coe_le_coe_iff.mpr hx
    exact Filter.le_liminf_of_le (by isBoundedDefault) hev'
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hcpos) hlim

/-- WUVS (document: "WUVS (weak uniform VaR superadditivity)"). -/
def WUVS (μ : Measure ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ t : ℝ,
    Fb μ t ≤ (μ.prod μ).real {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2}

theorem wuvs_midpoint (μ : Measure ℝ) (h : WUVS μ) : Midpoint μ := by
  intro t _
  have hset : {p : ℝ × ℝ | t < (p.1 + p.2) / 2}
      = {p : ℝ × ℝ | t < (1 / 2 : ℝ) * p.1 + (1 - 1 / 2 : ℝ) * p.2} := by
    ext p
    simp only [Set.mem_setOf_eq]
    constructor <;> intro hp <;> linarith
  rw [hset]
  exact h (1 / 2) (by norm_num) (by norm_num) t

/-- WUVS corollary (document: "in particular this holds under WUVS"). -/
theorem dep_par1_wuvs (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (hnc : ∀ c : ℝ, μ {c} ≠ 1) (hW : WUVS μ) :
    0 < Filter.liminf (fun x : ℝ => ((x * Fb μ x : ℝ) : EReal)) Filter.atTop :=
  dep_par1_main μ h0 hnc (wuvs_midpoint μ hW)

end Par1



#print axioms Par1.dep_par1_quant
#print axioms Par1.dep_par1_main
#print axioms Par1.dep_par1_wuvs
#print axioms Par1.bounded_dirac
#print axioms Par1.chain_L4
#print axioms Par1.ode_comparison
