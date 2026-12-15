/-
rm:prud:ex (Proposition, APPROACH/claims/rm.tex l.38-49; proof APPROACH/proofs/rm.tex l.196-245).

Statement in words. (i) If p ≥ 2 and 0 ≤ c ≤ 1, ρ_{p,c}(X) = E X + c ‖(X - E X)_+‖_p satisfies (S) and is
≤_3-consistent; if 1 ≤ p < 2 and c > 0, it is not ≤_3-consistent. (ii) ES_α (α ∈ (0,1)) and every expectile
e_α (α ∈ (1/2,1)) are not ≤_3-consistent. (iii) min{(E + ess sup)/2, ρ_{2,1}} is law-invariant, monotone,
cash-additive and ≤_3-consistent but has an empty subdifferential at some simple X.

What is checked here (pieces only; verdict PARTIAL). All statements are about simple laws, modelled on a
finite probability space Fin N with weights (the laws of simple random variables; ρ_{p,c}, E, ess sup and the
order ≤_3 depend only on laws, and on an atomless space every such finite law is the law of a simple random
variable; the passage to the atomless space is not formalised).
  * ≤_3 for bounded variables is used in its stop-loss form (stated in the document's definitions):
    E X ≤ E Y and E(X - t)_+^2 ≤ E(Y - t)_+^2 for all t.
  * (i), the case c > 1 of the negative statement, for EVERY p ≥ 1 (`rho_pc_not_consistent_c_gt_one`): on
    two states with weights (q, 1-q), q = (1 - c^{-p})/2, X = (-1, 0) satisfies X ≤_3 0 (indeed X ≤ 0) and
    ρ_{p,c}(X) > 0 = ρ_{p,c}(0). (The document's argument; it does not use p < 2.)
  * (iii), the empty subdifferential (`iii_empty_subdifferential`): on five equally likely states, with
    X1 = (1/2, 9/4, 3, 3, 1/4), X2 = (1, 1/4, 7/4, 3, 7/4), X = (X1+X2)/2, the exact values
    ρ(X) = 187/80, ρ(X1) = 12/5, ρ(X2) = 31/20 + sqrt(873/2000) hold and ρ(X) > (ρ(X1)+ρ(X2))/2, so no
    Z (a random variable on the five states) satisfies ρ(Y) ≥ ρ(X) + E[Z(Y - X)] for all Y. Here
    ρ1 = (E + max)/2 (ess sup = max on a finite uniform space), ρ2 = E + sqrt(E (X - E X)_+^2).
  * (ii), ES_{1/2}: the exact violating pair was Lean-checked earlier (PROOF/H72team/L1/L1_D_ES_violation.lean);
    not repeated here.
NOT checked: (S) and ≤_3-consistency of ρ_{p,c} for p ≥ 2; the negative statement for 0 < c ≤ 1, 1 ≤ p < 2
(rests on Theorem rm:prud:deg); ES_α for α ≠ 1/2 and expectiles (rest on Theorem rm:prud:main); (S) and
≤_3-consistency of the minimum in (iii). These need the subgradient characterisation (Theorem rm:prud:main),
which is not formalised.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open Finset

noncomputable section
namespace RmPrudEx

/-! ### (i), c > 1: non-monotonicity, hence not ≤₃-consistent, for every p ≥ 1 -/

/-- expectation on a finite weighted space -/
def Ew {N : ℕ} (w : Fin N → ℝ) (x : Fin N → ℝ) : ℝ := ∑ i, w i * x i

/-- `ρ_{p,c}(X) = E X + c (E (X - E X)_+^p)^{1/p}` -/
def rhoPC {N : ℕ} (p c : ℝ) (w : Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  Ew w x + c * (∑ i, w i * (max (x i - Ew w x) 0) ^ p) ^ (1 / p)

/-- the stop-loss form of `X ≤₃ Y` -/
def Le3 {N : ℕ} (w : Fin N → ℝ) (x y : Fin N → ℝ) : Prop :=
  Ew w x ≤ Ew w y ∧ ∀ t : ℝ, ∑ i, w i * (max (x i - t) 0) ^ 2 ≤ ∑ i, w i * (max (y i - t) 0) ^ 2

theorem rho_pc_not_consistent_c_gt_one {p c : ℝ} (hp : 1 ≤ p) (hc : 1 < c) :
    ∃ w x : Fin 2 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, x i ≤ 0) ∧
      Le3 w x (fun _ => 0) ∧ rhoPC p c w (fun _ => 0) < rhoPC p c w x := by
  have hp0 : 0 < p := by linarith
  set k := c ^ (-p) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos (by linarith) _
  have hk1 : k < 1 := Real.rpow_lt_one_of_one_lt_of_neg hc (by linarith)
  set q := (1 - k) / 2 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  refine ⟨![q, 1 - q], ![-1, 0], fun i => ?_, by simp [Fin.sum_univ_two], fun i => ?_, ⟨?_, fun t => ?_⟩, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp
  · simp [Ew, Fin.sum_univ_two]; linarith
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : max (-1 - t) 0 ≤ max (0 - t) 0 := max_le_max (by linarith) le_rfl
    have h2 : (max (-1 - t) 0) ^ 2 ≤ (max (0 - t) 0) ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) h1 2
    have := mul_le_mul_of_nonneg_left h2 hq0.le
    try simp only [Matrix.head_cons]
    nlinarith [sq_nonneg (max (0 - t) 0)]
  · -- ρ(0) = 0 and ρ(X) = q (c (1-q)^{1/p} - 1) > 0
    have hE0 : Ew ![q, 1 - q] (fun _ : Fin 2 => (0:ℝ)) = 0 := by simp [Ew]
    have hr0 : rhoPC p c ![q, 1 - q] (fun _ => 0) = 0 := by
      simp only [rhoPC, hE0, sub_zero, max_self, Real.zero_rpow hp0.ne', mul_zero, Finset.sum_const_zero,
        Real.zero_rpow (one_div_pos.mpr hp0).ne', add_zero]
    have hEx : Ew ![q, 1 - q] ![-1, 0] = -q := by simp [Ew, Fin.sum_univ_two]
    have hsum : ∑ i, ![q, 1 - q] i * (max (![(-1:ℝ), 0] i - Ew ![q, 1 - q] ![-1, 0]) 0) ^ p =
        (1 - q) * q ^ p := by
      rw [hEx]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [max_eq_right (by linarith : -1 - -q ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ 0 - -q),
        Real.zero_rpow hp0.ne']
      ring_nf
    rw [hr0]
    simp only [rhoPC]
    rw [hsum, hEx, Real.mul_rpow (by linarith) (Real.rpow_nonneg hq0.le _), ← Real.rpow_mul hq0.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    -- need c (1-q)^{1/p} > 1
    have h1q : k < 1 - q := by rw [hq]; linarith
    have hroot : c⁻¹ < (1 - q) ^ (1 / p) := by
      have e : c⁻¹ = k ^ (1 / p) := by
        rw [hk, ← Real.rpow_mul (by linarith), show -p * (1 / p) = -1 by field_simp, Real.rpow_neg_one]
      rw [e]
      exact Real.rpow_lt_rpow hk0.le h1q (one_div_pos.mpr hp0)
    have hc0 : 0 < c := by linarith
    have : 1 < c * (1 - q) ^ (1 / p) := by
      have := mul_lt_mul_of_pos_left hroot hc0
      rwa [mul_inv_cancel₀ hc0.ne'] at this
    nlinarith

/-! ### (iii): the empty subdifferential -/

def E5 (x : Fin 5 → ℝ) : ℝ := (∑ i, x i) / 5
def max5 (x : Fin 5 → ℝ) : ℝ := max (max (max (max (x 0) (x 1)) (x 2)) (x 3)) (x 4)
def rho1 (x : Fin 5 → ℝ) : ℝ := (E5 x + max5 x) / 2
def sd2 (x : Fin 5 → ℝ) : ℝ := (∑ i, (max (x i - E5 x) 0) ^ 2) / 5
def rho2 (x : Fin 5 → ℝ) : ℝ := E5 x + Real.sqrt (sd2 x)
def rhoM (x : Fin 5 → ℝ) : ℝ := min (rho1 x) (rho2 x)

def X1 : Fin 5 → ℝ := ![1/2, 9/4, 3, 3, 1/4]
def X2 : Fin 5 → ℝ := ![1, 1/4, 7/4, 3, 7/4]
def X0 : Fin 5 → ℝ := fun i => (X1 i + X2 i) / 2

lemma X0_eq : X0 = ![3/4, 5/4, 19/8, 3, 1] := by
  funext i; fin_cases i <;> simp [X0, X1, X2] <;> norm_num

lemma rho1_X0 : rho1 X0 = 187/80 := by
  rw [X0_eq]; simp [rho1, E5, max5, Fin.sum_univ_five]; norm_num
lemma sd2_X0 : sd2 X0 = 3593/8000 := by
  rw [X0_eq]; simp [sd2, E5, Fin.sum_univ_five]; norm_num
lemma E5_X0 : E5 X0 = 67/40 := by rw [X0_eq]; simp [E5, Fin.sum_univ_five]; norm_num
lemma rho1_X1 : rho1 X1 = 12/5 := by simp [rho1, E5, max5, X1, Fin.sum_univ_five]; norm_num
lemma sd2_X1 : sd2 X1 = 1233/2000 := by simp [sd2, E5, X1, Fin.sum_univ_five]; norm_num
lemma E5_X1 : E5 X1 = 9/5 := by simp [E5, X1, Fin.sum_univ_five]; norm_num
lemma rho1_X2 : rho1 X2 = 91/40 := by simp [rho1, E5, max5, X2, Fin.sum_univ_five]; norm_num
lemma sd2_X2 : sd2 X2 = 873/2000 := by simp [sd2, E5, X2, Fin.sum_univ_five]; norm_num
lemma E5_X2 : E5 X2 = 31/20 := by simp [E5, X2, Fin.sum_univ_five]; norm_num

theorem rhoM_X0 : rhoM X0 = 187/80 := by
  unfold rhoM rho2
  rw [rho1_X0, E5_X0, sd2_X0]
  apply min_eq_left
  have : (53/80 : ℝ) ≤ Real.sqrt (3593/8000) := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

theorem rhoM_X1 : rhoM X1 = 12/5 := by
  unfold rhoM rho2
  rw [rho1_X1, E5_X1, sd2_X1]
  apply min_eq_left
  have : (3/5 : ℝ) ≤ Real.sqrt (1233/2000) := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

theorem rhoM_X2 : rhoM X2 = 31/20 + Real.sqrt (873/2000) := by
  unfold rhoM rho2
  rw [rho1_X2, E5_X2, sd2_X2]
  apply min_eq_right
  have : Real.sqrt (873/2000) ≤ 29/40 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  linarith

theorem rhoM_strict : (rhoM X1 + rhoM X2) / 2 < rhoM X0 := by
  rw [rhoM_X0, rhoM_X1, rhoM_X2]
  have : Real.sqrt (873/2000) < 29/40 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **(iii)**: the subdifferential of `ρ = min{(E + max)/2, ρ_{2,1}}` at the simple `X0` is empty. -/
theorem iii_empty_subdifferential :
    ¬ ∃ Z : Fin 5 → ℝ, ∀ Y : Fin 5 → ℝ, rhoM X0 + (∑ i, Z i * (Y i - X0 i)) / 5 ≤ rhoM Y := by
  rintro ⟨Z, hZ⟩
  have h1 := hZ X1
  have h2 := hZ X2
  have hsum : (∑ i, Z i * (X1 i - X0 i)) + (∑ i, Z i * (X2 i - X0 i)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp only [X0]; ring
  have := rhoM_strict
  linarith

end RmPrudEx

#print axioms RmPrudEx.rho_pc_not_consistent_c_gt_one
#print axioms RmPrudEx.iii_empty_subdifferential
#print axioms RmPrudEx.rhoM_strict
