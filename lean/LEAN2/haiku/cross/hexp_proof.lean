/-
HEXP WORKER (dep:cross:thm, haiku). Partial proof of the expansion bound hexp.

Status: the statement of hexp itself is NOT proved here. This file proves the exact algebraic
decomposition of R(s) - 1 + delta(eps) that isolates the hard term:

  Rfun g a s - 1 + (1 - a^g - (1-a)^g)
    = a^g ((1-(1-a)s)^(-g) - 1) - (1-a)^g (s^g U^(-g)) + (1-a)^g (s^g Ecorr g a s),

with U = (1-(1-a)s)/a and Ecorr g a s = int_s^U g v^(-(g+1)) ((1-av)^(-g) - 1) dv.

The remaining gap is the bound |(1-a)^g s^g Ecorr - m s(1-s^eps)/eps| <= C s, see progress.txt.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Real

noncomputable def fI (γ a u : ℝ) : ℝ := γ * u ^ (-(γ + 1)) * (1 - a * u) ^ (-γ)

noncomputable def Ifun (γ a s : ℝ) : ℝ := ∫ v in s..((1 - (1 - a) * s) / a), fI γ a v

noncomputable def Rfun (γ a s : ℝ) : ℝ :=
  a ^ γ * (1 - (1 - a) * s) ^ (-γ) + (1 - a) ^ γ * (s ^ γ * Ifun γ a s)

noncomputable def Ecorr (γ a s : ℝ) : ℝ :=
  ∫ v in s..((1 - (1 - a) * s) / a), γ * v ^ (-(γ + 1)) * ((1 - a * v) ^ (-γ) - 1)

lemma int_main (γ s U : ℝ) (hs : 0 < s) (hsU : s ≤ U) :
    ∫ v in s..U, γ * v ^ (-(γ + 1)) = s ^ (-γ) - U ^ (-γ) := by
  have hderiv : ∀ x ∈ Set.uIcc s U,
      HasDerivAt (fun y : ℝ => -(y ^ (-γ))) (γ * x ^ (-(γ + 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le hsU] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hs hx.1).ne'
    have h := (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hx0)).neg
    convert h using 1
    rw [show -γ - 1 = -(γ + 1) by ring]
    ring
  have hcont : ContinuousOn (fun v : ℝ => γ * v ^ (-(γ + 1))) (Set.uIcc s U) := by
    intro x hx
    rw [Set.uIcc_of_le hsU] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hs hx.1).ne'
    exact (((Real.hasDerivAt_rpow_const (p := -(γ + 1)) (Or.inl hx0)).continuousAt).const_mul γ).continuousWithinAt
  have hint : IntervalIntegrable (fun v : ℝ => γ * v ^ (-(γ + 1))) MeasureTheory.volume s U :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma U_ge (a s : ℝ) (ha : 0 < a) (hs1 : s ≤ 1) :
    s ≤ (1 - (1 - a) * s) / a := by
  rw [le_div_iff₀ ha]
  nlinarith

lemma Ifun_eq (γ a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    Ifun γ a s = (s ^ (-γ) - ((1 - (1 - a) * s) / a) ^ (-γ)) + Ecorr γ a s := by
  have hsU : s ≤ (1 - (1 - a) * s) / a := U_ge a s ha hs1
  have hUa : a * ((1 - (1 - a) * s) / a) = 1 - (1 - a) * s := by
    field_simp
  -- on [s, U]: 0 < v and 0 < 1 - a v
  have hpos : ∀ x ∈ Set.uIcc s ((1 - (1 - a) * s) / a), 0 < x ∧ 0 < 1 - a * x := by
    intro x hx
    rw [Set.uIcc_of_le hsU] at hx
    refine ⟨lt_of_lt_of_le hs hx.1, ?_⟩
    have h1 : a * x ≤ a * ((1 - (1 - a) * s) / a) := mul_le_mul_of_nonneg_left hx.2 ha.le
    have h2 : 0 < (1 - a) * s := mul_pos (by linarith) hs
    nlinarith
  have hc1 : ContinuousOn (fun v : ℝ => γ * v ^ (-(γ + 1))) (Set.uIcc s ((1 - (1 - a) * s) / a)) := by
    intro x hx
    have hx0 : x ≠ 0 := (hpos x hx).1.ne'
    exact (((Real.hasDerivAt_rpow_const (p := -(γ + 1)) (Or.inl hx0)).continuousAt).const_mul γ).continuousWithinAt
  have hc2 : ContinuousOn (fun v : ℝ => (1 - a * v) ^ (-γ)) (Set.uIcc s ((1 - (1 - a) * s) / a)) := by
    intro x hx
    have hne : (1 - a * x) ≠ 0 := (hpos x hx).2.ne'
    exact (ContinuousAt.rpow_const (f := fun v : ℝ => 1 - a * v) (by fun_prop) (Or.inl hne)).continuousWithinAt
  have hi1 : IntervalIntegrable (fun v : ℝ => γ * v ^ (-(γ + 1))) MeasureTheory.volume s ((1 - (1 - a) * s) / a) :=
    hc1.intervalIntegrable
  have hi2 : IntervalIntegrable (fun v : ℝ => γ * v ^ (-(γ + 1)) * ((1 - a * v) ^ (-γ) - 1))
      MeasureTheory.volume s ((1 - (1 - a) * s) / a) := by
    exact ContinuousOn.intervalIntegrable (hc1.mul (hc2.sub continuousOn_const))
  have hsplit : ∀ v : ℝ, fI γ a v
      = γ * v ^ (-(γ + 1)) + γ * v ^ (-(γ + 1)) * ((1 - a * v) ^ (-γ) - 1) := by
    intro v
    unfold fI
    ring
  unfold Ifun Ecorr
  have hcongr : (∫ v in s..((1 - (1 - a) * s) / a), fI γ a v)
      = ∫ v in s..((1 - (1 - a) * s) / a),
          (γ * v ^ (-(γ + 1)) + γ * v ^ (-(γ + 1)) * ((1 - a * v) ^ (-γ) - 1)) :=
    intervalIntegral.integral_congr (fun v _ => hsplit v)
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, int_main γ s _ hs hsU]

lemma Rfun_decomp (γ a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    Rfun γ a s - 1 + (1 - a ^ γ - (1 - a) ^ γ)
      = a ^ γ * ((1 - (1 - a) * s) ^ (-γ) - 1)
        - (1 - a) ^ γ * (s ^ γ * ((1 - (1 - a) * s) / a) ^ (-γ))
        + (1 - a) ^ γ * (s ^ γ * Ecorr γ a s) := by
  unfold Rfun
  rw [Ifun_eq γ a s ha ha1 hs hs1]
  have hAB : s ^ γ * s ^ (-γ) = 1 := by
    rw [Real.rpow_neg hs.le]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hs γ).ne'
  linear_combination (1 - a) ^ γ * hAB

#print axioms int_main
#print axioms U_ge
#print axioms Ifun_eq
#print axioms Rfun_decomp
