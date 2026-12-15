import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Numerical side conditions of Lemma rmP:submod:prop for the example of `rm:submod:thm`.
On `|u| ≤ 1`, `φ'(u) = -6u(1-u²)²` and `φ''(u) = (1-u²)(30u²-6)`; the polynomial bounds below
give `sup|φ'| ≤ 96/(25√5)` and `sup|φ''| ≤ 6` (the derivative identities themselves are not
formalised here). With `s₁ = 2a, s₂ = 24, k₁ = 5a, k₂ = 150, R = 3/2`, `ε = 10⁻⁵`:
`ε C₁ < 1` and `ε C₂ < 1`. -/

namespace RmSubmodConst

theorem dphi_bound (u : ℝ) (hu : |u| ≤ 1) :
    |6 * u * (1 - u ^ 2) ^ 2| ≤ 96 / (25 * Real.sqrt 5) := by
  have h5 : 0 < Real.sqrt 5 := by positivity
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hv : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
  rw [abs_le]
  have key : (6 * u * (1 - u ^ 2) ^ 2) ^ 2 ≤ (96 / (25 * Real.sqrt 5)) ^ 2 := by
    have v0 : 0 ≤ u ^ 2 := sq_nonneg u
    have : (6 * u * (1 - u ^ 2) ^ 2) ^ 2 = 36 * u ^ 2 * (1 - u ^ 2) ^ 4 := by ring
    rw [this, div_pow, mul_pow (25 : ℝ), hs, le_div_iff₀ (by norm_num)]
    nlinarith [mul_nonneg v0 (sq_nonneg (u ^ 2 - 1 / 5)), sq_nonneg (u ^ 2 - 1 / 5),
      mul_nonneg (mul_nonneg v0 (sq_nonneg (u ^ 2 - 1 / 5))) (sub_nonneg.mpr hv),
      mul_nonneg (sq_nonneg (u ^ 2 - 1 / 5)) (sub_nonneg.mpr hv),
      mul_nonneg (mul_nonneg (sq_nonneg (u ^ 2 - 1 / 5)) (sub_nonneg.mpr hv)) (sub_nonneg.mpr hv)]
  have hb : 0 ≤ 96 / (25 * Real.sqrt 5) := by positivity
  exact abs_le_of_sq_le_sq' key hb

theorem d2phi_bound (u : ℝ) (hu : |u| ≤ 1) : |(1 - u ^ 2) * (30 * u ^ 2 - 6)| ≤ 6 := by
  have hv : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
  have v0 : 0 ≤ u ^ 2 := sq_nonneg u
  rw [abs_le]; constructor
  · nlinarith [mul_nonneg v0 (sub_nonneg.mpr hv)]
  · nlinarith [sq_nonneg (u ^ 2 - 3 / 5)]

lemma exp_three_halves_lt : Real.exp (3 / 2) < 9 / 2 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos (3 / 2 : ℝ)
  have h1 : 0 < Real.exp 1 := Real.exp_pos 1
  have : Real.exp 3 < 81 / 4 := by
    rw [h3]
    calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
      _ < 81 / 4 := by norm_num
  nlinarith

theorem constants_ok :
    let a := 96 / (25 * Real.sqrt 5)
    let E := Real.exp (3 / 2)
    let s₁ := 2 * a; let s₂ : ℝ := 24; let k₁ := 5 * a; let k₂ : ℝ := 150
    let C₁ := k₁ * s₁ * (E + 1)
    let C₂ := k₂ * s₁ ^ 2 * (E + 1) ^ 2 + k₁ * (2 * s₂ * E + s₁ + s₂)
    (1 / 100000 : ℝ) * C₁ < 1 ∧ (1 / 100000 : ℝ) * C₂ < 1 := by
  intro a E s₁ s₂ k₁ k₂ C₁ C₂
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5 : 2.236 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha2 : a ^ 2 = 9216 / 3125 := by
    simp only [a]; rw [div_pow, mul_pow, hs]; norm_num
  have ha0 : 0 < a := by positivity
  have ha : a < 1.72 := by
    simp only [a]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hE := exp_three_halves_lt
  have hE0 : 0 < E := Real.exp_pos _
  simp only [C₁, C₂, s₁, s₂, k₁, k₂]
  constructor
  · have : 5 * a * (2 * a) * (E + 1) = 10 * a ^ 2 * (E + 1) := by ring
    rw [this, ha2]; nlinarith
  · have : 150 * (2 * a) ^ 2 * (E + 1) ^ 2 + 5 * a * (2 * 24 * E + 2 * a + 24)
        = 600 * a ^ 2 * (E + 1) ^ 2 + 5 * a * (48 * E + 24) + 10 * a ^ 2 := by ring
    rw [this, ha2]
    have hE1 : (E + 1) ^ 2 < (11 / 2) ^ 2 := by gcongr; linarith
    nlinarith [mul_lt_mul_of_pos_left ha (by linarith : (0:ℝ) < 48 * E + 24)]

end RmSubmodConst

#print axioms RmSubmodConst.dphi_bound
#print axioms RmSubmodConst.d2phi_bound
#print axioms RmSubmodConst.constants_ok
