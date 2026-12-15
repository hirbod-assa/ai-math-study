import Mathlib

/-!
# L1, target B: pointwise tangent inequality for the generator u(z) = (z - t)_+^2

For all reals x, y, t:
  (y - t)_+^2 ≥ (x - t)_+^2 + 2 (x - t)_+ (y - x),
i.e. u(y) ≥ u(x) + u'(x) (y - x) for u(z) = (max (z - t) 0)^2, u'(x) = 2 (x - t)_+.
-/

namespace L1B

theorem tangent_pp_sq (x y t : ℝ) :
    (max (y - t) 0) ^ 2 ≥ (max (x - t) 0) ^ 2 + 2 * (max (x - t) 0) * (y - x) := by
  rcases le_total x t with hx | hx
  · rw [max_eq_right (by linarith : x - t ≤ 0)]
    nlinarith [sq_nonneg (max (y - t) 0)]
  · rw [max_eq_left (by linarith : 0 ≤ x - t)]
    rcases le_total y t with hy | hy
    · rw [max_eq_right (by linarith : y - t ≤ 0)]
      -- (x-t)^2 + 2(x-t)(y-x) = (x-t)(2y - x - t) ≤ 0
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - t) (by linarith : (0:ℝ) ≤ t - y),
        mul_nonneg (by linarith : (0:ℝ) ≤ x - t) (by linarith : (0:ℝ) ≤ x - y)]
    · rw [max_eq_left (by linarith : 0 ≤ y - t)]
      nlinarith [sq_nonneg (y - x)]

/-- Finite-sum (expectation) version: for weights p_i ≥ 0 and paired values x_i, y_i,
`Σ p_i (y_i-t)_+^2 ≥ Σ p_i (x_i-t)_+^2 + Σ p_i 2 (x_i-t)_+ (y_i-x_i)`. -/
theorem tangent_pp_sq_sum {ι : Type*} (s : Finset ι) (p x y : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (t : ℝ) :
    ∑ i ∈ s, p i * (max (y i - t) 0) ^ 2 ≥
      ∑ i ∈ s, p i * (max (x i - t) 0) ^ 2
        + ∑ i ∈ s, p i * (2 * (max (x i - t) 0) * (y i - x i)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have := tangent_pp_sq (x i) (y i) t
  have h := mul_le_mul_of_nonneg_left this (hp i hi)
  linarith

end L1B

#print axioms L1B.tangent_pp_sq
#print axioms L1B.tangent_pp_sq_sum
