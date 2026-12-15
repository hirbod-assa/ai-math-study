/-
dep:par1:thm. A nonconstant nonnegative law satisfying midpoint
dominance has uniformly positive x times survival for large x.

F is the survival function, t the current level and eta the step
parameter. q is the survival at 2 eta t, A is the survival at t and B
is the survival at the next level. Given the one-step probability
bound combined with midpoint dominance, this establishes the
exponential comparison of the proof. The event bound, iteration and
strictly positive tail conclusion are outside this check.
-/
import Mathlib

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

#print axioms dep_par1_step
