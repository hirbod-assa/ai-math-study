/-
dep:spread:thm. For decreasing densities the VaR spread is at least C(q)
times the ES spread, sharply, with a specific counterexample to 1/q.

sharpCoefficient is the document's C(q). The numerical example takes
the closed forms for the hinge contribution as hypotheses, using the
document's x = c - k, m = (1 - q)/2. The coupling formulas and
sharpness optimization are outside this check.
-/
import Mathlib

noncomputable def sharpCoefficient (q : ℝ) :=
  (1 + Real.sqrt (1 - q + q^2)) / (2 * q)

theorem dep_spread_coefficient {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    sharpCoefficient q < 1 / q ∧ (933 : ℝ) / 1000 ≤ q * sharpCoefficient q := by
  have hp : 0 ≤ 1 - q + q^2 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hs := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg (1 - q + q^2)
  have hq2 := mul_pos hq (sub_pos.mpr hq')
  have upper : Real.sqrt (1 - q + q^2) < 1 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ Real.sqrt (1 - q + q^2) + 1)]
  have lower : (866 : ℝ) / 1000 ≤ Real.sqrt (1 - q + q^2) := by
    by_contra! h
    nlinarith [sq_nonneg (q - 1 / 2), mul_pos (sub_pos.mpr h)
      (by linarith : 0 < (866 : ℝ) / 1000 + Real.sqrt (1 - q + q^2))]
  unfold sharpCoefficient
  constructor
  · apply (div_lt_div_iff₀ (by positivity) hq).2
    nlinarith [mul_pos (sub_pos.mpr upper) hq]
  · have he : q * ((1 + Real.sqrt (1 - q + q^2)) / (2 * q)) =
        (1 + Real.sqrt (1 - q + q^2)) / 2 := by field_simp
    rw [he]
    linarith

theorem dep_spread_example (ε V E : ℝ)
    (hV : V = ε + 2 * (11 / 20) - max (11 / 20 - 2 / 5) 0)
    (hE : E = ε / 5 + ((11 / 20)^2 - (max (11 / 20 - 2 / 5) 0)^2 -
        (max (11 / 20 - 1 / 5) 0)^2) / (4 / 5)) :
    V / 5 - E = -11 / 1600 := by
  rw [hV, hE]
  norm_num [max_def]
  ring

#print axioms dep_spread_coefficient
#print axioms dep_spread_example
