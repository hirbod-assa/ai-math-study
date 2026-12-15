/-
dep:par1:thm. A nonconstant nonnegative law satisfying midpoint
dominance has uniformly positive x times survival for large x.

F is the survival function, t the current level and eta the step
parameter. q is the survival at 2 eta t, A is the survival at t and B
is the survival at the next level. The event envelope uses Measure.real for probabilities, Measure.map for
equality of laws and IndepFun for independence. The abstract iteration uses
h(j) for level j's scaled survival and loss(j) for its exponential error.
The specific chain and the final strictly positive tail bound are unchecked.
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

open MeasureTheory Set ProbabilityTheory

/-- The probability envelope for the sum of two independent copies. -/
theorem dep_par1_sum_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y μ) (hlaw : μ.map X = μ.map Y)
    {t r : ℝ} (htr : t ≤ r) :
    μ.real {ω | 2 * t < X ω + Y ω} ≤
      2 * μ.real (X ⁻¹' Ioi r) +
      2 * μ.real (X ⁻¹' Ioi (2*t-r)) *
        (μ.real (X ⁻¹' Ioi t) - μ.real (X ⁻¹' Ioi r)) := by
  let A := X ⁻¹' Ioi r
  let B := Y ⁻¹' Ioi r
  let C := (X ⁻¹' Ioc t r) ∩ (Y ⁻¹' Ioi (2*t-r))
  let D := (X ⁻¹' Ioi (2*t-r)) ∩ (Y ⁻¹' Ioc t r)
  have he (s : Set ℝ) (hs : MeasurableSet s) : μ.real (X ⁻¹' s) = μ.real (Y ⁻¹' s) := by
    simp only [measureReal_def]
    rw [← Measure.map_apply hX hs, hlaw, Measure.map_apply hY hs]
  have hinterval : μ.real (X ⁻¹' Ioc t r) = μ.real (X ⁻¹' Ioi t) - μ.real A := by
    rw [show Ioc t r = Ioi t \ Ioi r by ext; simp [and_comm]]
    exact measureReal_sdiff (preimage_mono (Ioi_subset_Ioi htr)) (hX measurableSet_Ioi)
  have hC : μ.real C = μ.real (X ⁻¹' Ioc t r) * μ.real (Y ⁻¹' Ioi (2*t-r)) := by
    simp only [C, measureReal_def]
    rw [hi.measure_inter_preimage_eq_mul _ _ measurableSet_Ioc measurableSet_Ioi, ENNReal.toReal_mul]
  have hD : μ.real D = μ.real (X ⁻¹' Ioi (2*t-r)) * μ.real (Y ⁻¹' Ioc t r) := by
    simp only [D, measureReal_def]
    rw [hi.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioc, ENNReal.toReal_mul]
  have hsub : {ω | 2*t < X ω + Y ω} ⊆ (A ∪ B) ∪ (C ∪ D) := by
    intro ω hω
    change 2*t < X ω + Y ω at hω
    by_cases hxr : r < X ω
    · exact Or.inl (Or.inl hxr)
    by_cases hyr : r < Y ω
    · exact Or.inl (Or.inr hyr)
    by_cases hxt : t < X ω
    · have hYtail : 2*t-r < Y ω := by linarith [le_of_not_gt hxr]
      exact Or.inr (Or.inl ⟨⟨hxt, le_of_not_gt hxr⟩, hYtail⟩)
    · have hXtail : 2*t-r < X ω := by linarith [le_of_not_gt hyr]
      have hYtail : t < Y ω := by linarith [le_of_not_gt hxt]
      exact Or.inr (Or.inr ⟨hXtail, ⟨hYtail, le_of_not_gt hyr⟩⟩)
  calc
    _ ≤ μ.real ((A ∪ B) ∪ (C ∪ D)) := measureReal_mono hsub
    _ ≤ (μ.real A + μ.real B) + (μ.real C + μ.real D) :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ = _ := by
      rw [show μ.real B = μ.real A from (he _ measurableSet_Ioi).symm, hC, hD,
        ← he (Ioi _) measurableSet_Ioi, ← he (Ioc _ _) measurableSet_Ioc, hinterval]
      dsimp [A]
      ring

#print axioms dep_par1_sum_bound

theorem dep_par1_iterate (h loss : ℕ → ℝ)
    (step : ∀ j, h j ≤ h (j+1) * Real.exp (loss j)) (k : ℕ) :
    h 0 ≤ h k * Real.exp (∑ j ∈ Finset.range k, loss j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    have hk := mul_le_mul_of_nonneg_right (step k)
      (Real.exp_pos (∑ j ∈ Finset.range k, loss j)).le
    rw [Finset.sum_range_succ, Real.exp_add]
    convert hk using 1 <;> ring

#print axioms dep_par1_iterate
