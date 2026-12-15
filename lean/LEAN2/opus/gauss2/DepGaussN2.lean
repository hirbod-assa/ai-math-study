/-
dep:gauss:thm, n = 2 setting and first steps towards part (ii).

* `R2 ρ = !![1, ρ; ρ, 1]` is a correlation matrix for `|ρ| ≤ 1`; weights `w2 a = (a, 1-a)`
  are admissible for `a ∈ (0,1)`, `ρ < 1`.
* `pareto_margin`: `P(V_i > s) = 1/s` for `s > 1` (Pareto(1) margins), any `n`.
* `W2_iff_T_gt_O`: Lemma depP:gauss:l:R2fact(a): `D(t) = T(t) - O(t)`, i.e. (W) at `t > 1` holds
  iff `O(t) < T(t)`, where `T = P(Σ > t, aV₁ ≤ t, bV₂ ≤ t)` and `O = P(aV₁ > t, bV₂ > t)`.
-/
import DepGaussPartI

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DepGauss

/-- The `2 × 2` correlation matrix with correlation `ρ`. -/
def R2 (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, ρ; ρ, 1]

/-- The weights `(a, 1 - a)`. -/
def w2 (a : ℝ) : Fin 2 → ℝ := ![a, 1 - a]

lemma R2_corr (ρ : ℝ) (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) : IsCorrelationMatrix (R2 ρ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [R2]
    · simp [R2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ρ) (sq_nonneg (x 0 + x 1)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ρ) (sq_nonneg (x 0 - x 1))]
  · intro i; fin_cases i <;> simp [R2]

lemma w2_admissible (ρ a : ℝ) (hρ : ρ < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    AdmissibleWeights (R2 ρ) (w2 a) := by
  refine ⟨fun i => ?_, by simp [w2, Fin.sum_univ_two], 0, 1, by simp [w2, ha0],
    by simp [w2]; linarith, by simp [R2, hρ]⟩
  fin_cases i <;> simp [w2] <;> linarith

/-- dep:gauss:thm (i) for `n = 2`. -/
theorem dep_gauss_part_i_n2 (ρ a : ℝ) (hρ0 : -1 ≤ ρ) (hρ : ρ < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (t : ℝ) (ht1 : 1 < t) (ht2 : t ≤ 2) :
    WAt (multivariateGaussian 0 (R2 ρ)) (w2 a) t :=
  dep_gauss_part_i (R2 ρ) (R2_corr ρ hρ0 hρ.le) (w2 a) (w2_admissible ρ a hρ ha0 ha1) t ht1 ht2

lemma gaussian_Iio (c : ℝ) : gaussianReal 0 1 (Iio c) = ENNReal.ofReal (Phi c) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Phi, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    measure_congr Iio_ae_eq_Iic]

/-- Pareto(1) margins: `P(V_i > s) = 1/s` for `s > 1`. -/
lemma pareto_margin {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (hR : IsCorrelationMatrix R) (i : ι) (s : ℝ) (hs : 1 < s) :
    (multivariateGaussian 0 R).real {z | s < 1 / Phi (z i)} = 1 / s := by
  have hs0 : 0 < s := by linarith
  obtain ⟨c, hc⟩ := exists_Phi_eq (1 / s) (by positivity) (by rw [div_lt_one hs0]; exact hs)
  have hset : {z : EuclideanSpace ℝ ι | s < 1 / Phi (z i)} = (fun z => z i) ⁻¹' Iio c := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_Iio]
    rw [lt_one_div hs0 (Phi_pos _), ← hc, Phi_strictMono.lt_iff_lt]
  rw [hset, measureReal_def,
    (measurePreserving_eval_multivariateGaussian hR.1 (i := i)).measure_preimage
      measurableSet_Iio.nullMeasurableSet]
  simp only [PiLp.zero_apply, hR.2 i, Real.toNNReal_one]
  rw [gaussian_Iio, ENNReal.toReal_ofReal (Phi_pos c).le, hc]

/-- Lemma depP:gauss:l:R2fact(a): for `n = 2` and `t > 1`, (W) at `t` holds iff `O(t) < T(t)`. -/
theorem W2_iff_T_gt_O (ρ a : ℝ) (hρ0 : -1 ≤ ρ) (hρ : ρ ≤ 1) (ha0 : 0 < a) (ha1 : a < 1)
    (t : ℝ) (ht1 : 1 < t) :
    WAt (multivariateGaussian 0 (R2 ρ)) (w2 a) t ↔
      (multivariateGaussian 0 (R2 ρ)).real
          {z | t < a * (1 / Phi (z 0)) ∧ t < (1 - a) * (1 / Phi (z 1))} <
        (multivariateGaussian 0 (R2 ρ)).real
          {z | t < a * (1 / Phi (z 0)) + (1 - a) * (1 / Phi (z 1)) ∧
            a * (1 / Phi (z 0)) ≤ t ∧ (1 - a) * (1 / Phi (z 1)) ≤ t} := by
  set ν := multivariateGaussian 0 (R2 ρ)
  have hR := R2_corr ρ hρ0 hρ
  have hb0 : 0 < 1 - a := by linarith
  have ht0 : 0 < t := by linarith
  set f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => a * (1 / Phi (z 0)) with hf1
  set f2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => (1 - a) * (1 / Phi (z 1)) with hf2
  have hc1 : Continuous f1 :=
    continuous_const.mul (continuous_const.div (continuous_Phi.comp (by fun_prop))
      fun z => (Phi_pos _).ne')
  have hc2 : Continuous f2 :=
    continuous_const.mul (continuous_const.div (continuous_Phi.comp (by fun_prop))
      fun z => (Phi_pos _).ne')
  have hf1pos : ∀ z, 0 < f1 z := fun z => mul_pos ha0 (one_div_pos.2 (Phi_pos _))
  have hf2pos : ∀ z, 0 < f2 z := fun z => mul_pos hb0 (one_div_pos.2 (Phi_pos _))
  set A := {z | t < f1 z} with hA
  set B := {z | t < f2 z} with hB
  set Tset := {z | t < f1 z + f2 z ∧ f1 z ≤ t ∧ f2 z ≤ t} with hT
  set S := {z | t < f1 z + f2 z} with hS
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hc1.measurable
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hc2.measurable
  have hSdec : S = Tset ∪ (A ∪ B) := by
    ext z
    simp only [hS, hT, hA, hB, mem_union, mem_ofPred_eq]
    constructor
    · intro h
      by_cases h1 : t < f1 z
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : t < f2 z
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨h, not_lt.1 h1, not_lt.1 h2⟩
    · rintro (h | h | h)
      · exact h.1
      · linarith [hf2pos z]
      · linarith [hf1pos z]
  have hdisj : Disjoint Tset (A ∪ B) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, h1, h2⟩ (h | h)
    · exact absurd h (not_lt.2 h1)
    · exact absurd h (not_lt.2 h2)
  have hPA : ν.real A = a / t := by
    have hs : 1 < t / a := by rw [one_lt_div ha0]; linarith
    have := pareto_margin (R2 ρ) hR 0 (t / a) hs
    have hset : A = {z : EuclideanSpace ℝ (Fin 2) | t / a < 1 / Phi (z 0)} := by
      ext z; simp only [hA, hf1, mem_ofPred_eq]
      rw [div_lt_iff₀' ha0]
    rw [hset, this]; field_simp
  have hPB : ν.real B = (1 - a) / t := by
    have hs : 1 < t / (1 - a) := by rw [one_lt_div hb0]; linarith
    have := pareto_margin (R2 ρ) hR 1 (t / (1 - a)) hs
    have hset : B = {z : EuclideanSpace ℝ (Fin 2) | t / (1 - a) < 1 / Phi (z 1)} := by
      ext z; simp only [hB, hf2, mem_ofPred_eq]
      rw [div_lt_iff₀' hb0]
    rw [hset, this]; field_simp
  have hU := measureReal_union_add_inter (μ := ν) (s := A) hBm
  have hS' : ν.real S = ν.real Tset + ν.real (A ∪ B) := by
    rw [hSdec, measureReal_union hdisj (hAm.union hBm)]
  have hWdef : WAt ν (w2 a) t ↔ 1 / t < ν.real S := by
    unfold WAt
    have : {z : EuclideanSpace ℝ (Fin 2) |
        t < ∑ i, w2 a i * (1 / cdf (gaussianReal 0 1) (z i))} = S := by
      ext z; simp [hS, hf1, hf2, w2, Fin.sum_univ_two, Phi]
    rw [this]
  have hAB : ν.real {z : EuclideanSpace ℝ (Fin 2) |
      t < a * (1 / Phi (z 0)) ∧ t < (1 - a) * (1 / Phi (z 1))} = ν.real (A ∩ B) := rfl
  rw [hWdef, hAB]
  have hsplit : 1 / t = a / t + (1 - a) / t := by field_simp; ring
  constructor
  · intro h; linarith
  · intro h; linarith

end DepGauss

#print axioms DepGauss.R2_corr
#print axioms DepGauss.pareto_margin
#print axioms DepGauss.W2_iff_T_gt_O
