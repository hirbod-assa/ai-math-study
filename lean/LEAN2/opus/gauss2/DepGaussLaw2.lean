/-
dep:gauss:thm, n = 2: the law `multivariateGaussian 0 (R2 ρ)` as an iterated integral with an
explicit density (nothing assumed; proved from Mathlib's definition via characteristic functions).

* `law2_eq_map`: `N(0, R2 ρ)` is the image of `N(0,1) ⊗ N(0,1)` under
  `(x, y) ↦ (x, ρ x + s y)`, `s = √(1-ρ²)`, for `-1 < ρ < 1`.
* `law2_lintegral`: for every measurable `A`,
  `N(0,R2 ρ)(A) = ∫⁻ x, ∫⁻ z, 1_A(x,z) · dens2 ρ x z`,
  `dens2 ρ x z = φ(x) φ((z-ρx)/s) / s`.
* `dens2_eq`: `dens2 ρ x z = s⁻¹ g(x) g(z) exp(-κ (x-z)²)` with `g(x) = φ(x) exp(γ x²/2)`,
  `γ = ρ/(1+ρ)`, `κ = ρ/(2(1-ρ²))` (Lemma depP:gauss:l:R2fact(b) in Gaussian coordinates).
-/
import DepGaussN2

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal RealInnerProductSpace

namespace DepGauss

/-- `s = √(1-ρ²)`. -/
noncomputable def sρ (ρ : ℝ) : ℝ := Real.sqrt (1 - ρ ^ 2)

lemma sρ_pos {ρ : ℝ} (h0 : -1 < ρ) (h1 : ρ < 1) : 0 < sρ ρ :=
  Real.sqrt_pos.2 (by nlinarith)

lemma sρ_sq {ρ : ℝ} (h0 : -1 < ρ) (h1 : ρ < 1) : sρ ρ ^ 2 = 1 - ρ ^ 2 :=
  Real.sq_sqrt (by nlinarith)

/-- The linear map `(x, y) ↦ (x, ρ x + s y)`. -/
noncomputable def L2 (ρ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, ρ * p.1 + sρ ρ * p.2]

lemma measurable_L2 (ρ : ℝ) : Measurable (L2 ρ) := by
  unfold L2
  refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma charFun_std (u : ℝ) : charFun (gaussianReal 0 1) u = Complex.exp (-(u ^ 2 / 2 : ℝ)) := by
  rw [charFun_gaussianReal]
  congr 1
  push_cast
  ring

theorem law2_eq_map (ρ : ℝ) (h0 : -1 < ρ) (h1 : ρ < 1) :
    multivariateGaussian 0 (R2 ρ) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (L2 ρ) := by
  have hR := R2_corr ρ h0.le h1.le
  have : IsProbabilityMeasure (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (L2 ρ)) :=
    inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_multivariateGaussian hR.1, charFun_apply,
    integral_map (measurable_L2 ρ).aemeasurable (by fun_prop)]
  set α := t 0 + ρ * t 1
  set β := sρ ρ * t 1
  have hin : ∀ p : ℝ × ℝ, (⟪L2 ρ p, t⟫ : ℝ) = α * p.1 + β * p.2 := fun p => by
    simp only [L2, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, α, β]
    ring
  have hsplit : ∀ p : ℝ × ℝ, Complex.exp (((⟪L2 ρ p, t⟫ : ℝ) : ℂ) * I) =
      Complex.exp (((α * p.1 : ℝ) : ℂ) * I) * Complex.exp (((β * p.2 : ℝ) : ℂ) * I) := fun p => by
    rw [hin, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hsplit]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (((α * x : ℝ) : ℂ) * I))
    (fun y : ℝ => Complex.exp (((β * y : ℝ) : ℂ) * I))]
  have e1 : ∫ x, Complex.exp (((α * x : ℝ) : ℂ) * I) ∂(gaussianReal 0 1) =
      charFun (gaussianReal 0 1) α := by rw [charFun_apply_real]; simp
  have e2 : ∫ x, Complex.exp (((β * x : ℝ) : ℂ) * I) ∂(gaussianReal 0 1) =
      charFun (gaussianReal 0 1) β := by rw [charFun_apply_real]; simp
  rw [e1, e2, charFun_std, charFun_std, ← Complex.exp_add]
  congr 1
  have hs := sρ_sq h0 h1
  simp only [R2, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, dotProduct,
    Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, α, β]
  push_cast
  have hs' : (sρ ρ : ℂ) ^ 2 = 1 - (ρ : ℂ) ^ 2 := by exact_mod_cast hs
  linear_combination ((t 1 : ℂ) ^ 2 / 2) * hs'

/-- The density of `N(0, R2 ρ)` in the coordinates `(z₀, z₁) = (x, z)`. -/
noncomputable def dens2 (ρ x z : ℝ) : ℝ := phi x * phi ((z - ρ * x) / sρ ρ) / sρ ρ

lemma dens2_nonneg (ρ x z : ℝ) (h0 : -1 < ρ) (h1 : ρ < 1) : 0 ≤ dens2 ρ x z :=
  div_nonneg (mul_nonneg (phi_pos _).le (phi_pos _).le) (sρ_pos h0 h1).le

lemma gaussianPDF_std (x : ℝ) : gaussianPDF 0 1 x = ENNReal.ofReal (phi x) := rfl

lemma measurable_phi : Measurable phi := continuous_phi.measurable

theorem law2_lintegral (ρ : ℝ) (h0 : -1 < ρ) (h1 : ρ < 1) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (hA : MeasurableSet A) :
    multivariateGaussian 0 (R2 ρ) A =
      ∫⁻ x, ∫⁻ z, A.indicator 1 (WithLp.toLp 2 ![x, z]) * ENNReal.ofReal (dens2 ρ x z) := by
  have hs := sρ_pos h0 h1
  rw [law2_eq_map ρ h0 h1, Measure.map_apply (measurable_L2 ρ) hA,
    ← lintegral_indicator_one (measurable_L2 ρ hA)]
  have hmeasF : Measurable ((L2 ρ ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurable_L2 ρ hA)
  rw [lintegral_prod _ hmeasF.aemeasurable]
  have hγ : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂(gaussianReal 0 1) = ∫⁻ y, gaussianPDF 0 1 y * f y := fun f hf => by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf]
    rfl
  rw [hγ _ (Measurable.lintegral_prod_right' hmeasF)]
  congr 1
  funext x
  rw [hγ (fun y => (L2 ρ ⁻¹' A).indicator 1 (x, y)) (hmeasF.comp measurable_prodMk_left)]
  -- substitute `y = (z - ρ x)/s`
  set F : ℝ → ℝ≥0∞ := fun z => A.indicator 1 (WithLp.toLp 2 ![x, z]) *
    ENNReal.ofReal (phi ((z - ρ * x) / sρ ρ)) with hF
  have hFm : Measurable F := by
    refine Measurable.mul ?_ (ENNReal.measurable_ofReal.comp
      (measurable_phi.comp (by fun_prop)))
    refine (measurable_one.indicator hA).comp ?_
    refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hinner : ∫⁻ y, gaussianPDF 0 1 y * (L2 ρ ⁻¹' A).indicator 1 (x, y) =
      ∫⁻ y, F (ρ * x + sρ ρ * y) := by
    congr 1; funext y
    simp only [hF, gaussianPDF_std, Set.indicator, mem_preimage, L2, Pi.one_apply]
    have : (ρ * x + sρ ρ * y - ρ * x) / sρ ρ = y := by field_simp; ring
    rw [this, mul_comm]
    rfl
  have hsub : ∫⁻ y, F (ρ * x + sρ ρ * y) = ENNReal.ofReal (sρ ρ)⁻¹ * ∫⁻ z, F z := by
    have h1 : ∫⁻ y, F (ρ * x + sρ ρ * y) = ∫⁻ w, F (ρ * x + w) ∂(Measure.map (fun y => sρ ρ * y) volume) := by
      rw [lintegral_map (f := fun w => F (ρ * x + w)) (hFm.comp (measurable_const_add _))
        (measurable_const_mul _)]
    rw [h1, Real.map_volume_mul_left hs.ne', lintegral_smul_measure,
      lintegral_add_left_eq_self (fun w => F w) (ρ * x), abs_of_pos (inv_pos.2 hs)]
    simp
  rw [hinner, hsub, ← lintegral_const_mul _ hFm, ← lintegral_const_mul]
  · congr 1; funext z
    simp only [hF, gaussianPDF_std, dens2]
    rw [show phi x * phi ((z - ρ * x) / sρ ρ) / sρ ρ =
      (sρ ρ)⁻¹ * phi ((z - ρ * x) / sρ ρ) * phi x by field_simp]
    rw [ENNReal.ofReal_mul (mul_nonneg (inv_pos.2 hs).le (phi_pos _).le),
      ENNReal.ofReal_mul (inv_pos.2 hs).le]
    ring
  · exact (hFm.const_mul _)

/-- `γ = ρ/(1+ρ)`. -/
noncomputable def γρ (ρ : ℝ) : ℝ := ρ / (1 + ρ)

/-- `κ = ρ/(2(1-ρ²))`. -/
noncomputable def κρ (ρ : ℝ) : ℝ := ρ / (2 * (1 - ρ ^ 2))

/-- `g(x) = φ(x) exp(γ x²/2)`. -/
noncomputable def gρ (ρ x : ℝ) : ℝ := phi x * Real.exp (γρ ρ * x ^ 2 / 2)

lemma gρ_pos (ρ x : ℝ) : 0 < gρ ρ x := mul_pos (phi_pos x) (Real.exp_pos _)

/-- Lemma depP:gauss:l:R2fact(b), in Gaussian coordinates. -/
theorem dens2_eq (ρ x z : ℝ) (h0 : -1 < ρ) (h1 : ρ < 1) :
    dens2 ρ x z = (sρ ρ)⁻¹ * gρ ρ x * gρ ρ z * Real.exp (-(κρ ρ * (x - z) ^ 2)) := by
  have hs := sρ_pos h0 h1
  have hs2 := sρ_sq h0 h1
  have hρ1 : 0 < 1 + ρ := by linarith
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  simp only [dens2, gρ, phi_eq, γρ, κρ]
  have hexp : Real.exp (-(1 / 2) * x ^ 2) * Real.exp (-(1 / 2) * ((z - ρ * x) / sρ ρ) ^ 2) =
      Real.exp (-(1 / 2) * x ^ 2) * Real.exp (ρ / (1 + ρ) * x ^ 2 / 2) *
        (Real.exp (-(1 / 2) * z ^ 2) * Real.exp (ρ / (1 + ρ) * z ^ 2 / 2)) *
          Real.exp (-(ρ / (2 * (1 - ρ ^ 2)) * (x - z) ^ 2)) := by
    simp only [← Real.exp_add]
    congr 1
    rw [div_pow, hs2]
    field_simp
    ring
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * ((z - ρ * x) / sρ ρ) ^ 2)) / sρ ρ
      = (sρ ρ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(1 / 2) * x ^ 2) * Real.exp (-(1 / 2) * ((z - ρ * x) / sρ ρ) ^ 2)) := by
        field_simp
    _ = _ := by rw [hexp]; ring

end DepGauss

#print axioms DepGauss.law2_eq_map
#print axioms DepGauss.law2_lintegral
#print axioms DepGauss.dens2_eq
