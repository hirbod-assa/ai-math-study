/-
dep:gauss:thm -- analytic facts about the standard normal distribution function.

`Phi = cdf (gaussianReal 0 1)` (Mathlib's standard normal law), `phi` its density.
Proved here from the density (nothing assumed):
* `Phi_eq_integral`, `hasDerivAt_Phi` (Phi' = phi), `Phi_pos`, `Phi_strictMono`, `Phi_zero` (= 1/2),
* `mills`: for x < 0, -x * Phi x ≤ phi x  (Mills ratio bound, Lemma R2mills (iii) of dep.tex),
* `gInv := 1/Phi` is strictly convex and strictly decreasing (Lemma facts (A3) of dep.tex).
-/
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DepGauss

/-- Standard normal density. -/
noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- Standard normal distribution function `Φ`. -/
noncomputable def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

lemma Phi_def : Phi = fun x => cdf (gaussianReal 0 1) x := rfl

lemma phi_eq (x : ℝ) : phi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
  simp only [phi, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

lemma phi_pos (x : ℝ) : 0 < phi x := by
  rw [phi_eq]; positivity

lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have h : phi = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * y ^ 2) :=
    funext phi_eq
  have := (((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  rw [h]
  convert this using 1
  norm_num; ring

lemma continuous_phi : Continuous phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_phi x).continuousAt

lemma integrable_phi : Integrable phi := integrable_gaussianPDFReal 0 1

lemma Phi_eq_integral (x : ℝ) : Phi x = ∫ y in Iic x, phi y := by
  rw [Phi, cdf_eq_real, measureReal_def,
    gaussianReal_apply_eq_integral 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _)]
  rfl

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have hint : ∀ a : ℝ, IntegrableOn phi (Iic a) := fun a => integrable_phi.integrableOn
  have h : Phi = fun u => (∫ y in Iic 0, phi y) + ∫ y in (0 : ℝ)..u, phi y := by
    funext u
    rw [Phi_eq_integral, ← intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint u)]
    ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_phi.intervalIntegrable _ _)
    (continuous_phi.stronglyMeasurableAtFilter _ _) continuous_phi.continuousAt).const_add _

lemma continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Phi x).continuousAt

lemma Phi_pos (x : ℝ) : 0 < Phi x := by
  rw [Phi, cdf_eq_real, measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) h
  rw [Real.volume_Iic] at this
  exact ENNReal.top_ne_zero this

lemma Phi_strictMono : StrictMono Phi :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_Phi x).deriv]; exact phi_pos x

lemma tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot (gaussianReal 0 1)

lemma tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop (gaussianReal 0 1)

lemma exists_Phi_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : ∃ c, Phi c = p := by
  have h := mem_range_of_exists_le_of_exists_ge continuous_Phi
    (((tendsto_Phi_atBot.eventually (gt_mem_nhds hp0)).exists).imp fun _ h => h.le)
    (((tendsto_Phi_atTop.eventually (lt_mem_nhds hp1)).exists).imp fun _ h => h.le)
  exact h

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  set N := gaussianReal 0 1
  have hsym : N (Ioi 0) = N (Iic 0) := by
    have hmap : N.map (fun x => -x) = N := by
      simp only [N]; rw [gaussianReal_map_neg, neg_zero]
    calc N (Ioi 0) = (N.map (fun x => -x)) (Ioi 0) := by rw [hmap]
      _ = N (Iio 0) := by
        rw [Measure.map_apply measurable_neg measurableSet_Ioi]
        congr 1; ext x; simp
      _ = N (Iic 0) := measure_congr Iio_ae_eq_Iic
  have hsum : N (Iic 0) + N (Ioi 0) = 1 := by
    rw [← compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  rw [hsym] at hsum
  have hfin : N (Iic 0) ≠ ∞ := measure_ne_top _ _
  have h2 : (N (Iic 0)).toReal + (N (Iic 0)).toReal = 1 := by
    rw [← ENNReal.toReal_add hfin hfin, hsum, ENNReal.toReal_one]
  rw [Phi, cdf_eq_real, measureReal_def]
  linarith

lemma tendsto_phi_atBot : Tendsto phi atBot (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
    have := (tendsto_pow_atTop (α := ℝ) (two_ne_zero : (2 : ℕ) ≠ 0)).comp tendsto_neg_atBot_atTop
    exact this.congr fun y => by simp
  have h2 : Tendsto (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (by norm_num))
  have := h2.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at this
  exact this.congr fun y => (phi_eq y).symm

lemma integrable_neg_mul_phi : Integrable (fun y => -y * phi y) := by
  have := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (-(Real.sqrt (2 * Real.pi))⁻¹)
  refine this.congr (ae_of_all _ fun y => ?_)
  simp only [phi_eq]
  ring

lemma integral_Iic_neg_mul_phi (x : ℝ) : ∫ y in Iic x, -y * phi y = phi x := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := phi) (f' := fun y => -y * phi y) (m := 0) (a := x)
    continuous_phi.continuousWithinAt (fun y _ => hasDerivAt_phi y)
    integrable_neg_mul_phi.integrableOn tendsto_phi_atBot
  simpa using this

/-- Mills ratio bound: `Φ(x) ≤ φ(x)/|x|` for `x < 0` (stated for all `x`; trivial for `x ≥ 0`). -/
lemma mills (x : ℝ) : -x * Phi x ≤ phi x := by
  rw [Phi_eq_integral, ← integral_Iic_neg_mul_phi x, ← integral_const_mul]
  refine setIntegral_mono_on ?_ integrable_neg_mul_phi.integrableOn measurableSet_Iic ?_
  · exact (integrable_phi.integrableOn (s := Iic x)).const_mul _
  · intro y hy
    have h1 := phi_pos y
    have h2 : y ≤ x := hy
    nlinarith

lemma key_pos (x : ℝ) : 0 < x * Phi x + 2 * phi x := by
  have h1 := phi_pos x
  have h2 := Phi_pos x
  rcases le_or_gt 0 x with hx | hx
  · nlinarith
  · have := mills x
    nlinarith

/-- `g = 1/Φ`, the map `Z_i ↦ V_i`. -/
noncomputable def gInv (x : ℝ) : ℝ := (Phi x)⁻¹

lemma gInv_pos (x : ℝ) : 0 < gInv x := inv_pos.2 (Phi_pos x)

lemma hasDerivAt_gInv (x : ℝ) : HasDerivAt gInv (-(phi x) / Phi x ^ 2) x :=
  (hasDerivAt_Phi x).inv (Phi_pos x).ne'

lemma continuous_gInv : Continuous gInv :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_gInv x).continuousAt

lemma deriv_gInv : deriv gInv = fun x => -(phi x) / Phi x ^ 2 :=
  funext fun x => (hasDerivAt_gInv x).deriv

lemma hasDerivAt_dgInv (x : ℝ) :
    HasDerivAt (fun y => -(phi y) / Phi y ^ 2)
      (phi x * Phi x * (x * Phi x + 2 * phi x) / (Phi x ^ 2) ^ 2) x := by
  have := ((hasDerivAt_phi x).neg).div ((hasDerivAt_Phi x).pow 2)
    (pow_ne_zero 2 (Phi_pos x).ne')
  convert this using 1
  norm_num; ring

lemma dgInv_strictMono : StrictMono (fun y => -(phi y) / Phi y ^ 2) :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_dgInv x).deriv]
    have := Phi_pos x
    exact div_pos (mul_pos (mul_pos (phi_pos x) this) (key_pos x)) (by positivity)

lemma strictConvexOn_gInv : StrictConvexOn ℝ univ gInv :=
  StrictMonoOn.strictConvexOn_of_deriv convex_univ continuous_gInv.continuousOn
    (by rw [interior_univ, deriv_gInv]; exact dgInv_strictMono.strictMonoOn _)

lemma strictAnti_gInv : StrictAnti gInv :=
  strictAnti_of_deriv_neg fun x => by
    rw [deriv_gInv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (phi_pos x)) (pow_pos (Phi_pos x) 2)

end DepGauss

#print axioms DepGauss.mills
#print axioms DepGauss.strictConvexOn_gInv
#print axioms DepGauss.Phi_zero
