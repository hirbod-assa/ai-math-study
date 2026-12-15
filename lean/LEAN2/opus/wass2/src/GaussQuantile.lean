/-
# GaussQuantile — standard normal tail facts for rm:wass:thm (b), lognormal case

Standalone analytic facts about the standard normal law, built from its density (nothing assumed,
in the style of opus/gauss/DepGaussPhi.lean for a different claim — this file is self-contained,
not an import of it, and extends it with a two-sided Mills ratio bound and a quantile function with
the properties `WassRoot.QHyp` needs for a lognormal benchmark).

* `phi`, `Phi = cdf (gaussianReal 0 1)`: standard normal density / distribution function.
* `Gbar z = 1 - Phi z`: standard normal survival function.
* `millsU : z * Gbar z ≤ phi z` for all `z` (upper Mills bound).
* `millsL : z * phi z ≤ (1 + z ^ 2) * Gbar z` for `z > 0` (lower Mills bound).
* `Zinv : ℝ → ℝ`, the standard normal quantile function on `(0,1)` (`Phi (Zinv u) = u`), strictly
  increasing and continuous on `(0,1)`, with `Zinv u → ∞` as `u → 1⁻`.
-/
import Mathlib
import WassRoot

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace GaussQuantile

noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

noncomputable def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

lemma phi_eq (x : ℝ) : phi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
  simp only [phi, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

lemma phi_pos (x : ℝ) : 0 < phi x := by rw [phi_eq]; positivity

lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have h : phi = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * y ^ 2) :=
    funext phi_eq
  have := (((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  rw [h]; convert this using 1; norm_num; ring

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

lemma Gbar_pos_aux (x : ℝ) : 0 < ((gaussianReal 0 1) (Ioi x)).toReal := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) h
  rw [Real.volume_Ioi] at this
  exact ENNReal.top_ne_zero this

lemma Phi_lt_one (x : ℝ) : Phi x < 1 := by
  have hpos := Gbar_pos_aux x
  rw [Phi, cdf_eq_real, measureReal_def]
  have hsum : (gaussianReal 0 1) (Iic x) + (gaussianReal 0 1) (Ioi x) = 1 := by
    rw [← compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  have hfin1 : (gaussianReal 0 1) (Iic x) ≠ ∞ := measure_ne_top _ _
  have hfin2 : (gaussianReal 0 1) (Ioi x) ≠ ∞ := measure_ne_top _ _
  have hsumR : ((gaussianReal 0 1) (Iic x)).toReal + ((gaussianReal 0 1) (Ioi x)).toReal = 1 := by
    rw [← ENNReal.toReal_add hfin1 hfin2, hsum, ENNReal.toReal_one]
  linarith

lemma Phi_strictMono : StrictMono Phi :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_Phi x).deriv]; exact phi_pos x

lemma tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot (gaussianReal 0 1)
lemma tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop (gaussianReal 0 1)

lemma exists_Phi_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : ∃ c, Phi c = p :=
  mem_range_of_exists_le_of_exists_ge continuous_Phi
    (((tendsto_Phi_atBot.eventually (gt_mem_nhds hp0)).exists).imp fun _ h => h.le)
    (((tendsto_Phi_atTop.eventually (lt_mem_nhds hp1)).exists).imp fun _ h => h.le)

lemma tendsto_phi_atBot : Tendsto phi atBot (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
    have := (tendsto_pow_atTop (α := ℝ) (two_ne_zero : (2 : ℕ) ≠ 0)).comp tendsto_neg_atBot_atTop
    exact this.congr fun y => by simp
  have h2 : Tendsto (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (by norm_num))
  have := h2.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at this
  exact this.congr fun y => (phi_eq y).symm

lemma tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h2 : Tendsto (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (by norm_num))
  have := h2.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at this
  exact this.congr fun y => (phi_eq y).symm

lemma integrable_neg_mul_phi : Integrable (fun y => -y * phi y) := by
  have := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (-(Real.sqrt (2 * Real.pi))⁻¹)
  refine this.congr (ae_of_all _ fun y => ?_)
  simp only [phi_eq]; ring

lemma integrable_mul_phi : Integrable (fun y => y * phi y) := by
  have h : Integrable (fun y => -(-y * phi y)) := integrable_neg_mul_phi.neg
  refine h.congr (ae_of_all _ fun y => ?_); ring

lemma integral_Iic_neg_mul_phi (x : ℝ) : ∫ y in Iic x, -y * phi y = phi x := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := phi) (f' := fun y => -y * phi y) (m := 0)
    (a := x) continuous_phi.continuousWithinAt (fun y _ => hasDerivAt_phi y)
    integrable_neg_mul_phi.integrableOn tendsto_phi_atBot
  simpa using this

/-- Mills ratio bound, `Φ`-side: `-x * Φ x ≤ φ x` for all `x`. -/
lemma mills (x : ℝ) : -x * Phi x ≤ phi x := by
  rw [Phi_eq_integral, ← integral_Iic_neg_mul_phi x, ← integral_const_mul]
  refine setIntegral_mono_on ?_ integrable_neg_mul_phi.integrableOn measurableSet_Iic ?_
  · exact (integrable_phi.integrableOn (s := Iic x)).const_mul _
  · intro y hy
    have h1 := phi_pos y
    have h2 : y ≤ x := hy
    nlinarith

/-! ### The survival function `Gbar` and its two-sided Mills bounds -/

noncomputable def Gbar (z : ℝ) : ℝ := 1 - Phi z

lemma Gbar_eq_integral (x : ℝ) : Gbar x = ∫ y in Ioi x, phi y := by
  have h1 : Integrable phi := integrable_phi
  have h2 : (∫ y in Iic x, phi y) + ∫ y in Ioi x, phi y = ∫ y, phi y := by
    have h3 := integral_add_compl (μ := volume) (s := Iic x) measurableSet_Iic h1
    rwa [compl_Iic] at h3
  have h3 : ∫ y, phi y = 1 := by
    have := integral_gaussianPDFReal_eq_one (0:ℝ) (one_ne_zero : (1:ℝ≥0) ≠ 0)
    simpa [phi] using this
  rw [Gbar, Phi_eq_integral]
  linarith

lemma Gbar_pos (x : ℝ) : 0 < Gbar x := by unfold Gbar; linarith [Phi_lt_one x]
lemma Gbar_lt_one (x : ℝ) : Gbar x < 1 := by unfold Gbar; linarith [Phi_pos x]

lemma Gbar_strictAnti : StrictAnti Gbar := fun x y hxy => by
  unfold Gbar; have := Phi_strictMono hxy; linarith

lemma continuous_Gbar : Continuous Gbar := continuous_const.sub continuous_Phi

lemma tendsto_Gbar_atTop : Tendsto Gbar atTop (𝓝 0) := by
  have h : Tendsto (fun x => 1 - Phi x) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_Phi_atTop
    simpa using this
  exact h

lemma integral_Ioi_mul_phi (x : ℝ) : ∫ y in Ioi x, y * phi y = phi x := by
  have hten : Tendsto (fun y => -phi y) atTop (𝓝 0) := by
    simpa using tendsto_phi_atTop.neg
  have hder : ∀ y ∈ Ici x, HasDerivAt (fun y => -phi y) (y * phi y) y := by
    intro y _
    have := (hasDerivAt_phi y).neg
    convert this using 1; ring
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun y => -phi y) (f' := fun y => y * phi y)
    (a := x) hder integrable_mul_phi.integrableOn hten
  simpa using this

/-- Mills ratio bound, upper direction, `Gbar`-side: `z * Gbar z ≤ φ z` for all `z`. -/
lemma millsU (z : ℝ) : z * Gbar z ≤ phi z := by
  rw [Gbar_eq_integral, ← integral_Ioi_mul_phi z, ← integral_const_mul]
  refine setIntegral_mono_on ?_ integrable_mul_phi.integrableOn measurableSet_Ioi ?_
  · exact (integrable_phi.integrableOn (s := Ioi z)).const_mul _
  · intro y hy
    have h1 := phi_pos y
    have h2 : z ≤ y := hy.le
    nlinarith

lemma integrable_one_add_inv_sq_mul_phi {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun y => phi y * (1 + 1 / y ^ 2)) (Ioi z) := by
  have hbound : ∀ y ∈ Ioi z, ‖phi y * (1 + 1 / y ^ 2)‖ ≤ (1 + 1 / z ^ 2) * phi y := by
    intro y hy
    have hzy : z ≤ y := hy.le
    have hy0 : 0 < y := lt_of_lt_of_le hz hzy
    have h1 : 1 / y ^ 2 ≤ 1 / z ^ 2 := by
      have := one_div_le_one_div_of_le (by positivity : (0:ℝ) < z ^ 2)
        (pow_le_pow_left₀ hz.le hzy 2)
      exact this
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (phi_pos y) (by positivity))]
    nlinarith [phi_pos y]
  have hmeasFull : Measurable (fun y : ℝ => phi y * (1 + 1 / y ^ 2)) :=
    continuous_phi.measurable.mul
      (measurable_const.add (measurable_const.div (measurable_id.pow_const 2)))
  have hmeas : AEStronglyMeasurable (fun y => phi y * (1 + 1 / y ^ 2)) (volume.restrict (Ioi z)) :=
    hmeasFull.aestronglyMeasurable
  exact Integrable.mono' ((integrable_phi.integrableOn (s := Ioi z)).const_mul (1 + 1 / z ^ 2))
    hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))

lemma hasDerivAt_negPhiDivId {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y => -phi y / y) (phi y * (1 + 1 / y ^ 2)) y := by
  have h : HasDerivAt (fun y => -phi y / y)
      ((-(-y * phi y) * y - (-phi y) * 1) / y ^ 2) y :=
    ((hasDerivAt_phi y).neg).div (hasDerivAt_id' (x := y)) hy
  convert h using 1
  field_simp
  ring

lemma tendsto_negPhiDivId_atTop : Tendsto (fun y => -phi y / y) atTop (𝓝 0) :=
  (show Tendsto (fun y : ℝ => -phi y) atTop (𝓝 0) by simpa using tendsto_phi_atTop.neg).div_atTop
    tendsto_id

/-- The antiderivative identity behind the lower Mills bound: for `z > 0`,
`∫_{(z,∞)} φ(y) (1 + 1/y²) dy = φ(z)/z`. -/
lemma integral_Ioi_one_add_inv_sq_mul_phi {z : ℝ} (hz : 0 < z) :
    ∫ y in Ioi z, phi y * (1 + 1 / y ^ 2) = phi z / z := by
  have hder : ∀ y ∈ Ici z, HasDerivAt (fun y => -phi y / y) (phi y * (1 + 1 / y ^ 2)) y := by
    intro y hy
    exact hasDerivAt_negPhiDivId (ne_of_gt (lt_of_lt_of_le hz hy))
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun y => -phi y / y)
    (f' := fun y => phi y * (1 + 1 / y ^ 2)) (a := z) hder
    (integrable_one_add_inv_sq_mul_phi hz) tendsto_negPhiDivId_atTop
  rw [this]; ring

/-- Mills ratio bound, lower direction: `z * φ z ≤ (1+z²) * Gbar z` for `z > 0`. -/
lemma millsL {z : ℝ} (hz : 0 < z) : z * phi z ≤ (1 + z ^ 2) * Gbar z := by
  have hz2 : (0:ℝ) < z ^ 2 := by positivity
  have hJint : IntegrableOn (fun y => phi y / y ^ 2) (Ioi z) := by
    have hsub : IntegrableOn (fun y => phi y * (1 + 1 / y ^ 2)) (Ioi z) :=
      integrable_one_add_inv_sq_mul_phi hz
    have heq : (fun y => phi y / y ^ 2) = fun y => phi y * (1 + 1 / y ^ 2) - phi y := by
      funext y; ring
    rw [heq]; exact hsub.sub (integrable_phi.integrableOn)
  have hsplit : ∫ y in Ioi z, phi y * (1 + 1 / y ^ 2)
      = (∫ y in Ioi z, phi y) + ∫ y in Ioi z, phi y / y ^ 2 := by
    rw [← integral_add (integrable_phi.integrableOn) hJint]
    congr 1; funext y; ring
  have hid := integral_Ioi_one_add_inv_sq_mul_phi hz
  rw [hsplit, ← Gbar_eq_integral] at hid
  -- hid : phi z / z = Gbar z + ∫ y in Ioi z, phi y / y ^ 2
  have hJbound : (∫ y in Ioi z, phi y / y ^ 2) ≤ Gbar z / z ^ 2 := by
    rw [Gbar_eq_integral, ← integral_div]
    refine setIntegral_mono_on hJint (integrable_phi.integrableOn.div_const _) measurableSet_Ioi ?_
    intro y hy
    have hzy : z ≤ y := hy.le
    have hy0 : 0 < y := lt_of_lt_of_le hz hzy
    have h1 := phi_pos y
    have h2 : 1 / y ^ 2 ≤ 1 / z ^ 2 :=
      one_div_le_one_div_of_le hz2 (pow_le_pow_left₀ hz.le hzy 2)
    have hm := mul_le_mul_of_nonneg_left h2 h1.le
    have e1 : phi y * (1 / y ^ 2) = phi y / y ^ 2 := by ring
    have e2 : phi y * (1 / z ^ 2) = phi y / z ^ 2 := by ring
    linarith [hm, e1, e2]
  have hJ' : (∫ y in Ioi z, phi y / y ^ 2) * z ^ 2 ≤ Gbar z := (le_div_iff₀ hz2).mp hJbound
  have hpz' : phi z = (Gbar z + ∫ y in Ioi z, phi y / y ^ 2) * z :=
    (div_eq_iff hz.ne').mp hid.symm
  have hzpz : z * phi z
      = z ^ 2 * Gbar z + z ^ 2 * ∫ y in Ioi z, phi y / y ^ 2 := by rw [hpz']; ring
  rw [hzpz]
  nlinarith [hJ']

/-! ### The quantile function of the standard normal law -/

noncomputable def Zinv (u : ℝ) : ℝ :=
  if h : u ∈ Ioo (0:ℝ) 1 then Classical.choose (exists_Phi_eq u h.1 h.2) else 0

lemma Zinv_spec {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : Phi (Zinv u) = u := by
  unfold Zinv; rw [dif_pos hu]; exact Classical.choose_spec (exists_Phi_eq u hu.1 hu.2)

lemma Zinv_Phi (b : ℝ) : Zinv (Phi b) = b := by
  have hc : Phi b ∈ Ioo (0:ℝ) 1 := ⟨Phi_pos b, Phi_lt_one b⟩
  exact Phi_strictMono.injective (Zinv_spec hc)

lemma Zinv_strictMonoOn : StrictMonoOn Zinv (Ioo (0:ℝ) 1) := by
  intro u hu v hv huv
  by_contra hc
  push_neg at hc
  have h1 : Phi (Zinv v) ≤ Phi (Zinv u) := Phi_strictMono.monotone hc
  rw [Zinv_spec hu, Zinv_spec hv] at h1
  linarith

lemma Zinv_continuousOn : ContinuousOn Zinv (Ioo (0:ℝ) 1) := by
  intro u hu
  refine (Zinv_strictMonoOn.continuousAt_of_exists_between (isOpen_Ioo.mem_nhds hu) ?_
    ?_).continuousWithinAt
  · intro b hb
    exact ⟨Phi b, ⟨Phi_pos b, Phi_lt_one b⟩, by rw [Zinv_Phi]; exact ⟨le_refl b, hb⟩⟩
  · intro b hb
    exact ⟨Phi b, ⟨Phi_pos b, Phi_lt_one b⟩, by rw [Zinv_Phi]; exact ⟨hb, le_refl b⟩⟩

lemma tendsto_Zinv_atTop : Tendsto Zinv (𝓝[<] (1:ℝ)) atTop := by
  rw [tendsto_atTop]
  intro M
  have h1 : (Ioi (Phi M) : Set ℝ) ∈ 𝓝 (1:ℝ) := Ioi_mem_nhds (Phi_lt_one M)
  have h2 : (Ioi (Phi M) : Set ℝ) ∈ 𝓝[<] (1:ℝ) := mem_nhdsWithin_of_mem_nhds h1
  filter_upwards [h2, self_mem_nhdsWithin] with u hu1 hu2
  rw [mem_Ioi] at hu1
  rw [mem_Iio] at hu2
  have huO : u ∈ Ioo (0:ℝ) 1 := ⟨(Phi_pos M).trans hu1, hu2⟩
  by_contra hcon
  push_neg at hcon
  have h3 : Phi (Zinv u) < Phi M := Phi_strictMono hcon
  rw [Zinv_spec huO] at h3
  linarith

end GaussQuantile
