/-
# WassUL — abstract second-order tail bound for `θY₁+(1-θ)Y₂` (rm:wass:thm, used for (a) and (b))

(a) Role. This replaces inequality (U) of Lemma rmP:wass:UL (APPROACH/proofs/rm.tex) by a version with
the same mechanism (the split of `{X+Z>t}` into `{X ≤ t/2}`, `{Z ≤ t/2}`, `{X,Z > t/2}`, the expansion
`1/(t-u) ≤ 1/t + u/t² + 2u²/t³`, the first- and second-moment bounds `E[Y;Y≤M] ≤ ∫_0^M Ḡ`,
`E[Y²;Y≤M] ≤ 2 C₂ M`), but with hypotheses phrased directly on `Ḡ`, which is what the two
applications need:
  `TailHyp μ ε y0 K γ ρlo ρhi`:  `Y ≥ 0` a.s., and for `y ≥ y0 ≥ 1`
     `ε/y + ρlo(y)/y² ≤ Ḡ(y) ≤ ε/y + ρhi(y)/y²`,  `ρlo ≥ 0`,  `ρhi` non-decreasing,  `ρhi(y) ≤ K y^γ`, `γ < 1`.
  (In the document's notation `Ḡ = ε/(y - r)`, so `y²Ḡ - εy = ε r/(1 - r/y)`; `ρlo, ρhi` are lower/upper
  envelopes of that quantity. `ρlo ≥ 0` is the document's `r ≥ 0`; `ρhi ≤ K y^γ` replaces
  "`r = o(y)` and `∫ r/y² < ∞`"; monotonicity of `ρhi` replaces the suprema `R_c(t,δ)`, `R̂(t)`.)
Main theorem `D_upper`: for `a ∈ (0,1)`, `b = 1-a`, there is `C` with, for all large `t`,
   `t² D(a,t) ≤ 2abε² log t + a² ρhi(t/a) + b² ρhi(t/b) − ρlo(t) + C`,
where `D(a,t) = P(aY₁+bY₂>t) − P(Y>t)`. This is the document's (U) with `δ = 0` and the suprema
`R_a, R_b` replaced by `ρhi(t/a), ρhi(t/b)` (the document's (U) has `ε R_c` where `R_c` bounds `r`;
here `ρhi` already includes the factor `ε`).

(b) Lean definitions against the document.
* `Gbar μ y = μ.real (Ioi y)` is `Ḡ(y) = P(Y > y)` for `Y ~ μ`.
* `P(aY₁+bY₂>t)` for independent `Y₁,Y₂ ~ μ` is `(μ.prod μ).real {p | t < a p.1 + b p.2}`
  (the joint law of an independent pair is the product measure).

(c) Differences. The lower bound (L) of Lemma rmP:wass:UL is not needed for the theorem and is not
proved. (U) is proved in the envelope form above rather than with `R_c(t,δ)`, `R̂(t)`, `η(t)`; the two
applications (Exp(1) in part (a), Pareto/lognormal in part (b)) are derived from this form.
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Set Real Filter

namespace WassUL

/-- survival function `Ḡ(y) = μ(Y > y)` -/
noncomputable def Gbar (μ : Measure ℝ) (y : ℝ) : ℝ := μ.real (Ioi y)

set_option linter.unusedSectionVars false
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma Gbar_anti : Antitone (Gbar μ) := fun x y hxy =>
  measureReal_mono (Ioi_subset_Ioi hxy)

lemma Gbar_nonneg (y : ℝ) : 0 ≤ Gbar μ y := measureReal_nonneg

lemma Gbar_le_one (y : ℝ) : Gbar μ y ≤ 1 := by
  unfold Gbar; exact (measureReal_mono (subset_univ _)).trans (by simp)

lemma Gbar_meas : Measurable (Gbar μ) := Gbar_anti.measurable

/-- slice formula: the measure of `{a p.1 ≤ t/2, t < a p.1 + b p.2}` under the product. -/
lemma prod_A1 {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (μ.prod μ).real {p : ℝ × ℝ | a * p.1 ≤ t / 2 ∧ t < a * p.1 + b * p.2} =
      ∫ y, (Iic (t / (2 * a))).indicator (fun y => Gbar μ ((t - a * y) / b)) y ∂μ := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | a * p.1 ≤ t / 2 ∧ t < a * p.1 + b * p.2} := by
    apply MeasurableSet.inter
    · exact measurableSet_le (measurable_const.mul measurable_fst) measurable_const
    · exact measurableSet_lt measurable_const
        ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  have hslice : ∀ y, μ (Prod.mk y ⁻¹' {p : ℝ × ℝ | a * p.1 ≤ t / 2 ∧ t < a * p.1 + b * p.2}) =
      ENNReal.ofReal ((Iic (t / (2 * a))).indicator (fun y => Gbar μ ((t - a * y) / b)) y) := by
    intro y
    by_cases hy : y ≤ t / (2 * a)
    · have h1 : a * y ≤ t / 2 := by
        rw [le_div_iff₀ (by positivity)] at hy; linarith
      have : Prod.mk y ⁻¹' {p : ℝ × ℝ | a * p.1 ≤ t / 2 ∧ t < a * p.1 + b * p.2} =
          Ioi ((t - a * y) / b) := by
        ext z; simp only [mem_preimage, mem_ofPred_eq, mem_Ioi, div_lt_iff₀ hb]
        constructor
        · rintro ⟨-, h⟩; linarith
        · intro h; exact ⟨h1, by linarith⟩
      rw [this, indicator_of_mem (by simpa using hy), Gbar, ofReal_measureReal]
    · have h1 : ¬ a * y ≤ t / 2 := by
        intro h; apply hy; rw [le_div_iff₀ (by positivity)]; linarith
      have : Prod.mk y ⁻¹' {p : ℝ × ℝ | a * p.1 ≤ t / 2 ∧ t < a * p.1 + b * p.2} = ∅ := by
        ext z; simp [h1]
      rw [this, indicator_of_notMem (by simpa using hy)]; simp
  rw [measureReal_def, Measure.prod_apply hmeas]
  simp_rw [hslice]
  have hint : Integrable (fun y => (Iic (t / (2 * a))).indicator (fun y => Gbar μ ((t - a * y) / b)) y) μ := by
    refine Integrable.indicator ?_ measurableSet_Iic
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · exact (Gbar_meas.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Gbar_nonneg _)]; exact Gbar_le_one _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint, ENNReal.toReal_ofReal]
  · exact integral_nonneg (fun y => indicator_nonneg (fun y _ => Gbar_nonneg _) y)
  · exact Eventually.of_forall (fun y => indicator_nonneg (fun y _ => Gbar_nonneg _) y)


/-- `A2` by symmetry -/
lemma prod_A2 {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (μ.prod μ).real {p : ℝ × ℝ | b * p.2 ≤ t / 2 ∧ t < a * p.1 + b * p.2} =
      ∫ y, (Iic (t / (2 * b))).indicator (fun y => Gbar μ ((t - b * y) / a)) y ∂μ := by
  rw [← prod_A1 hb ha]
  have hB : MeasurableSet {p : ℝ × ℝ | b * p.1 ≤ t / 2 ∧ t < b * p.1 + a * p.2} := by
    apply MeasurableSet.inter
    · exact measurableSet_le (measurable_const.mul measurable_fst) measurable_const
    · exact measurableSet_lt measurable_const
        ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  have hset : {p : ℝ × ℝ | b * p.2 ≤ t / 2 ∧ t < a * p.1 + b * p.2} =
      Prod.swap ⁻¹' {p : ℝ × ℝ | b * p.1 ≤ t / 2 ∧ t < b * p.1 + a * p.2} := by
    ext p; simp only [mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hset, measureReal_def, measureReal_def, ← Measure.map_apply measurable_swap hB,
    Measure.prod_swap]

lemma prod_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (μ.prod μ).real {p : ℝ × ℝ | t < a * p.1 + b * p.2} ≤
      (∫ y, (Iic (t / (2 * a))).indicator (fun y => Gbar μ ((t - a * y) / b)) y ∂μ)
      + (∫ y, (Iic (t / (2 * b))).indicator (fun y => Gbar μ ((t - b * y) / a)) y ∂μ)
      + Gbar μ (t / (2 * a)) * Gbar μ (t / (2 * b)) := by
  rw [← prod_A1 ha hb, ← prod_A2 ha hb, Gbar, Gbar, ← measureReal_prod_prod]
  refine (measureReal_mono (h₂ := measure_ne_top _ _) ?_).trans
    ((measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _))
  intro p hp
  simp only [mem_ofPred_eq] at hp
  simp only [mem_union, mem_ofPred_eq, mem_prod, mem_Ioi]
  by_cases h1 : a * p.1 ≤ t / 2
  · exact Or.inl (Or.inl ⟨h1, hp⟩)
  by_cases h2 : b * p.2 ≤ t / 2
  · exact Or.inl (Or.inr ⟨h2, hp⟩)
  push Not at h1 h2
  right; constructor
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- layer cake, first moment: `E[Y; 0 ≤ Y ≤ M] ≤ ∫_0^M Ḡ`. -/
lemma first_moment_le {M : ℝ} (hM : 0 ≤ M) :
    ∫ y in Icc 0 M, y ∂μ ≤ ∫ x in (0:ℝ)..M, Gbar μ x := by
  rw [← integral_indicator measurableSet_Icc]
  have hint : Integrable ((Icc 0 M).indicator (fun y : ℝ => y)) μ := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact continuous_id.integrableOn_Icc
  have hnn : 0 ≤ᵐ[μ] (Icc 0 M).indicator (fun y : ℝ => y) :=
    Eventually.of_forall (fun y => indicator_nonneg (fun y hy => hy.1) y)
  rw [hint.integral_eq_integral_meas_lt hnn, intervalIntegral.integral_of_le hM,
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  have hle : ∀ x ∈ Ioi (0:ℝ), μ.real {y | x < (Icc 0 M).indicator (fun y : ℝ => y) y} ≤
      (Ioo 0 M).indicator (Gbar μ) x := by
    intro x hx
    by_cases hxM : x < M
    · rw [indicator_of_mem (show x ∈ Ioo 0 M from ⟨hx, hxM⟩)]
      apply measureReal_mono (h₂ := measure_ne_top _ _)
      intro y hy
      simp only [mem_ofPred_eq] at hy
      by_cases hyI : y ∈ Icc 0 M
      · rw [indicator_of_mem hyI] at hy; exact hy
      · rw [indicator_of_notMem hyI] at hy; exact absurd hy (not_lt.mpr (le_of_lt hx))
    · rw [indicator_of_notMem (fun h => hxM h.2)]
      have : {y | x < (Icc 0 M).indicator (fun y : ℝ => y) y} = ∅ := by
        ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        by_cases hyI : y ∈ Icc 0 M
        · rw [indicator_of_mem hyI]; push Not at hxM; exact hyI.2.trans hxM
        · rw [indicator_of_notMem hyI]; exact le_of_lt hx
      rw [this]; simp
  have hint2 : IntegrableOn ((Ioo 0 M).indicator (Gbar μ)) (Ioi 0) := by
    refine Integrable.integrableOn ?_
    rw [integrable_indicator_iff measurableSet_Ioo]
    refine (integrableOn_const (C := (1:ℝ)) (by simp)).mono' Gbar_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Gbar_nonneg _)]; exact Gbar_le_one _)
  calc ∫ x in Ioi 0, μ.real {y | x < (Icc 0 M).indicator (fun y : ℝ => y) y}
      ≤ ∫ x in Ioi 0, (Ioo 0 M).indicator (Gbar μ) x := by
        refine setIntegral_mono_on ?_ hint2 measurableSet_Ioi hle
        refine hint2.mono' ?_ ?_
        · have hanti : Antitone (fun x : ℝ =>
              μ.real {y | x < (Icc 0 M).indicator (fun y : ℝ => y) y}) :=
            fun x x' hxx' => measureReal_mono (fun y hy => lt_of_le_of_lt hxx' hy)
          exact hanti.measurable.aestronglyMeasurable
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun x hx => ?_))
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact hle x hx
    _ = ∫ x, (Ioo 0 M).indicator (Gbar μ) x := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro x hx; exact indicator_of_notMem (fun h => hx h.1) _


lemma integral_inv_sqrt {M : ℝ} (hM : 0 ≤ M) : ∫ x in (0:ℝ)..M^2, (√x)⁻¹ = 2 * M := by
  have h1 : ∫ x in (0:ℝ)..M^2, (√x)⁻¹ = ∫ x in (0:ℝ)..M^2, x ^ (-(1/2:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by positivity)] at hx
    simp only
    rw [Real.rpow_neg hx.1, Real.sqrt_eq_rpow]
  rw [h1, integral_rpow (Or.inl (by norm_num))]
  rw [show -(1/2:ℝ) + 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hM, Real.sqrt_zero]
  ring

/-- layer cake, second moment: `E[Y²; 0 ≤ Y ≤ M] ≤ 2 C₂ M` when `x Ḡ(x) ≤ C₂`. -/
lemma second_moment_le {M C2 : ℝ} (hM : 0 ≤ M) (hC2 : ∀ x > 0, x * Gbar μ x ≤ C2) :
    ∫ y in Icc 0 M, y ^ 2 ∂μ ≤ 2 * C2 * M := by
  rw [← integral_indicator measurableSet_Icc]
  set f := (Icc 0 M).indicator (fun y : ℝ => y ^ 2) with hf
  have hint : Integrable f μ := by
    rw [hf, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_pow 2).integrableOn_Icc
  have hnn : 0 ≤ᵐ[μ] f :=
    Eventually.of_forall (fun y => indicator_nonneg (fun y _ => sq_nonneg y) y)
  rw [hint.integral_eq_integral_meas_lt hnn]
  set g : ℝ → ℝ := (Ioo 0 (M^2)).indicator (fun x => C2 * (√x)⁻¹) with hg
  have hle : ∀ x ∈ Ioi (0:ℝ), μ.real {y | x < f y} ≤ g x := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    by_cases hxM : x < M^2
    · rw [hg, indicator_of_mem (show x ∈ Ioo 0 (M^2) from ⟨hx0, hxM⟩)]
      have hs : 0 < √x := Real.sqrt_pos.mpr hx0
      calc μ.real {y | x < f y} ≤ Gbar μ (√x) := by
            apply measureReal_mono (h₂ := measure_ne_top _ _)
            intro y hy
            simp only [mem_ofPred_eq, hf] at hy
            by_cases hyI : y ∈ Icc 0 M
            · rw [indicator_of_mem hyI] at hy
              show √x < y
              exact (Real.sqrt_lt' (by nlinarith [hyI.1])).mpr hy
            · rw [indicator_of_notMem hyI] at hy; exact absurd hy (not_lt.mpr hx0.le)
        _ ≤ C2 * (√x)⁻¹ := by
            have := hC2 (√x) hs
            rw [← div_eq_mul_inv, le_div_iff₀ hs]; linarith
    · rw [hg, indicator_of_notMem (fun h => hxM h.2)]
      have : {y | x < f y} = ∅ := by
        ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, hf]
        by_cases hyI : y ∈ Icc 0 M
        · rw [indicator_of_mem hyI]; push Not at hxM
          exact (pow_le_pow_left₀ hyI.1 hyI.2 2).trans hxM
        · rw [indicator_of_notMem hyI]; exact hx0.le
      rw [this]; simp
  have hgint : IntegrableOn g (Ioi 0) := by
    refine Integrable.integrableOn ?_
    rw [hg, integrable_indicator_iff measurableSet_Ioo]
    have : IntervalIntegrable (fun x : ℝ => C2 * x ^ (-(1/2:ℝ))) volume 0 (M^2) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul C2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at this
    refine (this.mono_set Ioo_subset_Ioc_self).congr_fun (fun x hx => ?_) measurableSet_Ioo
    simp only; rw [Real.rpow_neg hx.1.le, Real.sqrt_eq_rpow]
  have hanti : Antitone (fun x : ℝ => μ.real {y | x < f y}) :=
    fun x x' hxx' => measureReal_mono (fun y hy => lt_of_le_of_lt hxx' hy)
  calc ∫ x in Ioi 0, μ.real {y | x < f y} ≤ ∫ x in Ioi 0, g x := by
        refine setIntegral_mono_on ?_ hgint measurableSet_Ioi hle
        refine hgint.mono' hanti.measurable.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun x hx => ?_))
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact hle x hx
    _ = ∫ x in Ioo 0 (M^2), C2 * (√x)⁻¹ := by
        rw [hg, setIntegral_indicator measurableSet_Ioo, Ioi_inter_Ioo, max_self]
    _ = 2 * C2 * M := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
          intervalIntegral.integral_const_mul, integral_inv_sqrt hM]; ring


/-- The hypotheses of the abstract tail bound: two-sided second-order expansion of `Ḡ`. -/
structure TailHyp (μ : Measure ℝ) (ε y0 K γ : ℝ) (ρlo ρhi : ℝ → ℝ) : Prop where
  nonneg : μ (Iio 0) = 0
  eps_pos : 0 < ε
  y0_ge : 1 ≤ y0
  K_nonneg : 0 ≤ K
  gam_lt : γ < 1
  lower : ∀ y ≥ y0, ε / y + ρlo y / y ^ 2 ≤ Gbar μ y
  upper : ∀ y ≥ y0, Gbar μ y ≤ ε / y + ρhi y / y ^ 2
  lo_nonneg : ∀ y ≥ y0, 0 ≤ ρlo y
  hi_mono : MonotoneOn ρhi (Ici y0)
  hi_bound : ∀ y ≥ y0, ρhi y ≤ K * y ^ γ

variable {ε y0 K γ : ℝ} {ρlo ρhi : ℝ → ℝ}

lemma TailHyp.hi_nonneg (h : TailHyp μ ε y0 K γ ρlo ρhi) {y : ℝ} (hy : y0 ≤ y) : 0 ≤ ρhi y := by
  have h1 := h.lower y hy
  have h2 := h.upper y hy
  have hy0 : 0 < y := by linarith [h.y0_ge]
  have h3 := h.lo_nonneg y hy
  have : ρlo y / y ^ 2 ≤ ρhi y / y ^ 2 := by linarith
  have := (div_le_div_iff_of_pos_right (by positivity)).mp this
  linarith

lemma TailHyp.C2 (h : TailHyp μ ε y0 K γ ρlo ρhi) : ∀ x > 0, x * Gbar μ x ≤ y0 + ε + K := by
  intro x hx
  have hε := h.eps_pos; have hK := h.K_nonneg
  by_cases hxy : y0 ≤ x
  · have h1 := h.upper x hxy
    have h2 := h.hi_bound x hxy
    have hx1 : 1 ≤ x := h.y0_ge.trans hxy
    have hpow : x ^ (γ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [h.gam_lt])
    have hpow' : x ^ γ / x ≤ 1 := by rw [← Real.rpow_sub_one hx.ne']; exact hpow
    calc x * Gbar μ x ≤ x * (ε / x + ρhi x / x ^ 2) := mul_le_mul_of_nonneg_left h1 hx.le
      _ = ε + ρhi x / x := by field_simp
      _ ≤ ε + K * x ^ γ / x := by gcongr
      _ = ε + K * (x ^ γ / x) := by ring
      _ ≤ ε + K * 1 := by gcongr
      _ ≤ y0 + ε + K := by linarith [h.y0_ge]
  · push Not at hxy
    calc x * Gbar μ x ≤ x * 1 := mul_le_mul_of_nonneg_left (Gbar_le_one _) hx.le
      _ ≤ y0 + ε + K := by linarith

lemma TailHyp.C1 (h : TailHyp μ ε y0 K γ ρlo ρhi) {M : ℝ} (hM : y0 ≤ M) :
    ∫ x in (0:ℝ)..M, Gbar μ x ≤ ε * log M + (y0 + K / (1 - γ)) := by
  have hε := h.eps_pos; have hK := h.K_nonneg; have hy1 := h.y0_ge; have hg := h.gam_lt
  have hy0 : 0 < y0 := by linarith
  have hII : ∀ u v : ℝ, IntervalIntegrable (Gbar μ) volume u v :=
    fun u v => Gbar_anti.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 y0) (hII y0 M)]
  have hA : ∫ x in (0:ℝ)..y0, Gbar μ x ≤ y0 := by
    calc ∫ x in (0:ℝ)..y0, Gbar μ x ≤ ∫ x in (0:ℝ)..y0, (1:ℝ) :=
          intervalIntegral.integral_mono_on hy0.le (hII 0 y0) intervalIntegrable_const
            (fun x _ => Gbar_le_one x)
      _ = y0 := by simp
  have h0 : (0:ℝ) ∉ uIcc y0 M := by
    rw [uIcc_of_le hM]; intro h0; linarith [h0.1]
  have hint1 : IntervalIntegrable (fun x : ℝ => ε * x⁻¹) volume y0 M :=
    (intervalIntegral.intervalIntegrable_inv (fun x hx => by
      rw [uIcc_of_le hM] at hx; simp only [id]; linarith [hx.1]) continuousOn_id).const_mul ε
  have hint2 : IntervalIntegrable (fun x : ℝ => K * x ^ (γ - 2)) volume y0 M :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul K
  have hB : ∫ x in y0..M, Gbar μ x ≤ ∫ x in y0..M, (ε * x⁻¹ + K * x ^ (γ - 2)) := by
    apply intervalIntegral.integral_mono_on hM (hII y0 M) (hint1.add hint2)
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 := h.upper x hx.1
    have h2 := h.hi_bound x hx.1
    have hpow : x ^ (γ - 2) = x ^ γ / x ^ 2 := by
      rw [Real.rpow_sub hx0, Real.rpow_two]
    calc Gbar μ x ≤ ε / x + ρhi x / x ^ 2 := h1
      _ ≤ ε / x + K * x ^ γ / x ^ 2 := by gcongr
      _ = ε * x⁻¹ + K * x ^ (γ - 2) := by rw [hpow]; ring
  have hC : ∫ x in y0..M, (ε * x⁻¹ + K * x ^ (γ - 2))
      = ε * log (M / y0) + K * ((M ^ (γ - 2 + 1) - y0 ^ (γ - 2 + 1)) / (γ - 2 + 1)) := by
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_inv h0,
      integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  have hlog : log (M / y0) ≤ log M := by
    rw [Real.log_div (by linarith) hy0.ne']; linarith [Real.log_nonneg hy1]
  have hpowy : y0 ^ (γ - 2 + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
  have hpowM : 0 ≤ M ^ (γ - 2 + 1) := Real.rpow_nonneg (by linarith) _
  have hfrac : (M ^ (γ - 2 + 1) - y0 ^ (γ - 2 + 1)) / (γ - 2 + 1) ≤ 1 / (1 - γ) := by
    rw [show γ - 2 + 1 = -(1 - γ) by ring, div_neg, ← neg_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    rw [show γ - 2 + 1 = -(1 - γ) by ring] at hpowy hpowM
    linarith
  have : K * ((M ^ (γ - 2 + 1) - y0 ^ (γ - 2 + 1)) / (γ - 2 + 1)) ≤ K / (1 - γ) := by
    calc _ ≤ K * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left hfrac hK
      _ = K / (1 - γ) := by ring
  nlinarith [mul_le_mul_of_nonneg_left hlog hε.le]

/-- `c t^γ (A log t + B) ≤ t` eventually, for `γ < 1`. -/
lemma eventually_small {c A B γ : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hγ : γ < 1) :
    ∀ᶠ t in atTop, c * t ^ γ * (A * log t + B) ≤ t := by
  set r := (1 - γ) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set L := c * (A / r + |B|) with hL
  have hL0 : 0 ≤ L := by positivity
  have h1 : ∀ᶠ t in atTop, L ≤ t ^ r := (tendsto_rpow_atTop hr0).eventually_ge_atTop L
  filter_upwards [h1, eventually_ge_atTop 1] with t ht ht1
  have ht0 : 0 < t := by linarith
  have hlog : log t ≤ t ^ r / r := Real.log_le_rpow_div ht0.le hr0
  have htr : 1 ≤ t ^ r := Real.one_le_rpow ht1 hr0.le
  have hsum : A * log t + B ≤ t ^ r * (A / r + |B|) := by
    have e1 : A * log t ≤ A * (t ^ r / r) := mul_le_mul_of_nonneg_left hlog hA
    have e2 : B ≤ |B| * t ^ r := (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) htr)
    calc A * log t + B ≤ A * (t ^ r / r) + |B| * t ^ r := by linarith
      _ = t ^ r * (A / r + |B|) := by ring
  have htg : 0 ≤ t ^ γ := Real.rpow_nonneg ht0.le _
  have hsplit : t ^ γ * t ^ r * t ^ r = t := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, hr]
    rw [show γ + (1 - γ) / 2 + (1 - γ) / 2 = 1 by ring, Real.rpow_one]
  calc c * t ^ γ * (A * log t + B) ≤ c * t ^ γ * (t ^ r * (A / r + |B|)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hc htg)
    _ = t ^ γ * t ^ r * L := by rw [hL]; ring
    _ ≤ t ^ γ * t ^ r * t ^ r :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg htg (Real.rpow_nonneg ht0.le _))
    _ = t := hsplit


lemma inv_bounds {t u : ℝ} (ht : 0 < t) (hu0 : 0 ≤ u) (hu : u ≤ t / 2) :
    1 / (t - u) ≤ (t ^ 2 + u * t + 2 * u ^ 2) / t ^ 3 ∧ 1 / (t - u) ^ 2 ≤ (t + 8 * u) / t ^ 3 := by
  have htu : 0 < t - u := by linarith
  constructor
  · rw [div_le_div_iff₀ htu (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hu0 hu0) (by linarith : (0:ℝ) ≤ t - 2 * u)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 6 * t ^ 2 - 15 * t * u + 8 * u ^ 2 := by nlinarith
    nlinarith [mul_nonneg hu0 this]

lemma point_bound (h : TailHyp μ ε y0 K γ ρlo ρhi) {a b t y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht0 : 0 < t) (hty : y0 ≤ t / (2 * b)) (hy0 : 0 ≤ y) (hyM : y ≤ t / (2 * a)) :
    Gbar μ ((t - a * y) / b) ≤ (ε * b / t + ρhi (t / b) * b ^ 2 / t ^ 2)
      + (ε * a * b / t ^ 2 + 8 * a * b ^ 2 * ρhi (t / b) / t ^ 3) * y
      + (2 * ε * a ^ 2 * b / t ^ 3) * y ^ 2 := by
  set u := a * y with hu
  have hu0 : 0 ≤ u := mul_nonneg ha.le hy0
  have hu2 : u ≤ t / 2 := by
    rw [le_div_iff₀ (by positivity)] at hyM; rw [hu]; linarith
  have htu : 0 < t - u := by linarith
  set x := (t - u) / b with hx
  have hx1 : t / (2 * b) ≤ x := by
    rw [hx, div_le_div_iff₀ (by positivity) hb]; nlinarith
  have hx2 : x ≤ t / b := by rw [hx]; exact div_le_div_of_nonneg_right (by linarith) hb.le
  have hxy : y0 ≤ x := hty.trans hx1
  have htby : y0 ≤ t / b := hxy.trans hx2
  have hxpos : 0 < x := by linarith [h.y0_ge]
  set ρ := ρhi (t / b) with hρ
  have hρ0 : 0 ≤ ρ := h.hi_nonneg htby
  have hmono : ρhi x ≤ ρ := h.hi_mono hxy htby hx2
  obtain ⟨k1, k2⟩ := inv_bounds ht0 hu0 hu2
  have hε := h.eps_pos
  calc Gbar μ x ≤ ε / x + ρhi x / x ^ 2 := h.upper x hxy
    _ ≤ ε / x + ρ / x ^ 2 := by gcongr
    _ = ε * b * (1 / (t - u)) + ρ * b ^ 2 * (1 / (t - u) ^ 2) := by
        rw [hx]; field_simp
    _ ≤ ε * b * ((t ^ 2 + u * t + 2 * u ^ 2) / t ^ 3) + ρ * b ^ 2 * ((t + 8 * u) / t ^ 3) := by
        gcongr
    _ = _ := by rw [hu]; field_simp; ring

lemma Ta_le (h : TailHyp μ ε y0 K γ ρlo ρhi) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht0 : 0 < t) (htb : y0 ≤ t / (2 * b)) (hta : y0 ≤ t / (2 * a)) :
    ∫ y, (Iic (t / (2 * a))).indicator (fun y => Gbar μ ((t - a * y) / b)) y ∂μ ≤
      (ε * b / t + ρhi (t / b) * b ^ 2 / t ^ 2)
      + (ε * a * b / t ^ 2 + 8 * a * b ^ 2 * ρhi (t / b) / t ^ 3)
          * (ε * log (t / (2 * a)) + (y0 + K / (1 - γ)))
      + (2 * ε * a ^ 2 * b / t ^ 3) * (2 * (y0 + ε + K) * (t / (2 * a))) := by
  set M := t / (2 * a) with hM
  have hy1 := h.y0_ge
  have hM0 : 0 ≤ M := by linarith
  have htby : y0 ≤ t / b := htb.trans (div_le_div_of_nonneg_left ht0.le hb (by linarith))
  set ρ := ρhi (t / b) with hρ
  have hρ0 : 0 ≤ ρ := h.hi_nonneg htby
  have hε := h.eps_pos
  set c0 := ε * b / t + ρ * b ^ 2 / t ^ 2 with hc0
  set c1 := ε * a * b / t ^ 2 + 8 * a * b ^ 2 * ρ / t ^ 3 with hc1
  set c2 := 2 * ε * a ^ 2 * b / t ^ 3 with hc2
  have hc0' : 0 ≤ c0 := by positivity
  have hc1' : 0 ≤ c1 := by positivity
  have hc2' : 0 ≤ c2 := by positivity
  rw [integral_indicator measurableSet_Iic]
  have hset : Iic M =ᵐ[μ] Icc 0 M := by
    rw [ae_eq_set]; constructor
    · refine measure_mono_null (fun y hy => ?_) h.nonneg
      simp only [Set.mem_sdiff, mem_Iic, mem_Icc, not_and, not_le] at hy
      rw [mem_Iio]; by_contra hc; push Not at hc; exact absurd (hy.2 hc) (not_lt.mpr hy.1)
    · rw [sdiff_eq_empty.mpr Icc_subset_Iic_self]; simp
  rw [setIntegral_congr_set hset]
  have hfint : IntegrableOn (fun y => Gbar μ ((t - a * y) / b)) (Icc 0 M) μ := by
    refine Integrable.integrableOn ?_
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · exact (Gbar_meas.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Gbar_nonneg _)]; exact Gbar_le_one _)
  have hi0 : IntegrableOn (fun _ : ℝ => c0) (Icc 0 M) μ := continuous_const.integrableOn_Icc
  have hi1 : IntegrableOn (fun y : ℝ => c1 * y) (Icc 0 M) μ :=
    (continuous_const.mul continuous_id).integrableOn_Icc
  have hi2 : IntegrableOn (fun y : ℝ => c2 * y ^ 2) (Icc 0 M) μ :=
    (continuous_const.mul (continuous_pow 2)).integrableOn_Icc
  have step1 : ∫ y in Icc 0 M, Gbar μ ((t - a * y) / b) ∂μ ≤
      ∫ y in Icc 0 M, (c0 + c1 * y + c2 * y ^ 2) ∂μ := by
    apply setIntegral_mono_on hfint ((hi0.add hi1).add hi2) measurableSet_Icc
    intro y hy
    exact point_bound h ha hb ht0 htb hy.1 hy.2
  have step2 : ∫ y in Icc 0 M, (c0 + c1 * y + c2 * y ^ 2) ∂μ =
      c0 * μ.real (Icc 0 M) + c1 * ∫ y in Icc 0 M, y ∂μ + c2 * ∫ y in Icc 0 M, y ^ 2 ∂μ := by
    rw [integral_add (f := fun y => c0 + c1 * y) (g := fun y => c2 * y ^ 2) (hi0.add hi1) hi2,
      integral_add (f := fun _ => c0) (g := fun y => c1 * y) hi0 hi1, setIntegral_const,
      integral_const_mul, integral_const_mul, smul_eq_mul, mul_comm (μ.real _)]
  have e0 : μ.real (Icc 0 M) ≤ 1 := measureReal_le_one
  have e1 : ∫ y in Icc 0 M, y ∂μ ≤ ε * log M + (y0 + K / (1 - γ)) :=
    (first_moment_le hM0).trans (h.C1 hta)
  have e2 : ∫ y in Icc 0 M, y ^ 2 ∂μ ≤ 2 * (y0 + ε + K) * M := second_moment_le hM0 h.C2
  rw [step2] at step1
  refine step1.trans ?_
  have := mul_le_mul_of_nonneg_left e0 hc0'
  have := mul_le_mul_of_nonneg_left e1 hc1'
  have := mul_le_mul_of_nonneg_left e2 hc2'
  linarith


/-- `t² T_a ≤ ε b t + a b ε² log t + b² ρhi(t/b) + C` for large `t`. -/
lemma Ta_eventually (h : TailHyp μ ε y0 K γ ρlo ρhi) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C, ∀ᶠ t in atTop,
      t ^ 2 * ∫ y, (Iic (t / (2 * a))).indicator (fun y => Gbar μ ((t - a * y) / b)) y ∂μ ≤
        ε * b * t + a * b * ε ^ 2 * log t + b ^ 2 * ρhi (t / b) + C := by
  set C1 := y0 + K / (1 - γ) with hC1
  set C2 := y0 + ε + K with hC2
  set B := C1 - ε * log (2 * a) with hB
  have hε := h.eps_pos; have hK := h.K_nonneg; have hy1 := h.y0_ge
  refine ⟨ε * a * b * B + 8 * a * b ^ 2 + 2 * ε * a * b * C2, ?_⟩
  have hev := eventually_small (c := K / b ^ γ) (A := ε) (B := B) (by positivity) hε.le h.gam_lt
  filter_upwards [hev, eventually_ge_atTop (2 * b * y0), eventually_ge_atTop (2 * a * y0),
    eventually_gt_atTop 0] with t hsmall htb' hta' ht0
  have htb : y0 ≤ t / (2 * b) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hta : y0 ≤ t / (2 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
  have key := Ta_le h ha hb ht0 htb hta
  have htby : y0 ≤ t / b := htb.trans (div_le_div_of_nonneg_left ht0.le hb (by linarith))
  set ρ := ρhi (t / b) with hρ
  have hρ0 : 0 ≤ ρ := h.hi_nonneg htby
  have hlog : log (t / (2 * a)) = log t - log (2 * a) :=
    Real.log_div ht0.ne' (by positivity)
  set L := ε * log (t / (2 * a)) + C1 with hL
  have hLeq : L = ε * log t + B := by rw [hL, hlog, hB]; ring
  -- ρ L ≤ t
  have hρL : ρ * L ≤ t := by
    by_cases hL0 : 0 ≤ L
    · have hρb : ρ ≤ K / b ^ γ * t ^ γ := by
        have := h.hi_bound (t / b) htby
        rw [Real.div_rpow ht0.le hb.le] at this
        calc ρ ≤ K * (t ^ γ / b ^ γ) := this
          _ = K / b ^ γ * t ^ γ := by ring
      calc ρ * L ≤ K / b ^ γ * t ^ γ * L := mul_le_mul_of_nonneg_right hρb hL0
        _ = K / b ^ γ * t ^ γ * (ε * log t + B) := by rw [hLeq]
        _ ≤ t := hsmall
    · push Not at hL0
      nlinarith
  have hmul := mul_le_mul_of_nonneg_left key (sq_nonneg t)
  have e1 : t ^ 2 * ((ε * b / t + ρ * b ^ 2 / t ^ 2)
      + (ε * a * b / t ^ 2 + 8 * a * b ^ 2 * ρ / t ^ 3) * L
      + (2 * ε * a ^ 2 * b / t ^ 3) * (2 * C2 * (t / (2 * a))))
      = ε * b * t + ρ * b ^ 2 + ε * a * b * L + 8 * a * b ^ 2 * (ρ * L / t)
        + 2 * ε * a * b * C2 := by
    field_simp; ring
  have e2 : ρ * L / t ≤ 1 := (div_le_one ht0).mpr hρL
  rw [e1] at hmul
  rw [hLeq] at hmul e2
  nlinarith [mul_le_mul_of_nonneg_left e2 (by positivity : (0:ℝ) ≤ 8 * a * b ^ 2)]

/-- **Abstract tail bound (replaces inequality (U) of Lemma rmP:wass:UL).** -/
theorem D_upper (h : TailHyp μ ε y0 K γ ρlo ρhi) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ C, ∀ᶠ t in atTop,
      t ^ 2 * ((μ.prod μ).real {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2} - Gbar μ t) ≤
        2 * a * (1 - a) * ε ^ 2 * log t + a ^ 2 * ρhi (t / a) + (1 - a) ^ 2 * ρhi (t / (1 - a))
          - ρlo t + C := by
  set b := 1 - a with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  obtain ⟨Ca, hCa⟩ := Ta_eventually h ha hb0
  obtain ⟨Cb, hCb⟩ := Ta_eventually h hb0 ha
  set C2 := y0 + ε + K with hC2
  refine ⟨Ca + Cb + 4 * a * b * C2 ^ 2, ?_⟩
  have hε := h.eps_pos; have hK := h.K_nonneg; have hy1 := h.y0_ge
  filter_upwards [hCa, hCb, eventually_ge_atTop y0, eventually_gt_atTop 0] with t hA hB' hty ht0
  have hdec := prod_le (μ := μ) (t := t) ha hb0
  -- T3
  have hT3 : t ^ 2 * (Gbar μ (t / (2 * a)) * Gbar μ (t / (2 * b))) ≤ 4 * a * b * C2 ^ 2 := by
    have p1 := h.C2 (t / (2 * a)) (by positivity)
    have p2 := h.C2 (t / (2 * b)) (by positivity)
    have g1 := Gbar_nonneg (μ := μ) (t / (2 * a))
    have g2 := Gbar_nonneg (μ := μ) (t / (2 * b))
    have hprod := mul_le_mul p1 p2 (mul_nonneg (by positivity) g2) (by positivity)
    have : t / (2 * a) * Gbar μ (t / (2 * a)) * (t / (2 * b) * Gbar μ (t / (2 * b)))
        = t ^ 2 * (Gbar μ (t / (2 * a)) * Gbar μ (t / (2 * b))) / (4 * a * b) := by
      field_simp; ring
    rw [this, div_le_iff₀ (by positivity)] at hprod
    nlinarith
  have hlow := h.lower t hty
  have hGt : ε * t + ρlo t ≤ t ^ 2 * Gbar μ t := by
    have := mul_le_mul_of_nonneg_left hlow (sq_nonneg t)
    have e : t ^ 2 * (ε / t + ρlo t / t ^ 2) = ε * t + ρlo t := by field_simp
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdec (sq_nonneg t)
  have hab : a + b = 1 := by rw [hb]; ring
  have e3 : ε * b * t + ε * a * t = ε * t := by
    have : ε * b * t + ε * a * t = ε * t * (a + b) := by ring
    rw [this, hab, mul_one]
  nlinarith

end WassUL
