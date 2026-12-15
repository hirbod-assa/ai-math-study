/-
ASYMPTOTIC EXTENSION (haiku worker, dep:cross:thm). This file contains the unique-crossing proof of
dep_cross_thm (unchanged from dep_cross_thm.lean, same statements) PLUS:
  - DepAsym lemmas: the explicit crossing formula is prob_diff_eq (in the original part);
    limits of delta(eps)/eps -> h(a), m(eps) -> 2a(1-a), the scale sF(rho,c,eps) = rho c eps/(-log eps),
    and core_limit: (R(s(eps))-1)/eps -> (rho-1) H under the expansion hypothesis `hexp`.
  - dep_cross_asym_given: CONDITIONAL on hexp, 1 - p* ~ (h/(2ab)) eps/log(1/eps).
  - dep_cross_rate_false: (1-p*)/eps -> 0 (conditional on hexp).
THE EXPANSION hexp (|R(s)-1+delta-m s(1-s^eps)/eps| <= C s, uniform in small eps, s) IS NOT PROVED HERE.
-/
import Mathlib.Probability.Distributions.Pareto

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

lemma pareto_tail_ge (γ z : ℝ) (hγ : 0 < γ) (hz : 1 ≤ z) :
    paretoMeasure 1 γ (Ioi z) = ENNReal.ofReal (z ^ (-γ)) := by
  have hz0 : 0 < z := by linarith
  have hint : ∫ x in Ioi z, γ * x ^ (-(γ + 1)) = z ^ (-γ) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hz0]
    have h1 : -(γ + 1) + 1 = -γ := by ring
    rw [h1]
    field_simp
  have hcongr : EqOn (fun x => paretoPDFReal 1 γ x) (fun x => γ * x ^ (-(γ + 1))) (Ioi z) := by
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by simp only [mem_Ioi] at hx; linarith
    simp only [paretoPDFReal, hx1, ↓reduceIte, Real.one_rpow, mul_one]
  have hint' : IntegrableOn (fun x => γ * x ^ (-(γ + 1))) (Ioi z) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hz0).const_mul γ
  have hint2 : IntegrableOn (fun x => paretoPDFReal 1 γ x) (Ioi z) :=
    hint'.congr_fun hcongr.symm measurableSet_Ioi
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  have hpdf : (fun x => paretoPDF 1 γ x) = fun x => ENNReal.ofReal (paretoPDFReal 1 γ x) := rfl
  rw [hpdf]
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi z)] fun x => paretoPDFReal 1 γ x := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x _ => ?_)
    exact paretoPDFReal_nonneg zero_le_one hγ.le x
  have hval : ∫ x in Ioi z, paretoPDFReal 1 γ x = z ^ (-γ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint]
  rw [← hval, ← ofReal_integral_eq_lintegral_ofReal hint2 hpos]


noncomputable def paretoTail (γ z : ℝ) : ℝ := if z < 1 then 1 else z ^ (-γ)

lemma paretoTail_nonneg (γ z : ℝ) : 0 ≤ paretoTail γ z := by
  unfold paretoTail
  split_ifs with h
  · exact zero_le_one
  · exact Real.rpow_nonneg (by linarith [not_lt.mp h]) _

lemma paretoTail_le_one (γ z : ℝ) (hγ : 0 < γ) : paretoTail γ z ≤ 1 := by
  unfold paretoTail
  split_ifs with h
  · exact le_rfl
  · have hz : 1 ≤ z := not_lt.mp h
    exact Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)

lemma paretoTail_measurable (γ : ℝ) : Measurable (paretoTail γ) := by
  unfold paretoTail
  exact Measurable.ite measurableSet_Iio measurable_const (measurable_id.pow_const _)

lemma paretoMeasure_Ioi (γ z : ℝ) (hγ : 0 < γ) :
    paretoMeasure 1 γ (Ioi z) = ENNReal.ofReal (paretoTail γ z) := by
  have hprob : IsProbabilityMeasure (paretoMeasure 1 γ) :=
    isProbabilityMeasure_paretoMeasure one_pos hγ
  by_cases hz : 1 ≤ z
  · rw [paretoTail, if_neg (not_lt.mpr hz)]
    exact pareto_tail_ge γ z hγ hz
  · simp only [not_le] at hz
    rw [paretoTail, if_pos hz, ENNReal.ofReal_one]
    have h1 : paretoMeasure 1 γ (Ioi 1) = 1 := by
      rw [pareto_tail_ge γ 1 hγ le_rfl, Real.one_rpow, ENNReal.ofReal_one]
    apply le_antisymm prob_le_one
    calc (1 : ENNReal) = paretoMeasure 1 γ (Ioi 1) := h1.symm
      _ ≤ paretoMeasure 1 γ (Ioi z) := measure_mono (Ioi_subset_Ioi hz.le)

lemma joint_tail (γ a b t : ℝ) (hγ : 0 < γ) (hb : 0 < b) :
    (paretoMeasure 1 γ).prod (paretoMeasure 1 γ) {p : ℝ × ℝ | t < a * p.1 + b * p.2}
      = ENNReal.ofReal (∫ x in Ici (1:ℝ), γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b)) := by
  have : IsProbabilityMeasure (paretoMeasure 1 γ) := isProbabilityMeasure_paretoMeasure one_pos hγ
  have hE : MeasurableSet {p : ℝ × ℝ | t < a * p.1 + b * p.2} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hinner : ∀ x : ℝ, paretoMeasure 1 γ (Prod.mk x ⁻¹' {p : ℝ × ℝ | t < a * p.1 + b * p.2})
      = ENNReal.ofReal (paretoTail γ ((t - a * x) / b)) := by
    intro x
    have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | t < a * p.1 + b * p.2}
        = Ioi ((t - a * x) / b) := by
      ext y
      simp only [mem_preimage, mem_setOf_eq, mem_Ioi]
      rw [div_lt_iff₀ hb]
      constructor <;> intro h <;> linarith
    rw [hset, paretoMeasure_Ioi γ _ hγ]
  rw [Measure.prod_apply hE]
  simp_rw [hinner]
  have hpdfM : Measurable (paretoPDF 1 γ) := (measurable_paretoPDFReal 1 γ).ennreal_ofReal
  have hTm : Measurable (fun x : ℝ => paretoTail γ ((t - a * x) / b)) :=
    (paretoTail_measurable γ).comp (by fun_prop)
  have hgI : IntegrableOn (fun x : ℝ => γ * x ^ (-(γ + 1))) (Ici (1:ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul γ
  have hint : IntegrableOn (fun x : ℝ => γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b))
      (Ici (1:ℝ)) := by
    refine Integrable.mono' hgI ?_ ?_
    · exact ((measurable_const.mul (measurable_id.pow_const _)).mul hTm).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ici (fun x hx => ?_)
      have hx0 : (0:ℝ) ≤ x := by simp only [mem_Ici] at hx; linarith
      have hnn : 0 ≤ γ * x ^ (-(γ + 1)) := mul_nonneg hγ.le (Real.rpow_nonneg hx0 _)
      rw [Real.norm_of_nonneg (mul_nonneg hnn (paretoTail_nonneg _ _))]
      exact mul_le_of_le_one_right hnn (paretoTail_le_one γ _ hγ)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ici (1:ℝ))]
      fun x : ℝ => γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b) := by
    refine ae_restrict_of_forall_mem measurableSet_Ici (fun x hx => ?_)
    have hx0 : (0:ℝ) ≤ x := by simp only [mem_Ici] at hx; linarith
    exact mul_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg hx0 _)) (paretoTail_nonneg _ _)
  unfold paretoMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hpdfM hTm.ennreal_ofReal]
  have hpt : ∀ x : ℝ, (paretoPDF 1 γ x) * ENNReal.ofReal (paretoTail γ ((t - a * x) / b))
      = (Ici (1:ℝ)).indicator
          (fun x => ENNReal.ofReal (γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b))) x := by
    intro x
    by_cases hx : 1 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (1:ℝ) from hx)]
      have hx0 : (0:ℝ) ≤ x := by linarith
      have hnn : 0 ≤ γ * x ^ (-(γ + 1)) := mul_nonneg hγ.le (Real.rpow_nonneg hx0 _)
      simp only [paretoPDF, paretoPDFReal, if_pos hx, Real.one_rpow, mul_one]
      rw [ENNReal.ofReal_mul hnn]
    · rw [indicator_of_notMem (show x ∉ Ici (1:ℝ) from hx)]
      simp only [paretoPDF, paretoPDFReal, if_neg hx, ENNReal.ofReal_zero, zero_mul]
  have hcongr : ∫⁻ x, (paretoPDF 1 γ x) * ENNReal.ofReal (paretoTail γ ((t - a * x) / b)) ∂volume
      = ∫⁻ x, (Ici (1:ℝ)).indicator
          (fun x => ENNReal.ofReal (γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b))) x ∂volume :=
    lintegral_congr hpt
  simp only [Pi.mul_apply]
  rw [hcongr, lintegral_indicator measurableSet_Ici,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg]

lemma pareto_integrand_integrableOn (γ a b t : ℝ) (hγ : 0 < γ) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b)) (Ici (1:ℝ)) := by
  have hTm : Measurable (fun x : ℝ => paretoTail γ ((t - a * x) / b)) :=
    (paretoTail_measurable γ).comp (by fun_prop)
  have hgI : IntegrableOn (fun x : ℝ => γ * x ^ (-(γ + 1))) (Ici (1:ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul γ
  refine Integrable.mono' hgI ?_ ?_
  · exact ((measurable_const.mul (measurable_id.pow_const _)).mul hTm).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ici (fun x hx => ?_)
    have hx0 : (0:ℝ) ≤ x := by simp only [mem_Ici] at hx; linarith
    have hnn : 0 ≤ γ * x ^ (-(γ + 1)) := mul_nonneg hγ.le (Real.rpow_nonneg hx0 _)
    rw [Real.norm_of_nonneg (mul_nonneg hnn (paretoTail_nonneg _ _))]
    exact mul_le_of_le_one_right hnn (paretoTail_le_one γ _ hγ)

lemma joint_real (γ a b t : ℝ) (hγ : 0 < γ) (hb : 0 < b) :
    ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ) {p : ℝ × ℝ | t < a * p.1 + b * p.2}).toReal
      = ∫ x in Ici (1:ℝ), γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b) := by
  rw [joint_tail γ a b t hγ hb, ENNReal.toReal_ofReal]
  refine setIntegral_nonneg measurableSet_Ici (fun x hx => ?_)
  have hx0 : (0:ℝ) ≤ x := by simp only [mem_Ici] at hx; linarith
  exact mul_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg hx0 _)) (paretoTail_nonneg _ _)

lemma rpow_div_neg' (x y γ : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    (x / y) ^ (-γ) = x ^ (-γ) * y ^ γ := by
  rw [Real.div_rpow hx hy.le, Real.rpow_neg hy.le γ, div_inv_eq_mul]

lemma pareto_integral_Ioi (γ z : ℝ) (hγ : 0 < γ) (hz : 0 < z) :
    ∫ x in Ioi z, γ * x ^ (-(γ + 1)) = z ^ (-γ) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hz]
  have h1 : -(γ + 1) + 1 = -γ := by ring
  rw [h1]
  field_simp

lemma split_formula (γ a b t : ℝ) (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (ht : 1 < t) :
    ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ) {p : ℝ × ℝ | t < a * p.1 + b * p.2}).toReal
      = a ^ γ * (t - b) ^ (-γ)
        + b ^ γ * ∫ x in Ioc (1:ℝ) ((t - b) / a), γ * x ^ (-(γ + 1)) * (t - a * x) ^ (-γ) := by
  rw [joint_real γ a b t hγ hb, integral_Ici_eq_integral_Ioi]
  set B := (t - b) / a with hBdef
  have hBge : 1 ≤ B := by rw [hBdef, le_div_iff₀ ha]; linarith
  have hBpos : 0 < B := by linarith
  have hsplit : Ioi (1:ℝ) = Ioc 1 B ∪ Ioi B := (Ioc_union_Ioi_eq_Ioi hBge).symm
  have hdisj : Disjoint (Ioc (1:ℝ) B) (Ioi B) :=
    Set.disjoint_left.2 (fun x hx hx' => absurd hx.2 (not_le.mpr hx'))
  have hint := pareto_integrand_integrableOn γ a b t hγ hb
  have hint1 := hint.mono_set (fun x (hx : x ∈ Ioc (1:ℝ) B) => mem_Ici.mpr hx.1.le)
  have hint2 := hint.mono_set (fun x (hx : B < x) => mem_Ici.mpr (le_trans hBge hx.le))
  have e1 : ∫ x in Ioc (1:ℝ) B, γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b)
      = b ^ γ * ∫ x in Ioc (1:ℝ) B, γ * x ^ (-(γ + 1)) * (t - a * x) ^ (-γ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    have h1 : x * a ≤ t - b := (le_div_iff₀ ha).mp hx.2
    have hz : 1 ≤ (t - a * x) / b := by
      rw [le_div_iff₀ hb]; linarith [mul_comm x a]
    show γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b)
      = b ^ γ * (γ * x ^ (-(γ + 1)) * (t - a * x) ^ (-γ))
    rw [paretoTail, if_neg (not_lt.mpr hz), rpow_div_neg' _ _ _ (by linarith [mul_comm a x]) hb]
    ring
  have e2 : ∫ x in Ioi B, γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b)
      = ∫ x in Ioi B, γ * x ^ (-(γ + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have h1 : t - b < x * a := (div_lt_iff₀ ha).mp hx
    have hz : (t - a * x) / b < 1 := by
      rw [div_lt_iff₀ hb]; linarith [mul_comm x a]
    show γ * x ^ (-(γ + 1)) * paretoTail γ ((t - a * x) / b) = γ * x ^ (-(γ + 1))
    rw [paretoTail, if_pos hz, mul_one]
  have e3 : ∫ x in Ioi B, γ * x ^ (-(γ + 1)) = B ^ (-γ) := pareto_integral_Ioi γ B hγ hBpos
  have hBpow : B ^ (-γ) = (t - b) ^ (-γ) * a ^ γ := rpow_div_neg' (t - b) a γ (by linarith) ha
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2, e1, e2, e3, hBpow]
  ring

lemma subst_point (γ a s v : ℝ) (hs : 0 < s) (hv : 0 < v) (hw : 0 < 1 - a * v) :
    s⁻¹ * (γ * (v / s) ^ (-(γ + 1)) * (1 / s - a * (v / s)) ^ (-γ))
      = s ^ γ * s ^ γ * (γ * v ^ (-(γ + 1)) * (1 - a * v) ^ (-γ)) := by
  have h1 : 1 / s - a * (v / s) = (1 - a * v) / s := by field_simp
  rw [h1, rpow_div_neg' v s (γ + 1) hv.le hs, rpow_div_neg' (1 - a * v) s γ hw.le hs,
    Real.rpow_add hs γ 1, Real.rpow_one]
  field_simp

lemma subst_formula (γ a b s : ℝ) (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hs : 0 < s) (hs1 : s < 1) :
    ∫ x in (1:ℝ)..((1 / s - b) / a), γ * x ^ (-(γ + 1)) * (1 / s - a * x) ^ (-γ)
      = s ^ γ * s ^ γ * ∫ v in s..((1 - b * s) / a), γ * v ^ (-(γ + 1)) * (1 - a * v) ^ (-γ) := by
  have hkey : ∫ x in (1:ℝ)..((1 / s - b) / a), γ * x ^ (-(γ + 1)) * (1 / s - a * x) ^ (-γ)
      = s⁻¹ • ∫ x in s..(s * ((1 / s - b) / a)),
          γ * (x / s) ^ (-(γ + 1)) * (1 / s - a * (x / s)) ^ (-γ) := by
    have := intervalIntegral.integral_comp_mul_left
      (fun v => γ * (v / s) ^ (-(γ + 1)) * (1 / s - a * (v / s)) ^ (-γ)) hs.ne'
      (a := 1) (b := (1 / s - b) / a)
    simp only [mul_div_cancel_left₀ _ hs.ne', mul_one] at this
    exact this
  have hsB : s * ((1 / s - b) / a) = (1 - b * s) / a := by
    field_simp
  have hsc : s ≤ (1 - b * s) / a := by
    rw [le_div_iff₀ ha]; nlinarith
  rw [hsB] at hkey
  have hpt : ∫ x in s..((1 - b * s) / a), s⁻¹ * (γ * (x / s) ^ (-(γ + 1)) * (1 / s - a * (x / s)) ^ (-γ))
      = ∫ x in s..((1 - b * s) / a), s ^ γ * s ^ γ * (γ * x ^ (-(γ + 1)) * (1 - a * x) ^ (-γ)) := by
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [Set.uIcc_of_le hsc] at hv
    obtain ⟨hv1, hv2⟩ := hv
    have hvpos : 0 < v := lt_of_lt_of_le hs hv1
    have hva : v * a ≤ 1 - b * s := (le_div_iff₀ ha).mp hv2
    have hw : 0 < 1 - a * v := by nlinarith [mul_pos hb hs]
    exact subst_point γ a s v hs hvpos hw
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hpt
  rw [hkey, smul_eq_mul]
  exact hpt

lemma closed_form (γ a b s : ℝ) (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hs : 0 < s) (hs1 : s < 1) :
    s ^ (-γ) * ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ) {p : ℝ × ℝ | 1 / s < a * p.1 + b * p.2}).toReal
      = a ^ γ * (1 - b * s) ^ (-γ)
        + b ^ γ * s ^ γ * ∫ v in s..((1 - b * s) / a), γ * v ^ (-(γ + 1)) * (1 - a * v) ^ (-γ) := by
  have ht : (1:ℝ) < 1 / s := by rw [lt_div_iff₀ hs]; linarith
  have hB1 : (1:ℝ) ≤ (1 / s - b) / a := by rw [le_div_iff₀ ha]; linarith
  rw [split_formula γ a b (1 / s) hγ ha hb hab ht, ← intervalIntegral.integral_of_le hB1,
    subst_formula γ a b s hγ ha hb hab hs hs1]
  have hpos : 0 < 1 - b * s := by nlinarith [mul_nonneg (show (0:ℝ) ≤ a by linarith) hs.le]
  have h1 : 1 / s - b = (1 - b * s) / s := by field_simp
  rw [h1, rpow_div_neg' (1 - b * s) s γ hpos.le hs, Real.rpow_neg hs.le γ]
  have hsg : 0 < s ^ γ := Real.rpow_pos_of_pos hs γ
  field_simp

noncomputable def fI (γ a u : ℝ) : ℝ := γ * u ^ (-(γ + 1)) * (1 - a * u) ^ (-γ)

noncomputable def Ifun (γ a s : ℝ) : ℝ := ∫ v in s..((1 - (1 - a) * s) / a), fI γ a v

noncomputable def Fprim (γ a x : ℝ) : ℝ := ∫ u in (1/2 : ℝ)..x, fI γ a u

lemma fI_continuousAt (γ a u : ℝ) (hu : 0 < u) (hau : a * u < 1) :
    ContinuousAt (fI γ a) u := by
  unfold fI
  apply ContinuousAt.mul
  · exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hu.ne'))
  · have hne : (1 - a * u) ≠ 0 := by
      have : 0 < 1 - a * u := by linarith
      exact this.ne'
    exact ContinuousAt.rpow_const (f := fun x => 1 - a * x) (by fun_prop) (Or.inl hne)

lemma uIcc_mem_Ioo {x y lo hi z : ℝ} (hx : x ∈ Ioo lo hi) (hy : y ∈ Ioo lo hi)
    (hz : z ∈ Set.uIcc x y) : z ∈ Ioo lo hi := by
  rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

lemma fI_continuousOn (γ a : ℝ) (ha : 0 < a) : ContinuousOn (fI γ a) (Ioo 0 (1 / a)) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply fI_continuousAt γ a z hz.1
  have := (lt_div_iff₀ ha).mp hz.2
  linarith

lemma fI_intervalIntegrable (γ a x y : ℝ) (ha : 0 < a) (hx : x ∈ Ioo 0 (1 / a))
    (hy : y ∈ Ioo 0 (1 / a)) : IntervalIntegrable (fI γ a) volume x y := by
  apply ContinuousOn.intervalIntegrable
  exact (fI_continuousOn γ a ha).mono (fun z hz => uIcc_mem_Ioo hx hy hz)

lemma Fprim_hasDerivAt (γ a x : ℝ) (ha : 0 < a) (ha1 : a < 1) (hx : x ∈ Ioo 0 (1 / a)) :
    HasDerivAt (Fprim γ a) (fI γ a x) x := by
  have h1 : (1 / 2 : ℝ) ∈ Ioo 0 (1 / a) := by
    have : 1 < 1 / a := by rw [lt_div_iff₀ ha]; linarith
    constructor <;> linarith
  unfold Fprim
  exact intervalIntegral.integral_hasDerivAt_right
    (fI_intervalIntegrable γ a _ _ ha h1 hx)
    ((fI_continuousOn γ a ha).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (fI_continuousAt γ a x hx.1 (by have := (lt_div_iff₀ ha).mp hx.2; linarith))

lemma cfun_mem (a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs2 : s < 1 / (1 - a)) :
    (1 - (1 - a) * s) / a ∈ Ioo 0 (1 / a) := by
  have hb : 0 < 1 - a := by linarith
  have hbs : (1 - a) * s < 1 := by
    have := (lt_div_iff₀ hb).mp hs2
    linarith [mul_comm s (1 - a)]
  have hbs0 : 0 < (1 - a) * s := mul_pos hb hs
  constructor
  · apply div_pos _ ha; linarith
  · apply div_lt_div_of_pos_right _ ha; linarith

lemma Ifun_eq_Fprim (γ a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s < 1 / a)
    (hs2 : s < 1 / (1 - a)) :
    Ifun γ a s = Fprim γ a ((1 - (1 - a) * s) / a) - Fprim γ a s := by
  have hc : (1 - (1 - a) * s) / a ∈ Ioo 0 (1 / a) := cfun_mem a s ha ha1 hs hs2
  have hsI : s ∈ Ioo 0 (1 / a) := ⟨hs, hs1⟩
  have h1 : (1 / 2 : ℝ) ∈ Ioo 0 (1 / a) := by
    have : 1 < 1 / a := by rw [lt_div_iff₀ ha]; linarith
    constructor <;> linarith
  have key := intervalIntegral.integral_interval_sub_left
    (fI_intervalIntegrable γ a (1 / 2) _ ha h1 hc) (fI_intervalIntegrable γ a (1 / 2) s ha h1 hsI)
  unfold Ifun Fprim
  linarith

noncomputable def Rfun (γ a s : ℝ) : ℝ :=
  a ^ γ * (1 - (1 - a) * s) ^ (-γ) + (1 - a) ^ γ * (s ^ γ * Ifun γ a s)

noncomputable def Jfun (γ a s : ℝ) : ℝ := Ifun γ a s - (s * (1 - a * s)) ^ (-γ)

lemma rpow_neg_succ' (x γ : ℝ) (hx : 0 < x) : x ^ (-(γ + 1)) = (x ^ γ * x)⁻¹ := by
  rw [show -(γ + 1) = -γ - 1 by ring, Real.rpow_sub_one hx.ne', Real.rpow_neg hx.le]
  field_simp

lemma div_rpow_neg_succ' (x a γ : ℝ) (hx : 0 < x) (ha : 0 < a) :
    (x / a) ^ (-(γ + 1)) = (x ^ γ * x)⁻¹ * (a ^ γ * a) := by
  rw [rpow_div_neg' x a (γ + 1) hx.le ha, rpow_neg_succ' x γ hx, Real.rpow_add ha γ 1,
    Real.rpow_one]

lemma E1_identity (γ a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    a ^ γ * ((-γ) * (1 - (1 - a) * s) ^ (-γ - 1) * (-(1 - a)))
      + (1 - a) ^ γ * s ^ γ * (fI γ a ((1 - (1 - a) * s) / a) * (-((1 - a) * 1) / a)) = 0 := by
  have hw : 0 < 1 - (1 - a) * s := by nlinarith
  have hc : 1 - a * ((1 - (1 - a) * s) / a) = (1 - a) * s := by field_simp; ring
  have hb : 0 < 1 - a := by linarith
  unfold fI
  rw [hc, div_rpow_neg_succ' _ _ _ hw ha, Real.rpow_sub_one hw.ne', Real.rpow_neg hw.le,
    Real.mul_rpow hb.le hs.le, Real.rpow_neg hb.le, Real.rpow_neg hs.le]
  have h1 : 0 < (1 - a) ^ γ := Real.rpow_pos_of_pos hb γ
  have h2 : 0 < s ^ γ := Real.rpow_pos_of_pos hs γ
  have h3 : 0 < (1 - (1 - a) * s) ^ γ := Real.rpow_pos_of_pos hw γ
  have h4 : 0 < a ^ γ := Real.rpow_pos_of_pos ha γ
  field_simp
  ring

lemma E2_identity (γ a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    (1 - a) ^ γ * s ^ γ * (-(γ * s ^ (-(γ + 1)) * (1 - a * s) ^ (-γ)))
      = -(γ * (1 - a) ^ γ * s ^ (γ - 1) * (s * (1 - a * s)) ^ (-γ)) := by
  have hb : 0 < 1 - a := by linarith
  have hq : 0 < 1 - a * s := by nlinarith
  rw [rpow_neg_succ' s γ hs, Real.rpow_neg hq.le γ, Real.rpow_sub_one hs.ne',
    Real.rpow_neg (mul_nonneg hs.le hq.le), Real.mul_rpow hs.le hq.le]
  have h2 : 0 < s ^ γ := Real.rpow_pos_of_pos hs γ
  have h3 : 0 < (1 - a * s) ^ γ := Real.rpow_pos_of_pos hq γ
  field_simp

lemma Rfun_hasDerivAt (γ a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    HasDerivAt (Rfun γ a) (γ * (1 - a) ^ γ * s ^ (γ - 1) * Jfun γ a s) s := by
  have hw : 0 < 1 - (1 - a) * s := by nlinarith
  have hb : 0 < 1 - a := by linarith
  have hA : s < 1 / a := by rw [lt_div_iff₀ ha]; nlinarith
  have hB : s < 1 / (1 - a) := by rw [lt_div_iff₀ hb]; nlinarith
  have hsI : s ∈ Ioo 0 (1 / a) := ⟨hs, hA⟩
  have hlin : HasDerivAt (fun y => (1 - (1 - a) * y) / a) (-((1 - a) * 1) / a) s := by
    exact (((hasDerivAt_id' s).const_mul (1 - a)).const_sub 1).div_const a
  have hFc := HasDerivAt.comp s (Fprim_hasDerivAt γ a _ ha ha1 (cfun_mem a s ha ha1 hs hB)) hlin
  have hFs := Fprim_hasDerivAt γ a s ha ha1 hsI
  have hI : HasDerivAt (Ifun γ a)
      (fI γ a ((1 - (1 - a) * s) / a) * (-((1 - a) * 1) / a) - fI γ a s) s := by
    refine (hFc.sub hFs).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs (lt_min hA hB)] with y hy
    exact Ifun_eq_Fprim γ a y ha ha1 hy.1 (lt_of_lt_of_le hy.2 (min_le_left _ _))
      (lt_of_lt_of_le hy.2 (min_le_right _ _))
  have hpow1 : HasDerivAt (fun y => (1 - (1 - a) * y) ^ (-γ))
      ((-γ) * (1 - (1 - a) * s) ^ (-γ - 1) * (-((1 - a) * 1))) s := by
    have h := ((((hasDerivAt_id' s).const_mul (1 - a)).const_sub 1).rpow_const
      (p := -γ) (Or.inl hw.ne'))
    exact h.congr_deriv (by ring)
  have hpow2 : HasDerivAt (fun y => y ^ γ) (γ * s ^ (γ - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have hfun := (hpow1.const_mul (a ^ γ)).add ((hpow2.mul hI).const_mul ((1 - a) ^ γ))
  have hE1 := E1_identity γ a s ha ha1 hs hs1
  have hE2 := E2_identity γ a s ha ha1 hs hs1
  show HasDerivAt (fun y => a ^ γ * (1 - (1 - a) * y) ^ (-γ)
    + (1 - a) ^ γ * (y ^ γ * Ifun γ a y)) _ s
  refine HasDerivAt.congr_deriv hfun ?_
  unfold Jfun
  have E2' : (1 - a) ^ γ * s ^ γ * (-fI γ a s)
      = -(γ * (1 - a) ^ γ * s ^ (γ - 1) * (s * (1 - a * s)) ^ (-γ)) := by
    unfold fI; exact E2_identity γ a s ha ha1 hs hs1
  linear_combination hE1 + E2'

lemma fI_pos (γ a u : ℝ) (hγ : 0 < γ) (ha : 0 < a) (hu : u ∈ Ioo 0 (1 / a)) :
    0 < fI γ a u := by
  have hau : 0 < 1 - a * u := by
    have := (lt_div_iff₀ ha).mp hu.2
    linarith [mul_comm u a]
  unfold fI
  exact mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hu.1 _)) (Real.rpow_pos_of_pos hau _)

lemma Jfun_hasDerivAt (γ a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    HasDerivAt (Jfun γ a)
      (fI γ a ((1 - (1 - a) * s) / a) * (-((1 - a) * 1) / a) - fI γ a s
        + γ * (s * (1 - a * s)) ^ (-(γ + 1)) * (1 - 2 * a * s)) s := by
  have hb : 0 < 1 - a := by linarith
  have hw : 0 < 1 - (1 - a) * s := by nlinarith
  have hA : s < 1 / a := by rw [lt_div_iff₀ ha]; nlinarith
  have hB : s < 1 / (1 - a) := by rw [lt_div_iff₀ hb]; nlinarith
  have hsI : s ∈ Ioo 0 (1 / a) := ⟨hs, hA⟩
  have hlin : HasDerivAt (fun y => (1 - (1 - a) * y) / a) (-((1 - a) * 1) / a) s := by
    exact (((hasDerivAt_id' s).const_mul (1 - a)).const_sub 1).div_const a
  have hFc := HasDerivAt.comp s (Fprim_hasDerivAt γ a _ ha ha1 (cfun_mem a s ha ha1 hs hB)) hlin
  have hFs := Fprim_hasDerivAt γ a s ha ha1 hsI
  have hI : HasDerivAt (Ifun γ a)
      (fI γ a ((1 - (1 - a) * s) / a) * (-((1 - a) * 1) / a) - fI γ a s) s := by
    refine (hFc.sub hFs).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs (lt_min hA hB)] with y hy
    exact Ifun_eq_Fprim γ a y ha ha1 hy.1 (lt_of_lt_of_le hy.2 (min_le_left _ _))
      (lt_of_lt_of_le hy.2 (min_le_right _ _))
  have hq1 : HasDerivAt (fun y => y * (1 - a * y)) (1 * (1 - a * s) + s * (-(a * 1))) s :=
    (hasDerivAt_id' s).mul (((hasDerivAt_id' s).const_mul a).const_sub 1)
  have hq0 : s * (1 - a * s) ≠ 0 := by
    have : 0 < 1 - a * s := by nlinarith
    exact (mul_pos hs this).ne'
  have hq2 := hq1.rpow_const (p := -γ) (Or.inl hq0)
  rw [show -γ - 1 = -(γ + 1) by ring] at hq2
  have hJ := hI.sub hq2
  show HasDerivAt (fun y => Ifun γ a y - (y * (1 - a * y)) ^ (-γ)) _ s
  refine hJ.congr_deriv ?_
  ring

lemma Jfun_deriv_neg (γ a s : ℝ) (hγ : 0 < γ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s)
    (hs1 : s < 1) :
    fI γ a ((1 - (1 - a) * s) / a) * (-((1 - a) * 1) / a) - fI γ a s
      + γ * (s * (1 - a * s)) ^ (-(γ + 1)) * (1 - 2 * a * s) < 0 := by
  have hb : 0 < 1 - a := by linarith
  have hq : 0 < 1 - a * s := by nlinarith
  have hfc : 0 < fI γ a ((1 - (1 - a) * s) / a) :=
    fI_pos γ a _ hγ ha (cfun_mem a s ha ha1 hs (by rw [lt_div_iff₀ hb]; nlinarith))
  have h1 : fI γ a ((1 - (1 - a) * s) / a) * (-((1 - a) * 1) / a) < 0 :=
    mul_neg_of_pos_of_neg hfc (div_neg_of_neg_of_pos (by linarith) ha)
  have E3 : -fI γ a s + γ * (s * (1 - a * s)) ^ (-(γ + 1)) * (1 - 2 * a * s)
      = -(γ * a * s ^ (-γ) * (1 - a * s) ^ (-γ - 1)) := by
    have hs0 : 0 < s := hs
    have hsq : 0 < s * (1 - a * s) := mul_pos hs hq
    unfold fI
    rw [rpow_neg_succ' (s * (1 - a * s)) γ hsq, Real.mul_rpow hs.le hq.le,
      rpow_neg_succ' s γ hs, Real.rpow_neg hq.le γ, Real.rpow_sub_one hq.ne' (-γ),
      Real.rpow_neg hq.le γ, Real.rpow_neg hs.le γ]
    have h2 : 0 < s ^ γ := Real.rpow_pos_of_pos hs γ
    have h3 : 0 < (1 - a * s) ^ γ := Real.rpow_pos_of_pos hq γ
    have h4 : (1 - a * s) ≠ 0 := hq.ne'
    have h5 : (1 - s * a) ≠ 0 := by rw [mul_comm]; exact hq.ne'
    have h6 : (1 - s * a) ^ γ ≠ 0 := by rw [mul_comm]; exact h3.ne'
    have h7 : (1 - a * s) ^ γ ≠ 0 := h3.ne'
    have h8 : s ^ γ ≠ 0 := h2.ne'
    have h9 : s ≠ 0 := hs.ne'
    field_simp
    ring
  have h2 : 0 < γ * a * s ^ (-γ) * (1 - a * s) ^ (-γ - 1) := by
    apply mul_pos (mul_pos (mul_pos hγ ha) (Real.rpow_pos_of_pos hs _))
    exact Real.rpow_pos_of_pos hq _
  linarith [E3]

lemma Ifun_one (γ a : ℝ) (ha : 0 < a) (ha1 : a < 1) : Ifun γ a 1 = 0 := by
  unfold Ifun
  rw [show (1 - (1 - a) * 1) / a = 1 by rw [show 1 - (1 - a) * 1 = a by ring, div_self ha.ne'],
    intervalIntegral.integral_same]

lemma Rfun_one (γ a : ℝ) (ha : 0 < a) (ha1 : a < 1) : Rfun γ a 1 = 1 := by
  have h1 : a ^ γ * a ^ (-γ) = 1 := by
    rw [Real.rpow_neg ha.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ha γ).ne']
  unfold Rfun
  rw [Ifun_one γ a ha ha1, show 1 - (1 - a) * 1 = a by ring]
  simp only [mul_zero, add_zero]
  exact h1

lemma Jfun_one_neg (γ a : ℝ) (ha : 0 < a) (ha1 : a < 1) : Jfun γ a 1 < 0 := by
  have hb : 0 < 1 - a := by linarith
  unfold Jfun
  rw [Ifun_one γ a ha ha1, one_mul]
  have : 0 < (1 - a * 1) ^ (-γ) := Real.rpow_pos_of_pos (by linarith) _
  linarith

lemma cross_exists (γ a : ℝ) (hγ : 0 < γ) (ha : 0 < a) (ha1 : a < 1)
    (hbound : ∃ s, 0 < s ∧ s < 1 ∧ Rfun γ a s < 1) :
    ∃ c, 0 < c ∧ c < 1 ∧ Rfun γ a c = 1 ∧
      (∀ s, 0 < s → s < c → Rfun γ a s < 1) ∧ (∀ s, c < s → s < 1 → 1 < Rfun γ a s) := by
  have hb : 0 < 1 - a := by linarith
  have hRd : ∀ s ∈ Ioc (0:ℝ) 1, HasDerivAt (Rfun γ a)
      (γ * (1 - a) ^ γ * s ^ (γ - 1) * Jfun γ a s) s :=
    fun s hs => Rfun_hasDerivAt γ a s ha ha1 hs.1 hs.2
  have hRc : ContinuousOn (Rfun γ a) (Ioc 0 1) :=
    fun s hs => (hRd s hs).continuousAt.continuousWithinAt
  have hJd : ∀ s ∈ Ioc (0:ℝ) 1, HasDerivAt (Jfun γ a)
      (fI γ a ((1 - (1 - a) * s) / a) * (-((1 - a) * 1) / a) - fI γ a s
        + γ * (s * (1 - a * s)) ^ (-(γ + 1)) * (1 - 2 * a * s)) s :=
    fun s hs => Jfun_hasDerivAt γ a s ha ha1 hs.1 hs.2
  have hJc : ContinuousOn (Jfun γ a) (Ioc 0 1) :=
    fun s hs => (hJd s hs).continuousAt.continuousWithinAt
  have hJanti : StrictAntiOn (Jfun γ a) (Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hJc
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hJd x ⟨hx.1, hx.2.le⟩).deriv]
    exact Jfun_deriv_neg γ a x hγ ha ha1 hx.1 hx.2
  have hJ1 : Jfun γ a 1 < 0 := Jfun_one_neg γ a ha ha1
  obtain ⟨s0, hs0, hs01, hRs0⟩ := hbound
  have hpos : ∃ s1, s1 ∈ Ioc (0:ℝ) 1 ∧ 0 < Jfun γ a s1 := by
    by_contra hcon
    push_neg at hcon
    have hanti : AntitoneOn (Rfun γ a) (Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hRc
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hRd x ⟨hx.1, hx.2.le⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hRd x ⟨hx.1, hx.2.le⟩).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg hb.le _))
            (Real.rpow_nonneg hx.1.le _))
          (hcon x ⟨hx.1, hx.2.le⟩)
    have h1 : Rfun γ a 1 ≤ Rfun γ a s0 :=
      hanti ⟨hs0, hs01.le⟩ ⟨one_pos, le_rfl⟩ hs01.le
    rw [Rfun_one γ a ha ha1] at h1
    linarith
  obtain ⟨s1, ⟨hs1a, hs1b⟩, hJs1⟩ := hpos
  obtain ⟨m, hm, hJm⟩ : ∃ m ∈ Icc s1 1, Jfun γ a m = 0 := by
    have hcont : ContinuousOn (Jfun γ a) (Icc s1 1) :=
      hJc.mono (fun x hx => ⟨lt_of_lt_of_le hs1a hx.1, hx.2⟩)
    exact intermediate_value_Icc' hs1b hcont ⟨hJ1.le, hJs1.le⟩
  have hmpos : 0 < m := lt_of_lt_of_le hs1a hm.1
  have hmlt : m < 1 := by
    rcases eq_or_lt_of_le hm.2 with h | h
    · rw [h] at hJm; linarith [hJ1]
    · exact h
  have hJpos : ∀ x ∈ Ioo 0 m, 0 < Jfun γ a x := by
    intro x hx
    have := hJanti ⟨hx.1, hx.2.le.trans hmlt.le⟩ ⟨hmpos, hmlt.le⟩ hx.2
    linarith
  have hJneg : ∀ x ∈ Ioo m 1, Jfun γ a x < 0 := by
    intro x hx
    have := hJanti ⟨hmpos, hmlt.le⟩ ⟨lt_trans hmpos hx.1, hx.2.le⟩ hx.1
    linarith
  have hmono : StrictMonoOn (Rfun γ a) (Ioc 0 m) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 m)
      (hRc.mono (Ioc_subset_Ioc_right hmlt.le))
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hRd x ⟨hx.1, by linarith [hx.2]⟩).deriv]
    exact mul_pos (mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hb _))
      (Real.rpow_pos_of_pos hx.1 _)) (hJpos x ⟨hx.1, hx.2⟩)
  have hanti' : StrictAntiOn (Rfun γ a) (Icc m 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc m 1)
      (hRc.mono (fun x hx => ⟨lt_of_lt_of_le hmpos hx.1, hx.2⟩))
    intro x hx
    rw [interior_Icc] at hx
    rw [(hRd x ⟨lt_trans hmpos hx.1, hx.2.le⟩).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hb _))
      (Real.rpow_pos_of_pos (lt_trans hmpos hx.1) _)) (hJneg x hx)
  have hRm1 : 1 < Rfun γ a m := by
    have := hanti' ⟨le_rfl, hmlt.le⟩ ⟨hmlt.le, le_rfl⟩ hmlt
    rw [Rfun_one γ a ha ha1] at this
    exact this
  have hs0m : s0 < m := by
    by_contra h
    push_neg at h
    have := hanti' ⟨h, hs01.le⟩ ⟨hmlt.le, le_rfl⟩ hs01
    rw [Rfun_one γ a ha ha1] at this
    linarith
  obtain ⟨c, hc, hRc1⟩ : ∃ c ∈ Icc s0 m, Rfun γ a c = 1 := by
    have hcont : ContinuousOn (Rfun γ a) (Icc s0 m) :=
      hRc.mono (fun x hx => ⟨lt_of_lt_of_le hs0 hx.1, le_trans hx.2 hmlt.le⟩)
    exact intermediate_value_Icc hs0m.le hcont ⟨hRs0.le, hRm1.le⟩
  have hc0 : s0 < c := lt_of_le_of_ne hc.1 (fun h => by rw [← h] at hRc1; linarith)
  have hcm : c < m := lt_of_le_of_ne hc.2 (fun h => by rw [h] at hRc1; linarith)
  have hcpos : 0 < c := lt_trans hs0 hc0
  refine ⟨c, hcpos, lt_trans hcm hmlt, hRc1, ?_, ?_⟩
  · intro s hs0' hsc
    have := hmono (⟨hs0', lt_trans hsc hcm |>.le⟩ : s ∈ Ioc 0 m) ⟨hcpos, hcm.le⟩ hsc
    rw [hRc1] at this
    exact this
  · intro s hcs hs1
    by_cases hsm : s ≤ m
    · have := hmono ⟨hcpos, hcm.le⟩ (⟨lt_trans hcpos hcs, hsm⟩ : s ∈ Ioc 0 m) hcs
      rw [hRc1] at this
      exact this
    · push_neg at hsm
      have := hanti' ⟨hsm.le, hs1.le⟩ ⟨hmlt.le, le_rfl⟩ hs1
      rw [Rfun_one γ a ha ha1] at this
      exact this

lemma prob_diff_eq (γ a t : ℝ) (hγ : 0 < γ) (ha : 0 < a) (ha1 : a < 1) (ht : 1 < t) :
    ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}
      - (paretoMeasure 1 γ).real (Ioi t) = (1 / t) ^ γ * (Rfun γ a (1 / t) - 1) := by
  have hb : 0 < 1 - a := by linarith
  have ht0 : 0 < t := by linarith
  have hs : 0 < 1 / t := one_div_pos.mpr ht0
  have hs1 : 1 / t < 1 := by rw [div_lt_one ht0]; exact ht
  have hclosed := closed_form γ a (1 - a) (1 / t) hγ ha hb (by ring) hs hs1
  rw [one_div_one_div] at hclosed
  have hR : Rfun γ a (1 / t)
      = (1 / t) ^ (-γ) * ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)
          {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}).toReal := by
    rw [hclosed]
    unfold Rfun Ifun fI
    ring
  have hμ : (paretoMeasure 1 γ).real (Ioi t) = (1 / t) ^ γ := by
    rw [measureReal_def, paretoMeasure_Ioi γ t hγ]
    unfold paretoTail
    rw [if_neg (not_lt.mpr ht.le), ENNReal.toReal_ofReal (Real.rpow_nonneg ht0.le _),
      Real.rpow_neg ht0.le, one_div, Real.inv_rpow ht0.le]
  have hpow : (1 / t) ^ γ * (1 / t) ^ (-γ) = 1 := by
    rw [Real.rpow_neg hs.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs γ).ne']
  rw [measureReal_def, hμ, hR]
  linear_combination (-(((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)
          {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}).toReal)) * hpow

theorem dep_cross_given (γ a : ℝ) (hγ : 1 < γ) (ha : 0 < a) (ha1 : a < 1)
    (hbound : ∃ s, 0 < s ∧ s < 1 ∧ Rfun γ a s < 1) :
    ∃! T : ℝ, 1 < T ∧
      (∀ t : ℝ, 1 < t → t < T →
        (paretoMeasure 1 γ).real (Ioi t)
          < ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real
              {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}) ∧
      (∀ t : ℝ, T < t →
        ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real
              {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}
          < (paretoMeasure 1 γ).real (Ioi t)) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨c, hc0, hc1, _, hlow, hhigh⟩ := cross_exists γ a hγ0 ha ha1 hbound
  have hpos : ∀ t : ℝ, 1 < t →
      (0 < ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real
              {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}
        - (paretoMeasure 1 γ).real (Ioi t) ↔ 1 < Rfun γ a (1 / t)) := by
    intro t ht
    rw [prob_diff_eq γ a t hγ0 ha ha1 ht]
    have hp : 0 < (1 / t) ^ γ := Real.rpow_pos_of_pos (one_div_pos.mpr (by linarith)) _
    constructor
    · intro h
      have := (pos_iff_pos_of_mul_pos h).mp hp
      linarith
    · intro h
      exact mul_pos hp (by linarith)
  have hneg : ∀ t : ℝ, 1 < t →
      (((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real
              {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}
        - (paretoMeasure 1 γ).real (Ioi t) < 0 ↔ Rfun γ a (1 / t) < 1) := by
    intro t ht
    rw [prob_diff_eq γ a t hγ0 ha ha1 ht]
    have hp : 0 < (1 / t) ^ γ := Real.rpow_pos_of_pos (one_div_pos.mpr (by linarith)) _
    constructor
    · intro h
      have h' : Rfun γ a (1 / t) - 1 < 0 := by
        by_contra hc
        push_neg at hc
        have := mul_nonneg hp.le hc
        linarith
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hp (by linarith)
  have hc_inv : 1 < 1 / c := (one_lt_one_div hc0 hc1)
  have good_lo : ∀ t : ℝ, 1 < t → t < 1 / c →
      (paretoMeasure 1 γ).real (Ioi t)
        < ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real
            {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2} := by
    intro t ht1 ht2
    have hs_lo : c < 1 / t := (lt_one_div hc0 (by linarith)).mpr ht2
    have hR1 := hhigh (1 / t) hs_lo (by rw [div_lt_one (by linarith)]; exact ht1)
    have := (hpos t ht1).mpr hR1
    linarith
  have good_hi : ∀ t : ℝ, 1 / c < t →
      ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real
            {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}
        < (paretoMeasure 1 γ).real (Ioi t) := by
    intro t ht
    have ht1 : 1 < t := lt_trans hc_inv ht
    have hs_hi : 1 / t < c := (one_div_lt (by linarith) hc0).mpr ht
    have hR1 := hlow (1 / t) (one_div_pos.mpr (by linarith)) hs_hi
    have := (hneg t ht1).mpr hR1
    linarith
  refine ⟨1 / c, ⟨hc_inv, good_lo, good_hi⟩, ?_⟩
  rintro T' ⟨hT1, hT_lo, hT_hi⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := good_lo ((T' + 1 / c) / 2) (by linarith) (by linarith)
    have h2 := hT_hi ((T' + 1 / c) / 2) (by linarith)
    linarith
  · have h1 := good_hi ((1 / c + T') / 2) (by linarith)
    have h2 := hT_lo ((1 / c + T') / 2) (by linarith) (by linarith)
    linarith

lemma integrableOn_pareto_Ioi (γ s : ℝ) (hγ : 0 < γ) (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => γ * u ^ (-(γ + 1))) (Ioi s) :=
  (integrableOn_Ioi_rpow_of_lt (show -(γ + 1) < -1 by linarith) hs).const_mul γ

lemma pieceA (γ a s δ : ℝ) (hγ : 0 < γ) (ha : 0 < a) (hs : 0 < s) (hsδ : s ≤ δ)
    (hδ0 : 0 < δ) (hδ1 : a * δ < 1) :
    ∫ u in s..δ, fI γ a u ≤ (1 - a * δ) ^ (-γ) * s ^ (-γ) := by
  have hδA : δ ∈ Ioo 0 (1 / a) := ⟨hδ0, by rw [lt_div_iff₀ ha]; linarith [mul_comm δ a]⟩
  have hsA : s ∈ Ioo 0 (1 / a) := ⟨hs, lt_of_le_of_lt hsδ hδA.2⟩
  have hK : 0 < 1 - a * δ := by linarith
  have hgint : IntervalIntegrable (fun u : ℝ => (1 - a * δ) ^ (-γ) * (γ * u ^ (-(γ + 1))))
      volume s δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsδ]
    have hI2 : IntegrableOn (fun u : ℝ => (1 - a * δ) ^ (-γ) * (γ * u ^ (-(γ + 1)))) (Ioi s) :=
      (integrableOn_pareto_Ioi γ s hγ hs).const_mul _
    exact hI2.mono_set Ioc_subset_Ioi_self
  have hpt : ∀ u ∈ Icc s δ, fI γ a u ≤ (1 - a * δ) ^ (-γ) * (γ * u ^ (-(γ + 1))) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hs hu.1
    have hau : a * δ ≤ a * δ := le_rfl
    have hle : (1 - a * δ) ≤ (1 - a * u) := by nlinarith [hu.2]
    have hpow : (1 - a * u) ^ (-γ) ≤ (1 - a * δ) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hK hle (by linarith)
    unfold fI
    have hg : 0 ≤ γ * u ^ (-(γ + 1)) := mul_nonneg hγ.le (Real.rpow_nonneg hu0.le _)
    have hq : 0 ≤ (1 - a * u) ^ (-γ) := Real.rpow_nonneg (by nlinarith [hu.2]) _
    nlinarith [mul_le_mul_of_nonneg_left hpow hg]
  have hbound : ∫ u in s..δ, γ * u ^ (-(γ + 1)) ≤ s ^ (-γ) := by
    rw [intervalIntegral.integral_of_le hsδ]
    have hIoi : ∫ u in Ioi s, γ * u ^ (-(γ + 1)) = s ^ (-γ) := pareto_integral_Ioi γ s hγ hs
    rw [← hIoi]
    apply setIntegral_mono_set
    · exact integrableOn_pareto_Ioi γ s hγ hs
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
      exact mul_nonneg hγ.le (Real.rpow_nonneg (le_of_lt (lt_trans hs hu)) _)
    · exact Ioc_subset_Ioi_self.eventuallyLE
  calc ∫ u in s..δ, fI γ a u
      ≤ ∫ u in s..δ, (1 - a * δ) ^ (-γ) * (γ * u ^ (-(γ + 1))) :=
        intervalIntegral.integral_mono_on hsδ (fI_intervalIntegrable γ a s δ ha hsA hδA)
          hgint hpt
    _ = (1 - a * δ) ^ (-γ) * ∫ u in s..δ, γ * u ^ (-(γ + 1)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (1 - a * δ) ^ (-γ) * s ^ (-γ) := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hK.le _)

lemma pieceB (γ a s δ : ℝ) (hγ : 1 < γ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s < 1)
    (hδ0 : 0 < δ) (hδc : δ ≤ (1 - (1 - a) * s) / a) :
    ∫ u in δ..((1 - (1 - a) * s) / a), fI γ a u
      ≤ γ * δ ^ (-(γ + 1)) * (((1 - a) * s) ^ (1 - γ) / (a * (γ - 1))) := by
  have hb : 0 < 1 - a := by linarith
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hcA : (1 - (1 - a) * s) / a ∈ Ioo 0 (1 / a) :=
    cfun_mem a s ha ha1 hs (by rw [lt_div_iff₀ hb]; nlinarith)
  set c := (1 - (1 - a) * s) / a with hc_def
  have hac : a * c = 1 - (1 - a) * s := by rw [hc_def]; field_simp
  have hδA : δ ∈ Ioo 0 (1 / a) := ⟨hδ0, lt_of_le_of_lt hδc hcA.2⟩
  have hδc' : δ ≤ c := hδc
  have hc_lt : ∀ x ∈ uIcc δ c, 0 < 1 - a * x := by
    intro x hx
    rw [Set.uIcc_of_le hδc'] at hx
    have : a * x ≤ a * c := mul_le_mul_of_nonneg_left hx.2 ha.le
    have hbs : 0 < (1 - a) * s := mul_pos hb hs
    linarith
  have hpt : ∀ u ∈ Icc δ c, fI γ a u ≤ γ * δ ^ (-(γ + 1)) * (1 - a * u) ^ (-γ) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hδ0 hu.1
    have hpow : u ^ (-(γ + 1)) ≤ δ ^ (-(γ + 1)) :=
      Real.rpow_le_rpow_of_nonpos hδ0 hu.1 (by linarith)
    have hq : 0 ≤ (1 - a * u) ^ (-γ) := Real.rpow_nonneg (hc_lt u (by
      rw [Set.uIcc_of_le hδc']; exact hu)).le _
    unfold fI
    have hg : 0 ≤ γ := hγ0.le
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hg) hq]
  have hcont : ContinuousOn (fun x => (1 - a * x) ^ (-γ)) (uIcc δ c) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hne : (1 - a * x) ≠ 0 := (hc_lt x hx).ne'
    exact ContinuousAt.rpow_const (f := fun x => 1 - a * x) (by fun_prop) (Or.inl hne)
  have hint : IntervalIntegrable (fun x => (1 - a * x) ^ (-γ)) volume δ c :=
    hcont.intervalIntegrable
  have hderiv : ∀ x ∈ uIcc δ c, HasDerivAt (fun y => (1 - a * y) ^ (1 - γ) / (a * (γ - 1)))
      ((1 - a * x) ^ (-γ)) x := by
    intro x hx
    have hne : (1 - a * x) ≠ 0 := (hc_lt x hx).ne'
    have h1 : HasDerivAt (fun y => 1 - a * y) (-(a * 1)) x :=
      ((hasDerivAt_id' x).const_mul a).const_sub 1
    have h2 := h1.rpow_const (p := 1 - γ) (Or.inl hne)
    have h3 := h2.div_const (a * (γ - 1))
    refine h3.congr_deriv ?_
    rw [show 1 - γ - 1 = -γ by ring]
    field_simp
    ring
  have hFTC : ∫ x in δ..c, (1 - a * x) ^ (-γ)
      = (1 - a * c) ^ (1 - γ) / (a * (γ - 1)) - (1 - a * δ) ^ (1 - γ) / (a * (γ - 1)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hGδ : 0 ≤ (1 - a * δ) ^ (1 - γ) / (a * (γ - 1)) := by
    have hδpos : 0 < 1 - a * δ := hc_lt δ (by rw [Set.uIcc_of_le hδc']; exact ⟨le_rfl, hδc'⟩)
    have hden : 0 < a * (γ - 1) := mul_pos ha (by linarith)
    exact div_nonneg (Real.rpow_nonneg hδpos.le _) hden.le
  have hmain : ∫ u in δ..c, fI γ a u
      ≤ γ * δ ^ (-(γ + 1)) * ∫ x in δ..c, (1 - a * x) ^ (-γ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hδc' (fI_intervalIntegrable γ a δ c ha hδA hcA)
      ((hcont.intervalIntegrable).const_mul _) hpt
  have h1ac : 1 - a * c = (1 - a) * s := by linarith [hac]
  rw [hFTC, h1ac] at hmain
  have hpos : 0 ≤ γ * δ ^ (-(γ + 1)) := mul_nonneg hγ0.le (Real.rpow_nonneg hδ0.le _)
  have key := mul_le_mul_of_nonneg_left
    (show ((1 - a) * s) ^ (1 - γ) / (a * (γ - 1)) - (1 - a * δ) ^ (1 - γ) / (a * (γ - 1))
        ≤ ((1 - a) * s) ^ (1 - γ) / (a * (γ - 1)) by linarith) hpos
  linarith [hmain, key]

lemma pieceC (γ a s δ : ℝ) (hγ : 1 < γ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s < 1)
    (hsδ : s ≤ δ) (hδ0 : 0 < δ) (hδ1 : a * δ < 1) (hδc : δ ≤ (1 - (1 - a) * s) / a) :
    s ^ γ * Ifun γ a s
      ≤ (1 - a * δ) ^ (-γ)
        + γ * δ ^ (-(γ + 1)) * (1 - a) ^ (1 - γ) / (a * (γ - 1)) * s := by
  have hb : 0 < 1 - a := by linarith
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hcA : (1 - (1 - a) * s) / a ∈ Ioo 0 (1 / a) :=
    cfun_mem a s ha ha1 hs (by rw [lt_div_iff₀ hb]; nlinarith)
  have hsA : s ∈ Ioo 0 (1 / a) := ⟨hs, by rw [lt_div_iff₀ ha]; nlinarith [mul_comm s a]⟩
  have hδA : δ ∈ Ioo 0 (1 / a) := ⟨hδ0, by rw [lt_div_iff₀ ha]; linarith [mul_comm δ a]⟩
  have hA := pieceA γ a s δ hγ0 ha hs hsδ hδ0 hδ1
  have hB := pieceB γ a s δ hγ ha ha1 hs hs1 hδ0 hδc
  have hsplit : Ifun γ a s = (∫ u in s..δ, fI γ a u)
      + ∫ u in δ..((1 - (1 - a) * s) / a), fI γ a u := by
    unfold Ifun
    exact (intervalIntegral.integral_add_adjacent_intervals
      (fI_intervalIntegrable γ a s δ ha hsA hδA)
      (fI_intervalIntegrable γ a δ _ ha hδA hcA)).symm
  have hsg : s ^ γ * s ^ (-γ) = 1 := by
    rw [Real.rpow_neg hs.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs γ).ne']
  have hs1g : s ^ γ * s ^ (1 - γ) = s := by
    rw [← Real.rpow_add hs, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
  have hsg0 : 0 ≤ s ^ γ := (Real.rpow_pos_of_pos hs γ).le
  rw [hsplit, mul_add]
  have hA' : s ^ γ * (∫ u in s..δ, fI γ a u) ≤ s ^ γ * ((1 - a * δ) ^ (-γ) * s ^ (-γ)) :=
    mul_le_mul_of_nonneg_left hA hsg0
  have hB' : s ^ γ * (∫ u in δ..((1 - (1 - a) * s) / a), fI γ a u)
      ≤ s ^ γ * (γ * δ ^ (-(γ + 1)) * (((1 - a) * s) ^ (1 - γ) / (a * (γ - 1)))) :=
    mul_le_mul_of_nonneg_left hB hsg0
  have hEq : s ^ γ * ((1 - a * δ) ^ (-γ) * s ^ (-γ))
      + s ^ γ * (γ * δ ^ (-(γ + 1)) * (((1 - a) * s) ^ (1 - γ) / (a * (γ - 1))))
      = (1 - a * δ) ^ (-γ)
        + γ * δ ^ (-(γ + 1)) * (1 - a) ^ (1 - γ) / (a * (γ - 1)) * s := by
    rw [Real.mul_rpow hb.le hs.le]
    linear_combination ((1 - a * δ) ^ (-γ)) * hsg
      + (γ * δ ^ (-(γ + 1)) * (1 - a) ^ (1 - γ) / (a * (γ - 1))) * hs1g
  linarith [hA', hB', hEq]

lemma pieceD (γ a s δ : ℝ) (hγ : 1 < γ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s < 1)
    (hsδ : s ≤ δ) (hδ0 : 0 < δ) (hδ1 : a * δ < 1) (hδc : δ ≤ (1 - (1 - a) * s) / a) :
    Rfun γ a s
      ≤ a ^ γ * (1 - (1 - a) * s) ^ (-γ)
        + (1 - a) ^ γ * ((1 - a * δ) ^ (-γ)
          + γ * δ ^ (-(γ + 1)) * (1 - a) ^ (1 - γ) / (a * (γ - 1)) * s) := by
  unfold Rfun
  have hC := pieceC γ a s δ hγ ha ha1 hs hs1 hsδ hδ0 hδ1 hδc
  have hb : 0 < (1 - a) ^ γ := Real.rpow_pos_of_pos (by linarith) _
  have := mul_le_mul_of_nonneg_left hC hb.le
  linarith [this]

lemma exists_delta (γ a : ℝ) (hγ : 1 < γ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ δ, 0 < δ ∧ a * δ < 1 ∧ a ^ γ + (1 - a) ^ γ * (1 - a * δ) ^ (-γ) < 1 := by
  have hb : 0 < 1 - a := by linarith
  have hlt1 : a ^ γ + (1 - a) ^ γ < 1 := by
    have h1 : a ^ γ < a := by
      have := Real.rpow_lt_rpow_of_exponent_gt ha ha1 (show (1:ℝ) < γ by linarith)
      rwa [Real.rpow_one] at this
    have h2 : (1 - a) ^ γ < 1 - a := by
      have := Real.rpow_lt_rpow_of_exponent_gt hb (show 1 - a < 1 by linarith)
        (show (1:ℝ) < γ by linarith)
      rwa [Real.rpow_one] at this
    linarith
  have hcont : ContinuousAt (fun δ : ℝ => a ^ γ + (1 - a) ^ γ * (1 - a * δ) ^ (-γ)) 0 := by
    apply ContinuousAt.add continuousAt_const
    apply ContinuousAt.mul continuousAt_const
    exact ContinuousAt.rpow_const (f := fun δ : ℝ => 1 - a * δ) (by fun_prop)
      (Or.inl (by simp))
  have h0 : a ^ γ + (1 - a) ^ γ * (1 - a * 0) ^ (-γ) < 1 := by
    simp only [mul_zero, sub_zero, Real.one_rpow, mul_one]
    exact hlt1
  have hev1 : ∀ᶠ δ in 𝓝 (0:ℝ), a ^ γ + (1 - a) ^ γ * (1 - a * δ) ^ (-γ) < 1 :=
    hcont.eventually_lt continuousAt_const h0
  have hev2 : ∀ᶠ δ in 𝓝 (0:ℝ), δ < 1 / a := Iio_mem_nhds (one_div_pos.mpr ha)
  have hev3 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := eventually_mem_nhdsWithin
  have hall := (hev1.filter_mono nhdsWithin_le_nhds).and
    ((hev2.filter_mono nhdsWithin_le_nhds).and hev3)
  obtain ⟨δ, h1, h2, h3⟩ := hall.exists
  exact ⟨δ, h3, (lt_div_iff₀ ha).mp h2 |> fun h => by linarith [mul_comm δ a], h1⟩

lemma R_bound (γ a : ℝ) (hγ : 1 < γ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ s, 0 < s ∧ s < 1 ∧ Rfun γ a s < 1 := by
  obtain ⟨δ, hδ0, hδ1, hδψ⟩ := exists_delta γ a hγ ha ha1
  have hb : 0 < 1 - a := by linarith
  have hψc : ContinuousAt (fun s : ℝ => a ^ γ * (1 - (1 - a) * s) ^ (-γ)
      + (1 - a) ^ γ * ((1 - a * δ) ^ (-γ)
        + γ * δ ^ (-(γ + 1)) * (1 - a) ^ (1 - γ) / (a * (γ - 1)) * s)) 0 := by
    apply ContinuousAt.add
    · apply ContinuousAt.mul continuousAt_const
      exact ContinuousAt.rpow_const (f := fun s : ℝ => 1 - (1 - a) * s) (by fun_prop)
        (Or.inl (by simp))
    · apply ContinuousAt.mul continuousAt_const
      exact continuousAt_const.add ((continuousAt_const.mul continuousAt_id))
  have hψ0 : a ^ γ * (1 - (1 - a) * 0) ^ (-γ)
      + (1 - a) ^ γ * ((1 - a * δ) ^ (-γ)
        + γ * δ ^ (-(γ + 1)) * (1 - a) ^ (1 - γ) / (a * (γ - 1)) * 0) < 1 := by
    simp only [mul_zero, sub_zero, Real.one_rpow, mul_one, zero_mul, add_zero]
    exact hδψ
  have hev1 := hψc.eventually_lt continuousAt_const hψ0
  have hcc : ContinuousAt (fun s : ℝ => (1 - (1 - a) * s) / a) 0 :=
    ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).div_const a
  have hδc0 : δ < (1 - (1 - a) * 0) / a := by
    rw [mul_zero, sub_zero, lt_div_iff₀ ha]
    linarith [mul_comm δ a]
  have hev2 := continuousAt_const.eventually_lt hcc hδc0
  have hev3 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 (min δ 1) := Ioo_mem_nhdsGT (lt_min hδ0 one_pos)
  have hall := (hev1.filter_mono nhdsWithin_le_nhds).and
    ((hev2.filter_mono nhdsWithin_le_nhds).and hev3)
  obtain ⟨s, hψs, hδcs, hsI⟩ := hall.exists
  have hs0 : 0 < s := hsI.1
  have hsδ : s ≤ δ := le_of_lt (lt_of_lt_of_le hsI.2 (min_le_left _ _))
  have hs1 : s < 1 := lt_of_lt_of_le hsI.2 (min_le_right _ _)
  refine ⟨s, hs0, hs1, ?_⟩
  have hD := pieceD γ a s δ hγ ha ha1 hs0 hs1 hsδ hδ0 hδ1 hδcs.le
  exact lt_of_le_of_lt hD hψs

theorem dep_cross_thm (γ a : ℝ) (hγ : 1 < γ) (ha : 0 < a) (ha1 : a < 1) :
    ∃! T : ℝ, 1 < T ∧
      (∀ t : ℝ, 1 < t → t < T →
        (paretoMeasure 1 γ).real (Ioi t)
          < ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real
              {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}) ∧
      (∀ t : ℝ, T < t →
        ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real
              {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}
          < (paretoMeasure 1 γ).real (Ioi t)) :=
  dep_cross_given γ a hγ ha ha1 (R_bound γ a hγ ha ha1)

namespace DepAsym

/-- h(a) = -a log a - (1-a) log (1-a) is positive for a in (0,1). -/
lemma h_pos (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    0 < -a * log a - (1 - a) * log (1 - a) := by
  have hb : 0 < 1 - a := by linarith
  have h1 : log a < 0 := Real.log_neg ha ha1
  have h2 : log (1 - a) < 0 := Real.log_neg hb (by linarith)
  nlinarith [mul_pos ha (neg_pos.mpr h1), mul_pos hb (neg_pos.mpr h2)]

/-- (exp(c y) - 1)/y -> c as y -> 0 (y not 0). -/
lemma tendsto_expslope (c : ℝ) :
    Tendsto (fun y : ℝ => (exp (c * y) - 1) / y) (𝓝[≠] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun y : ℝ => exp (c * y)) c 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul c).exp
    simpa using this
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hd
  refine h.congr (fun y => ?_)
  simp only [smul_eq_mul, zero_add, mul_zero, exp_zero, div_eq_inv_mul]

/-- G2(y) = (1 - exp(-y))/y -> 1 as y -> 0 (y not 0). -/
lemma tendsto_G2 :
    Tendsto (fun y : ℝ => (1 - exp (-y)) / y) (𝓝[≠] 0) (𝓝 1) := by
  have h := (tendsto_expslope (-1)).neg
  rw [neg_neg] at h
  refine h.congr (fun y => ?_)
  rw [neg_one_mul]
  ring

/-- delta(eps)/eps -> h(a), where delta(eps) = 1 - a^(1+eps) - (1-a)^(1+eps). -/
lemma tendsto_delta_div (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun ε : ℝ => (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε)) / ε) (𝓝[≠] 0)
      (𝓝 (-a * log a - (1 - a) * log (1 - a))) := by
  have hb : 0 < 1 - a := by linarith
  have key : ∀ ε : ℝ, (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε)) / ε
      = -a * ((exp (log a * ε) - 1) / ε) - (1 - a) * ((exp (log (1 - a) * ε) - 1) / ε) := by
    intro ε
    have e1 : a ^ (1 + ε) = a * exp (log a * ε) := by
      rw [Real.rpow_add ha, Real.rpow_one, Real.rpow_def_of_pos ha]
    have e2 : (1 - a) ^ (1 + ε) = (1 - a) * exp (log (1 - a) * ε) := by
      rw [Real.rpow_add hb, Real.rpow_one, Real.rpow_def_of_pos hb]
    rw [e1, e2]
    ring
  have hA := (tendsto_expslope (log a)).const_mul (-a)
  have hB := (tendsto_expslope (log (1 - a))).const_mul (1 - a)
  have hsum := hA.sub hB
  exact hsum.congr (fun ε => (key ε).symm)

/-- m(eps) = (1+eps)^2 a (1-a)^(1+eps) + (1+eps) a^(1+eps) (1-a) -> 2 a (1-a) as eps -> 0+. -/
lemma tendsto_m (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun ε : ℝ => (1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
      (𝓝[>] 0) (𝓝 (2 * a * (1 - a))) := by
  have hb : 0 < 1 - a := by linarith
  have hc1 : Continuous fun ε : ℝ => (1 - a) ^ (1 + ε) :=
    Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl hb.ne')
  have hc2 : Continuous fun ε : ℝ => a ^ (1 + ε) :=
    Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl ha.ne')
  have hcont : Continuous fun ε : ℝ =>
      (1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a) := by
    fun_prop
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  convert hcont.tendsto 0 using 2
  simp only [add_zero, one_pow, Real.rpow_one, one_mul]
  ring

/-- -log eps -> +infinity as eps -> 0+. -/
lemma tendsto_negLog : Tendsto (fun ε : ℝ => -log ε) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- log(l)/l -> 0 where l = -log eps. -/
lemma tendsto_loglog_div :
    Tendsto (fun ε : ℝ => log (-log ε) / (-log ε)) (𝓝[>] 0) (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_negLog).tendsto_div_nhds_zero

/-- eps * log eps -> 0. -/
lemma tendsto_eps_logeps : Tendsto (fun ε : ℝ => ε * log ε) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x * log x) (𝓝 0) (𝓝 (0 * log 0)) :=
    Real.continuous_mul_log.tendsto 0
  have h' := h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ)))
  simpa using h'

/-- eps * log(-log eps) -> 0. -/
lemma tendsto_eps_loglog :
    Tendsto (fun ε : ℝ => ε * log (-log ε)) (𝓝[>] 0) (𝓝 0) := by
  have hup : Tendsto (fun ε : ℝ => -(ε * log ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_eps_logeps.neg
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < exp (-1) :=
    eventually_of_mem (Ioo_mem_nhdsGT (exp_pos (-1))) (fun ε hε => ⟨hε.1, hε.2⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hev] with ε hε
    have hl1 : log ε < -1 := by
      have := Real.log_lt_log hε.1 hε.2
      rwa [Real.log_exp] at this
    have hnn : 0 ≤ log (-log ε) := Real.log_nonneg (by linarith)
    exact mul_nonneg hε.1.le hnn
  · filter_upwards [hev] with ε hε
    have hl1 : log ε < -1 := by
      have := Real.log_lt_log hε.1 hε.2
      rwa [Real.log_exp] at this
    have hle : log (-log ε) ≤ -log ε - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hmul : ε * log (-log ε) ≤ ε * (-log ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.1.le
    linarith

/-- The crossing scale s(eps) = rho c eps / (-log eps). -/
noncomputable def sF (ρ c ε : ℝ) : ℝ := ρ * c * ε / (-log ε)

/-- The limit-relevant part of the expansion of (R(s)-1)/eps. -/
noncomputable def Qf (a ρ c ε : ℝ) : ℝ :=
  -((1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε)) / ε)
    + ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
      * (ρ * c * ((-log (sF ρ c ε)) / (-log ε)))
      * ((1 - exp (-(ε * (-log (sF ρ c ε))))) / (ε * (-log (sF ρ c ε))))

/-- Algebra: (s (1 - s^eps)/eps)/eps = (s/eps) (-log s) G2(eps (-log s)). -/
lemma key_identity (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (hs1 : s < 1) :
    (s * (1 - s ^ ε) / ε) / ε
      = (s / ε) * (-log s) * ((1 - exp (-(ε * (-log s)))) / (ε * (-log s))) := by
  have hx : 0 < -log s := by linarith [Real.log_neg hs hs1]
  have hpow : s ^ ε = exp (-(ε * (-log s))) := by
    rw [Real.rpow_def_of_pos hs]
    congr 1
    ring
  rw [hpow]
  have hx0 : -log s ≠ 0 := hx.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  generalize -log s = x at hx0 ⊢
  field_simp

lemma sF_eq (ρ c ε : ℝ) (hε : 0 < ε) (hl : -log ε ≠ 0) :
    sF ρ c ε / ε = ρ * c / (-log ε) := by
  unfold sF
  field_simp

/-- Main limit: under the expansion of R(s) - 1, (R(s)-1)/eps -> (rho - 1) H. -/
lemma core_limit (a H ρ c : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hH : H = -a * log a - (1 - a) * log (1 - a)) (hc : c = H / (2 * a * (1 - a)))
    (hρ : 0 < ρ) (Rf : ℝ → ℝ → ℝ)
    (hexp : ∃ C : ℝ, ∀ ε s : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < s → s ≤ 1 / 2 →
      |Rf ε s - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
        - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (s * (1 - s ^ ε) / ε)| ≤ C * s) :
    Tendsto (fun ε : ℝ => (Rf ε (sF ρ c ε) - 1) / ε) (𝓝[>] 0) (𝓝 ((ρ - 1) * H)) := by
  obtain ⟨C, hC⟩ := hexp
  have hb : 0 < 1 - a := by linarith
  have hH0 : 0 < H := hH ▸ h_pos a ha ha1
  have h2ab : 0 < 2 * a * (1 - a) := mul_pos (mul_pos two_pos ha) hb
  have hc0 : 0 < c := by rw [hc]; exact div_pos hH0 h2ab
  have hc2 : 2 * a * (1 - a) * c = H := by
    rw [hc]; field_simp
  have hρc : 0 < ρ * c := mul_pos hρ hc0
  have hEv : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 / 2 :=
    eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 2)) (fun ε hε => ⟨hε.1, hε.2⟩)
  have hsTend : Tendsto (fun ε : ℝ => sF ρ c ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ρ * c * ε) (𝓝[>] 0) (𝓝 0) := by
      have hcn : Continuous fun ε : ℝ => ρ * c * ε := continuous_const.mul continuous_id
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      convert hcn.tendsto (0:ℝ) using 2
      simp
    exact h1.div_atTop tendsto_negLog
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), sF ρ c ε ≤ 1 / 2 :=
    hsTend.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))
  have hlogℓ : ∀ ε : ℝ, 0 < ε → ε < 1 → 0 < -log ε := fun ε h0 h1 => by
    linarith [Real.log_neg h0 h1]
  have hspos : ∀ ε : ℝ, 0 < ε → ε < 1 → 0 < sF ρ c ε := fun ε h0 h1 =>
    div_pos (mul_pos hρc h0) (hlogℓ ε h0 h1)
  have hlog : ∀ ε : ℝ, 0 < ε → ε < 1 →
      log (sF ρ c ε) = log (ρ * c) + log ε - log (-log ε) := by
    intro ε h0 h1
    unfold sF
    rw [Real.log_div (mul_pos hρc h0).ne' (hlogℓ ε h0 h1).ne', Real.log_mul hρc.ne' h0.ne']
  -- eps * log s -> 0
  have hεlogs : Tendsto (fun ε : ℝ => ε * log (sF ρ c ε)) (𝓝[>] 0) (𝓝 0) := by
    have hA : Tendsto (fun ε : ℝ => ε * log (ρ * c)) (𝓝[>] 0) (𝓝 0) := by
      have hcn : Continuous fun ε : ℝ => ε * log (ρ * c) := continuous_id.mul continuous_const
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      convert hcn.tendsto (0:ℝ) using 2
      simp
    have hsum := (hA.add tendsto_eps_logeps).sub tendsto_eps_loglog
    have h0 : (0:ℝ) + 0 - 0 = 0 := by ring
    rw [h0] at hsum
    refine hsum.congr' ?_
    filter_upwards [hEv] with ε hε
    rw [hlog ε hε.1 (by linarith)]
    ring
  -- x / l -> 1 where x = -log s, l = -log eps
  have hxℓ : Tendsto (fun ε : ℝ => (-log (sF ρ c ε)) / (-log ε)) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Tendsto (fun ε : ℝ => log (ρ * c) / (-log ε)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_negLog
    have h1c : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1) := tendsto_const_nhds
    have h3 := (h1c.add tendsto_loglog_div).sub h2
    have h3' : (1:ℝ) + 0 - 0 = 1 := by ring
    rw [h3'] at h3
    refine h3.congr' ?_
    filter_upwards [hEv] with ε hε
    have hl0 : -log ε ≠ 0 := (hlogℓ ε hε.1 (by linarith)).ne'
    rw [hlog ε hε.1 (by linarith)]
    have hinv : (-log ε) * (-log ε)⁻¹ = 1 := mul_inv_cancel₀ hl0
    simp only [div_eq_mul_inv]
    linear_combination (-1 : ℝ) * hinv
  -- eps * x -> 0 (x = -log s), approached from the nonzero side
  have hεx : Tendsto (fun ε : ℝ => ε * (-log (sF ρ c ε))) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := hεlogs.neg
      rw [neg_zero] at h
      refine h.congr (fun ε => ?_)
      ring
    · filter_upwards [hEv, hsmall] with ε hε hs2
      have hs := hspos ε hε.1 (by linarith)
      have hs1 : sF ρ c ε < 1 := by linarith
      have hx : 0 < -log (sF ρ c ε) := by linarith [Real.log_neg hs hs1]
      exact (mul_pos hε.1 hx).ne'
  have hG2 : Tendsto (fun ε : ℝ => (1 - exp (-(ε * (-log (sF ρ c ε)))))
      / (ε * (-log (sF ρ c ε)))) (𝓝[>] 0) (𝓝 1) :=
    tendsto_G2.comp hεx
  have hδ : Tendsto (fun ε : ℝ => -((1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε)) / ε)) (𝓝[>] 0)
      (𝓝 (-H)) := by
    have h := ((tendsto_delta_div a ha ha1).mono_left
      (nhdsWithin_mono (0:ℝ) (fun x (hx : (0:ℝ) < x) => hx.ne'))).neg
    rw [hH]
    exact h
  have hm := tendsto_m a ha ha1
  have hr : Tendsto (fun ε : ℝ => ρ * c * ((-log (sF ρ c ε)) / (-log ε))) (𝓝[>] 0)
      (𝓝 (ρ * c * 1)) := hxℓ.const_mul (ρ * c)
  have hQ : Tendsto (fun ε : ℝ => Qf a ρ c ε) (𝓝[>] 0) (𝓝 ((ρ - 1) * H)) := by
    have h := hδ.add ((hm.mul hr).mul hG2)
    have hlim : -H + 2 * a * (1 - a) * (ρ * c * 1) * 1 = (ρ - 1) * H := by
      linear_combination ρ * hc2
    rw [hlim] at h
    exact h
  -- error term
  have hbound : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ‖(Rf ε (sF ρ c ε) - 1) / ε - Qf a ρ c ε‖ ≤ C * (ρ * c) / (-log ε) := by
    filter_upwards [hEv, hsmall] with ε hε hs2
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := by linarith [hε.2]
    have hs := hspos ε hε0 hε1
    have hs1 : sF ρ c ε < 1 := by linarith
    have hkey := hC ε (sF ρ c ε) hε0 hε.2.le hs hs2
    have hid := key_identity ε (sF ρ c ε) hε0 hs hs1
    have hsε := sF_eq ρ c ε hε0 (hlogℓ ε hε0 hε1).ne'
    have hl0 : -log ε ≠ 0 := (hlogℓ ε hε0 hε1).ne'
    -- Qf equals -delta/eps + m * (s/eps)(-log s) G2
    have hQeq : Qf a ρ c ε
        = -((1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε)) / ε)
          + ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * ((sF ρ c ε / ε) * (-log (sF ρ c ε)))
            * ((1 - exp (-(ε * (-log (sF ρ c ε))))) / (ε * (-log (sF ρ c ε)))) := by
      unfold Qf
      rw [hsε]
      ring
    have hmΦ : ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
          * (sF ρ c ε * (1 - (sF ρ c ε) ^ ε) / ε) / ε
        = ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * ((sF ρ c ε / ε) * (-log (sF ρ c ε)))
            * ((1 - exp (-(ε * (-log (sF ρ c ε))))) / (ε * (-log (sF ρ c ε)))) := by
      rw [mul_div_assoc, hid]
      ring
    have hdiff : (Rf ε (sF ρ c ε) - 1) / ε - Qf a ρ c ε
        = (Rf ε (sF ρ c ε) - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
            - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
              * (sF ρ c ε * (1 - (sF ρ c ε) ^ ε) / ε)) / ε := by
      rw [hQeq, ← hmΦ]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hε0]
    have hkey' : |Rf ε (sF ρ c ε) - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
        - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (sF ρ c ε * (1 - (sF ρ c ε) ^ ε) / ε)| ≤ C * sF ρ c ε := hkey
    calc |Rf ε (sF ρ c ε) - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
          - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (sF ρ c ε * (1 - (sF ρ c ε) ^ ε) / ε)| / ε
        ≤ C * sF ρ c ε / ε := div_le_div_of_nonneg_right hkey' hε0.le
      _ = C * (ρ * c) / (-log ε) := by
        rw [mul_div_assoc, hsε]
        ring
  have hbase : Tendsto (fun ε : ℝ => C * (ρ * c) / (-log ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_negLog
  have hE : Tendsto (fun ε : ℝ => (Rf ε (sF ρ c ε) - 1) / ε - Qf a ρ c ε) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' hbound hbase
  have hfin := hE.add hQ
  rw [zero_add] at hfin
  exact hfin.congr (fun ε => by ring)

lemma sF_log_eq (ρ c ε : ℝ) (hρc : 0 < ρ * c) (h0 : 0 < ε) (h1 : ε < 1) :
    log (sF ρ c ε) = log (ρ * c) + log ε - log (-log ε) := by
  have hl : 0 < -log ε := by linarith [Real.log_neg h0 h1]
  unfold sF
  rw [Real.log_div (mul_pos hρc h0).ne' hl.ne', Real.log_mul hρc.ne' h0.ne']

lemma sF_scale (ρ c ε : ℝ) : sF ρ c ε = ρ * sF 1 c ε := by
  unfold sF; ring

lemma sF_pos (ρ c ε : ℝ) (hρc : 0 < ρ * c) (h0 : 0 < ε) (h1 : ε < 1) :
    0 < sF ρ c ε := by
  unfold sF
  exact div_pos (mul_pos hρc h0) (by linarith [Real.log_neg h0 h1])

/-- eps * log s(eps) -> 0 for the scale s(eps) = rho c eps / (-log eps). -/
lemma tendsto_eps_log_sF (ρ c : ℝ) (hρc : 0 < ρ * c) :
    Tendsto (fun ε : ℝ => ε * log (sF ρ c ε)) (𝓝[>] 0) (𝓝 0) := by
  have hA : Tendsto (fun ε : ℝ => ε * log (ρ * c)) (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun ε : ℝ => ε * log (ρ * c) := continuous_id.mul continuous_const
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    convert hcn.tendsto (0:ℝ) using 2
    simp
  have hsum := (hA.add tendsto_eps_logeps).sub tendsto_eps_loglog
  have h0 : (0:ℝ) + 0 - 0 = 0 := by ring
  rw [h0] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_of_mem (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))
    (fun ε hε => hε)] with ε hε
  rw [sF_log_eq ρ c ε hρc hε.1 hε.2]
  ring

lemma pos_of_div_pos' (x e : ℝ) (he : 0 < e) (h : 0 < x / e) : 0 < x := by
  have := mul_pos h he
  rwa [div_mul_cancel₀ x he.ne'] at this

lemma neg_of_div_neg' (x e : ℝ) (he : 0 < e) (h : x / e < 0) : x < 0 := by
  have := mul_neg_of_neg_of_pos h he
  rwa [div_mul_cancel₀ x he.ne'] at this

/-- If (S - (1-eta) L) and ((1+eta) L - S) are controlled for every eta, then S/L -> 1. -/
lemma tendsto_ratio_one {S L : ℝ → ℝ}
    (hL : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < L ε)
    (h : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (1 - η) * L ε ≤ S ε ∧ S ε ≤ (1 + η) * L ε) :
    Tendsto (fun ε => S ε / L ε) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a' ha'
    have hη0 : 0 < min ((1 - a') / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hη1 : min ((1 - a') / 2) (1 / 2) < 1 :=
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    filter_upwards [h _ hη0 hη1, hL] with ε hε hLε
    have hle : 1 - min ((1 - a') / 2) (1 / 2) ≤ S ε / L ε := by
      rw [le_div_iff₀ hLε]; exact hε.1
    have hm := min_le_left ((1 - a') / 2) (1 / 2)
    linarith
  · intro b' hb'
    have hη0 : 0 < min ((b' - 1) / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hη1 : min ((b' - 1) / 2) (1 / 2) < 1 :=
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    filter_upwards [h _ hη0 hη1, hL] with ε hε hLε
    have hle : S ε / L ε ≤ 1 + min ((b' - 1) / 2) (1 / 2) := by
      rw [div_le_iff₀ hLε]; exact hε.2
    have hm := min_le_left ((b' - 1) / 2) (1 / 2)
    linarith

lemma tendsto_sF (ρ c : ℝ) (hρc : 0 < ρ * c) :
    Tendsto (fun ε : ℝ => sF ρ c ε) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => ρ * c * ε) (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun ε : ℝ => ρ * c * ε := continuous_const.mul continuous_id
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    convert hcn.tendsto (0:ℝ) using 2
    simp
  exact h1.div_atTop tendsto_negLog

end DepAsym


/-! ## The gamma -> 1 asymptotic (conditional on the expansion `hexp`) -/

open DepAsym

/-- The unique-crossing predicate of `dep_cross_thm`, for a given candidate T. -/
def IsCrossing (γ a T : ℝ) : Prop :=
  1 < T ∧
    (∀ t : ℝ, 1 < t → t < T →
      (paretoMeasure 1 γ).real (Ioi t)
        < ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real
            {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}) ∧
    (∀ t : ℝ, T < t →
      ((paretoMeasure 1 γ).prod (paretoMeasure 1 γ)).real
            {p : ℝ × ℝ | t < a * p.1 + (1 - a) * p.2}
        < (paretoMeasure 1 γ).real (Ioi t))

lemma crossing_exists (γ a : ℝ) (hγ : 1 < γ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ T : ℝ, IsCrossing γ a T := by
  obtain ⟨T, hT, _⟩ := dep_cross_thm γ a hγ ha ha1
  exact ⟨T, hT⟩

lemma crossing_R_gt (γ a T : ℝ) (hγ : 0 < γ) (ha : 0 < a) (ha1 : a < 1)
    (hT : IsCrossing γ a T) (s : ℝ) (h1 : 1 / T < s) (h2 : s < 1) : 1 < Rfun γ a s := by
  have hT0 : 0 < T := by linarith [hT.1]
  have hs0 : 0 < s := lt_trans (one_div_pos.2 hT0) h1
  have ht : 1 < 1 / s := one_lt_one_div hs0 h2
  have htT : 1 / s < T := (one_div_lt hs0 hT0).2 h1
  have key := prob_diff_eq γ a (1 / s) hγ ha ha1 ht
  rw [one_div_one_div] at key
  have hlt := hT.2.1 (1 / s) ht htT
  have hpos : 0 < s ^ γ := Real.rpow_pos_of_pos hs0 γ
  by_contra hc
  push_neg at hc
  nlinarith

lemma crossing_R_lt (γ a T : ℝ) (hγ : 0 < γ) (ha : 0 < a) (ha1 : a < 1)
    (hT : IsCrossing γ a T) (s : ℝ) (hs0 : 0 < s) (h2 : s < 1 / T) : Rfun γ a s < 1 := by
  have hT0 : 0 < T := by linarith [hT.1]
  have htT : T < 1 / s := by
    rw [lt_div_iff₀ hs0]
    have := (lt_div_iff₀ hT0).1 h2
    linarith [mul_comm s T]
  have ht : 1 < 1 / s := by linarith [hT.1]
  have key := prob_diff_eq γ a (1 / s) hγ ha ha1 ht
  rw [one_div_one_div] at key
  have hlt := hT.2.2 (1 / s) htT
  have hpos : 0 < s ^ γ := Real.rpow_pos_of_pos hs0 γ
  by_contra hc
  push_neg at hc
  nlinarith

lemma crossing_squeeze (γ a T s1 s2 : ℝ) (hγ : 0 < γ) (ha : 0 < a) (ha1 : a < 1)
    (hT : IsCrossing γ a T) (hs1 : 0 < s1) (hs1' : s1 < 1) (hR1 : Rfun γ a s1 < 1)
    (hs2 : 0 < s2) (hs2' : s2 < 1) (hR2 : 1 < Rfun γ a s2) :
    s1 ≤ 1 / T ∧ 1 / T ≤ s2 := by
  constructor
  · by_contra h
    push_neg at h
    have := crossing_R_gt γ a T hγ ha ha1 hT s1 h hs1'
    linarith
  · by_contra h
    push_neg at h
    have := crossing_R_lt γ a T hγ ha ha1 hT s2 hs2 h
    linarith

/-- CONDITIONAL asymptotic: assuming the expansion `hexp` of R(s) - 1, the crossing scale
    satisfies 1 - p* = (1/t*)^gamma ~ (h(a)/(2ab)) eps / log(1/eps) with eps = gamma - 1. -/
theorem dep_cross_asym_given (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hexp : ∃ C : ℝ, ∀ ε s : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < s → s ≤ 1 / 2 →
      |Rfun (1 + ε) a s - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
        - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (s * (1 - s ^ ε) / ε)| ≤ C * s)
    (T : ℝ → ℝ) (hT : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → IsCrossing (1 + ε) a (T ε)) :
    Tendsto (fun ε : ℝ => (1 - (1 - T ε ^ (-(1 + ε)))) /
        ((-a * log a - (1 - a) * log (1 - a)) / (2 * a * (1 - a)) * ε / log (1 / ε)))
      (𝓝[>] 0) (𝓝 1) := by
  have hb : 0 < 1 - a := by linarith
  set H := -a * log a - (1 - a) * log (1 - a) with hHdef
  have hH0 : 0 < H := h_pos a ha ha1
  set c := H / (2 * a * (1 - a)) with hcdef
  have h2ab : 0 < 2 * a * (1 - a) := mul_pos (mul_pos two_pos ha) hb
  have hc0 : 0 < c := div_pos hH0 h2ab
  have hlogi : ∀ ε : ℝ, log (1 / ε) = -log ε := fun ε => by rw [one_div, Real.log_inv]
  have hEv : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 / 2 :=
    eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 2)) (fun ε hε => ⟨hε.1, hε.2⟩)
  have hcore : ∀ ρ : ℝ, 0 < ρ → Tendsto (fun ε : ℝ => (Rfun (1 + ε) a (sF ρ c ε) - 1) / ε)
      (𝓝[>] 0) (𝓝 ((ρ - 1) * H)) :=
    fun ρ hρ => core_limit a H ρ c ha ha1 hHdef hcdef hρ (fun ε s => Rfun (1 + ε) a s) hexp
  -- the crossing is squeezed between sF(1-eta) and sF(1+eta)
  have hbr : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      sF (1 - η) c ε ≤ 1 / T ε ∧ 1 / T ε ≤ sF (1 + η) c ε := by
    intro η hη0 hη1
    have hp := hcore (1 + η) (by linarith)
    have hm := hcore (1 - η) (by linarith)
    have hFp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < (Rfun (1 + ε) a (sF (1 + η) c ε) - 1) / ε :=
      hp.eventually_const_lt (by
        have := mul_pos hη0 hH0
        linarith [show (1 + η - 1) * H = η * H by ring])
    have hFm : ∀ᶠ ε in 𝓝[>] (0:ℝ), (Rfun (1 + ε) a (sF (1 - η) c ε) - 1) / ε < 0 :=
      hm.eventually_lt_const (by
        have := mul_pos hη0 hH0
        linarith [show (1 - η - 1) * H = -(η * H) by ring])
    have hSp : ∀ᶠ ε in 𝓝[>] (0:ℝ), sF (1 + η) c ε < 1 := by
      have := (tendsto_sF (1 + η) c (mul_pos (by linarith) hc0)).eventually
        (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
      exact this
    have hSm : ∀ᶠ ε in 𝓝[>] (0:ℝ), sF (1 - η) c ε < 1 := by
      have := (tendsto_sF (1 - η) c (mul_pos (by linarith) hc0)).eventually
        (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
      exact this
    filter_upwards [hFp, hFm, hEv, hSp, hSm] with ε hFp' hFm' hε hSp' hSm'
    have hε0 := hε.1
    have hε1 : ε < 1 := by linarith [hε.2]
    have hRp : 1 < Rfun (1 + ε) a (sF (1 + η) c ε) := by
      have := pos_of_div_pos' _ _ hε0 hFp'
      linarith
    have hRm : Rfun (1 + ε) a (sF (1 - η) c ε) < 1 := by
      have := neg_of_div_neg' _ _ hε0 hFm'
      linarith
    exact crossing_squeeze (1 + ε) a (T ε) (sF (1 - η) c ε) (sF (1 + η) c ε) (by linarith)
      ha ha1 (hT ε hε0 hε.2.le) (sF_pos _ c ε (mul_pos (by linarith) hc0) hε0 hε1) hSm'
      hRm (sF_pos _ c ε (mul_pos (by linarith) hc0) hε0 hε1) hSp' hRp
  have hc1 : 0 < 1 * c := by rw [one_mul]; exact hc0
  have hLpos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < sF 1 c ε := by
    filter_upwards [hEv] with ε hε
    exact sF_pos 1 c ε hc1 hε.1 (by linarith [hε.2])
  -- the ratio 1/(t* eps) / L -> 1
  have hratio : Tendsto (fun ε : ℝ => (1 / T ε) / sF 1 c ε) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_ratio_one hLpos ?_
    intro η hη0 hη1
    filter_upwards [hbr η hη0 hη1] with ε hε
    rw [sF_scale (1 - η) c ε, sF_scale (1 + η) c ε] at hε
    exact hε
  -- exp factor (1/T)^eps -> 1
  have hlogT : Tendsto (fun ε : ℝ => ε * log (1 / T ε)) (𝓝[>] 0) (𝓝 0) := by
    have hpos₁ : 0 < (1 - 1 / 2) * c := mul_pos (by norm_num) hc0
    have hpos₂ : 0 < (1 + 1 / 2) * c := mul_pos (by norm_num) hc0
    have hlo := tendsto_eps_log_sF (1 - 1 / 2) c hpos₁
    have hhi := tendsto_eps_log_sF (1 + 1 / 2) c hpos₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hbr (1 / 2) (by norm_num) (by norm_num), hEv] with ε hε hε2
      have hspos : 0 < sF (1 - 1 / 2) c ε :=
        sF_pos _ c ε hpos₁ hε2.1 (by linarith [hε2.2])
      have hTpos : 0 < 1 / T ε := one_div_pos.2 (by linarith [(hT ε hε2.1 hε2.2.le).1])
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hspos hε.1) hε2.1.le
    · filter_upwards [hbr (1 / 2) (by norm_num) (by norm_num), hEv] with ε hε hε2
      have hspos : 0 < sF (1 + 1 / 2) c ε :=
        sF_pos _ c ε hpos₂ hε2.1 (by linarith [hε2.2])
      have hTpos : 0 < 1 / T ε := one_div_pos.2 (by linarith [(hT ε hε2.1 hε2.2.le).1])
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hTpos hε.2) hε2.1.le
  have hexpf : Tendsto (fun ε : ℝ => (1 / T ε) ^ ε) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun ε : ℝ => Real.exp (ε * log (1 / T ε))) (𝓝[>] 0) (𝓝 1) := by
      have := (Real.continuous_exp.tendsto 0).comp hlogT
      rw [Real.exp_zero] at this
      exact this
    refine h1.congr' ?_
    filter_upwards [hEv] with ε hε
    have hTpos : 0 < 1 / T ε := one_div_pos.2 (by linarith [(hT ε hε.1 hε.2.le).1])
    rw [Real.rpow_def_of_pos hTpos]
    congr 1
    ring
  have hfinal := hratio.mul hexpf
  rw [mul_one] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [hEv] with ε hε
  have hT0 : 0 < T ε := by linarith [(hT ε hε.1 hε.2.le).1]
  have hL' : c * ε / log (1 / ε) = sF 1 c ε := by
    unfold sF
    rw [hlogi, one_mul]
  have hpow : T ε ^ (-(1 + ε)) = (1 / T ε) * (1 / T ε) ^ ε := by
    rw [one_div (T ε), Real.inv_rpow hT0.le, Real.rpow_neg hT0.le, Real.rpow_add hT0,
      Real.rpow_one, mul_inv]
  rw [hL', hpow]
  ring

/-- Consequence: (1 - p*)/(gamma - 1) -> 0, so no linear rate 1 - p* ~ kappa (gamma - 1), kappa > 0. -/
theorem dep_cross_rate_false (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hexp : ∃ C : ℝ, ∀ ε s : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < s → s ≤ 1 / 2 →
      |Rfun (1 + ε) a s - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
        - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (s * (1 - s ^ ε) / ε)| ≤ C * s)
    (T : ℝ → ℝ) (hT : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → IsCrossing (1 + ε) a (T ε)) :
    Tendsto (fun ε : ℝ => (1 - (1 - T ε ^ (-(1 + ε)))) / ε) (𝓝[>] 0) (𝓝 0) := by
  have hmain := dep_cross_asym_given a ha ha1 hexp T hT
  set H := -a * log a - (1 - a) * log (1 - a) with hHdef
  have hH0 : 0 < H := h_pos a ha ha1
  set c := H / (2 * a * (1 - a)) with hcdef
  have hc0 : 0 < c := div_pos hH0 (mul_pos (mul_pos two_pos ha) (by linarith))
  have hEv : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 / 2 :=
    eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 2)) (fun ε hε => ⟨hε.1, hε.2⟩)
  have hc_ratio : Tendsto (fun ε : ℝ => c / (-log ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_negLog
  have hprod := hmain.mul hc_ratio
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [hEv] with ε hε
  have hl0 : -log ε ≠ 0 := (by linarith [Real.log_neg hε.1 (by linarith [hε.2])] : -log ε > 0).ne'
  have hlogi : log (1 / ε) = -log ε := by rw [one_div, Real.log_inv]
  rw [hlogi]
  have hε0 : ε ≠ 0 := hε.1.ne'
  have hc0' : c ≠ 0 := hc0.ne'
  have hlog0 : log ε ≠ 0 := fun h => hl0 (by rw [h, neg_zero])
  field_simp

/-- Existence of the crossing point for each gamma > 1 (from dep_cross_thm). -/
theorem crossing_for_each_eps (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, IsCrossing (1 + ε) a T :=
  crossing_exists (1 + ε) a (by linarith) ha ha1

#print axioms dep_cross_thm
#print axioms dep_cross_asym_given
#print axioms dep_cross_rate_false
#print axioms crossing_for_each_eps
#print axioms DepAsym.core_limit
