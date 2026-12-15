/-
FAITHFULNESS (dep:cross:thm, APPROACH/claims/dep.tex line ~144; proof depP:cross, proofs/dep.tex ~3024)

(a) Claim in words. X, X1, X2 are i.i.d. Pareto(gamma): P(X > x) = x^(-gamma) for x >= 1, with gamma > 1;
a in (0,1), b = 1 - a, h(a) = -a log a - b log b. Put S = a X1 + b X2. Then there is a unique t* with
P(S > t) > P(X > t) for 1 < t < t*, and P(S > t) < P(X > t) for t > t*. The document also states the
gamma -> 1 asymptotic 1 - p* ~ (h(a)/(2ab)) (gamma-1)/log(1/(gamma-1)) with p* = 1 - (t*)^(-gamma).
THIS FILE PROVES THE UNIQUE-CROSSING PART ONLY. THE gamma -> 1 ASYMPTOTIC IS NOT FORMALISED (see below).

(b) Lean definitions against the document.
- Pareto law: `paretoMeasure 1 γ` (Mathlib: scale 1, shape gamma, density gamma x^(-(gamma+1)) on [1,inf)).
  Its tail P(X > x) = x^(-gamma) for x >= 1 is proved in `pareto_tail_ge`; `paretoMeasure_Ioi` gives the
  tail for every x (value 1 for x < 1). The pair (X1, X2) i.i.d. is the product measure `μ.prod μ`.
- `paretoTail γ z := if z < 1 then 1 else z^(-γ)` : auxiliary; equals P(X > z) for every real z.
- `fI γ a u := γ * u^(-(γ+1)) * (1 - a*u)^(-γ)` : the integrand of I(s) in the document, with the
  document's I(s) = integral over u from s to c(s) of gamma u^(-gamma-1) (1-au)^(-gamma).
- `Ifun γ a s := ∫ v in s..((1 - (1-a)*s)/a), fI γ a v` : the document's I(s), with b = 1-a and
  c(s) = (1 - b s)/a.
- `Rfun γ a s := a^γ (1-(1-a)s)^(-γ) + (1-a)^γ (s^γ I(s))` : the document's R(s) in closed form
  (proof sketch, step "R(s) = a^gamma(1-bs)^(-gamma)+b^gamma s^gamma I(s)"). The document defines R(t) as
  P(S>t)/P(X>t) = t^gamma P(S>t) with s = 1/t; this equality is PROVED (`closed_form`, `prob_diff_eq`),
  it is not a definition.
- `Jfun γ a s := Ifun γ a s - (s*(1-a*s))^(-γ)` : the document's J(s) = I(s) - (s(1-as))^(-gamma).
- `Fprim`: auxiliary primitive of fI (no document counterpart); `split_formula`, `subst_formula`,
  `closed_form`, `pieceA/B/C/D`, `R_bound`, `cross_exists`: auxiliary lemmas.

(c) Differences from the document (all stated explicitly).
1. Random variables are replaced by their law: P(.) is `Measure.real` of `μ` or `μ.prod μ`. For i.i.d.
   Pareto margins this is the same probability (the law is determined by the tail).
2. b is written as (1 - a) throughout (the document's b = 1 - a).
3. "Unique t*" is formalised as `∃! T, 1 < T ∧ (sign on (1,T)) ∧ (sign on (T,∞))`. The condition 1 < T is
   added; it is not a restriction in effect, since the sign conditions already force T > 1 (D(t) > 0 just
   above t = 1 is proved as part of the argument).
4. The gamma -> 1 asymptotic and the "linear rate is false" consequence are NOT formalised.
5. The unconditional theorem `dep_cross_thm` is proved without extra hypotheses (R(s) < 1 for some s is
   proved in `R_bound`, not assumed); `dep_cross_given` is the same result with that bound as a hypothesis.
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
