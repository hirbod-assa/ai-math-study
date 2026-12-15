/-
# rm:wass:thm
The theorem gives the critical WUVS radius for an exponential benchmark and
failure results for Pareto and lognormal benchmarks. The current definition explicitly allows
the quantile envelope Gε to lie outside the Wasserstein-1 ball.
Here s(y) is the envelope's survival and r(y) is the correction appearing
in rmP:wass:rep: s(y)(y-r(y))=ε with r(y)≥0 above its lower endpoint.
The exponential benchmark survival there is exp(-y). We prove that the
absolute difference of the two CDFs is not integrable even on the right tail. Independently, clipped
constructs a genuine competing CDF for each threshold, and cdfBall is the
document’s CDF formula for the Wasserstein-1 ball, with integrability recording
finite distance. No greatest member exists for the Mathlib exponential law
at any positive rate and radius. The envelope’s own WUVS is outside this check.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology
namespace RMWass

theorem exp_envelope_outside_ball {s r : ℝ → ℝ} {a ε : ℝ} (hε : 0 < ε)
    (hs : ∀ y > a, 0 ≤ s y)
    (hr : ∀ y > a, 0 ≤ r y)
    (heq : ∀ y > a, s y * (y - r y) = ε) :
    ¬ IntegrableOn (fun y => |s y - exp (-y)|) (Ioi a) := by
  intro hi
  let b := max a 1
  have hb : (0 : ℝ) < b := zero_lt_one.trans_le (le_max_right _ _)
  have hi' := hi.mono_set (Ioi_subset_Ioi (le_max_left a 1))
  have hg : IntegrableOn (fun y => |s y - exp (-y)| + exp (-y)) (Ioi b) :=
    hi'.add (integrableOn_exp_neg_Ioi b)
  have hscaled : IntegrableOn (fun y : ℝ => y⁻¹) (Ioi b) := by
    refine (hg.const_mul ε⁻¹).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hay : a < y := (le_max_left a 1).trans_lt hy
    have hypos : 0 < y := hb.trans hy
    have hεy : ε ≤ y * s y := by nlinarith [heq y hay, mul_nonneg (hs y hay) (hr y hay)]
    have hbnd : s y ≤ |s y - exp (-y)| + exp (-y) := by
      linarith [le_abs_self (s y - exp (-y))]
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hypos.le)]
    rw [le_inv_mul_iff₀ hε]
    rw [mul_comm ε, ← div_eq_inv_mul]
    exact ((div_le_iff₀ hypos).mpr (by simpa [mul_comm] using hεy)).trans hbnd
  exact not_integrableOn_Ioi_inv hscaled

theorem exp_quantile_identity_outside_ball {s : ℝ → ℝ} {a ε : ℝ} (hε : 0 < ε)
    (hs : ∀ y > a, 0 < s y ∧ s y ≤ 1)
    (hq : ∀ y > a, log (1 / s y) ≤ y)
    (heq : ∀ y > a, s y * (y - (1 + log (1 / s y))) + exp (-y) = ε) :
    ¬ IntegrableOn (fun y => |s y - exp (-y)|) (Ioi a) := by
  let r := fun y => 1 + log (1 / s y) - exp (-y) / s y
  refine exp_envelope_outside_ball (r := r) hε (fun y hy => (hs y hy).1.le) ?_ ?_
  · intro y hy
    have hspos := (hs y hy).1
    have hlog : 0 ≤ log (1 / s y) := log_nonneg ((le_div_iff₀ hspos).mpr (by simpa using (hs y hy).2))
    have hexp : exp (-y) ≤ s y := by
      calc
        exp (-y) ≤ exp (-log (1 / s y)) := exp_le_exp.mpr (neg_le_neg (hq y hy))
        _ = s y := by rw [exp_neg, exp_log (div_pos one_pos hspos), one_div, inv_inv]
    have hdiv : exp (-y) / s y ≤ 1 := (div_le_one hspos).mpr hexp
    dsimp [r]
    linarith
  · intro y hy
    dsimp [r]
    have hmul := div_mul_cancel₀ (exp (-y)) (hs y hy).1.ne'
    nlinarith [heq y hy, hmul]

/-- A ball member obtained by moving all the mass below a cap to the cutoff. -/
noncomputable def clipped (F : StieltjesFunction ℝ) (T c : ℝ) : StieltjesFunction ℝ where
  toFun x := if x < T then min (F x) c else F x
  mono' := by
    intro x y hxy
    by_cases hy : y < T
    · simp [hy, hxy.trans_lt hy, min_le_min_right c (F.mono hxy)]
    · by_cases hx : x < T
      · simpa [hx, hy] using (min_le_left (F x) c).trans (F.mono hxy)
      · simpa [hx, hy] using F.mono hxy
  right_continuous' := by
    intro x
    by_cases hx : x < T
    · have hcont : ContinuousWithinAt (fun y => min (F y) c) (Ici x) x :=
        (F.right_continuous x).min continuousWithinAt_const
      refine hcont.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy
      exact ite_eq_left (show y < T from hy)
    · refine (F.right_continuous x).congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [not_lt.mpr ((le_of_not_gt hx).trans hy)]

theorem no_largest_cdf_ball (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hzero : ∀ x ≤ 0, cdf μ x = 0)
    (htail : IntegrableOn (fun x => 1 - cdf μ x) (Ioi 1))
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ G : Measure ℝ, IsProbabilityMeasure G ∧
      Integrable (fun x => |cdf μ x - cdf G x|) ∧
      (∀ H : Measure ℝ, IsProbabilityMeasure H →
        Integrable (fun x => |cdf μ x - cdf H x|) →
        (∫ x, |cdf μ x - cdf H x|) ≤ ε → ∀ x, cdf G x ≤ cdf H x) := by
  rintro ⟨G, hG, hi, hgreat⟩
  let k := min (1/2 : ℝ) (ε/2)
  have hk : 0 < k := lt_min (by norm_num) (by linarith)
  have hlower (t : ℝ) (ht : 1 < t) : k / t ≤ 1 - cdf G t := by
    let p := k / t
    let T := t + 1
    have htpos : 0 < t := zero_lt_one.trans ht
    have hp : 0 ≤ p := div_nonneg hk.le htpos.le
    have hple : p ≤ 1 := (div_le_one htpos).mpr ((min_le_left _ _).trans (by linarith))
    let J := clipped (cdf μ) T (1-p)
    have hJ0 : Tendsto J atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      change 0 = if x < T then min (cdf μ x) (1-p) else cdf μ x
      simp [hzero x hx, min_eq_left (sub_nonneg.mpr hple)]
    have hJ1 : Tendsto J atTop (𝓝 1) := by
      refine (tendsto_cdf_atTop μ).congr' ?_
      filter_upwards [eventually_ge_atTop T] with x hx
      change _ = if x < T then _ else _
      rw [ite_eq_right (not_lt.mpr hx)]
    have hJprob : IsProbabilityMeasure J.measure :=
      ⟨by rw [J.measure_univ hJ0 hJ1, sub_zero, ENNReal.ofReal_one]⟩
    have hJcdf := cdf_measure_stieltjesFunction J hJ0 hJ1
    let major : ℝ → ℝ := (Ioc 0 T).indicator (fun _ => p)
    have hmaj : Integrable major := by
      exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const p)
    have hpoint (x : ℝ) : |cdf μ x - J x| ≤ major x := by
      change |cdf μ x - (if x < T then min (cdf μ x) (1-p) else cdf μ x)| ≤ _
      by_cases hx : x ∈ Ioc 0 T
      · rw [show major x = p from indicator_of_mem hx _]
        by_cases hxT : x < T
        · rw [ite_eq_left hxT, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
          rcases le_total (cdf μ x) (1-p) with hh | hh
          · simpa [min_eq_left hh] using hp
          · rw [min_eq_right hh]
            linarith [cdf_le_one μ x]
        · simpa [hxT] using hp
      · rw [show major x = 0 from indicator_of_notMem hx _]
        by_cases hxT : x < T
        · have hx0 : x ≤ 0 := le_of_not_gt (fun h => hx ⟨h, hxT.le⟩)
          simp [hxT, hzero x hx0, min_eq_left (sub_nonneg.mpr hple)]
        · simp [hxT]
    have hint : Integrable (fun x => |cdf μ x - J x|) := by
      apply hmaj.mono' (continuous_abs.measurable.comp ((cdf μ).mono.measurable.sub J.mono.measurable)).aestronglyMeasurable
      exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_abs] using hpoint x
    have hcost : (∫ x, |cdf μ x - J x|) ≤ ε := by
      calc
        _ ≤ ∫ x, major x := integral_mono hint hmaj hpoint
        _ = p * T := by
          have hT : 0 ≤ T := by dsimp [T]; linarith
          simp [major, integral_indicator measurableSet_Ioc, hT, mul_comm]
        _ ≤ ε := by
          dsimp [p, T]
          calc
            k / t * (t + 1) ≤ k / t * (2*t) :=
              mul_le_mul_of_nonneg_left (by linarith) hp
            _ = 2*k := by field_simp
            _ ≤ ε := by linarith [min_le_right (1/2 : ℝ) (ε/2)]
    have hdom := hgreat J.measure hJprob (hJcdf.symm ▸ hint) (hJcdf.symm ▸ hcost) t
    rw [hJcdf] at hdom
    change cdf G t ≤ (if t < T then min (cdf μ t) (1-p) else cdf μ t) at hdom
    rw [ite_eq_left (show t < T by dsimp [T]; linarith)] at hdom
    have hh := hdom.trans (min_le_right (cdf μ t) (1-p))
    linarith
  have hg : IntegrableOn (fun x => |cdf μ x - cdf G x| + (1 - cdf μ x)) (Ioi 1) :=
    hi.integrableOn.add htail
  have hbad : IntegrableOn (fun x : ℝ => x⁻¹) (Ioi 1) := by
    refine (hg.const_mul k⁻¹).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxpos.le), le_inv_mul_iff₀ hk]
    have hh := hlower x hx
    rw [mul_comm, ← div_eq_inv_mul]
    linarith [le_abs_self (cdf μ x - cdf G x)]
  exact not_integrableOn_Ioi_inv hbad

/-- The probability laws at finite CDF distance at most ε from μ. -/
def cdfBall (μ : Measure ℝ) (ε : ℝ) : Set (Measure ℝ) :=
  {G | IsProbabilityMeasure G ∧ Integrable (fun x => |cdf μ x - cdf G x|) ∧
    (∫ x, |cdf μ x - cdf G x|) ≤ ε}

theorem no_largest_exp_ball {rate ε : ℝ} (hrate : 0 < rate) (hε : 0 < ε) :
    ¬ ∃ G ∈ cdfBall (expMeasure rate) ε,
      ∀ H ∈ cdfBall (expMeasure rate) ε, ∀ x, cdf G x ≤ cdf H x := by
  let : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  have hzero (x : ℝ) (hx : x ≤ 0) : cdf (expMeasure rate) x = 0 := by
    rcases hx.lt_or_eq with hx | rfl
    · simp [cdf_expMeasure_eq hrate, not_le.mpr hx]
    · simp [cdf_expMeasure_eq hrate]
  have htail : IntegrableOn (fun x => 1 - cdf (expMeasure rate) x) (Ioi 1) := by
    refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hrate) 1).congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx0 : 0 ≤ x := zero_le_one.trans (le_of_lt (show 1 < x from hx))
    simp [cdf_expMeasure_eq hrate, hx0, neg_mul]
  rintro ⟨G, ⟨hprob, hint, _⟩, hgreat⟩
  exact no_largest_cdf_ball (expMeasure rate) hzero htail hε
    ⟨G, hprob, hint, fun H hH hi hc => hgreat H ⟨hH, hi, hc⟩⟩

#print axioms exp_quantile_identity_outside_ball
#print axioms no_largest_cdf_ball
#print axioms no_largest_exp_ball
end RMWass
