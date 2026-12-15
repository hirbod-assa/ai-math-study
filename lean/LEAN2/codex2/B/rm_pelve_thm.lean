/-
# rm:pelve:thm
A continuous candidate π with strictly increasing y/π(y) is attainable iff
the integral of 1/(y π(y)) diverges at zero. This file checks divergence for
bounded candidates and attainment for π≡2 in the quantile formulation.
affineTail is the decreasing uniform-tail quantile on (0,1], and averageTail
is Expected Shortfall via the interval integral. Attainment is certified as
the quantile identity, with the probability-law realization supplied by
Lebesgue measure restricted to [0,1]. The delay-equation criterion for general curves
and its asymptotic examples are outside this check. The powerTail example adds
the quantile identity for f(s) = −s^r and π = (r+1)^(1/r) for every r>0.
Only the affine example is identified with a probability-law quantile in Lean.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Probability.CDF
import Mathlib.Tactic.NormNum

open MeasureTheory Set
namespace RMPelve

noncomputable def affineTail (s : ℝ) : ℝ := 1 - s

noncomputable def averageTail (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..y, f x) / y

theorem affine_tail_attains_two :
    ContinuousOn affineTail (Ioc 0 1) ∧ StrictAntiOn affineTail (Ioc 0 1) ∧
    IntegrableOn affineTail (Ioc 0 1) ∧
    ∀ y ∈ Ioc (0 : ℝ) 1, averageTail affineTail y = affineTail (y / 2) := by
  have hc : Continuous affineTail := continuous_const.sub continuous_id
  refine ⟨hc.continuousOn, ?_, ?_, ?_⟩
  · intro x _ y _ hxy
    exact sub_lt_sub_left hxy 1
  · exact (hc.intervalIntegrable 0 1).1
  · intro y hy
    unfold averageTail affineTail
    change (∫ x in (0 : ℝ)..y, 1 - id x) / y = 1 - y / 2
    rw [intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable 0 y : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 y)
      (continuous_id.intervalIntegrable 0 y : IntervalIntegrable (fun x : ℝ => x) volume 0 y),
      intervalIntegral.integral_const]
    change ((y - 0) • (1 : ℝ) - ∫ x in (0 : ℝ)..y, x) / y = 1 - y / 2
    rw [integral_id]
    simp only [sub_zero, smul_eq_mul, mul_one, zero_pow (by decide : 2 ≠ 0)]
    field_simp [hy.1.ne']

theorem bounded_candidate_diverges (π : ℝ → ℝ) {B : ℝ}
    (hπ : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < π y ∧ π y ≤ B) :
    ¬ IntegrableOn (fun y => (y * π y)⁻¹) (Ioo (0 : ℝ) 1) := by
  intro hi
  have h : IntegrableOn (fun y : ℝ => y⁻¹) (Ioo (0 : ℝ) 1) := by
    refine (hi.const_mul B).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hpos := (hπ y hy).1
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hy.1.le), ← div_eq_mul_inv,
      ← one_div, div_le_div_iff₀ hy.1 (mul_pos hy.1 hpos)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hπ y hy).2 hy.1.le
  have hpow : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) := by
    simpa only [Real.rpow_neg_one] using h
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hpow)

noncomputable def uniformLoss : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniformLoss := by
  constructor
  simp [uniformLoss, Real.volume_Icc]

theorem uniform_cdf_on_unit (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf uniformLoss x = x := by
  rw [ProbabilityTheory.cdf_eq_real, uniformLoss, measureReal_restrict_apply measurableSet_Iic]
  have hset : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
    ext z
    constructor
    · exact fun hz => ⟨hz.2.1, hz.1⟩
    · exact fun hz => ⟨hz.2, hz.1, hz.2.trans hx.2⟩
  rw [hset, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx.1]

theorem affine_tail_uniform_quantile (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsLeast {x | 1 - s ≤ ProbabilityTheory.cdf uniformLoss x} (affineTail s) := by
  have hq : affineTail s ∈ Icc (0 : ℝ) 1 := by
    exact ⟨sub_nonneg.mpr hs.2.le, sub_le_self _ hs.1.le⟩
  refine ⟨by rw [show affineTail s = 1 - s by rfl] at hq; simp [affineTail, uniform_cdf_on_unit _ hq],
    ?_⟩
  intro x hx
  change 1 - s ≤ ProbabilityTheory.cdf uniformLoss x at hx
  change 1 - s ≤ x
  by_cases hx0 : 0 ≤ x
  · by_cases hx1 : x ≤ 1
    · rwa [uniform_cdf_on_unit _ ⟨hx0, hx1⟩] at hx
    · exact hq.2.trans (le_of_not_ge hx1)
  · have hc := (ProbabilityTheory.monotone_cdf uniformLoss) (le_of_not_ge hx0)
    rw [uniform_cdf_on_unit 0 ⟨le_rfl, zero_le_one⟩] at hc
    exact False.elim ((not_le_of_gt (sub_pos.mpr hs.2)) (hx.trans hc))

#print axioms affine_tail_attains_two
#print axioms bounded_candidate_diverges
#print axioms affine_tail_uniform_quantile
end RMPelve

namespace RMPelve

noncomputable def powerTail (r s : ℝ) : ℝ := -(s ^ r)
noncomputable def powerCurve (r : ℝ) : ℝ := (r+1) ^ (1/r)

theorem power_tail_constant_curve {r : ℝ} (hr : 0 < r) :
    1 < powerCurve r ∧ ContinuousOn (powerTail r) (Ioc 0 1) ∧
    StrictAntiOn (powerTail r) (Ioc 0 1) ∧ IntegrableOn (powerTail r) (Ioc 0 1) ∧
    ∀ y ∈ Ioc (0 : ℝ) 1,
      averageTail (powerTail r) y = powerTail r (y / powerCurve r) := by
  have hc : Continuous (powerTail r) := (Real.continuous_rpow_const (by linarith)).neg
  have hp : 1 < powerCurve r := Real.one_lt_rpow (by linarith) (one_div_pos.mpr hr)
  refine ⟨hp, hc.continuousOn, ?_, (hc.intervalIntegrable 0 1).1, ?_⟩
  · intro x hx y _ hxy
    exact neg_lt_neg (Real.rpow_lt_rpow hx.1.le hxy hr)
  · intro y hy
    unfold averageTail powerTail
    rw [intervalIntegral.integral_neg, integral_rpow (Or.inl (show -1 < r by linarith)),
      Real.zero_rpow (show r+1 ≠ 0 by linarith), sub_zero,
      Real.rpow_add_one hy.1.ne', Real.div_rpow hy.1.le (by linarith)]
    have he : powerCurve r ^ r = r+1 := by
      unfold powerCurve
      rw [← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hr.ne', Real.rpow_one]
    rw [he]
    field_simp [hy.1.ne', show r+1 ≠ 0 by linarith]

#print axioms power_tail_constant_curve
end RMPelve
