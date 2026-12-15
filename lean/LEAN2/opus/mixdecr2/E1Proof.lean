/-
E1Proof (opus/mixdecr2, 12 Dec 2026): the document's external result (E1) (complete mixability of
laws with a non-increasing density; the 2011 complete-mixability paper, Theorem 2.4 / Corollary 2.9, at m = n) is
proved, in the two forms used by mixdecr:
  * `hypE1open_proof : MixDecr.HypE1open` (density non-increasing on the OPEN interval (a,b),
    possibly unbounded near a; the document's Lemma atomCM with w = 0), and
  * `hypE1_proof : MixDecr.HypE1` (the form of mixdecr/DecrCoupling.lean, closed interval).
For n >= 3 this is `cm_of_shift_mono` (CMLattice: lattice approximation, the combinatorial lemma
of CMDiscrete, and closure under weak convergence, CMClosure). For n = 2 the mean condition forces
the density to be constant on (a,b) and the coupling is (X, a+b-X) (`cm_two`).
-/
import DecrAtom
import CMLattice

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MixDecr2
open MixDecr

section
variable {a b : ℝ} {p : ℝ → ℝ}

theorem wd_Iic (hzero : ∀ x, x ∉ Ioo a b → p x = 0) :
    (volume.withDensity fun x => ENNReal.ofReal (p x)) (Iic a) = 0 := by
  rw [withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic (g := fun _ => (0 : ℝ≥0∞))
      (fun x hx => by rw [hzero x (fun h => absurd h.1 (not_lt.2 hx)), ENNReal.ofReal_zero])]
  simp

theorem wd_Ici (hzero : ∀ x, x ∉ Ioo a b → p x = 0) :
    (volume.withDensity fun x => ENNReal.ofReal (p x)) (Ici b) = 0 := by
  rw [withDensity_apply _ measurableSet_Ici,
    setLIntegral_congr_fun measurableSet_Ici (g := fun _ => (0 : ℝ≥0∞))
      (fun x hx => by rw [hzero x (fun h => absurd h.2 (not_lt.2 hx)), ENNReal.ofReal_zero])]
  simp

/-- translating an interval to the right does not increase its mass -/
theorem shift_mono (hpm : Measurable p) (hanti : AntitoneOn p (Ioo a b))
    (hzero : ∀ x, x ∉ Ioo a b → p x = 0) (hp0 : ∀ x, 0 ≤ p x) {h : ℝ} (hh : 0 < h) {u v : ℝ}
    (hu : a ≤ u) :
    (volume.withDensity fun x => ENNReal.ofReal (p x)) (Ico (u + h) (v + h)) ≤
      (volume.withDensity fun x => ENNReal.ofReal (p x)) (Ico u v) := by
  set F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (p x)
  rw [withDensity_apply _ measurableSet_Ico, withDensity_apply _ measurableSet_Ico,
    ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
    ← lintegral_add_right_eq_self _ h]
  refine lintegral_mono_ae ?_
  filter_upwards [(countable_singleton a).ae_notMem volume] with x hx
  have hxa : x ≠ a := hx
  by_cases hxm : x ∈ Ico u v
  · have hxm' : x + h ∈ Ico (u + h) (v + h) := ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
    rw [indicator_of_mem hxm', indicator_of_mem hxm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hax : a < x := lt_of_le_of_ne (hu.trans hxm.1) (Ne.symm hxa)
    by_cases hxb : x + h < b
    · exact hanti ⟨hax, by linarith⟩ ⟨by linarith, hxb⟩ (by linarith)
    · rw [hzero (x + h) (fun hc => hxb hc.2)]; exact hp0 x
  · have hxm' : x + h ∉ Ico (u + h) (v + h) := fun hc => hxm ⟨by linarith [hc.1], by linarith [hc.2]⟩
    rw [indicator_of_notMem hxm', indicator_of_notMem hxm]

/-- `n = 2`: the mean condition forces the uniform law, coupled by `(X, a+b-X)` -/
theorem cm_two (hab : a < b) (hp0 : ∀ x, 0 ≤ p x) (hpm : Measurable p)
    (hanti : AntitoneOn p (Ioo a b)) (hzero : ∀ x, x ∉ Ioo a b → p x = 0)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (p x)))
    (hmean : a + (b - a) / 2 ≤ ∫ x, x ∂(volume.withDensity fun x => ENNReal.ofReal (p x))) :
    ∃ π : Measure (Fin 2 → ℝ), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun z => z i) = volume.withDensity fun x => ENNReal.ofReal (p x)) ∧
      ∀ᵐ z ∂π, ∑ i, z i = 2 * ∫ x, x ∂(volume.withDensity fun x => ENNReal.ofReal (p x)) := by
  set P := volume.withDensity fun x => ENNReal.ofReal (p x)
  set c : ℝ := (a + b) / 2
  have hzero' : ∀ x, x ∉ Icc a b → p x = 0 := fun x hx => hzero x (fun h => hx (Ioo_subset_Icc_self h))
  have hpi : Integrable p := by
    refine ⟨hpm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp0)]
    have : (∫⁻ x, ENNReal.ofReal (p x)) = P univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [this]; exact measure_lt_top _ _
  have hintP : ∀ g : ℝ → ℝ, ∫ x, g x ∂P = ∫ x in a..b, p x * g x := fun g => by
    rw [int_wd hp0 hpm, int_supp hzero' hab.le]
  have hp1 : ∫ x in a..b, p x = 1 := by
    have := hintP (fun _ => 1)
    simp only [mul_one, integral_const, smul_eq_mul, probReal_univ] at this
    exact this.symm
  have hpint : ∀ u v, IntervalIntegrable p volume u v := fun u v => hpi.intervalIntegrable
  -- the Chebyshev integrand
  set k : ℝ → ℝ := fun x => (x - c) * (p x - p c)
  have hcI : c ∈ Ioo a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hk_le : ∀ x ∈ Ioo a b, k x ≤ 0 := by
    intro x hx
    simp only [k]
    rcases le_total x c with h | h
    · have := hanti hx hcI h; nlinarith
    · have := hanti hcI hx h; nlinarith
  have i1 : IntervalIntegrable (fun x => (x - c) * p x) volume a b :=
    (hpint _ _).continuousOn_mul (continuous_id.sub continuous_const).continuousOn
  have i2 : IntervalIntegrable (fun x => (x - c) * p c) volume a b :=
    (by fun_prop : Continuous fun x : ℝ => (x - c) * p c).intervalIntegrable _ _
  have hkint : IntervalIntegrable k volume a b := by
    have := i1.sub i2
    refine this.congr (fun x _ => ?_)
    show (x - c) * p x - (x - c) * p c = (x - c) * (p x - p c)
    ring
  have hk_eq : ∫ x in a..b, k x = (∫ x, x ∂P) - c := by
    have e1 : ∫ x in a..b, k x = (∫ x in a..b, (x - c) * p x) - ∫ x in a..b, (x - c) * p c := by
      rw [← intervalIntegral.integral_sub i1 i2]
      exact intervalIntegral.integral_congr fun x _ => by simp only [k]; ring
    have e2 : ∫ x in a..b, (x - c) * p c = 0 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right (fun x => x) c, integral_id]
      simp only [c]; ring
    have e3 : ∫ x in a..b, (x - c) * p x = (∫ x in a..b, p x * x) - c * ∫ x in a..b, p x := by
      have j : IntervalIntegrable (fun x => p x * x) volume a b :=
        (hpint _ _).mul_continuousOn continuous_id.continuousOn
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub j
        ((hpint _ _).const_mul c)]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [e1, e2, e3, hp1, hintP (fun x => x)]; ring
  have hk_nonpos : ∫ x in a..b, k x ≤ 0 := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hab.le hkint
      (intervalIntegrable_const (c := (0 : ℝ))) (fun x hx => hk_le x hx)
    simpa using this
  have hmean_eq : ∫ x, x ∂P = c := by
    have h1 : c ≤ ∫ x, x ∂P := by simp only [c]; linarith
    have h2 : (∫ x, x ∂P) - c ≤ 0 := hk_eq ▸ hk_nonpos
    linarith
  have hk0 : ∫ x in a..b, k x = 0 := by rw [hk_eq, hmean_eq]; ring
  -- `k = 0` a.e. on `(a, b]`
  have hkae : ∀ᵐ x ∂(volume.restrict (Ioc a b)), k x = 0 := by
    rw [intervalIntegral.integral_of_le hab.le] at hk0
    have hneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc a b)] fun x => -k x := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(countable_singleton b).ae_notMem volume] with x hx hxm
      have hxb : x ≠ b := hx
      have := hk_le x ⟨hxm.1, lt_of_le_of_ne hxm.2 hxb⟩
      simp only [Pi.zero_apply]; linarith
    have hint : Integrable (fun x => -k x) (volume.restrict (Ioc a b)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hkint).neg
    have h0 : ∫ x in Ioc a b, -k x = 0 := by rw [integral_neg, hk0, neg_zero]
    have := (integral_eq_zero_iff_of_nonneg_ae hneg hint).1 h0
    filter_upwards [this] with x hx
    simpa using hx
  rw [ae_restrict_iff' measurableSet_Ioc] at hkae
  -- the density is a.e. constant on `(a, b)`
  set q : ℝ → ℝ := (Ioo a b).indicator fun _ => p c
  have hPq : P = volume.withDensity fun x => ENNReal.ofReal (q x) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hkae, (countable_singleton c).ae_notMem volume] with x hx hxc
    have hxc' : x ≠ c := hxc
    by_cases hxm : x ∈ Ioo a b
    · have := hx ⟨hxm.1, hxm.2.le⟩
      simp only [k] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hxc'
      · simp only [q, indicator_of_mem hxm]; rw [sub_eq_zero.1 h]
    · simp only [q, indicator_of_notMem hxm]; rw [hzero x hxm]
  have hqsymm : ∀ x, q (a + b - x) = q x := by
    intro x
    simp only [q, indicator, mem_Ioo]
    by_cases hx : a < x ∧ x < b
    · rw [if_pos hx, if_pos ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    · rw [if_neg hx, if_neg (fun hc => hx ⟨by linarith [hc.2], by linarith [hc.1]⟩)]
  have hqm : Measurable q := measurable_const.indicator measurableSet_Ioo
  have hrefl : P.map (fun x => a + b - x) = P := by
    refine Measure.ext fun s hs => ?_
    have hRm : Measurable fun x : ℝ => a + b - x := by fun_prop
    rw [Measure.map_apply hRm hs, hPq, withDensity_apply _ (hRm hs), withDensity_apply _ hs,
      ← lintegral_indicator (hRm hs), ← lintegral_indicator hs,
      ← lintegral_sub_left_eq_self (s.indicator fun x => ENNReal.ofReal (q x)) (a + b)]
    refine lintegral_congr fun x => ?_
    by_cases hx : a + b - x ∈ s
    · rw [indicator_of_mem (show x ∈ (fun x : ℝ => a + b - x) ⁻¹' s from hx), indicator_of_mem hx,
        hqsymm]
    · rw [indicator_of_notMem (show x ∉ (fun x : ℝ => a + b - x) ⁻¹' s from hx),
        indicator_of_notMem hx]
  -- the coupling
  set Fm : ℝ → Fin 2 → ℝ := fun x => ![x, a + b - x]
  have hFm : Measurable Fm := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · exact measurable_id
    · show Measurable fun x : ℝ => a + b - x
      fun_prop
  refine ⟨P.map Fm, (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 hprob, fun i => ?_, ?_⟩
  · rw [Measure.map_map (measurable_pi_apply i) hFm]
    fin_cases i
    · show P.map (fun x => x) = P
      exact Measure.map_id
    · show P.map (fun x => a + b - x) = P
      exact hrefl
  · rw [ae_map_iff hFm.aemeasurable (measurableSet_eq_fun
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)]
    refine Eventually.of_forall fun x => ?_
    rw [Fin.sum_univ_two, hmean_eq]
    simp only [Fm, c, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end

/-- **(E1) is true**, open-interval form (`MixDecr.HypE1open`, as stated in mixdecr/DecrMain.lean). -/
theorem hypE1open_proof : HypE1open := by
  intro n hn a b p hab hp0 hpm hanti hzero hprob hmean
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · obtain rfl : n = 2 := by omega
    have := cm_two hab hp0 hpm hanti hzero hprob (by simpa using hmean)
    simpa using this
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    have hd : 2 ≤ d := by omega
    set P := volume.withDensity fun x => ENNReal.ofReal (p x)
    have hlo : P (Iic a) = 0 := wd_Iic hzero
    have hhib : P (Ici b) = 0 := wd_Ici hzero
    have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hmean' : a + (b - a) / ((d : ℝ) + 1) ≤ ∫ x, x ∂P := by
      have := hmean; push_cast at this; exact this
    have hba : 0 < (b - a) / ((d : ℝ) + 1) := div_pos (by linarith) hd0
    have hb' : b ≤ a + ((d : ℝ) + 1) * ((∫ x, x ∂P) - a) := by
      have : (b - a) / ((d : ℝ) + 1) ≤ (∫ x, x ∂P) - a := by linarith
      rw [div_le_iff₀ hd0] at this
      linarith
    have hint : Integrable (fun x : ℝ => x) P := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable (max |a| |b|) ?_
      have h1 : ∀ᵐ x ∂P, a < x := by
        rw [ae_iff]; exact measure_mono_null (fun x (hx : ¬ a < x) => (not_lt.1 hx : x ≤ a)) hlo
      have h2 : ∀ᵐ x ∂P, x < b := by
        rw [ae_iff]; exact measure_mono_null (fun x (hx : ¬ x < b) => (not_lt.1 hx : b ≤ x)) hhib
      filter_upwards [h1, h2] with x hx1 hx2
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs_abs hx1.le hx2.le
    obtain ⟨ρ, hρp, hρm, hρs⟩ := cm_of_shift_mono hd (P := P) (a := a) (μ := ∫ x, x ∂P)
      (by linarith) hint rfl hlo (measure_mono_null (Ici_subset_Ici.2 hb') hhib)
      (fun h hh u v hu _ => shift_mono hpm hanti hzero hp0 hh hu)
    refine ⟨ρ, hρp, hρm, ?_⟩
    filter_upwards [hρs] with z hz
    rw [hz]; push_cast; ring

/-- **(E1) is true**, in the form of mixdecr/DecrCoupling.lean (`MixDecr.HypE1`). -/
theorem hypE1_proof : HypE1 := hypE1_of_open hypE1open_proof

end MixDecr2

#print axioms MixDecr2.hypE1open_proof
#print axioms MixDecr2.hypE1_proof
