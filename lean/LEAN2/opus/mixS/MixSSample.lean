/-
MixSSample (opus/mixS, 12 Dec 2026): the quantile function of a law on a bounded interval and
systematic sampling from it.

Document: APPROACH/proofs/dep.tex, conventions (Q1)-(Q3) and Lemma depP:mix:weak-syst (a), (b), in
the form used by the core lemma ("for a law D on [0,L] and N ≥ 1, with U uniform on (0,1) and
P_i = Q_D((i+U)/N), the intensity of (P_0,...,P_{N-1}) is N D and |Σ P_i - N mean(D)| ≤ L").

* `qf D = EqUniformLaw.quantile D` (lower quantile on (0,1), 0 outside).
* `BLaw D L`: `D` is a probability law with `D((-∞,0)) = 0` and `D((L,∞)) = 0`.
* `qf_nonneg`, `qf_le`, `qf_mono`, `lintegral_qf` (law of `Q_D(U)` is `D`), `integral_qf`
  (`∫_0^1 Q_D = mean D`).
* `sys_intensity_qf` (part (a)), `sys_bound` (part (b) with `l = 0`, `r = L`),
  `sys_integral` (`E Σ_i P_i = N mean D`).
* `measurable_qf_param`: `(θ, u) ↦ Q_{D_θ}(u)` is jointly measurable when every `θ ↦ D_θ((-∞,t])` is.
-/
import MixSConf

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixWeak MixSys

/-- the (lower) quantile function -/
noncomputable def qf (D : Measure ℝ) : ℝ → ℝ := EqUniformLaw.quantile D

/-- a probability law on `[0, L]` -/
structure BLaw (D : Measure ℝ) (L : ℝ) : Prop where
  prob : IsProbabilityMeasure D
  nonneg : D (Iio 0) = 0
  le : D (Ioi L) = 0

theorem qf_out {D : Measure ℝ} {u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) : qf D u = 0 := by
  simp [qf, EqUniformLaw.quantile, hu]

theorem qf_le_iff (D : Measure ℝ) {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    qf D u ≤ x ↔ u ≤ cdf D x := EqUniformLaw.quantile_le D hu

theorem measurable_qf (D : Measure ℝ) : Measurable (qf D) := EqUniformLaw.measurable_quantile D

theorem BLaw.cdf_neg {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) {x : ℝ} (hx : x < 0) : cdf D x = 0 := by
  have := hD.prob
  rw [cdf_eq_real, measureReal_def]
  have : D (Iic x) = 0 := measure_mono_null (fun y hy => lt_of_le_of_lt (mem_Iic.1 hy) hx) hD.nonneg
  simp [this]

theorem BLaw.cdf_L {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) : cdf D L = 1 := by
  have := hD.prob
  rw [cdf_eq_real, measureReal_def]
  have h : D (Iic L) = 1 := by
    rw [← compl_Ioi, prob_compl_eq_one_iff measurableSet_Ioi]
    exact hD.le
  simp [h]

theorem qf_nonneg {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) (u : ℝ) : 0 ≤ qf D u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · by_contra h
    push Not at h
    have h1 : qf D u ≤ qf D u / 2 := by linarith
    have h2 := (qf_le_iff D hu).1 h1
    rw [hD.cdf_neg (by linarith)] at h2
    linarith [hu.1]
  · rw [qf_out hu]

theorem qf_le {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    qf D u ≤ L := (qf_le_iff D hu).2 (by rw [hD.cdf_L]; exact hu.2.le)

theorem qf_le' {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) (hL : 0 ≤ L) (u : ℝ) : qf D u ≤ L := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · exact qf_le hD hu
  · rw [qf_out hu]; exact hL

theorem qf_mono (D : Measure ℝ) : MonotoneOn (qf D) (Ioo 0 1) := by
  intro u hu v hv huv
  exact (qf_le_iff D hu).2 ((huv).trans ((qf_le_iff D hv).1 le_rfl))

theorem BLaw.L_nonneg {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) : 0 ≤ L :=
  (qf_nonneg hD (1 / 2)).trans (qf_le hD ⟨by norm_num, by norm_num⟩)

theorem map_qf {D : Measure ℝ} [IsProbabilityMeasure D] : Lu.map (qf D) = D :=
  EqUniformLaw.quantile_map D

theorem lintegral_qf {D : Measure ℝ} [IsProbabilityMeasure D] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f (qf D u) ∂Lu = ∫⁻ x, f x ∂D := by
  rw [← lintegral_map hf (measurable_qf D), map_qf]

theorem BLaw.integrable {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) : Integrable (fun x : ℝ => x) D := by
  have := hD.prob
  have hb : ∀ᵐ x ∂D, ‖x‖ ≤ L := by
    have h1 : ∀ᵐ x ∂D, x ∉ Iio 0 := measure_eq_zero_iff_ae_notMem.1 hD.nonneg
    have h2 : ∀ᵐ x ∂D, x ∉ Ioi L := measure_eq_zero_iff_ae_notMem.1 hD.le
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [mem_Iio, not_lt, mem_Ioi, not_lt] at hx1 hx2
    rw [Real.norm_eq_abs, abs_of_nonneg hx1]; exact hx2
  exact Integrable.of_bound (by fun_prop) L hb

theorem integrableOn_qf {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) : Integrable (qf D) Lu := by
  have := hD.prob
  refine Integrable.of_bound (measurable_qf D).aestronglyMeasurable L (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (qf_nonneg hD u)]
  exact qf_le' hD hD.L_nonneg u

theorem integral_qf {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) :
    ∫ u, qf D u ∂Lu = ∫ x, x ∂D := by
  have := hD.prob
  have h := integral_map (μ := Lu) (measurable_qf D).aemeasurable (f := fun x : ℝ => x)
    aestronglyMeasurable_id
  rw [map_qf] at h
  exact h.symm

theorem intervalIntegral_qf {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) :
    ∫ u in (0 : ℝ)..1, qf D u = ∫ x, x ∂D := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_qf hD]
  exact (setIntegral_congr_set Ioo_ae_eq_Ioc).symm

theorem intervalIntegrable_qf {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) (a b : ℝ) :
    IntervalIntegrable (qf D) volume a b := by
  refine (intervalIntegrable_iff).2 ?_
  refine Measure.integrableOn_of_bounded (M := L) ?_ (measurable_qf D).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  · exact (measure_mono (Set.uIoc_subset_uIcc)).trans_lt measure_Icc_lt_top |>.ne
  · rw [Real.norm_eq_abs, abs_of_nonneg (qf_nonneg hD u)]; exact qf_le' hD hD.L_nonneg u

/-- **Lemma depP:mix:weak-syst (a)** for the quantile of `D`: intensity `N D`. -/
theorem sys_intensity_qf {D : Measure ℝ} [IsProbabilityMeasure D] (N : ℕ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ v, ∑ k ∈ Finset.range N, f (qf D ((v + k) / N)) ∂Lu = (N : ℝ≥0∞) * ∫⁻ x, f x ∂D := by
  have h := sys_intensity01 N (hf.comp (measurable_qf D))
  rw [show (∫⁻ v, ∑ k ∈ Finset.range N, f (qf D ((v + k) / N)) ∂Lu) =
    ∫⁻ v in Ioo (0 : ℝ) 1, ∑ k ∈ Finset.range N, (f ∘ qf D) ((v + k) / N) from rfl, h]
  congr 1
  exact lintegral_qf hf

/-- **Lemma depP:mix:weak-syst (b)** with `l = 0`, `r = L`. -/
theorem sys_bound {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) {N : ℕ} (hN : 1 ≤ N) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    |∑ k ∈ Finset.range N, qf D ((v + k) / N) - N * ∫ x, x ∂D| ≤ L := by
  have hL := hD.L_nonneg
  have hmono := qf_mono D
  have h01 : ∀ x ∈ Ioo (0 : ℝ) (0 + 1), x ∈ Ioo (0 : ℝ) 1 := fun x hx => by simpa using hx
  -- lower half
  have hlow := sys_lower (Q := qf D) (l := 0) (w := 1) (H := L) one_pos hv N
    (fun x hx y hy hxy => hmono (h01 x hx) (h01 y hy) hxy) (fun x _ => qf_nonneg hD x)
    (fun x hx => qf_le hD (h01 x hx)) hL (by simpa using intervalIntegrable_qf hD 0 1)
  simp only [zero_add, one_mul, div_one] at hlow
  rw [intervalIntegral_qf hD] at hlow
  -- upper half by reflection
  set Q' : ℝ → ℝ := fun x => L - qf D (1 - x) with hQ'
  have hii : IntervalIntegrable (fun x => qf D (1 - x)) volume 0 1 := by
    have h := (intervalIntegrable_qf hD 0 1).comp_sub_left 1
    simp only [sub_zero, sub_self] at h
    exact h.symm
  have hv' : 1 - v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hrefl : ∀ x ∈ Ioo (0 : ℝ) 1, 1 - x ∈ Ioo (0 : ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hup := sys_lower (Q := Q') (l := 0) (w := 1) (H := L) one_pos hv' N
    (fun x hx y hy hxy => by
      simp only [hQ']
      have := hmono (hrefl y (h01 y hy)) (hrefl x (h01 x hx)) (by linarith)
      linarith)
    (fun x hx => by simp only [hQ']; linarith [qf_le hD (hrefl x (h01 x hx))])
    (fun x hx => by simp only [hQ']; linarith [qf_nonneg hD (1 - x)]) hL
    (by simp only [zero_add]; exact intervalIntegrable_const.sub hii)
  simp only [zero_add, one_mul, div_one] at hup
  have hint' : ∫ x in (0 : ℝ)..1, Q' x = L - ∫ x, x ∂D := by
    simp only [hQ']
    rw [intervalIntegral.integral_sub intervalIntegrable_const hii,
      intervalIntegral.integral_comp_sub_left (fun x => qf D x), intervalIntegral.integral_const]
    simp [intervalIntegral_qf hD]
  rw [hint'] at hup
  have hsum : ∑ k ∈ Finset.range N, Q' ((1 - v + k) / N) =
      N * L - ∑ k ∈ Finset.range N, qf D ((v + k) / N) := by
    simp only [hQ']
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    rw [← Finset.sum_range_reflect (fun k => qf D ((v + k) / N)) N]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < N := Finset.mem_range.1 hk
    congr 1
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp
    push_cast
    ring
  rw [hsum] at hup
  rw [abs_le]
  constructor <;> nlinarith

/-- `E Σ_k Q_D((V+k)/N) = N mean D` -/
theorem sys_integral {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) (N : ℕ) :
    Integrable (fun v => ∑ k ∈ Finset.range N, qf D ((v + k) / N)) Lu ∧
    ∫ v, ∑ k ∈ Finset.range N, qf D ((v + k) / N) ∂Lu = N * ∫ x, x ∂D := by
  have h := sys_mean (F := qf D) (qf_nonneg hD) (measurable_qf D) (integrableOn_qf hD) N
  refine ⟨h.1, ?_⟩
  rw [show (∫ v, ∑ k ∈ Finset.range N, qf D ((v + k) / N) ∂Lu) =
    ∫ v in Ioo (0 : ℝ) 1, ∑ k ∈ Finset.range N, qf D ((v + k) / N) from rfl, h.2]
  congr 1
  exact integral_qf hD

/-- joint measurability of a parametric quantile function -/
theorem measurable_qf_param {Θ : Type*} [MeasurableSpace Θ] {D : Θ → Measure ℝ}
    (hprob : ∀ θ, IsProbabilityMeasure (D θ)) (hD : ∀ t, Measurable fun θ => D θ (Iic t)) :
    Measurable fun p : Θ × ℝ => qf (D p.1) p.2 := by
  refine measurable_of_Iic fun x => ?_
  have hc : Measurable fun θ => cdf (D θ) x := by
    have : (fun θ => cdf (D θ) x) = fun θ => (D θ (Iic x)).toReal := by
      funext θ; have := hprob θ; rw [cdf_eq_real, measureReal_def]
    rw [this]; exact ENNReal.measurable_toReal.comp (hD x)
  have he : (fun p : Θ × ℝ => qf (D p.1) p.2) ⁻¹' Iic x =
      ({p : Θ × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} ∩ {p | p.2 ≤ cdf (D p.1) x}) ∪
        ({p : Θ × ℝ | p.2 ∉ Ioo (0 : ℝ) 1} ∩ {_p | 0 ≤ x}) := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_setOf_eq]
    by_cases hu : p.2 ∈ Ioo (0 : ℝ) 1
    · rw [qf_le_iff _ hu]; simp [hu]
    · rw [qf_out hu]; simp [hu]
  rw [he]
  refine MeasurableSet.union ?_ ?_
  · exact (measurableSet_Ioo.preimage measurable_snd).inter
      (measurableSet_le measurable_snd (hc.comp measurable_fst))
  · exact (measurableSet_Ioo.preimage measurable_snd).compl.inter
      (by by_cases h : 0 ≤ x <;> simp [h])

end MixSO

#print axioms MixSO.sys_bound
#print axioms MixSO.sys_intensity_qf
#print axioms MixSO.sys_integral
#print axioms MixSO.measurable_qf_param
