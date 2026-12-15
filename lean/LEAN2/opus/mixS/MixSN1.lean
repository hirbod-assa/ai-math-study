/-
MixSN1 (opus/mixS, 12 Dec 2026): case (N1) of Lemma depP:mix:sharp-thmS (APPROACH/proofs/dep.tex,
"Proof of Lemma depP:mix:sharp-thmS, case (N1)").

If the atoms of `G` are not contained in one progression `a + hℤ`, then for every `ε > 0`
Lemma depP:mix:sharp-lem-group and the absorber lemma (`MixS.absorber_of_nonlattice`, haiku/mixS2,
copied unchanged) give atoms `α_1 < ... < α_J` of `G` forming an `ε`-absorber with a constant `R*`.
With `a_j = G({α_j})/2` (the document takes `a_j = G({α_j})`; halving keeps `Σ a_j ≤ 1/2 < 1`, which
the core lemma of MixSCore.lean requires), `A = Σ_j a_j δ_{α_j} ≤ G`, `L_0 = α_J` and the core lemma
(`core_lemma`) the abstract core property `CoreProp` holds, so `AbsorberData G ε` exists
(`absorberData_N1`), and `quantS_N1` follows from `quantS_of_absorber`.
-/
import MixSThresh

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

theorem Aat_smul {J : ℕ} (α a : Fin J → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Aat α (fun j => t * a j) = ENNReal.ofReal t • Aat α a := by
  unfold Aat
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ENNReal.ofReal_mul ht]

/-- a positive mean of `G` given `Y ≤ L_0` -/
theorem mref_pos {G : Measure ℝ} (hG : LossLaw G) {u L0 : ℝ} (hu : 0 < u) (huL : u ≤ L0)
    (hpos : 0 < G.real (Ioc u L0)) (hp : 0 < G.real (Iic L0)) : 0 < ∫ y, y ∂(nrm G L0) := by
  have := hG.prob
  rw [nrm_mean hG]
  refine div_pos ?_ hp
  have h1 : ∫ y in Ioc u L0, y ∂G ≤ ∫ y in Iic L0, y ∂G := by
    refine setIntegral_mono_set (integrableOn_id hG _) ?_ (ae_of_all _ Ioc_subset_Iic_self)
    filter_upwards [ae_restrict_of_ae hG.ae_nonneg] with y hy using hy
  have h2 : u * G.real (Ioc u L0) ≤ ∫ y in Ioc u L0, y ∂G := by
    have h := setIntegral_mono_on (integrableOn_const (C := u) (measure_ne_top G _))
      (integrableOn_id hG (Ioc u L0)) measurableSet_Ioc fun y hy => le_of_lt hy.1
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  have := mul_pos hu hpos
  linarith

theorem atom_nonneg {G : Measure ℝ} (hG : LossLaw G) {x : ℝ} (hx : x ∈ atomsOf G) : 0 ≤ x := by
  by_contra h
  push Not at h
  exact hx (measure_mono_null (fun y hy => by rw [mem_singleton_iff.1 hy]; exact h) hG.nonneg)

/-- **absorber data in case (N1)** -/
theorem absorberData_N1 {G : Measure ℝ} (hG : LossLaw G)
    (hN1 : ¬ ∃ a h : ℝ, 0 < h ∧ atomsOf G ⊆ {x | ∃ k : ℤ, x = a + h * k}) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (AbsorberData G ε) := by
  have := hG.prob
  obtain ⟨J, hJ, α, hmono, hatom, R, habs⟩ := absorber_of_nonlattice hN1 hε
  have hinj : Function.Injective α := hmono.injective
  set a : Fin J → ℝ := fun j => G.real {α j} / 2 with ha
  have hα0 : ∀ j, 0 ≤ α j := fun j => atom_nonneg hG (hatom j)
  have hapos : ∀ j, 0 < a j := by
    intro j
    have h := hatom j
    have : 0 < G.real {α j} := by
      rw [measureReal_def]; exact ENNReal.toReal_pos h (measure_ne_top _ _)
    simp only [ha]; linarith
  have hasum : asum a ≤ 1 / 2 := by
    have e : asum a = (∑ j, G.real {α j}) / 2 := by
      simp only [asum, ha, Finset.sum_div]
    rw [e]
    have h1 : ∑ j, G.real {α j} = G.real ↑(Finset.univ.image α) := by
      rw [measureReal_def, ← sum_measure_singleton, Finset.sum_image (by intro x _ y _ h; exact hinj h),
        ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
      rfl
    have h2 : G.real ↑(Finset.univ.image α) ≤ 1 := measureReal_le_one
    linarith
  have hAG : Aat α a ≤ G := by
    classical
    rw [Measure.le_iff]; intro s hs
    rw [Aat_apply α a hs]
    calc ∑ j, ENNReal.ofReal (a j) * s.indicator 1 (α j)
        ≤ ∑ j, G {α j} * s.indicator 1 (α j) := by
          gcongr with j
          rw [← ENNReal.ofReal_toReal (measure_ne_top G {α j})]
          exact ENNReal.ofReal_le_ofReal (by simp only [ha, measureReal_def]; linarith [ENNReal.toReal_nonneg (a := G {α j})])
      _ = ∑ j ∈ Finset.univ.filter (fun j => α j ∈ s), G {α j} := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : α j ∈ s <;> simp [h]
      _ = G ↑((Finset.univ.filter (fun j => α j ∈ s)).image α) := by
          rw [← sum_measure_singleton, Finset.sum_image (by intro x _ y _ h; exact hinj h)]
      _ ≤ G s := measure_mono (by intro x hx; simp at hx; obtain ⟨j, hj, rfl⟩ := hx; exact hj)
  set i0' := i0 hJ
  set i1' := i1 hJ
  have h01 : i0' < i1' := by
    show (⟨0, by omega⟩ : Fin J) < ⟨J - 1, by omega⟩
    exact Fin.mk_lt_mk.2 (by omega)
  have hle1 : ∀ j, α j ≤ α i1' := fun j => hmono.monotone (Fin.mk_le_mk.2 (by have := j.isLt; simp [i1']; omega))
  have hspread : 0 < α i1' - α i0' := by linarith [hmono h01]
  set L0 := α i1' with hL0def
  have hL0 : 0 < L0 := lt_of_le_of_lt (hα0 i0') (hmono h01)
  have hAL : Aat α a (Ioi L0) = 0 := by
    rw [Aat_apply α a measurableSet_Ioi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [indicator_of_notMem (show α j ∉ Ioi L0 from fun h => absurd (hle1 j) (not_le.2 h)), mul_zero]
  have hGL0 : 0 < G.real {L0} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (hatom i1') (measure_ne_top _ _)
  have hpL0 : 0 < G.real (Iic L0) :=
    hGL0.trans_le (measureReal_mono (singleton_subset_iff.2 (mem_Iic.2 le_rfl)) (measure_ne_top _ _))
  have hmref : 0 < ∫ y, y ∂(nrm G L0) := by
    refine mref_pos hG (u := L0 / 2) (by linarith) (by linarith) ?_ hpL0
    exact hGL0.trans_le (measureReal_mono (singleton_subset_iff.2 ⟨by linarith, le_rfl⟩)
      (measure_ne_top _ _))
  set amin := Finset.univ.inf' ⟨i0', Finset.mem_univ _⟩ a with hamin
  have hamin_le : ∀ j, amin ≤ a j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  have hamin_pos : 0 < amin := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' ⟨i0', Finset.mem_univ i0'⟩ a
    rw [hamin, hj]; exact hapos j
  set dinv := 1 / (α i1' - α i0') with hdinv
  refine ⟨⟨Aat α a, L0, R, amin, dinv, hAG, hAL, ?_, hL0, hpL0, hmref, hamin_pos,
    div_nonneg zero_le_one hspread.le⟩⟩
  -- the core property, from the core lemma
  intro B L t m hB hLL hLm htm hBI hBm ht0 ht1 hdom hthr
  have H : CoreHyp (Θ := ℝ) hJ ε R dinv m B L (fun _ => α) (fun x j => t x * a j) := {
    blaw := hB
    mB := hBI
    mmean := hBm
    mα := measurable_const
    ma := by
      rw [measurable_pi_iff]; intro j; exact htm.mul_const _
    α0 := fun _ j => hα0 j
    αL := fun x j => (hle1 j).trans (hLL x)
    spread := fun _ => hspread
    dinv_ge := fun _ => le_rfl
    a0 := fun x j => mul_pos (ht0 x) (hapos j)
    a1 := fun x => by
      have e : asum (fun j => t x * a j) = t x * asum a := by
        simp only [asum, Finset.mul_sum]
      rw [e]
      have h0 : 0 ≤ asum a := Finset.sum_nonneg (fun j _ => (hapos j).le)
      nlinarith [ht1 x, ht0 x]
    dom := fun x => by rw [Aat_smul α a (ht0 x).le]; exact hdom x
    absorb := fun _ m' y hy hR => habs m' y hy hR
    big := fun x j => by
      have h1 := hthr x
      have h2 : (m : ℝ) * t x * amin ≤ m * (t x * a j) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hamin_le j) (mul_nonneg (Nat.cast_nonneg _) (ht0 x).le)
      linarith }
  obtain ⟨hZ, hc⟩ := core_lemma H
  exact ⟨(ℝ × ℝ) × ℝ, inferInstance, ρ3, inferInstance, coreCfg hJ ε m B (fun _ => α)
    (fun x j => t x * a j), hZ, hc⟩

end MixSO

#print axioms MixSO.absorberData_N1
