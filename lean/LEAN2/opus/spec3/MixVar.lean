/-
# rm:spec:thm -- the VaR of a mixture.

If `F` and `G` have the same `β`-quantile `z` (`0 < β < 1`) then so has every
mixture `H` of them (this is the step "a mixture H of two laws with the same
quantiles α_i has those quantiles" in the upper bound of rm:spec:thm).
-/

import Mathlib
import Core
import Mix

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace RMC

noncomputable def indF (z : ℝ) : ℝ → ℝ≥0∞ := (Iic z).indicator (fun _ => (1:ℝ≥0∞))

lemma indF_meas (z : ℝ) : Measurable (indF z) := measurable_const.indicator measurableSet_Iic

lemma lintegral_Iic_ind {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    ∫⁻ u in Ioc (0:ℝ) 1, (Iic b).indicator (fun _ => (1:ℝ≥0∞)) u = ENNReal.ofReal b := by
  rw [lintegral_indicator measurableSet_Iic, setLIntegral_const, one_mul,
    Measure.restrict_apply' measurableSet_Ioc]
  have : Iic b ∩ Ioc (0:ℝ) 1 = Ioc 0 b := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h3⟩; exact ⟨h3, h2, h3.trans hb.2⟩
  rw [this, Real.volume_Ioc, sub_zero]

lemma lawExp_ind (F : Ms) {β : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) :
    lawExp F (indF (F.Q β)) = ENNReal.ofReal β := by
  rw [← lintegral_Iic_ind hβ]
  unfold lawExp
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have hiff : F.Q u ≤ F.Q β ↔ u ≤ β := F.strictMonoOn.le_iff_le hu' hβ
  by_cases h : u ≤ β
  · have h2 : F.Q u ≤ F.Q β := hiff.2 h
    simp [indF, Set.indicator, h, h2]
  · have h2 : ¬ F.Q u ≤ F.Q β := fun hh => h (hiff.1 hh)
    simp [indF, Set.indicator, h, h2]

lemma Ms.exists_delta (F : Ms) {β : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ Icc (0:ℝ) 1, |u - β| < δ → |F.Q u - F.Q β| < ε := by
  have hcont : ContinuousWithinAt F.Q (Icc 0 1) β := F.contOn β hβ
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, h⟩ := hcont ε hε
  refine ⟨δ, hδ, fun u hu hd => ?_⟩
  have := h hu (by rwa [Real.dist_eq])
  rwa [Real.dist_eq] at this

theorem mix_var {H F G : Ms} {a β : ℝ} (hmix : IsMix H F G a) (ha0 : 0 < a) (ha1 : a < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hFG : F.Q β = G.Q β) : H.Q β = F.Q β := by
  have hβ : β ∈ Icc (0:ℝ) 1 := ⟨hβ0.le, hβ1.le⟩
  have hLH : lawExp H (indF (F.Q β)) = ENNReal.ofReal β := by
    rw [hmix _ (indF_meas (F.Q β)), lawExp_ind F hβ, hFG, lawExp_ind G hβ,
      ← ENNReal.ofReal_mul ha0.le, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 1 - a by linarith),
      ← ENNReal.ofReal_add (mul_nonneg ha0.le hβ0.le)
        (mul_nonneg (show (0:ℝ) ≤ 1 - a by linarith) hβ0.le)]
    congr 1; ring
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- H.Q β < F.Q β
    obtain ⟨δ, hδ, hδ'⟩ := H.exists_delta hβ (sub_pos.2 hlt)
    have hm0 : 0 < min (δ/2) (1 - β) := lt_min (by linarith) (by linarith)
    have hm1 : min (δ/2) (1 - β) ≤ δ/2 := min_le_left _ _
    have hm2 : min (δ/2) (1 - β) ≤ 1 - β := min_le_right _ _
    have hu1I : β + min (δ/2) (1 - β) ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hdist : |β + min (δ/2) (1 - β) - β| < δ := by
      rw [add_sub_cancel_left, abs_of_pos hm0]; linarith
    have hHu1 : H.Q (β + min (δ/2) (1 - β)) < F.Q β := by
      have := hδ' _ hu1I hdist
      rw [abs_lt] at this; linarith [this.2]
    have hlow : ENNReal.ofReal (β + min (δ/2) (1 - β)) ≤ lawExp H (indF (F.Q β)) := by
      rw [← lintegral_Iic_ind hu1I]
      unfold lawExp
      apply setLIntegral_mono' measurableSet_Ioc
      intro u hu
      have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩
      by_cases h : u ≤ β + min (δ/2) (1 - β)
      · have h1 : H.Q u ≤ H.Q (β + min (δ/2) (1 - β)) :=
          H.strictMonoOn.monotoneOn hu' hu1I h
        have h2 : H.Q u ≤ F.Q β := le_of_lt (lt_of_le_of_lt h1 hHu1)
        simp [indF, Set.indicator, h, h2]
      · simp [Set.indicator, h]
    rw [hLH, ENNReal.ofReal_le_ofReal_iff hβ0.le] at hlow
    linarith
  · -- F.Q β < H.Q β
    obtain ⟨δ, hδ, hδ'⟩ := H.exists_delta hβ (sub_pos.2 hgt)
    have hm0 : 0 < min (δ/2) β := lt_min (by linarith) hβ0
    have hm1 : min (δ/2) β ≤ δ/2 := min_le_left _ _
    have hm2 : min (δ/2) β ≤ β := min_le_right _ _
    have hu0I : β - min (δ/2) β ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hdist : |β - min (δ/2) β - β| < δ := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hm0]; linarith
    have hHu0 : F.Q β < H.Q (β - min (δ/2) β) := by
      have := hδ' _ hu0I hdist
      rw [abs_lt] at this; linarith [this.1]
    have hup : lawExp H (indF (F.Q β)) ≤ ENNReal.ofReal (β - min (δ/2) β) := by
      rw [← lintegral_Iic_ind hu0I]
      unfold lawExp
      apply setLIntegral_mono' measurableSet_Ioc
      intro u hu
      have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩
      by_cases h : u ≤ β - min (δ/2) β
      · simp [indF, Set.indicator, h]
        split_ifs <;> simp
      · have h1 : H.Q (β - min (δ/2) β) ≤ H.Q u :=
          H.strictMonoOn.monotoneOn hu0I hu' (not_le.1 h).le
        have h2 : ¬ H.Q u ≤ F.Q β := not_le.2 (lt_of_lt_of_le hHu0 h1)
        simp [indF, Set.indicator, h, h2]
    rw [hLH, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hup
    linarith

end RMC

#print axioms RMC.mix_var
