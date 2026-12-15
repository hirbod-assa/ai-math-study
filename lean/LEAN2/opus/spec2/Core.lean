/-
# rm:spec:thm -- concrete core (M_s, VaR, ES, the ES-minimisation / hinge
  identity).

This file works directly with the document's M_s (laws on [0,infty) with
compact support and continuous strictly increasing quantile function),
represented by the quantile function itself, `Ms.Q : ℝ → ℝ` (meaningful on
`[0,1]`). This is a faithful 1-1 model of M_s: a law in M_s is exactly a
continuous strictly increasing bijection [0,1] -> [a,b] for some
0 <= a <= b < infinity, which is what `Ms.Q` is.

VaR_alpha(F) = F.Q alpha and ES_alpha(F) = (1-alpha)^{-1} * integral_alpha^1
F.Q, matching the Definitions of rm:spec (alpha ranges over [0,1)). The
hinge/minimisation lemmas below are the "standard minimisation formula for
Expected Shortfall" cited in the proof of rm:spec:thm (upper bound):
`hinge_eq_ES` is the equality at the true quantile, `hinge_ge` is the general
(non-strict) Rockafellar-Uryasev inequality, and `hinge_gt_of_ne` is its
strict form for beta in (0,1). `mix_eq` / `mix_strict` are the weighted
two-law combination facts used for the upper bound's convex level sets
(`mix_eq`) and for the lower bound's strict-concavity Lemma rmP:spec:conc
(`mix_strict`, with weight a = 1/2 giving the midpoint used there).
-/

import Mathlib

open MeasureTheory Set Filter Finset
open scoped Topology

namespace RMC

/-- A law in `M_s`: identified with its quantile function. -/
structure Ms where
  Q : ℝ → ℝ
  contOn : ContinuousOn Q (Icc 0 1)
  strictMonoOn : StrictMonoOn Q (Icc 0 1)
  nonneg0 : 0 ≤ Q 0

/-- Value-at-Risk at level `α ∈ [0,1)`. -/
def VaR (α : ℝ) (F : Ms) : ℝ := F.Q α

/-- Expected Shortfall at level `α ∈ [0,1)`, via the quantile-integral
representation (α = 0 gives the mean). -/
noncomputable def ES (α : ℝ) (F : Ms) : ℝ := (1 - α)⁻¹ * ∫ u in α..1, F.Q u

noncomputable def Emean (F : Ms) : ℝ := ∫ u in (0:ℝ)..1, F.Q u

lemma ES_zero (F : Ms) : ES 0 F = Emean F := by simp [ES, Emean]

/-- The hinge (Rockafellar-Uryasev) objective at level `β` and candidate `x`. -/
noncomputable def hinge (β : ℝ) (F : Ms) (x : ℝ) : ℝ :=
  x + (1 - β)⁻¹ * ∫ u in (0:ℝ)..1, max (F.Q u - x) 0

/-! ### Basic facts about `Icc 0 1` -/

lemma mem_Icc01_zero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
lemma mem_Icc01_one : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl 1⟩

/-! ### Basic integrability -/

lemma Ms.contOn_sub (F : Ms) (x : ℝ) : ContinuousOn (fun u => F.Q u - x) (Icc 0 1) :=
  F.contOn.sub continuousOn_const

lemma Ms.contOn_hinge (F : Ms) (x : ℝ) : ContinuousOn (fun u => max (F.Q u - x) 0) (Icc 0 1) :=
  continuous_max.comp_continuousOn ((F.contOn_sub x).prodMk continuousOn_const)

lemma Ms.integrableOn_hinge (F : Ms) (x : ℝ) :
    IntervalIntegrable (fun u => max (F.Q u - x) 0) volume 0 1 :=
  (F.contOn_hinge x).intervalIntegrable_of_Icc (by norm_num)

lemma Ms.integrableOn_sub (F : Ms) (x a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun u => F.Q u - x) volume a b :=
  ((F.contOn_sub x).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

lemma Ms.integrableOn_self' (F : Ms) (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable F.Q volume a b :=
  (F.contOn.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

lemma Ms.integrableOn_hinge' (F : Ms) (x a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun u => max (F.Q u - x) 0) volume a b :=
  ((F.contOn_hinge x).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

/-! ### The split-at-a-point computation -/

/-- Unconditional lower bound: splitting `[0,1]` at any `c`, the first piece
is `≥ 0` and the second dominates the identity. -/
lemma Ms.hinge_integral_ge (F : Ms) (x c : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
    (∫ u in c..1, (F.Q u - x)) ≤ ∫ u in (0:ℝ)..1, max (F.Q u - x) 0 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0:ℝ)) (b := c) (c := (1:ℝ))
    (F.integrableOn_hinge' x 0 c mem_Icc01_zero hc)
    (F.integrableOn_hinge' x c 1 hc mem_Icc01_one)
  have hnonneg : (0:ℝ) ≤ ∫ u in (0:ℝ)..c, max (F.Q u - x) 0 :=
    intervalIntegral.integral_nonneg hc.1 (fun u _ => le_max_right _ _)
  have hdom : (∫ u in c..1, (F.Q u - x)) ≤ ∫ u in c..1, max (F.Q u - x) 0 :=
    intervalIntegral.integral_mono_on hc.2 (F.integrableOn_sub x c 1 hc mem_Icc01_one)
      (F.integrableOn_hinge' x c 1 hc mem_Icc01_one) (fun u _ => le_max_left _ _)
  linarith [hsplit]

/-- Equality case: at `x = F.Q c`, the split computation is exact. -/
lemma Ms.hinge_integral_eq (F : Ms) (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..1, max (F.Q u - F.Q c) 0) = ∫ u in c..1, (F.Q u - F.Q c) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0:ℝ)) (b := c) (c := (1:ℝ))
    (F.integrableOn_hinge' (F.Q c) 0 c mem_Icc01_zero hc)
    (F.integrableOn_hinge' (F.Q c) c 1 hc mem_Icc01_one)
  have h1 : (∫ u in (0:ℝ)..c, max (F.Q u - F.Q c) 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (by
      intro u hu
      rw [uIcc_of_le hc.1] at hu
      have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans hc.2⟩
      have hle : F.Q u ≤ F.Q c := by
        rcases eq_or_lt_of_le hu.2 with h | h
        · rw [h]
        · exact (F.strictMonoOn hu' hc h).le
      simp [max_eq_right (sub_nonpos.mpr hle)])]
    simp
  have h2 : (∫ u in c..(1:ℝ), max (F.Q u - F.Q c) 0) = ∫ u in c..(1:ℝ), (F.Q u - F.Q c) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc.2] at hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hc.1.trans hu.1, hu.2⟩
    have hge : F.Q c ≤ F.Q u := by
      rcases eq_or_lt_of_le hu.1 with h | h
      · rw [h]
      · exact (F.strictMonoOn hc hu' h).le
    simp [max_eq_left (sub_nonneg.mpr hge)]
  linarith [hsplit, h1, h2]

/-- Lemma A: the hinge objective at the true quantile equals ES. -/
lemma hinge_eq_ES (F : Ms) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    hinge β F (F.Q β) = ES β F := by
  have hβ : β ∈ Icc (0:ℝ) 1 := ⟨hβ0, hβ1.le⟩
  rw [hinge, F.hinge_integral_eq β hβ, ES]
  rw [intervalIntegral.integral_sub (F.integrableOn_self' β 1 hβ mem_Icc01_one)
    intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have h1mb : (1:ℝ) - β ≠ 0 := by linarith
  field_simp
  ring

/-- The difference-of-integrals identity used by both `hinge_ge` and
`hinge_gt_of_ne`. -/
lemma Ms.diff_integral_eq (F : Ms) (β x : ℝ) (hβ : β ∈ Icc (0:ℝ) 1) :
    (∫ u in β..(1:ℝ), (F.Q u - x)) - (∫ u in β..(1:ℝ), (F.Q u - F.Q β)) =
      (1 - β) * (F.Q β - x) := by
  have hcombine : (∫ u in β..(1:ℝ), (F.Q u - x)) - (∫ u in β..(1:ℝ), (F.Q u - F.Q β)) =
      ∫ u in β..(1:ℝ), ((F.Q u - x) - (F.Q u - F.Q β)) :=
    (intervalIntegral.integral_sub (F.integrableOn_sub x β 1 hβ mem_Icc01_one)
      (F.integrableOn_sub (F.Q β) β 1 hβ mem_Icc01_one)).symm
  rw [hcombine]
  have heq : (fun u : ℝ => (F.Q u - x) - (F.Q u - F.Q β)) = fun _ : ℝ => F.Q β - x := by
    funext u; ring
  rw [heq, intervalIntegral.integral_const, smul_eq_mul]

/-- Lemma B: the general (non-strict) Rockafellar-Uryasev inequality. -/
lemma hinge_ge (F : Ms) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : ℝ) :
    hinge β F (F.Q β) ≤ hinge β F x := by
  have hβ : β ∈ Icc (0:ℝ) 1 := ⟨hβ0, hβ1.le⟩
  have h1mb : (1:ℝ) - β ≠ 0 := by linarith
  have hge := F.hinge_integral_ge x β hβ
  have hsub := F.diff_integral_eq β x hβ
  have step : (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - x)) -
      (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - F.Q β)) = F.Q β - x := by
    rw [← mul_sub, hsub, ← mul_assoc, inv_mul_cancel₀ h1mb, one_mul]
  have key : F.Q β + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - F.Q β)) =
      x + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - x)) := by linarith [step]
  have hinv_nonneg : (0:ℝ) ≤ (1 - β)⁻¹ := inv_nonneg.mpr (by linarith)
  calc hinge β F (F.Q β) = F.Q β + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - F.Q β)) := by
        rw [hinge, F.hinge_integral_eq β hβ]
    _ = x + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - x)) := key
    _ ≤ x + (1 - β)⁻¹ * (∫ u in (0:ℝ)..1, max (F.Q u - x) 0) := by
        linarith [mul_le_mul_of_nonneg_left hge hinv_nonneg]
    _ = hinge β F x := rfl

/-! ### Strict version (uniqueness of the minimiser for β ∈ (0,1)) -/

/-- There is positive mass of `max (F.Q u - x) 0` just to the left of `β`,
when `x < F.Q β` and `β > 0`. -/
lemma Ms.hinge_defect_pos_left (F : Ms) (β x : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hx : x < F.Q β) : 0 < ∫ u in (0:ℝ)..β, max (F.Q u - x) 0 := by
  have hβIcc : β ∈ Icc (0:ℝ) 1 := ⟨hβ0.le, hβ1⟩
  have hcont : ContinuousWithinAt F.Q (Icc 0 1) β := F.contOn β hβIcc
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ0, hδ⟩ := hcont (F.Q β - x) (by linarith)
  set δ' := min (δ / 2) β with hδ'_def
  have hδ'0 : 0 < δ' := lt_min (by linarith) hβ0
  have hδ'δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ'β : δ' ≤ β := min_le_right _ _
  have hsub : Icc (β - δ') β ⊆ Icc (0:ℝ) 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hbc : β - δ' ∈ Icc (0:ℝ) 1 := hsub ⟨le_refl _, by linarith⟩
  have hpos : ∀ u ∈ Icc (β - δ') β, x < F.Q u := by
    intro u hu
    have hdist : dist u β < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hd2 := hδ (hsub hu) hdist
    rw [Real.dist_eq, abs_lt] at hd2
    linarith [hd2.1]
  have hintpos : 0 < ∫ u in (β - δ')..β, max (F.Q u - x) 0 := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact F.integrableOn_hinge' x (β - δ') β hbc hβIcc
    · intro u hu
      have hxu := hpos u ⟨hu.1.le, hu.2.le⟩
      have h2 : (0:ℝ) < F.Q u - x := by linarith
      exact lt_of_lt_of_le h2 (le_max_left _ _)
    · linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0:ℝ)) (b := β - δ') (c := β)
    (F.integrableOn_hinge' x 0 (β - δ') mem_Icc01_zero hbc)
    (F.integrableOn_hinge' x (β - δ') β hbc hβIcc)
  have hnonneg : (0:ℝ) ≤ ∫ u in (0:ℝ)..(β - δ'), max (F.Q u - x) 0 :=
    intervalIntegral.integral_nonneg hbc.1 (fun u _ => le_max_right _ _)
  linarith [hsplit]

/-- There is a strict excess of `max (F.Q u - x) 0` over `F.Q u - x` just to
the right of `β`, when `F.Q β < x` and `β < 1`. -/
lemma Ms.hinge_defect_pos_right (F : Ms) (β x : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hx : F.Q β < x) :
    0 < (∫ u in β..(1:ℝ), max (F.Q u - x) 0) - ∫ u in β..(1:ℝ), (F.Q u - x) := by
  have hβIcc : β ∈ Icc (0:ℝ) 1 := ⟨hβ0, hβ1.le⟩
  have hcont : ContinuousWithinAt F.Q (Icc 0 1) β := F.contOn β hβIcc
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ0, hδ⟩ := hcont (x - F.Q β) (by linarith)
  set δ' := min (δ / 2) (1 - β) with hδ'_def
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by linarith)
  have hδ'δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ'β : δ' ≤ 1 - β := min_le_right _ _
  have hsub : Icc β (β + δ') ⊆ Icc (0:ℝ) 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hbc : β + δ' ∈ Icc (0:ℝ) 1 := hsub ⟨by linarith, le_refl _⟩
  have hneg : ∀ u ∈ Icc β (β + δ'), F.Q u < x := by
    intro u hu
    have hdist : dist u β < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hd2 := hδ (hsub hu) hdist
    rw [Real.dist_eq, abs_lt] at hd2
    linarith [hd2.2]
  have hintpos : 0 < ∫ u in β..(β + δ'), (max (F.Q u - x) 0 - (F.Q u - x)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (F.integrableOn_hinge' x β (β + δ') hβIcc hbc).sub
        (F.integrableOn_sub x β (β + δ') hβIcc hbc)
    · intro u hu
      have hxu := hneg u ⟨hu.1.le, hu.2.le⟩
      have h2 : F.Q u - x < 0 := by linarith
      have h3 : max (F.Q u - x) 0 = 0 := max_eq_right h2.le
      rw [h3]; linarith
    · linarith
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (a := β) (b := β + δ') (c := (1:ℝ))
    (F.integrableOn_hinge' x β (β + δ') hβIcc hbc)
    (F.integrableOn_hinge' x (β + δ') 1 hbc mem_Icc01_one)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (a := β) (b := β + δ') (c := (1:ℝ))
    (F.integrableOn_sub x β (β + δ') hβIcc hbc)
    (F.integrableOn_sub x (β + δ') 1 hbc mem_Icc01_one)
  have hdom : (∫ u in (β + δ')..(1:ℝ), (F.Q u - x)) ≤ ∫ u in (β + δ')..(1:ℝ), max (F.Q u - x) 0 :=
    intervalIntegral.integral_mono_on hbc.2
      (F.integrableOn_sub x (β + δ') 1 hbc mem_Icc01_one)
      (F.integrableOn_hinge' x (β + δ') 1 hbc mem_Icc01_one) (fun u _ => le_max_left _ _)
  have hintsplit : (∫ u in β..(β + δ'), (max (F.Q u - x) 0 - (F.Q u - x))) =
      (∫ u in β..(β + δ'), max (F.Q u - x) 0) - ∫ u in β..(β + δ'), (F.Q u - x) :=
    intervalIntegral.integral_sub (F.integrableOn_hinge' x β (β + δ') hβIcc hbc)
      (F.integrableOn_sub x β (β + δ') hβIcc hbc)
  linarith [hsplit1, hsplit2, hdom, hintsplit]

/-- Lemma B': strict uniqueness of the minimiser for `β ∈ (0,1)`. -/
lemma hinge_gt_of_ne (F : Ms) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (x : ℝ)
    (hx : x ≠ F.Q β) : hinge β F (F.Q β) < hinge β F x := by
  have hβ : β ∈ Icc (0:ℝ) 1 := ⟨hβ0.le, hβ1.le⟩
  have h1mb : (1:ℝ) - β ≠ 0 := by linarith
  have h1mbpos : (0:ℝ) < 1 - β := by linarith
  have hsub := F.diff_integral_eq β x hβ
  have step : (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - x)) -
      (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - F.Q β)) = F.Q β - x := by
    rw [← mul_sub, hsub, ← mul_assoc, inv_mul_cancel₀ h1mb, one_mul]
  have key : F.Q β + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - F.Q β)) =
      x + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - x)) := by linarith [step]
  have hinv_pos : (0:ℝ) < (1 - β)⁻¹ := inv_pos.mpr h1mbpos
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · -- x < F.Q β : positive defect on the left of β
    have hdefect := F.hinge_defect_pos_left β x hβ0 hβ1.le hlt
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (0:ℝ)) (b := β) (c := (1:ℝ))
      (F.integrableOn_hinge' x 0 β mem_Icc01_zero hβ)
      (F.integrableOn_hinge' x β 1 hβ mem_Icc01_one)
    have hdom2 : (∫ u in β..(1:ℝ), (F.Q u - x)) ≤ ∫ u in β..(1:ℝ), max (F.Q u - x) 0 :=
      intervalIntegral.integral_mono_on hβ.2 (F.integrableOn_sub x β 1 hβ mem_Icc01_one)
        (F.integrableOn_hinge' x β 1 hβ mem_Icc01_one) (fun u _ => le_max_left _ _)
    have hstrict : (∫ u in β..(1:ℝ), (F.Q u - x)) <
        ∫ u in (0:ℝ)..1, max (F.Q u - x) 0 := by linarith [hsplit, hdom2, hdefect]
    calc hinge β F (F.Q β) = F.Q β + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - F.Q β)) := by
          rw [hinge, F.hinge_integral_eq β hβ]
      _ = x + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - x)) := key
      _ < x + (1 - β)⁻¹ * (∫ u in (0:ℝ)..1, max (F.Q u - x) 0) := by
          have := mul_lt_mul_of_pos_left hstrict hinv_pos
          linarith [this]
      _ = hinge β F x := rfl
  · -- x > F.Q β : positive defect on the right of β
    have hdefect := F.hinge_defect_pos_right β x hβ0.le hβ1 hgt
    have hstrict : (∫ u in β..(1:ℝ), (F.Q u - x)) <
        ∫ u in β..(1:ℝ), max (F.Q u - x) 0 := by linarith [hdefect]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (0:ℝ)) (b := β) (c := (1:ℝ))
      (F.integrableOn_hinge' x 0 β mem_Icc01_zero hβ)
      (F.integrableOn_hinge' x β 1 hβ mem_Icc01_one)
    have hnonneg : (0:ℝ) ≤ ∫ u in (0:ℝ)..β, max (F.Q u - x) 0 :=
      intervalIntegral.integral_nonneg hβ.1 (fun u _ => le_max_right _ _)
    calc hinge β F (F.Q β) = F.Q β + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - F.Q β)) := by
          rw [hinge, F.hinge_integral_eq β hβ]
      _ = x + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), (F.Q u - x)) := key
      _ < x + (1 - β)⁻¹ * (∫ u in β..(1:ℝ), max (F.Q u - x) 0) := by
          have := mul_lt_mul_of_pos_left hstrict hinv_pos
          linarith [this]
      _ ≤ x + (1 - β)⁻¹ * (∫ u in (0:ℝ)..1, max (F.Q u - x) 0) := by
          have hmono : (∫ u in β..(1:ℝ), max (F.Q u - x) 0) ≤
              ∫ u in (0:ℝ)..1, max (F.Q u - x) 0 := by linarith [hsplit, hnonneg]
          linarith [mul_le_mul_of_nonneg_left hmono hinv_pos.le]
      _ = hinge β F x := rfl

/-! ### Weighted two-law combination (Lemma rmP:spec:conc and its equality
counterpart used for the upper bound's convex level sets). -/

/-- Equality case direction (always true, no hypothesis on the quantiles
needed): the `a`-weighted ES combination is `≤` the `a`-weighted hinge
objective everywhere. -/
lemma mix_eq (F G : Ms) (β a : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ha0 : 0 ≤ a) (ha1 : 0 ≤ 1 - a)
    (x : ℝ) :
    a * ES β F + (1 - a) * ES β G ≤ a * hinge β F x + (1 - a) * hinge β G x := by
  have h1 := hinge_ge F β hβ0 hβ1 x
  have h2 := hinge_ge G β hβ0 hβ1 x
  rw [hinge_eq_ES F β hβ0 hβ1] at h1
  rw [hinge_eq_ES G β hβ0 hβ1] at h2
  linarith [mul_le_mul_of_nonneg_left h1 ha0, mul_le_mul_of_nonneg_left h2 ha1]

/-- Equality at the common quantile, when `F.Q β = G.Q β`. -/
lemma mix_eq_at_common (F G : Ms) (β a : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hFG : F.Q β = G.Q β) :
    a * hinge β F (F.Q β) + (1 - a) * hinge β G (F.Q β) = a * ES β F + (1 - a) * ES β G := by
  have h1 : hinge β F (F.Q β) = ES β F := hinge_eq_ES F β hβ0 hβ1
  have h2 : hinge β G (F.Q β) = ES β G := by
    rw [hFG]; exact hinge_eq_ES G β hβ0 hβ1
  rw [h1, h2]

/-- Lemma rmP:spec:conc, in the general `a`-weighted form: when `F.Q β ≠ G.Q β`
and `0 < a < 1`, the `a`-weighted ES combination is strictly below the
`a`-weighted hinge objective at every candidate `x`. -/
lemma mix_strict (F G : Ms) (β a : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hFG : F.Q β ≠ G.Q β) (x : ℝ) :
    a * ES β F + (1 - a) * ES β G < a * hinge β F x + (1 - a) * hinge β G x := by
  rcases eq_or_ne x (F.Q β) with hx | hx
  · subst hx
    have h1 : hinge β F (F.Q β) = ES β F := hinge_eq_ES F β hβ0.le hβ1
    have h2 : ES β G < hinge β G (F.Q β) := by
      rw [← hinge_eq_ES G β hβ0.le hβ1]
      exact hinge_gt_of_ne G β hβ0 hβ1 (F.Q β) hFG
    have h1' : a * hinge β F (F.Q β) = a * ES β F := by rw [h1]
    have h2' : (1 - a) * ES β G < (1 - a) * hinge β G (F.Q β) :=
      mul_lt_mul_of_pos_left h2 (by linarith)
    linarith [h1', h2']
  · have h1 : ES β F < hinge β F x := by
      rw [← hinge_eq_ES F β hβ0.le hβ1]
      exact hinge_gt_of_ne F β hβ0 hβ1 x hx
    have h2 : ES β G ≤ hinge β G x := by
      rw [← hinge_eq_ES G β hβ0.le hβ1]
      exact hinge_ge G β hβ0.le hβ1 x
    have h1' : a * ES β F < a * hinge β F x := mul_lt_mul_of_pos_left h1 ha0
    have h2' : (1 - a) * ES β G ≤ (1 - a) * hinge β G x :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith [h1', h2']

end RMC

#print axioms RMC.hinge_eq_ES
#print axioms RMC.hinge_ge
#print axioms RMC.hinge_gt_of_ne
#print axioms RMC.mix_eq
#print axioms RMC.mix_eq_at_common
#print axioms RMC.mix_strict
