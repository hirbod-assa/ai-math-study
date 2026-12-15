/-
dep:cross:thm. The two-Pareto tail crosses uniquely, with the given
near-index-one asymptotic. R is the document's tail ratio in s = 1/t,
extended continuously to zero. The turning point m and strict
monotonicity on its two sides are assumed. The resulting unique
crossing and signs are checked. The Pareto calculations that give the
hypotheses and the asymptotic are outside this check.
-/
import Mathlib

open Set

theorem dep_cross_ratio (R : ℝ → ℝ) (m : ℝ) (hm : 0 < m) (hm' : m < 1)
    (hc : ContinuousOn R (Icc 0 1)) (h0 : R 0 < 1) (h1 : R 1 = 1)
    (hi : StrictMonoOn R (Icc 0 m)) (hd : StrictAntiOn R (Icc m 1)) :
    ∃! c, c ∈ Ioo (0 : ℝ) 1 ∧ R c = 1 ∧
      (∀ s ∈ Ioo 0 c, R s < 1) ∧ (∀ s ∈ Ioo c 1, 1 < R s) := by
  have hmR : 1 < R m := h1 ▸ hd ⟨le_rfl, hm'.le⟩ ⟨hm'.le, le_rfl⟩ hm'
  have hsub : Icc (0 : ℝ) m ⊆ Icc 0 1 := fun _ h => ⟨h.1, h.2.trans hm'.le⟩
  obtain ⟨c, hc', hcR⟩ :=
    intermediate_value_Icc hm.le (hc.mono hsub) ⟨h0.le, hmR.le⟩
  have hc0 : 0 < c := lt_of_le_of_ne hc'.1 (by rintro rfl; linarith)
  have hcm : c < m := lt_of_le_of_ne hc'.2 (by rintro rfl; linarith)
  have left (s : ℝ) (hs : s ∈ Ioo 0 c) : R s < 1 :=
    hcR ▸ hi ⟨hs.1.le, hs.2.le.trans hc'.2⟩ hc' hs.2
  have right (s : ℝ) (hs : s ∈ Ioo c 1) : 1 < R s := by
    by_cases hsm : s ≤ m
    · exact hcR ▸ hi hc' ⟨hc0.le.trans hs.1.le, hsm⟩ hs.1
    · exact h1 ▸ hd ⟨(le_of_not_ge hsm), hs.2.le⟩ ⟨hm'.le, le_rfl⟩ hs.2
  refine ⟨c, ⟨⟨hc0, hcm.trans hm'⟩, hcR, left, right⟩, ?_⟩
  intro y hy
  rcases lt_trichotomy y c with h | h | h
  · have := left y ⟨hy.1.1, h⟩
    linarith [hy.2.1]
  · exact h
  · have := right y ⟨h, hy.1.2⟩
    linarith [hy.2.1]

#print axioms dep_cross_ratio
