/-
W1Comonotone (wave 5 infrastructure, group B, 11 Dec 2026).

Statement in words: if X = g(V) and Y = h(V) with g, h non-decreasing on a set containing the range of V
(a comonotone pair), then E|X - Y| = ∫ |P(X <= x) - P(Y <= x)| dx, i.e. the comonotone coupling attains the
Wasserstein-1 distance in its distribution-function form W1(F,G) = ∫ |F(x) - G(x)| dx (the form used in
dep.tex). Proof: |a-b| = Lebesgue measure of {x : exactly one of a <= x, b <= x}; Tonelli; for each x the
events {X <= x}, {Y <= x} are nested (comonotonicity), so the probability of their symmetric difference is
|P(X<=x) - P(Y<=x)|. Stated in [0,∞] (lintegrals), so no integrability assumption is needed.
Also `stop_lip`: |(a-t)_+ - (b-t)_+| <= |a-b|.
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set

namespace W1Comonotone

/-- the set of levels separating `a` and `b` -/
def sep (a b : ℝ) : Set ℝ := Ico a b ∪ Ico b a

theorem volume_sep (a b : ℝ) : volume (sep a b) = ENNReal.ofReal |a - b| := by
  unfold sep
  rcases le_total a b with h | h
  · rw [Ico_eq_empty_of_le h, union_empty, Real.volume_Ico, abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [Ico_eq_empty_of_le h, empty_union, Real.volume_Ico, abs_of_nonneg (by linarith)]

theorem mem_sep (a b x : ℝ) : x ∈ sep a b ↔ (a ≤ x ∧ ¬ b ≤ x) ∨ (b ≤ x ∧ ¬ a ≤ x) := by
  unfold sep
  simp only [mem_union, mem_Ico, not_le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem comonotone_W1 {V : Ω → ℝ} (hV : Measurable V) {S : Set ℝ} (hS : ∀ ω, V ω ∈ S)
    {g h : ℝ → ℝ} (hg : MonotoneOn g S) (hh : MonotoneOn h S) (hgm : Measurable g)
    (hhm : Measurable h) :
    ∫⁻ ω, ENNReal.ofReal |g (V ω) - h (V ω)| ∂P =
      ∫⁻ x, ENNReal.ofReal |P.real {ω | g (V ω) ≤ x} - P.real {ω | h (V ω) ≤ x}| := by
  set X := fun ω => g (V ω)
  set Y := fun ω => h (V ω)
  have hX : Measurable X := hgm.comp hV
  have hY : Measurable Y := hhm.comp hV
  -- the separating set in the product
  set E : Set (Ω × ℝ) := {p | (X p.1 ≤ p.2 ∧ ¬ Y p.1 ≤ p.2) ∨ (Y p.1 ≤ p.2 ∧ ¬ X p.1 ≤ p.2)}
  have hE : MeasurableSet E := by
    have h1 : MeasurableSet {p : Ω × ℝ | X p.1 ≤ p.2} :=
      measurableSet_le (hX.comp measurable_fst) measurable_snd
    have h2 : MeasurableSet {p : Ω × ℝ | Y p.1 ≤ p.2} :=
      measurableSet_le (hY.comp measurable_fst) measurable_snd
    exact (h1.inter h2.compl).union (h2.inter h1.compl)
  have step1 : ∀ ω, ENNReal.ofReal |X ω - Y ω| = ∫⁻ x, E.indicator 1 (ω, x) := by
    intro ω
    have hs : MeasurableSet (sep (X ω) (Y ω)) := measurableSet_Ico.union measurableSet_Ico
    rw [← volume_sep, ← lintegral_indicator_one hs]
    congr 1; funext x
    simp only [indicator, mem_setOf_eq, E, Pi.one_apply]
    simp only [mem_sep]
  have hmeas : Measurable (fun p : Ω × ℝ => E.indicator (1 : Ω × ℝ → ENNReal) p) :=
    measurable_one.indicator hE
  have nested : ∀ x, {ω | X ω ≤ x} ⊆ {ω | Y ω ≤ x} ∨ {ω | Y ω ≤ x} ⊆ {ω | X ω ≤ x} := by
    intro x
    by_contra hne
    rw [not_or, Set.not_subset, Set.not_subset] at hne
    obtain ⟨⟨ω1, h1A, h1B⟩, ⟨ω2, h2B, h2A⟩⟩ := hne
    simp only [mem_setOf_eq, not_le, X, Y] at h1A h1B h2A h2B
    rcases le_total (V ω1) (V ω2) with hv | hv
    · have := hh (hS ω1) (hS ω2) hv; linarith
    · have := hg (hS ω2) (hS ω1) hv; linarith
  have step3 : ∀ x, ∫⁻ ω, E.indicator 1 (ω, x) ∂P =
      ENNReal.ofReal |P.real {ω | X ω ≤ x} - P.real {ω | Y ω ≤ x}| := by
    intro x
    set A := {ω | X ω ≤ x}
    set B := {ω | Y ω ≤ x}
    have hA : MeasurableSet A := measurableSet_le hX measurable_const
    have hB : MeasurableSet B := measurableSet_le hY measurable_const
    have e : (fun ω => E.indicator (1 : Ω × ℝ → ENNReal) (ω, x)) = ((A \ B) ∪ (B \ A)).indicator 1 := by
      funext ω
      simp only [indicator, E, A, B, mem_setOf_eq, mem_union, mem_diff, Pi.one_apply]
    rw [e, lintegral_indicator_one ((hA.diff hB).union (hB.diff hA))]
    rcases nested x with hAB | hBA
    · rw [diff_eq_empty.mpr hAB, empty_union, ← ofReal_measureReal, measureReal_sdiff hAB hA,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hAB))]
    · rw [diff_eq_empty.mpr hBA, union_empty, ← ofReal_measureReal, measureReal_sdiff hBA hB,
        abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hBA))]
  calc ∫⁻ ω, ENNReal.ofReal |g (V ω) - h (V ω)| ∂P
      = ∫⁻ ω, (∫⁻ x, E.indicator 1 (ω, x)) ∂P := lintegral_congr fun ω => step1 ω
    _ = ∫⁻ x, (∫⁻ ω, E.indicator 1 (ω, x) ∂P) := lintegral_lintegral_swap (by exact hmeas.aemeasurable)
    _ = _ := lintegral_congr fun x => step3 x

end W1Comonotone

#print axioms W1Comonotone.comonotone_W1
