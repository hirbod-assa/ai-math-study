/-
CxNested (cxstrong infrastructure for dep:cxmin:strong (ii), 11 Dec 2026).

(a) Label: dep:cxmin:strong, part (ii) (support lemma). Statement in words: if two real random
variables X, Y never cross, i.e. for every level x the events {X <= x} and {Y <= x} are nested
(one contains the other), then E|X - Y| = ∫ |P(X <= x) - P(Y <= x)| dx. This is the
distribution-function form of W_1 used in dep.tex (W_1(F,G) = ∫ |F(x) - G(x)| dx), attained by such
a pair.
(b) Definitions: E|X-Y| and the integral over x are lintegrals in [0,∞] (`ENNReal.ofReal |.|`), so no
integrability assumption is needed; P(X <= x) is `P.real {ω | X ω <= x}`.
(c) Difference: none. It generalises `W1Comonotone.comonotone_W1` (wave5/B, read only), whose proof is
reused verbatim except that nestedness is now a hypothesis instead of being derived from X = g(V),
Y = h(V); it is needed for couplings built by tie-breaking inside atoms of Y, which are not functions of
one real variable.
-/
import W1Comonotone

open MeasureTheory Set

namespace CxNested

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem W1_of_nested {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (nested : ∀ x, {ω | X ω ≤ x} ⊆ {ω | Y ω ≤ x} ∨ {ω | Y ω ≤ x} ⊆ {ω | X ω ≤ x}) :
    ∫⁻ ω, ENNReal.ofReal |X ω - Y ω| ∂P =
      ∫⁻ x, ENNReal.ofReal |P.real {ω | X ω ≤ x} - P.real {ω | Y ω ≤ x}| := by
  set E : Set (Ω × ℝ) := {p | (X p.1 ≤ p.2 ∧ ¬ Y p.1 ≤ p.2) ∨ (Y p.1 ≤ p.2 ∧ ¬ X p.1 ≤ p.2)}
  have hE : MeasurableSet E := by
    have h1 : MeasurableSet {p : Ω × ℝ | X p.1 ≤ p.2} :=
      measurableSet_le (hX.comp measurable_fst) measurable_snd
    have h2 : MeasurableSet {p : Ω × ℝ | Y p.1 ≤ p.2} :=
      measurableSet_le (hY.comp measurable_fst) measurable_snd
    exact (h1.inter h2.compl).union (h2.inter h1.compl)
  have step1 : ∀ ω, ENNReal.ofReal |X ω - Y ω| = ∫⁻ x, E.indicator 1 (ω, x) := by
    intro ω
    have hs : MeasurableSet (W1Comonotone.sep (X ω) (Y ω)) :=
      measurableSet_Ico.union measurableSet_Ico
    rw [← W1Comonotone.volume_sep, ← lintegral_indicator_one hs]
    congr 1; funext x
    simp only [indicator, mem_setOf_eq, E, Pi.one_apply]
    simp only [W1Comonotone.mem_sep]
  have hmeas : Measurable (fun p : Ω × ℝ => E.indicator (1 : Ω × ℝ → ENNReal) p) :=
    measurable_one.indicator hE
  have step3 : ∀ x, ∫⁻ ω, E.indicator 1 (ω, x) ∂P =
      ENNReal.ofReal |P.real {ω | X ω ≤ x} - P.real {ω | Y ω ≤ x}| := by
    intro x
    set A := {ω | X ω ≤ x}
    set B := {ω | Y ω ≤ x}
    have hA : MeasurableSet A := measurableSet_le hX measurable_const
    have hB : MeasurableSet B := measurableSet_le hY measurable_const
    have e : (fun ω => E.indicator (1 : Ω × ℝ → ENNReal) (ω, x)) =
        ((A \ B) ∪ (B \ A)).indicator 1 := by
      funext ω
      simp only [indicator, E, A, B, mem_setOf_eq, mem_union, mem_diff, Pi.one_apply]
    rw [e, lintegral_indicator_one ((hA.diff hB).union (hB.diff hA))]
    rcases nested x with hAB | hBA
    · rw [diff_eq_empty.mpr hAB, empty_union, ← ofReal_measureReal, measureReal_sdiff hAB hA,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hAB))]
    · rw [diff_eq_empty.mpr hBA, union_empty, ← ofReal_measureReal, measureReal_sdiff hBA hB,
        abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hBA))]
  calc ∫⁻ ω, ENNReal.ofReal |X ω - Y ω| ∂P
      = ∫⁻ ω, (∫⁻ x, E.indicator 1 (ω, x)) ∂P := lintegral_congr fun ω => step1 ω
    _ = ∫⁻ x, (∫⁻ ω, E.indicator 1 (ω, x) ∂P) := lintegral_lintegral_swap (by exact hmeas.aemeasurable)
    _ = _ := lintegral_congr fun x => step3 x

/-- nestedness from the absence of crossings -/
theorem nested_of_no_cross {X Y : Ω → ℝ}
    (h : ∀ x ω1 ω2, X ω1 ≤ x → x < Y ω1 → Y ω2 ≤ x → x < X ω2 → False) :
    ∀ x, {ω | X ω ≤ x} ⊆ {ω | Y ω ≤ x} ∨ {ω | Y ω ≤ x} ⊆ {ω | X ω ≤ x} := by
  intro x
  by_contra hne
  rw [not_or, Set.not_subset, Set.not_subset] at hne
  obtain ⟨⟨ω1, h1A, h1B⟩, ⟨ω2, h2B, h2A⟩⟩ := hne
  simp only [mem_setOf_eq, not_le] at h1A h1B h2A h2B
  exact h x ω1 ω2 h1A h1B h2B h2A

end CxNested

#print axioms CxNested.W1_of_nested
#print axioms CxNested.nested_of_no_cross
