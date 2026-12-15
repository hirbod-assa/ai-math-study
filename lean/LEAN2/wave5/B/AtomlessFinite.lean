/-
AtomlessFinite (wave 5 infrastructure, group B, 11 Dec 2026).

Statement in words: on an atomless probability space every finitely supported law is the law
of a random label. Precisely: for weights `q : Fin (n+1) → ℝ`, `q ≥ 0`, `∑ q = 1`, there is a
measurable `Z : Ω → Fin (n+1)` with `P(Z = m) = q m` for every `m`; and then
`E F(Z) = ∑_m F m q m` for every `F`. Composing `Z` with a finite table of values realises any
finitely supported joint law (couplings with finitely many atoms) on any atomless space.

Definitions: `EqAtomless.Atomless` as in AtomlessUniform.lean (positive-mass sets have subsets of
strictly smaller positive mass). `Fin (n+1)` carries its discrete (top) measurable structure.
No difference from the standard statement.
-/
import EqAtomless
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open MeasureTheory Set

namespace AtomlessFinite

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem exists_label (ha : EqAtomless.Atomless μ) {n : ℕ} (q : Fin (n+1) → ℝ)
    (hq : ∀ m, 0 ≤ q m) (hsum : ∑ m, q m = 1) :
    ∃ Z : Ω → Fin (n+1), Measurable Z ∧ ∀ m, μ.real (Z ⁻¹' {m}) = q m := by
  classical
  obtain ⟨C, hCm, hCd, hCu, hCr⟩ :=
    EqAtomless.partition μ ha MeasurableSet.univ q hq (by rw [hsum, probReal_univ])
  have hex : ∀ ω, ∃ m, ω ∈ C m := by
    intro ω
    have : ω ∈ ⋃ m, C m := by rw [hCu]; trivial
    simpa using this
  let Z : Ω → Fin (n+1) := fun ω => (hex ω).choose
  have hpre : ∀ m, Z ⁻¹' {m} = C m := by
    intro m
    ext ω
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h; rw [← h]; exact (hex ω).choose_spec
    · intro h
      by_contra hne
      exact Set.disjoint_left.mp (hCd hne) (hex ω).choose_spec h
  refine ⟨Z, measurable_to_countable' (fun m => by rw [hpre m]; exact hCm m), fun m => ?_⟩
  rw [hpre m, hCr m]

theorem integral_label {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) (F : Fin (n+1) → ℝ) :
    ∫ ω, F (Z ω) ∂μ = ∑ m, F m * μ.real (Z ⁻¹' {m}) := by
  classical
  have he : (fun ω => F (Z ω)) = fun ω => ∑ m, F m * (Z ⁻¹' {m}).indicator 1 ω := by
    funext ω
    rw [Finset.sum_eq_single (Z ω)]
    · simp [Set.indicator]
    · intro b _ hb
      simp [Set.indicator, Ne.symm hb]
    · simp
  rw [he, integral_finset_sum]
  · congr 1
    funext m
    rw [integral_const_mul, integral_indicator_one (hZ (measurableSet_singleton m))]
  · intro m _
    exact ((integrable_const (1:ℝ)).indicator (hZ (measurableSet_singleton m))).const_mul _

theorem measureReal_label {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) (T : Set (Fin (n+1))) :
    μ.real (Z ⁻¹' T) = ∑ m, T.indicator 1 m * μ.real (Z ⁻¹' {m}) := by
  rw [← integral_label hZ, ← integral_indicator_one (hZ (MeasurableSet.of_discrete))]
  rfl

end AtomlessFinite

#print axioms AtomlessFinite.exists_label
#print axioms AtomlessFinite.integral_label
#print axioms AtomlessFinite.measureReal_label
