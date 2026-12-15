/-
dep:point:thm. A bounded centered function on a standard atomless
space is a coboundary with the original essential range; under
the stated extra hypotheses there is a strictly interior ergodic
representation.

This specialization of (i) assumes a given measure-preserving
measurable equivalence S under which f changes sign. It uses pointwise
range [-a,a] and produces the measurable G=f/2 with range [-a/2,a/2].
The general construction of S and the ergodicity clause are unchecked.
-/
import Mathlib

open MeasureTheory Set

theorem dep_point_antisymmetric {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) (a : ℝ)
    (hb : ∀ x, f x ∈ Icc (-a) a)
    (S : Ω ≃ᵐ Ω) (hS : MeasurePreserving S P P)
    (hneg : ∀ᵐ x ∂P, f (S x) = -f x) :
    ∃ (T : Ω ≃ᵐ Ω) (G : Ω → ℝ), MeasurePreserving T P P ∧ Measurable G ∧
      (∀ x, G x ∈ Icc (-(a / 2)) (a / 2)) ∧
      (∀ᵐ x ∂P, f x = G x - G (T x)) := by
  refine ⟨S, fun x => f x / 2, hS, hf.div_const _, ?_, ?_⟩
  · intro x
    exact ⟨by linarith [(hb x).1], by linarith [(hb x).2]⟩
  · filter_upwards [hneg] with x hx
    rw [hx]
    ring

#print axioms dep_point_antisymmetric
