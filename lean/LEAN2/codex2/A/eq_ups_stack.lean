/-
eq:ups:stack. With two arbitrary and any number of continuous concave
weightings, the allocation score is bounded by the jackpot score.
Original is the vector of individual distortion integrals; phi is
the vector of probabilities that a given layer is assigned to each
agent. The middle-piece majorisation inequality (and exactness for
the first and last pieces) is supplied directly as integral dominance.
The theorem checks integration over the simplex and exact attainment
when a jackpot maximiser is available. The w_T example is outside this file.
-/
import Mathlib
open MeasureTheory Set BigOperators
namespace EqUpsStack

theorem stacking_of_coverage {T ι : Type*} [MeasurableSpace T]
    [Fintype ι] (ν : Measure T) [IsProbabilityMeasure ν]
    (weight : ι → ℝ → ℝ) (original : ι → ℝ) (phi : ι → T → ℝ) (H : ℝ)
    (hs : ∀ᵐ t ∂ν, (∀ i, 0 ≤ phi i t) ∧ (∑ i, phi i t) = 1)
    (hint : ∀ i, Integrable (fun t => weight i (phi i t)) ν)
    (hmid : ∀ i, original i ≤ ∫ t, weight i (phi i t) ∂ν)
    (hH : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∑ i, weight i (p i) ≤ H) :
    ∑ i, original i ≤ H := by
  classical
  calc
    _ ≤ ∑ i, ∫ t, weight i (phi i t) ∂ν := Finset.sum_le_sum fun i _ => hmid i
    _ = ∫ t, ∑ i, weight i (phi i t) ∂ν :=
      (integral_finsetSum _ (fun i _ => hint i)).symm
    _ ≤ H := by
      have hh : ∀ᵐ t ∂ν, ∑ i, weight i (phi i t) ≤ H := by
        filter_upwards [hs] with t ht
        exact hH (fun i => phi i t) ht.1 ht.2
      have he : (∫ _ : T, H ∂ν) = H := by simp
      rw [← he]
      exact integral_mono_ae (integrable_finsetSum _ (fun i _ => hint i)) (integrable_const _) hh

theorem optimum_of_stacking {T ι : Type*} [MeasurableSpace T]
    [Fintype ι] (ν : Measure T) [IsProbabilityMeasure ν]
    (U : Set (ι → ℝ)) (weight : ι → ℝ → ℝ) (H : ℝ)
    (cover : ∀ u ∈ U, ∃ phi : ι → T → ℝ,
      (∀ᵐ t ∂ν, (∀ i, 0 ≤ phi i t) ∧ (∑ i, phi i t) = 1) ∧
      (∀ i, Integrable (fun t => weight i (phi i t)) ν) ∧
      ∀ i, u i ≤ ∫ t, weight i (phi i t) ∂ν)
    (hH : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∑ i, weight i (p i) ≤ H)
    (jackpot : ∃ p : ι → ℝ, (fun i => weight i (p i)) ∈ U ∧
      (∑ i, weight i (p i)) = H) :
    IsGreatest ((fun u : ι → ℝ => ∑ i, u i) '' U) H := by
  obtain ⟨p,hp,hscore⟩ := jackpot
  refine ⟨⟨fun i => weight i (p i),hp,hscore⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨phi,hs,hint,hmid⟩ := cover u hu
  exact stacking_of_coverage ν weight u phi H hs hint hmid hH

#print axioms stacking_of_coverage
#print axioms optimum_of_stacking
end EqUpsStack
