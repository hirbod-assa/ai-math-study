/-
eq:ups:two. With two distortion agents at constant wealth, utility
vectors are averages of complementary jackpot vectors; maximising a
weighted utility requires the survival profile to stay at maximisers.
This file proves the complementary-tail identity, the hull inclusion
for finite-range survival profiles, and equality in the weighted layer
bound. The layer probability ν represents uniform time at wealth one.
The converse realisation of the full hull, part (b), and the complete
Pareto and jackpot characterisations in part (c) are outside this check.
-/
import Mathlib
open MeasureTheory Set Filter
namespace EqUpsTwo

theorem complementary_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    (Y : Ω → ℝ) (hY : Measurable Y) [NullSingletonClass ν] [SigmaFinite ν] :
    ∀ᵐ t ∂ν, P.real {x | Y x < t} = 1 - P.real {x | t < Y x} := by
  filter_upwards [meas_le_ae_eq_meas_lt P ν Y] with t ht
  have he : {x | Y x < t} = {x | t ≤ Y x}ᶜ := by
    ext x
    simp [not_le]
  have hM : MeasurableSet {x | t ≤ Y x} := measurableSet_le measurable_const hY
  have hh := measureReal_add_measureReal_compl (μ := P) hM
  rw [← he] at hh
  have h₁ : P.real univ = 1 := by simp
  rw [h₁] at hh
  have h₂ : P.real {x | t ≤ Y x} = P.real {x | t < Y x} := congrArg ENNReal.toReal ht
  linarith

theorem finite_layer_hull {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν]
    (w₁ w₂ : ℝ → ℝ) (s : T → ℝ) (R : Finset ℝ)
    (hs : ∀ᵐ t ∂ν, s t ∈ R) (hR : ∀ r ∈ R, r ∈ Icc 0 1)
    (hint : Integrable (fun t => (w₁ (s t), w₂ (1-s t))) ν) :
    (∫ t, (w₁ (s t), w₂ (1-s t)) ∂ν) ∈
      convexHull ℝ ((fun r => (w₁ r, w₂ (1-r))) '' Icc 0 1) := by
  let f (r : ℝ) := (w₁ r,w₂ (1-r))
  have hfin : (f '' (↑R : Set ℝ)).Finite := R.finite_toSet.image f
  apply convexHull_mono (image_mono hR)
  refine (convex_convexHull ℝ _).integral_mem (hfin.isClosed_convexHull ℝ) ?_ hint
  exact hs.mono fun t ht => subset_convexHull ℝ _ (mem_image_of_mem f ht)

theorem weighted_maximiser {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν]
    (score : ℝ → ℝ) (s : T → ℝ) (M : ℝ)
    (hM : ∀ r ∈ Icc 0 1, score r ≤ M)
    (hs : ∀ᵐ t ∂ν, s t ∈ Icc 0 1)
    (hi : Integrable (score ∘ s) ν) :
    (∫ t, score (s t) ∂ν) = M ↔ ∀ᵐ t ∂ν, score (s t) = M := by
  constructor
  · intro h
    have hpos : 0 ≤ᵐ[ν] (fun t => M - score (s t)) :=
      hs.mono fun _ ht => sub_nonneg.mpr (hM _ ht)
    have hI := (integrable_const M).sub hi
    have hz : (∫ t, M - score (s t) ∂ν) = 0 := by
      change (∫ t, M - (score ∘ s) t ∂ν) = 0
      rw [integral_sub (integrable_const M) hi]
      simpa using sub_eq_zero.mpr h.symm
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hpos hI).mp hz] with t ht
    exact (sub_eq_zero.mp ht).symm
  · intro h
    simpa using integral_congr_ae h

#print axioms complementary_tail
#print axioms finite_layer_hull
#print axioms weighted_maximiser
end EqUpsTwo
