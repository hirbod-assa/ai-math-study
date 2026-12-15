/-
eq:ups:half. The majorisation bound integrates the weighted tail score
below the concave envelope at mean total tail mass one. For three agents
the half-layer construction gives a score of 3/2 times the optimal
two-coordinate score at total 2/3.
The layer functions s are survivals, with their sum having mean one
supplied as an explicit hypothesis; ν represents uniform layer time.
The function F is the concave envelope, represented by any concave
upper bound on the weighted tail score. The half-layer helper checks
the probabilities and score formula for the six allocation outcomes.
The probabilistic realisation, sharp example and pairwise upper bound
from part (b) are outside this check.
-/
import Mathlib
open MeasureTheory Set Filter BigOperators
namespace EqUpsHalf

theorem majorisation_bound {T ι : Type*} [MeasurableSpace T]
    [Fintype ι] (ν : Measure T) [IsProbabilityMeasure ν]
    (w F : ℝ → ℝ) (s : ι → T → ℝ) (l : ι → ℝ) (n : ℝ)
    (hF : ConcaveOn ℝ (Icc 0 n) F) (hFc : ContinuousOn F (Icc 0 n))
    (hdom : ∀ p : ι → ℝ, (∀ i, p i ∈ Icc 0 1) →
      (∑ i, l i * w (p i)) ≤ F (∑ i, p i))
    (hs : ∀ᵐ t ∂ν, (∀ i, s i t ∈ Icc 0 1) ∧ (∑ i, s i t) ∈ Icc 0 n)
    (hm : (∫ t, ∑ i, s i t ∂ν) = 1)
    (hi : Integrable (fun t => ∑ i, s i t) ν)
    (hFi : Integrable (fun t => F (∑ i, s i t)) ν)
    (hsi : ∀ i, Integrable (fun t => w (s i t)) ν) :
    ∑ i, l i * (∫ t, w (s i t) ∂ν) ≤ F 1 := by
  classical
  calc
    _ = ∫ t, ∑ i, l i * w (s i t) ∂ν := by
      rw [integral_finsetSum _ (fun i _ => (hsi i).const_mul (l i))]
      simp_rw [integral_const_mul]
    _ ≤ ∫ t, F (∑ i, s i t) ∂ν := by
      apply integral_mono_ae (integrable_finsetSum _ (fun i _ => (hsi i).const_mul (l i))) hFi
      filter_upwards [hs] with t ht
      exact hdom (fun i => s i t) ht.1
    _ ≤ F 1 := by
      rw [← hm]
      exact hF.le_map_integral hFc isClosed_Icc (hs.mono fun _ h => h.2) hi hFi

theorem half_layer_probabilities (w : ℝ → ℝ) (s : ℝ)
    (hs : s ∈ Icc (1/3 : ℝ) (2/3)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 3*a+3*b = 1 ∧ a+2*b=s ∧
      3 * ((w (a+2*b) + w a)/2) = (3/2)*(w s + w (2/3-s)) := by
  refine ⟨2/3-s,s-1/3,sub_nonneg.mpr hs.2,sub_nonneg.mpr hs.1,by ring,by ring,?_⟩
  rw [show (2/3-s)+(2*(s-1/3)) = s by ring]
  ring

#print axioms majorisation_bound
#print axioms half_layer_probabilities
end EqUpsHalf
