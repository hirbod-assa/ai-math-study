/-
eq:rdu:cor. At the reference price, a constant demand is optimal when
the concave envelope is the identity, and a jackpot demand is optimal
when the weighting itself is concave. We check the one-agent inequalities
in (i) and (ii), normalising total wealth to 1. S is the weak survival
over unit layer time and its mean is the expected payoff. The feasible
budget cases use the constant and jackpot survival functions directly.
The simultaneous partition, scaling, and part (iii) are outside the file.
-/
import Mathlib
open MeasureTheory Set Filter
namespace EqRduCor

theorem identity_envelope {T : Type*} [MeasurableSpace T]
    (ν : Measure T) (w : ℝ → ℝ) (s : T → ℝ) (b : ℝ)
    (hdom : ∀ p ∈ Icc 0 1, w p ≤ p) (hS : ∀ᵐ t ∂ν, s t ∈ Icc 0 1)
    (hi : Integrable s ν) (hwi : Integrable (w ∘ s) ν)
    (hbudget : (∫ t, s t ∂ν) ≤ b) :
    (∫ t, w (s t) ∂ν) ≤ b := by
  exact (integral_mono_ae hwi hi (hS.mono fun _ ht => hdom _ ht)).trans hbudget

theorem concave_weighting {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (w : ℝ → ℝ)
    (s : T → ℝ) (b : ℝ)
    (hc : ConcaveOn ℝ (Icc 0 1) w) (hcont : ContinuousOn w (Icc 0 1))
    (hm : Monotone w) (hS : ∀ᵐ t ∂ν, s t ∈ Icc 0 1)
    (hi : Integrable s ν) (hwi : Integrable (w ∘ s) ν)
    (hbudget : (∫ t, s t ∂ν) ≤ b) :
    (∫ t, w (s t) ∂ν) ≤ ∫ _ : T, w b ∂ν := by
  have hh := hc.le_map_integral hcont isClosed_Icc hS hi hwi
  simpa using hh.trans (hm hbudget)

#print axioms identity_envelope
#print axioms concave_weighting
end EqRduCor
