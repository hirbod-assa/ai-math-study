/-
eq:ups:Q. For concave distortions ER mixing gives convex downward
utility sets; convex distortions and concave utilities also give
convex downward sets; strictly concave distortions force Pareto-optimal
allocations to be jackpots.
This file checks the layer-mixture inequality, the abstract implication
from utility-improving mixtures to convexity, and the second-moment
argument forcing jackpot payoffs. The probability-law transfer, the
concavity of convex distortion utility as a payoff functional, and the
strict convex-order comparison are outside this check. Equal second
moments and the conditional jackpot moment formula are explicit inputs.
-/
import Mathlib
open MeasureTheory Set Filter
namespace EqUpsQ

def down {A ι : Type*} (U : A → ι → ℝ) : Set (ι → ℝ) :=
  {z | ∃ a : A, z ≤ U a}

theorem convex_of_mixture {A ι : Type*} (U : A → ι → ℝ)
    (hmix : ∀ a b : A, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α+β=1 →
      ∃ c : A, α • U a + β • U b ≤ U c) :
    Convex ℝ (down U) := by
  rintro x ⟨a,ha⟩ y ⟨b,hb⟩ α β hα hβ hab
  obtain ⟨c,hc⟩ := hmix a b α β hα hβ hab
  refine ⟨c,fun i => ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left (ha i) hα)
    (mul_le_mul_of_nonneg_left (hb i) hβ)).trans (hc i)

theorem concave_layer_mixture {T : Type*} [MeasurableSpace T]
    (ν : Measure T) (w : ℝ → ℝ) (s r : T → ℝ) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α+β=1)
    (hw : ConcaveOn ℝ (Icc 0 1) w)
    (hs : ∀ᵐ t ∂ν, s t ∈ Icc 0 1 ∧ r t ∈ Icc 0 1)
    (hi : Integrable (w ∘ s) ν) (hj : Integrable (w ∘ r) ν)
    (hk : Integrable (fun t => w (α*s t+β*r t)) ν) :
    α*(∫ t, w (s t) ∂ν) + β*(∫ t, w (r t) ∂ν) ≤
      ∫ t, w (α*s t+β*r t) ∂ν := by
  change α*(∫ t, (w ∘ s) t ∂ν) + β*(∫ t, (w ∘ r) t ∂ν) ≤ _
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul α) (hj.const_mul β)]
  apply integral_mono_ae ((hi.const_mul α).add (hj.const_mul β)) hk
  filter_upwards [hs] with t ht
  exact hw.2 ht.1 ht.2 hα hβ hab

theorem jackpot_of_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Z : Ω → ℝ) (hb : ∀ᵐ x ∂P, 0 ≤ Y x ∧ Y x ≤ X x)
    (hi : Integrable (fun x => X x * Y x) P) (hj : Integrable (fun x => Y x ^ 2) P)
    (hconditional : (∫ x, Z x ^ 2 ∂P) = ∫ x, X x * Y x ∂P)
    (hsecond : (∫ x, Z x ^ 2 ∂P) = ∫ x, Y x ^ 2 ∂P) :
    ∀ᵐ x ∂P, Y x = 0 ∨ Y x = X x := by
  have hn : 0 ≤ᵐ[P] (fun x => X x * Y x - Y x ^ 2) :=
    hb.mono fun x hx => by
      change 0 ≤ X x * Y x - Y x ^ 2
      nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hh : (∫ x, X x * Y x - Y x ^ 2 ∂P) = 0 := by
    rw [integral_sub hi hj,← hconditional,← hsecond,sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (hi.sub hj)).mp hh] with x hx
  have he : Y x * (X x - Y x) = 0 := by
    change X x * Y x - Y x ^ 2 = 0 at hx
    linarith
  exact (mul_eq_zero.mp he).imp id (fun h => (sub_eq_zero.mp h).symm)

#print axioms convex_of_mixture
#print axioms concave_layer_mixture
#print axioms jackpot_of_moments
end EqUpsQ
