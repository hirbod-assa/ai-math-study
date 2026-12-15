/-
eq:eu:S4. A budget-balanced jackpot supported on maximisers is a
competitive equilibrium, even for agents with zero weight.
Here X is wealth, xi is endowment, u is utility, lambda is the weight,
V is the pointwise maximum of weighted utilities, and J is the jackpot.
q is the unnormalised price V/X. The equilibrium budget inequalities
use q directly because dividing both sides by its positive integral
leaves them equivalent. The theorem below checks individual optimality
for these budgets and budget balance. The analytic setup is supplied as
explicit integral existence conditions and pointwise bounds for the
maximum, rather than deriving them from boundedness and measurability.
-/
import Mathlib
open MeasureTheory Filter Set
namespace EqEuS4

noncomputable def J {Ω : Type*} (X : Ω → ℝ) (A : Set Ω) : Ω → ℝ :=
  A.indicator X

noncomputable def q {Ω : Type*} (X V : Ω → ℝ) (ω : Ω) : ℝ := V ω / X ω

theorem individual_optimality {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X V xi : Ω → ℝ) (A : Set Ω) (u : ℝ → ℝ) (l : ℝ)
    (hX : ∀ ω, 0 ≤ X ω) (hl : 0 ≤ l)
    (hV : ∀ ω, 0 < X ω → 0 < V ω)
    (hmax : ∀ ω, l * u (X ω) ≤ V ω)
    (hwin : ∀ ω ∈ A, 0 < X ω → V ω = l * u (X ω))
    (h0 : u 0 = 0)
    (hchord : ∀ x y, 0 ≤ y → y ≤ x → 0 < x → u y ≤ y * (u x / x))
    (hj : Integrable (u ∘ J X A) μ)
    (hb : (∫ ω, q X V ω * J X A ω ∂μ) = ∫ ω, q X V ω * xi ω ∂μ) :
    ∀ Y : Ω → ℝ, (∀ ω, 0 ≤ Y ω) → (∀ ω, Y ω ≤ X ω) →
      Integrable (u ∘ Y) μ → Integrable (fun ω => q X V ω * Y ω) μ →
      (∫ ω, q X V ω * Y ω ∂μ) ≤ (∫ ω, q X V ω * xi ω ∂μ) →
      (∫ ω, u (Y ω) ∂μ) ≤ ∫ ω, u (J X A ω) ∂μ := by
  intro Y hy0 hyX hyu hycost hbudget
  have heq (ω : Ω) : q X V ω * J X A ω = l * u (J X A ω) := by
    by_cases hA : ω ∈ A
    · simp only [J, indicator_of_mem hA, q]
      by_cases hx : 0 < X ω
      · rw [div_mul_cancel₀ _ hx.ne', hwin ω hA hx]
      · simp [show X ω = 0 by linarith [hX ω], h0]
    · simp [J, indicator_of_notMem hA, h0]
  have hcost : (∫ ω, q X V ω * J X A ω ∂μ) =
      l * ∫ ω, u (J X A ω) ∂μ := by
    simp_rw [heq, integral_const_mul]
  rcases hl.eq_or_lt with rfl | hlpos
  · have hJ (ω : Ω) : J X A ω = 0 := by
      by_cases ha : ω ∈ A
      · have hx : X ω = 0 := by
          by_contra hn
          have hp : 0 < X ω := lt_of_le_of_ne (hX ω) (Ne.symm hn)
          have hz := hwin ω ha hp
          simp at hz
          linarith [hV ω hp]
        simpa [J, ha] using hx
      · simp [J, ha]
    have hn (ω : Ω) : 0 ≤ q X V ω * Y ω := by
      rcases (hX ω).eq_or_lt with hx | hx
      · simp [q, ← hx]
      · exact mul_nonneg (div_nonneg (hV ω hx).le hx.le) (hy0 ω)
    have hz : (∫ ω, q X V ω * Y ω ∂μ) = 0 := by
      apply le_antisymm _ (integral_nonneg hn)
      rw [← hb, hcost] at hbudget
      simpa using hbudget
    have hae := (integral_eq_zero_iff_of_nonneg hn hycost).mp hz
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [hae] with ω hω
    have hY : Y ω = 0 := by
      rcases (hX ω).eq_or_lt with hx | hx
      · linarith [hy0 ω, hyX ω]
      · exact (mul_eq_zero.mp hω).resolve_left (div_pos (hV ω hx) hx).ne'
    rw [hY, hJ]
  · have hpoint (ω : Ω) : l * u (Y ω) ≤ q X V ω * Y ω := by
      rcases (hX ω).eq_or_lt with hx | hx
      · have hz : Y ω = 0 := by linarith [hy0 ω, hyX ω]
        simp [hz, h0]
      · calc
          l * u (Y ω) ≤ l * (Y ω * (u (X ω) / X ω)) :=
            mul_le_mul_of_nonneg_left (hchord _ _ (hy0 ω) (hyX ω) hx) hlpos.le
          _ = (l * u (X ω) / X ω) * Y ω := by ring
          _ ≤ q X V ω * Y ω :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hmax ω) hx.le) (hy0 ω)
    apply le_of_mul_le_mul_left _ hlpos
    calc
      l * (∫ ω, u (Y ω) ∂μ) = ∫ ω, l * u (Y ω) ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, q X V ω * Y ω ∂μ := integral_mono (hyu.const_mul l) hycost hpoint
      _ ≤ ∫ ω, q X V ω * xi ω ∂μ := hbudget
      _ = l * ∫ ω, u (J X A ω) ∂μ := hb.symm.trans hcost

#print axioms individual_optimality
end EqEuS4
