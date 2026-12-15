/-
eq:ups:aw. The objective of an allocation lies below the jackpot maximum
if the non-centre components have sufficiently small positive supports.
The functions p are the post-randomisation tails at complementary layers
and S are the original tails, over a probability space of layers (uniform
on [0,1] in the document). The simplex coverage and improvement of envelope
utility are supplied by the conditional jackpot lemma in the written proof.
The local bound is represented by p_i <= gamma for modified agents; the
unchanged agents keep their tail utility. H is any upper bound on simplex
scores. The conditional realisation and convex-order steps are hypotheses.
-/
import Mathlib
open MeasureTheory Set Filter BigOperators
namespace EqUpsAw

theorem allocation_bound {T ι : Type*} [MeasurableSpace T]
    [Fintype ι] (ν : Measure T) [IsProbabilityMeasure ν]
    (w envelope : ℝ → ℝ) (S p : ι → T → ℝ) (l : ι → ℝ)
    (γ H : ℝ) (modified : Set ι)
    (hl : ∀ i, 0 ≤ l i)
    (hcontact : ∀ s ∈ Icc 0 γ, w s = envelope s)
    (hprob : ∀ᵐ t ∂ν, (∀ i, 0 ≤ p i t) ∧ (∑ i, p i t) = 1)
    (heq : ∀ i ∉ modified, (∫ t, w (S i t) ∂ν) = ∫ t, w (p i t) ∂ν)
    (hsmall : ∀ i ∈ modified, ∀ᵐ t ∂ν, p i t ≤ γ)
    (himprove : ∀ i ∈ modified, (∫ t, w (S i t) ∂ν) ≤ ∫ t, envelope (p i t) ∂ν)
    (hint : ∀ i, Integrable (fun t => w (p i t)) ν)
    (hH : ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
      ∑ i, l i * w (q i) ≤ H) :
    ∑ i, l i * (∫ t, w (S i t) ∂ν) ≤ H := by
  classical
  calc
    _ ≤ ∑ i, l i * (∫ t, w (p i t) ∂ν) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hl i)
      by_cases hi : i ∈ modified
      · apply (himprove i hi).trans_eq
        apply integral_congr_ae
        filter_upwards [hprob, hsmall i hi] with t hp ht
        exact (hcontact (p i t) ⟨hp.1 i,ht⟩).symm
      · exact (heq i hi).le
    _ = ∫ t, ∑ i, l i * w (p i t) ∂ν := by
      rw [integral_finsetSum _ (fun i _ => (hint i).const_mul (l i))]
      simp_rw [integral_const_mul]
    _ ≤ H := by
      have hh : ∀ᵐ t ∂ν, (∑ i, l i * w (p i t)) ≤ H := by
        filter_upwards [hprob] with t ht
        exact hH (fun i => p i t) ht.1 ht.2
      have hc : (∫ _ : T, H ∂ν) = H := by simp
      rw [← hc]
      apply integral_mono_ae _ (integrable_const _) hh
      exact integrable_finsetSum _ (fun i _ => (hint i).const_mul (l i))

#print axioms allocation_bound
end EqUpsAw
