/-
eq:ups:centre. The mixed objective using the exact weighting for the centre
and the envelope for other agents bounds the allocation score. Equality
with the jackpot value holds if a mixed maximiser has all non-centre
coordinates in the contact interval. Here p is the post-rounding layer
profile, U is the set of feasible utility scores, and h_c is the upper
bound on mixed simplex scores. The probabilistic comparison to the
post-rounding profiles is supplied as a hypothesis. The strict numerical
comparison with the envelope bound is outside this check.
-/
import Mathlib
open MeasureTheory Set BigOperators
open scoped Classical
namespace EqUpsCentre

noncomputable def mixed (w envelope : ℝ → ℝ) {ι : Type*} (c i : ι) (s : ℝ) : ℝ :=
  if i = c then w s else envelope s

def score {ι : Type*} [Fintype ι] (l : ι → ℝ) (w : ι → ℝ → ℝ) (p : ι → ℝ) :=
  ∑ i, l i * w i (p i)

theorem centre_bound {ι T : Type*} [Fintype ι] [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν]
    (w envelope : ℝ → ℝ) (c : ι) (l : ι → ℝ) (p : T → ι → ℝ) (u h_c : ℝ)
    (hdom : u ≤ ∫ t, score l (mixed w envelope c) (p t) ∂ν)
    (hint : Integrable (fun t => score l (mixed w envelope c) (p t)) ν)
    (hs : ∀ᵐ t ∂ν, (∀ i, 0 ≤ p t i) ∧ (∑ i, p t i) = 1)
    (hmax : ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
      score l (mixed w envelope c) q ≤ h_c) : u ≤ h_c := by
  have hh : ∀ᵐ t ∂ν, score l (mixed w envelope c) (p t) ≤ h_c := by
    filter_upwards [hs] with t ht
    exact hmax (p t) ht.1 ht.2
  exact hdom.trans (by simpa using integral_mono_ae hint (integrable_const h_c) hh)

theorem comparison_and_contact {ι : Type*} [Fintype ι]
    (w envelope : ℝ → ℝ) (c : ι) (l q : ι → ℝ) (γ : ℝ)
    (hw : ∀ s ∈ Icc 0 1, w s ≤ envelope s)
    (hcontact : ∀ s ∈ Icc 0 γ, w s = envelope s)
    (hl : ∀ i, 0 ≤ l i) (hq : ∀ i, q i ∈ Icc 0 1) :
    score l (fun _ => w) q ≤ score l (mixed w envelope c) q ∧
    score l (mixed w envelope c) q ≤ score l (fun _ => envelope) q ∧
    ((∀ i ≠ c, q i ≤ γ) → score l (mixed w envelope c) q = score l (fun _ => w) q) := by
  refine ⟨?_,?_,?_⟩
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hl i)
    unfold mixed
    split
    · exact le_rfl
    · exact hw _ (hq i)
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hl i)
    unfold mixed
    split
    · exact hw _ (hq i)
    · exact le_rfl
  · intro h
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    unfold mixed
    split
    · rfl
    · rename_i hi
      exact (hcontact _ ⟨(hq i).1,h i hi⟩).symm

#print axioms centre_bound
#print axioms comparison_and_contact
end EqUpsCentre
