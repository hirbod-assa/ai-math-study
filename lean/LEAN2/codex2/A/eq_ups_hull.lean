/-
eq:ups:hull. The full claim concerns every point of the downward convex hull
of the jackpot vectors for cavex weighting. Here we specialise to two
jackpots and prove the finite probability-table construction, valid for
any weighting. p and q are the jackpot probability vectors, C is a joint
winning-index law, and C(i,i)=min(p_i,q_i) gives agent-wise nesting.
mixtureValue is the distortion score computed from the two nested layers.
Realisation of the table on an atomless space and combinations of three
or more jackpots are outside this file.
-/
import Mathlib
open BigOperators
namespace EqUpsHull

theorem nested_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : (∑ i, p i) = ∑ i, q i) :
    ∃ C : ι → ι → ℝ, (∀ i j, 0 ≤ C i j) ∧
      (∀ i, (∑ j, C i j) = p i) ∧ (∀ j, (∑ i, C i j) = q j) ∧
      ∀ i, C i i = min (p i) (q i) := by
  let d (i : ι) := min (p i) (q i)
  let a (i : ι) := p i - d i
  let b (i : ι) := q i - d i
  let D := ∑ i, a i
  have ha (i : ι) : 0 ≤ a i := sub_nonneg.mpr (min_le_left _ _)
  have hb (i : ι) : 0 ≤ b i := sub_nonneg.mpr (min_le_right _ _)
  have hd (i : ι) : 0 ≤ d i := le_min (hp i) (hq i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => ha i
  have hDb : (∑ i, b i) = D := by
    simp only [D,a,b,Finset.sum_sub_distrib,hs]
  let C (i j : ι) := (if i = j then d i else 0) + a i * b j / D
  have hr (i : ι) : a i * D / D = a i := by
    by_cases h : D = 0
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).mp h i (Finset.mem_univ _)
      simp [hzero]
    · field_simp
  have hc (j : ι) : D * b j / D = b j := by
    by_cases h : D = 0
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hb i).mp
        (hDb.trans h) j (Finset.mem_univ _)
      simp [hzero]
    · field_simp
  refine ⟨C,?_ ,?_,?_,?_⟩
  · intro i j
    apply add_nonneg
    · split
      · exact hd i
      · exact le_rfl
    · exact div_nonneg (mul_nonneg (ha i) (hb j)) hD
  · intro i
    simp only [C,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,hDb,hr]
    have he : (∑ j, if i = j then d i else 0) = d i := by
      rw [Fintype.sum_eq_single i]
      · simp
      · intro j hj
        simp [Ne.symm hj]
    rw [he]
    simp [a]
  · intro j
    simp only [C,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul]
    have he : (∑ i, if i = j then d i else 0) = d j := by
      rw [Fintype.sum_eq_single j]
      · simp
      · intro i hi
        simp [hi]
    rw [he]
    change d j + D * b j / D = q j
    rw [hc]
    simp [b]
  · intro i
    have hmul : a i * b i = 0 := by
      rcases le_total (p i) (q i) with h | h
      · simp [a,d,min_eq_left h]
      · simp [b,d,min_eq_right h]
    simp [C,hmul,d]

noncomputable def mixtureValue (w : ℝ → ℝ) (θ p q : ℝ) : ℝ :=
  if p ≤ q then (1-θ) * w q + θ * w p else θ * w p + (1-θ) * w q

theorem nested_score (w : ℝ → ℝ) (θ p q : ℝ) :
    mixtureValue w θ p q = θ * w p + (1-θ) * w q := by
  unfold mixtureValue
  split <;> ring

#print axioms nested_pair
#print axioms nested_score
end EqUpsHull
