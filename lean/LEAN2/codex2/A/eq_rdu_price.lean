/-
eq:rdu:price. Under (W0), (Wε) and nontrivial endowments, the reference
probability is the only absolutely continuous equilibrium price.
The quantile functions v and h represent the ordered density and the
antitone demands in the proof. Quantile rigidity is proved given the
pointwise vanishing covariance product. A second theorem checks the
profitable-bet arithmetic for an interior constant demand: q is the price
of the event and p is its distorted probability. It uses the affine
two-point cost and value formulas directly. The rearrangement, extraction
of the pointwise condition from the covariance integral, existence of
the cheap event, and corner allocations are outside this check.
-/
import Mathlib
open BigOperators
namespace EqRduPrice

theorem quantile_rigidity {T ι : Type*} [LinearOrder T] [Fintype ι]
    (v : T → ℝ) (h : ι → T → ℝ)
    (hv : ∃ a b, v a ≠ v b) (hh : ∀ i, Antitone (h i))
    (hprod : ∀ a b, (v a-v b) * ((∑ i, h i a) - ∑ i, h i b) = 0) :
    ∀ i a b, h i a = h i b := by
  let G (t : T) := ∑ i, h i t
  have hG_of_ne {a b : T} (hne : v a ≠ v b) : G a = G b :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hprod a b)).resolve_left (sub_ne_zero.mpr hne))
  have hG (a b : T) : G a = G b := by
    by_cases hab : v a = v b
    · obtain ⟨x,y,hxy⟩ := hv
      have hz : ∃ z, v a ≠ v z := by
        by_cases hx : v a = v x
        · exact ⟨y,fun hy => hxy (hx.symm.trans hy)⟩
        · exact ⟨x,hx⟩
      obtain ⟨z,hz⟩ := hz
      exact (hG_of_ne hz).trans (hG_of_ne (hab ▸ hz)).symm
    · exact hG_of_ne hab
  have ordered {a b : T} (hab : a ≤ b) (i : ι) : h i a = h i b := by
    have hz : ∑ j, (h j a - h j b) = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hG a b)
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => sub_nonneg.mpr (hh j hab)).mp hz i (Finset.mem_univ _))
  intro i a b
  rcases le_total a b with hab | hba
  · exact ordered hab i
  · exact (ordered hba i).symm

theorem profitable_bet (c q p : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hcheap : q < p) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 < b ∧ a+b ≤ 1 ∧ a+b*q = c ∧ c < a+b*p := by
  let b := min c (1-c)
  have hb : 0 < b := lt_min hc₀ (sub_pos.mpr hc₁)
  have hbc : b ≤ c := min_le_left _ _
  have hb1 : b ≤ 1-c := min_le_right _ _
  have h1 := mul_nonneg hb.le hq₀
  have h2 := mul_le_mul_of_nonneg_left hq₁ hb.le
  refine ⟨c-b*q,b,by linarith,hb,by linarith,by ring,?_⟩
  nlinarith [mul_pos hb (sub_pos.mpr hcheap)]

#print axioms quantile_rigidity
#print axioms profitable_bet
end EqRduPrice
