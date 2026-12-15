/-
# rm:prud:main
Under (S), third-order consistency, existence of simple convex subgradient
profiles, and existence of nonnegative nondecreasing convex profiles are
equivalent. This checks the finite weighted supporting inequality for an
elementary coupled step. The weights p are atom masses; profile is a
nonnegative constant plus a nonnegative finite combination of hinges
max(x-t,0), the interpolating form for nonnegative increasing convex
profiles. Coupled-step tests are the mean and hinge moments of the increment.
The step theorem assumes the displayed representation and a supporting
inequality at the endpoints. A second theorem checks that the finite scalar
subgradients are nonnegative and ordered at distinct loss values for a monotone
swap-invariant functional with equal positive atom weights p. Neither theorem
establishes profile existence or global dominance.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Logic.Equiv.Basic

open scoped BigOperators
namespace RMPrudMain

theorem finite_profile_step {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p x y : ι → ℝ) (t w : κ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hw : ∀ j, 0 ≤ w j)
    (mean : 0 ≤ ∑ i, p i * (y i - x i))
    (hinges : ∀ c : ℝ, 0 ≤ ∑ i, p i * (max (x i - c) 0 * (y i - x i)))
    (f : (ι → ℝ) → ℝ)
    (support : f x + (∑ i, p i * ((a + ∑ j, w j * max (x i - t j) 0) *
      (y i - x i))) ≤ f y) :
    f x ≤ f y := by
  have hsum : (∑ i, p i * ((a + ∑ j, w j * max (x i - t j) 0) * (y i - x i))) =
      a * (∑ i, p i * (y i - x i)) +
        ∑ j, w j * (∑ i, p i * (max (x i - t j) 0 * (y i - x i))) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => w j * (p i * (max (x i - t j) 0 * (y i - x i)))), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  exact (le_add_of_nonneg_right (hsum.symm ▸ add_nonneg (mul_nonneg ha mean)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hinges (t j))))).trans support

theorem finite_subgradient_sign_and_order {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x φ : ι → ℝ) (f : (ι → ℝ) → ℝ) (p : ℝ) (hp : 0 < p)
    (hmon : Monotone f) (hswap : ∀ i j, f (x ∘ Equiv.swap i j) = f x)
    (hsub : ∀ y, f x + (∑ i, p * φ i * (y i - x i)) ≤ f y) :
    (∀ i, 0 ≤ φ i) ∧ ∀ i j, x i < x j → φ i ≤ φ j := by
  constructor
  · intro i
    let y := Function.update x i (x i - 1)
    have hy : y ≤ x := by
      intro k
      by_cases hk : k = i
      · subst k
        simp [y]
      · simp [y, Function.update_of_ne hk]
    have h := (hsub y).trans (hmon hy)
    have hsum : (∑ k, p * φ k * (y k - x k)) = -(p * φ i) := by
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro k _ hk
        simp [y, Function.update_of_ne hk]
      · simp
    rw [hsum] at h
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ p * φ i) hp
  · intro i j hij
    have hne : i ≠ j := fun h => (ne_of_lt hij) (congrArg x h)
    let y := x ∘ Equiv.swap i j
    have h := hsub y
    have hsum : (∑ k, p * φ k * (y k - x k)) =
        p * (φ i - φ j) * (x j - x i) := by
      calc
        _ = ∑ k ∈ ({i,j} : Finset ι), p * φ k * (y k - x k) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk
          have hki : k ≠ i := fun e => hk (by simp [e])
          have hkj : k ≠ j := fun e => hk (by simp [e])
          simp [y, Equiv.swap_apply_of_ne_of_ne hki hkj]
        _ = _ := by
          simp [hne, y]
          ring
    rw [hsum, show f y = f x from hswap i j] at h
    by_contra hn
    have hpos := mul_pos (mul_pos hp (sub_pos.mpr (lt_of_not_ge hn))) (sub_pos.mpr hij)
    linarith

#print axioms finite_profile_step
#print axioms finite_subgradient_sign_and_order
end RMPrudMain
