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

namespace RMPrudMain

noncomputable def profileSlope (x v : ℕ → ℝ) (i : ℕ) :=
  (v (i+1)-v i)/(x (i+1)-x i)

noncomputable def hingeProfile (x v : ℕ → ℝ) (N : ℕ) (u : ℝ) :=
  v 0 + profileSlope x v 0 * max (u-x 0) 0 +
    ∑ i ∈ Finset.range N, (profileSlope x v (i+1) - profileSlope x v i) * max (u-x (i+1)) 0

/-- The nonnegative hinge coefficients are the successive differences
of adjacent slopes. Beyond the final strike no further coefficients
enter; values are interpolated on the atoms from zero to N+1. -/
theorem finite_hinge_interpolation (x v : ℕ → ℝ) (N : ℕ)
    (hx : StrictMono x) :
    ∀ k ≤ N + 1, hingeProfile x v N (x k) = v k := by
  have evalStep (k : ℕ) :
      hingeProfile x v k (x (k+1)) - hingeProfile x v k (x k) =
        v (k+1)-v k := by
    have hend (j : ℕ) (hj : j ≤ k) :
        max (x (k+1)-x j) 0 - max (x k-x j) 0 = x (k+1)-x k := by
      rw [max_eq_left (sub_nonneg.mpr (hx.monotone (hj.trans (Nat.le_succ k)))),
        max_eq_left (sub_nonneg.mpr (hx.monotone hj))]
      ring
    have hsum : (∑ i ∈ Finset.range k, (profileSlope x v (i+1) - profileSlope x v i) *
        max (x (k+1)-x (i+1)) 0) -
        (∑ i ∈ Finset.range k, (profileSlope x v (i+1) - profileSlope x v i) *
        max (x k-x (i+1)) 0) =
        (profileSlope x v k - profileSlope x v 0) * (x (k+1)-x k) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub (profileSlope x v) k, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← mul_sub, hend (i+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
    have hmul : profileSlope x v k * (x (k+1)-x k) = v (k+1)-v k :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hx (Nat.lt_succ_self k)).ne')
    unfold hingeProfile
    linarith only [hsum, hmul, congrArg (fun z => profileSlope x v 0 * z) (hend 0 (Nat.zero_le k))]
  have extend (k j : ℕ) (h : j ≤ k+1) :
      hingeProfile x v (k+1) (x j) = hingeProfile x v k (x j) := by
    unfold hingeProfile
    rw [Finset.sum_range_succ, max_eq_right (sub_nonpos.mpr (hx.monotone h)), mul_zero, add_zero]
  induction N with
  | zero =>
    intro k hk
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · simp [hingeProfile]
    · have h0 : hingeProfile x v 0 (x 0) = v 0 := by simp [hingeProfile]
      have h := evalStep 0
      linarith
  | succ N ih =>
    intro k hk
    by_cases h : k ≤ N+1
    · exact (extend N k h).trans (ih k h)
    · have he : k = N+1+1 := by omega
      subst k
      have h0 := (extend N (N+1) le_rfl).trans (ih (N+1) le_rfl)
      linarith [evalStep (N+1)]

theorem finite_hinge_coefficients_nonnegative (x v : ℕ → ℝ) (N : ℕ)
    (hx : StrictMono x) (h0 : 0 ≤ v 0) (h1 : v 0 ≤ v 1)
    (hconv : ∀ i < N, profileSlope x v i ≤ profileSlope x v (i+1)) :
    0 ≤ v 0 ∧ 0 ≤ profileSlope x v 0 ∧
      ∀ i < N, 0 ≤ profileSlope x v (i+1)-profileSlope x v i :=
  ⟨h0, div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (hx.monotone (by decide))),
    fun i hi => sub_nonneg.mpr (hconv i hi)⟩

#print axioms finite_hinge_interpolation
#print axioms finite_hinge_coefficients_nonnegative
end RMPrudMain
