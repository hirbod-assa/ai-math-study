/-
# rm:prud:reach
Strict third-order dominance with a positive shift admits finite chains of
coupled steps, while unequal balanced laws cannot be linked without a shift
even if increasing-convex-order steps are allowed. Here the no-shift obstruction
is checked for chains of coupled steps on a fixed finite probability space.
The functions p, x and y represent atom weights and losses; step is the
document's relation on a coupling, and shiftedSecond is the shifted square
moment used in its proof. The shifted construction and increasing-convex-order
steps are outside this statement. The final conclusion is pointwise equality
on the common space.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace RMPrudReach

variable {ι : Type*} [Fintype ι]

def step (p x y : ι → ℝ) : Prop :=
  0 ≤ ∑ i, p i * (y i - x i) ∧
  ∀ c : ℝ, 0 ≤ ∑ i, p i * (max (x i - c) 0 * (y i - x i))

def shiftedSecond (p x : ι → ℝ) (c : ℝ) : ℝ :=
  ∑ i, p i * (x i - c)^2

theorem step_energy {p x y : ι → ℝ} {c : ℝ} (hc : ∀ i, c ≤ x i)
    (h : step p x y) :
    (∑ i, p i * (y i - x i)^2) ≤ shiftedSecond p y c - shiftedSecond p x c := by
  have ht := h.2 c
  simp only [max_eq_left (sub_nonneg.mpr (hc _))] at ht
  have hid : shiftedSecond p y c - shiftedSecond p x c =
      2 * (∑ i, p i * ((x i - c) * (y i - x i))) +
        ∑ i, p i * (y i - x i)^2 := by
    unfold shiftedSecond
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

theorem balanced_chain_constant {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (x : ℕ → ι → ℝ) (N : ℕ) (c : ℝ) (hc : ∀ k ≤ N, ∀ i, c ≤ x k i)
    (hstep : ∀ k < N, step p (x k) (x (k+1)))
    (hmean : (∑ i, p i * x 0 i) = ∑ i, p i * x N i)
    (hsecond : (∑ i, p i * x 0 i ^ 2) = ∑ i, p i * x N i ^ 2) :
    x 0 = x N := by
  have hexpand (v : ι → ℝ) : shiftedSecond p v c =
      (∑ i, p i * v i ^ 2) - 2 * c * (∑ i, p i * v i) + ∑ i, p i * c^2 := by
    unfold shiftedSecond
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hends : shiftedSecond p (x 0) c = shiftedSecond p (x N) c := by
    rw [hexpand, hexpand, hmean, hsecond]
  have hnon (k : ℕ) : 0 ≤ ∑ i, p i * (x (k+1) i - x k i)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)
  have he (k : ℕ) (hk : k < N) := step_energy (hc k hk.le) (hstep k hk)
  have hm : Monotone (fun k : ℕ => shiftedSecond p (x (min k N)) c) := by
    apply monotone_nat_of_le_succ
    intro k
    by_cases hk : k < N
    · simpa only [min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk)] using
        (show shiftedSecond p (x k) c ≤ shiftedSecond p (x (k+1)) c by
          linarith [he k hk, hnon k])
    · have hkn := Nat.le_of_not_gt hk
      rw [min_eq_right hkn, min_eq_right (hkn.trans (Nat.le_succ k))]
  have hf (k : ℕ) (hk : k ≤ N) : shiftedSecond p (x k) c = shiftedSecond p (x 0) c := by
    have h₁ := hm (Nat.zero_le k)
    have h₂ := hm hk
    simp only [min_eq_left (Nat.zero_le N), min_eq_left hk, min_self] at h₁ h₂
    exact le_antisymm (h₂.trans_eq hends.symm) h₁
  have hsame (k : ℕ) (hk : k < N) : x k = x (k+1) := by
    have hbound := he k hk
    rw [hf k hk.le, hf (k+1) (Nat.succ_le_of_lt hk), sub_self] at hbound
    funext i
    have hi := Finset.single_le_sum
      (f := fun j => p j * (x (k+1) j - x k j)^2)
      (fun j _ => mul_nonneg (hp j).le (sq_nonneg _)) (Finset.mem_univ i)
    have hprod := hi.trans hbound
    by_contra hne
    exact (not_lt_of_ge hprod) (mul_pos (hp i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))))
  have hlast (k : ℕ) : k ≤ N → x 0 = x k := by
    induction k with
    | zero => intro; rfl
    | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_succ_le hk)).trans (hsame k (Nat.lt_of_succ_le hk))
  exact hlast N le_rfl

#print axioms balanced_chain_constant
end RMPrudReach
