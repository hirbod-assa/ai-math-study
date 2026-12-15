import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Discrete local utility on a uniform grid (rm.tex Lemmas rmP:prud:three:local and :coupling)

Grid points `z_i = a + i w`, `i = 0..K`.  `D_i = ĝ_i - f̂_i`, `κ_j = -Σ_{i ≤ j} D_i` (the difference of
the distribution functions at `z_j`).  For a profile `φ` with `φ_0 ≥ 0` and non-negative
second differences `c_k` (`c_0 = φ_1 - φ_0`):
* `disc_local`: if `Σ D = 0`, `Σ D_i i ≥ 0` and `Σ_i D_i ((i-k)_+)^2 ≥ 0` (`k < K`), then
  `Σ_{j<K} κ_j (φ_j + φ_{j+1}) ≥ 0`  (the "discrete local utility" `∫ u_φ d(Ĝ - F̂) ≥ 0`);
* `disc_step`: if moreover `|κ_j| ≤ 1` and `φ` is non-decreasing, then
  `Σ_{j<K} (κ_j^+ φ_j - κ_j^- φ_{j+1}) ≥ -(φ_K - φ_0)/2`  (the one-step coupling bound).
-/

open Finset

noncomputable section
namespace RmMain

/-- Abel summation -/
theorem abel_swap (D b : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ range (K+1), D i * ∑ j ∈ range i, b j =
      ∑ j ∈ range K, b j * (∑ i ∈ range (K+1), D i - ∑ i ∈ range (j+1), D i) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun i => D i * ∑ j ∈ range i, b j) (n+1), ih,
      sum_range_succ (fun j => b j * (∑ i ∈ range (n+1+1), D i - ∑ i ∈ range (j+1), D i)) n]
    have hT : ∑ i ∈ range (n+1+1), D i = ∑ i ∈ range (n+1), D i + D (n+1) := sum_range_succ D (n+1)
    rw [hT]
    have e : ∀ j ∈ range n, b j * (∑ i ∈ range (n+1), D i + D (n+1) - ∑ i ∈ range (j+1), D i) =
        b j * (∑ i ∈ range (n+1), D i - ∑ i ∈ range (j+1), D i) + D (n+1) * b j :=
      fun j _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, sum_range_succ b n]
    ring

def secDiff (φ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then φ 1 - φ 0 else (φ (k+1) - φ k) - (φ k - φ (k-1))

theorem secDiff_sum (φ : ℕ → ℝ) (j : ℕ) : ∑ k ∈ range (j+1), secDiff φ k = φ (j+1) - φ j := by
  induction j with
  | zero => simp [secDiff]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [secDiff, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    ring

theorem phi_repr (φ : ℕ → ℝ) (j : ℕ) :
    φ j = φ 0 + ∑ k ∈ range j, secDiff φ k * ((j:ℝ) - k) := by
  induction j with
  | zero => simp
  | succ n ih =>
    have e : ∀ k ∈ range (n+1), secDiff φ k * (((n+1 : ℕ) : ℝ) - k) =
        secDiff φ k * ((n:ℝ) - k) + secDiff φ k := fun k _ => by push_cast; ring
    rw [sum_congr rfl e, sum_add_distrib, secDiff_sum, sum_range_succ (fun k => secDiff φ k * ((n:ℝ) - k))]
    simp only [sub_self, mul_zero, add_zero]
    linarith

theorem psi_repr (φ : ℕ → ℝ) (i : ℕ) :
    ∑ j ∈ range i, (φ j + φ (j+1)) = 2 * i * φ 0 + ∑ k ∈ range i, secDiff φ k * ((i:ℝ) - k) ^ 2 := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have e : ∀ k ∈ range (n+1), secDiff φ k * (((n+1 : ℕ) : ℝ) - k) ^ 2 =
        secDiff φ k * ((n:ℝ) - k) ^ 2 + 2 * (secDiff φ k * ((n:ℝ) - k)) + secDiff φ k :=
      fun k _ => by push_cast; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, secDiff_sum,
      sum_range_succ (fun k => secDiff φ k * ((n:ℝ) - k) ^ 2),
      sum_range_succ (fun k => secDiff φ k * ((n:ℝ) - k))]
    have h3 := phi_repr φ n
    simp only [sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    push_cast
    linarith

theorem disc_local (K : ℕ) (D φ : ℕ → ℝ) (hsum : ∑ i ∈ range (K+1), D i = 0)
    (h1 : 0 ≤ ∑ i ∈ range (K+1), D i * i)
    (h2 : ∀ k < K, 0 ≤ ∑ i ∈ range (K+1), D i * (max ((i:ℝ) - k) 0) ^ 2)
    (hφ0 : 0 ≤ φ 0) (hc : ∀ k < K, 0 ≤ secDiff φ k) :
    0 ≤ ∑ j ∈ range K, (-∑ i ∈ range (j+1), D i) * (φ j + φ (j+1)) := by
  have hA := abel_swap D (fun j => φ j + φ (j+1)) K
  rw [hsum] at hA
  have e1 : ∑ j ∈ range K, (-∑ i ∈ range (j+1), D i) * (φ j + φ (j+1)) =
      ∑ i ∈ range (K+1), D i * ∑ j ∈ range i, (φ j + φ (j+1)) := by
    rw [hA]; exact sum_congr rfl fun j _ => by ring
  rw [e1]
  have e2 : ∀ i ∈ range (K+1), D i * ∑ j ∈ range i, (φ j + φ (j+1)) =
      2 * φ 0 * (D i * i) + ∑ k ∈ range K, secDiff φ k * (D i * (max ((i:ℝ) - k) 0) ^ 2) := by
    intro i hi
    rw [psi_repr]
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e3 : ∑ k ∈ range i, secDiff φ k * ((i:ℝ) - k) ^ 2 =
        ∑ k ∈ range K, secDiff φ k * (max ((i:ℝ) - k) 0) ^ 2 := by
      apply sum_subset_zero_on_sdiff (range_subset_range.mpr hiK)
      · intro k hk
        have : i ≤ k := by simpa using (mem_sdiff.mp hk).2
        have : (i:ℝ) ≤ k := by exact_mod_cast this
        rw [max_eq_right (by linarith)]; ring
      · intro k hk
        have : k < i := mem_range.mp hk
        have : (k:ℝ) < i := by exact_mod_cast this
        rw [max_eq_left (by linarith)]
    rw [e3, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl e2, sum_add_distrib, ← mul_sum, sum_comm]
  refine add_nonneg (mul_nonneg (by linarith) h1) (sum_nonneg fun k hk => ?_)
  rw [← mul_sum]
  exact mul_nonneg (hc k (mem_range.mp hk)) (h2 k (mem_range.mp hk))

theorem disc_step (K : ℕ) (κ φ : ℕ → ℝ) (hκ : ∀ j < K, |κ j| ≤ 1)
    (hmono : ∀ j < K, φ j ≤ φ (j+1)) (hL : 0 ≤ ∑ j ∈ range K, κ j * (φ j + φ (j+1))) :
    -(φ K - φ 0) / 2 ≤ ∑ j ∈ range K, (max (κ j) 0 * φ j - max (-κ j) 0 * φ (j+1)) := by
  have hterm : ∀ j ∈ range K, κ j * (φ j + φ (j+1)) / 2 - (φ (j+1) - φ j) / 2 ≤
      max (κ j) 0 * φ j - max (-κ j) 0 * φ (j+1) := by
    intro j hj
    have hj' := mem_range.mp hj
    have hk := abs_le.mp (hκ j hj')
    have hm := hmono j hj'
    rcases le_total 0 (κ j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      nlinarith
    · rw [max_eq_right h, max_eq_left (by linarith)]
      nlinarith
  have hs := sum_le_sum hterm
  rw [sum_sub_distrib, ← sum_div, ← sum_div, sum_range_sub (fun j => φ j)] at hs
  linarith

end RmMain
end

#print axioms RmMain.disc_local
#print axioms RmMain.disc_step
