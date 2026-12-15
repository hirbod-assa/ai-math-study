/-
K2. Pointwise steps of the lower bound D_n >= b_n.

(1) `setup:thm:lower` (a), paper/sec_setup.tex lines 290-318, display (setup:eq:pointwise):
    "almost surely, S - L >= sum_{i=1}^n (X_i - c)_+", for every c >= L, where
    S = X_1 + ... + X_n >= L a.s., X_i >= 0, and L = ess inf S >= 0 (the note says "L >= 0 because
    every X_i >= 0").
    Lean: `setup_pointwise`. The random vector is replaced by a fixed point x : Fin n → ℝ of the
    sample space; the hypotheses are the pointwise facts the proof uses: x_i >= 0, L <= sum x_i,
    0 <= L, L <= c. (z)_+ is `max z 0`.
    `setup_pointwise_general` shows the same inequality with "0 <= L" replaced by the weaker
    "0 <= c" (this is all the proof uses: |J| c >= c needs c >= 0).
    `setup_pointwise_needs_c_nonneg` shows that some sign condition is needed: with L = c = -1,
    n = 2, x = (0,0) the inequality fails. This does not affect the note, where L >= 0 holds.

(2) `limits:lem:trunc`, paper/sec_limits.tex lines 24-30:
    "On the event {S >= s} we have sum_i min(X_i, s) >= s" (s >= 0, X_i >= 0).
    Lean: `trunc_pointwise`. Plus the pointwise identity min(x,s) = x - (x - s)_+ behind
    "E min(X,s) = mu - E(X - s)_+": `min_eq_sub_pos`.

The passage to expectations is not formalised (linearity of expectation of these pointwise
inequalities is standard; the probabilistic part is out of scope).
-/
import Mathlib

open Finset

namespace HAteam.K2

/-- `setup:thm:lower` (a), display (setup:eq:pointwise), with the note's hypotheses
(X_i >= 0, S >= L, L >= 0, c >= L), at a fixed sample point. -/
theorem setup_pointwise {n : ℕ} (x : Fin n → ℝ) (L c : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hS : L ≤ ∑ i, x i) (hL : 0 ≤ L) (hc : L ≤ c) :
    ∑ i, max (x i - c) 0 ≤ (∑ i, x i) - L := by
  by_cases hJ : ∃ j, c < x j
  · obtain ⟨j, hj⟩ := hJ
    -- for each i: max (x i - c) 0 ≤ x i, and for i = j it equals x j - c
    have key : ∑ i, max (x i - c) 0 + c ≤ ∑ i, x i := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
        (fun i => max (x i - c) 0) (Finset.mem_univ j)
      have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
        (fun i => x i) (Finset.mem_univ j)
      have hle : ∑ i ∈ Finset.univ.erase j, max (x i - c) 0 ≤ ∑ i ∈ Finset.univ.erase j, x i := by
        apply Finset.sum_le_sum
        intro i _
        have := hx i
        have : 0 ≤ c := le_trans hL hc
        exact max_le (by linarith) (hx i)
      have hj' : max (x j - c) 0 = x j - c := max_eq_left (by linarith)
      rw [← hsplit, ← hsplit2, hj']
      linarith
    linarith
  · have hJ' : ∀ i, x i ≤ c := fun i => not_lt.mp (fun h => hJ ⟨i, h⟩)
    have : ∑ i, max (x i - c) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact max_eq_right (by linarith [hJ' i])
    rw [this]
    linarith

/-- Same inequality with `0 ≤ L` weakened to `0 ≤ c`. -/
theorem setup_pointwise_general {n : ℕ} (x : Fin n → ℝ) (L c : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hS : L ≤ ∑ i, x i) (hc0 : 0 ≤ c) (hc : L ≤ c) :
    ∑ i, max (x i - c) 0 ≤ (∑ i, x i) - L := by
  by_cases hJ : ∃ j, c < x j
  · obtain ⟨j, hj⟩ := hJ
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i => max (x i - c) 0) (Finset.mem_univ j)
    have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i => x i) (Finset.mem_univ j)
    have hle : ∑ i ∈ Finset.univ.erase j, max (x i - c) 0 ≤ ∑ i ∈ Finset.univ.erase j, x i := by
      apply Finset.sum_le_sum
      intro i _
      exact max_le (by linarith [hx i]) (hx i)
    have hj' : max (x j - c) 0 = x j - c := max_eq_left (by linarith)
    rw [← hsplit, ← hsplit2, hj']
    linarith
  · have hJ' : ∀ i, x i ≤ c := fun i => not_lt.mp (fun h => hJ ⟨i, h⟩)
    have : ∑ i, max (x i - c) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact max_eq_right (by linarith [hJ' i])
    rw [this]
    linarith

/-- Some sign condition on `c` (or `L`) is needed: n = 2, x = (0,0), L = c = -1. -/
theorem setup_pointwise_needs_c_nonneg :
    ¬ (∑ i : Fin 2, max ((fun _ => (0 : ℝ)) i - (-1)) 0
        ≤ (∑ i : Fin 2, (fun _ => (0 : ℝ)) i) - (-1)) := by
  simp

/-- `limits:lem:trunc`: on {S >= s}, sum_i min(X_i, s) >= s, for s >= 0 and X_i >= 0. -/
theorem trunc_pointwise {n : ℕ} (x : Fin n → ℝ) (s : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : 0 ≤ s) (hS : s ≤ ∑ i, x i) :
    s ≤ ∑ i, min (x i) s := by
  by_cases hJ : ∃ j, s ≤ x j
  · obtain ⟨j, hj⟩ := hJ
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i => min (x i) s) (Finset.mem_univ j)
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j, min (x i) s :=
      Finset.sum_nonneg (fun i _ => le_min (hx i) hs)
    rw [← hsplit, min_eq_right hj]
    linarith
  · have hJ' : ∀ i, x i < s := fun i => lt_of_not_ge (fun h => hJ ⟨i, h⟩)
    have : ∑ i, min (x i) s = ∑ i, x i :=
      Finset.sum_congr rfl (fun i _ => min_eq_left (hJ' i).le)
    rw [this]
    exact hS

/-- The pointwise identity behind E min(X, s) = mu - E(X - s)_+. -/
theorem min_eq_sub_pos (x s : ℝ) : min x s = x - max (x - s) 0 := by
  rcases le_total x s with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

end HAteam.K2
