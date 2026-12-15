/-
K3. Pointwise steps of the two dual lower bounds.

(1) `decr:lem-dual`, paper/sec_decr.tex lines 152-172. Proof: "Fix t in [0, W_n/n) and s in (nt, W_n)
    ... S >= s almost surely. Put L = s - nt > 0. We claim that, almost surely,
    sum_i min(L, (X_i - t)_+) >= L."  Then "using E min(L,(X-t)_+) = E(X-t)_+ - E(X-t-L)_+ and
    E(X-t)_+ = mu - t + E(t-X)_+ ... n(mu - t + E(t-X)_+ - Psi(s-(n-1)t)) >= s - nt, i.e.
    n mu - s >= n Psi(s-(n-1)t) - n E(t-X)_+. Here t + L = s - (n-1)t."
    Lean:
    * `dual_pointwise` : the claim, at a fixed sample point, with the note's hypotheses
      (X_i >= 0, t >= 0, n t < s <= S). `dual_pointwise_general` shows that only 0 <= L
      (i.e. n t <= s) and S >= s are used: neither X_i >= 0 nor t >= 0 is needed.
    * `min_pos_identity`  : min(L,(y-t)_+) = (y-t)_+ - (y-t-L)_+ for L >= 0.
    * `pos_part_identity` : (y-t)_+ = y - t + (t-y)_+.
    * `dual_algebra`      : the rearrangement to n mu - s >= n psi - n e, and t + L = s-(n-1)t.

(2) `limits:prop:dual` (a), paper/sec_limits.tex lines 276-293. Proof: "Put b = s-(n-1)t; then b > t
    because s > nt. Let c(x) = max{t, min{x,b}}, so that c(x) = x - (x-b)_+ + (t-x)_+ for every
    real x ... We claim sum_i c(X_i) >= s on {S >= s}."
    Lean: `clip_identity` (needs t <= b, which the note derives from s > nt) and
    `clip_pointwise` (hypotheses: n t < s <= S; no sign condition on t or X_i is needed, though the
    note assumes t >= 0 and X_i >= 0).

Expectations are not formalised.
-/
import Mathlib

open Finset

namespace HAteam.K3

/-- General form of the `decr:lem-dual` pointwise claim: only `0 ≤ L` and `S ≥ s` are used. -/
theorem dual_pointwise_general {n : ℕ} (x : Fin n → ℝ) (t s : ℝ)
    (hL : 0 ≤ s - n * t) (hS : s ≤ ∑ i, x i) :
    s - n * t ≤ ∑ i, min (s - n * t) (max (x i - t) 0) := by
  set L := s - n * t with hLdef
  by_cases hJ : ∃ j, t + L ≤ x j
  · obtain ⟨j, hj⟩ := hJ
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i => min L (max (x i - t) 0)) (Finset.mem_univ j)
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j, min L (max (x i - t) 0) :=
      Finset.sum_nonneg (fun i _ => le_min hL (le_max_right _ _))
    have hj' : min L (max (x j - t) 0) = L :=
      min_eq_left (le_trans (by linarith) (le_max_left _ _))
    rw [← hsplit, hj']
    linarith
  · have hJ' : ∀ i, x i < t + L := fun i => lt_of_not_ge (fun h => hJ ⟨i, h⟩)
    have h1 : ∀ i, x i - t ≤ min L (max (x i - t) 0) := by
      intro i
      rcases le_total (x i - t) 0 with h | h
      · rw [max_eq_right h, min_eq_right hL]; exact h
      · rw [max_eq_left h, min_eq_right (by linarith [hJ' i])]
    have h2 : ∑ i, (x i - t) ≤ ∑ i, min L (max (x i - t) 0) :=
      Finset.sum_le_sum (fun i _ => h1 i)
    rw [Finset.sum_sub_distrib] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith

/-- `decr:lem-dual`, the pointwise claim with the note's hypotheses
(X_i >= 0, 0 <= t, n t < s, S >= s; L = s - n t). -/
theorem dual_pointwise {n : ℕ} (x : Fin n → ℝ) (t s : ℝ)
    (_hx : ∀ i, 0 ≤ x i) (_ht : 0 ≤ t) (hts : n * t < s) (hS : s ≤ ∑ i, x i) :
    s - n * t ≤ ∑ i, min (s - n * t) (max (x i - t) 0) :=
  dual_pointwise_general x t s (by linarith) hS

/-- min(L, (y-t)_+) = (y-t)_+ - (y-t-L)_+ for L >= 0. -/
theorem min_pos_identity (y t L : ℝ) (hL : 0 ≤ L) :
    min L (max (y - t) 0) = max (y - t) 0 - max (y - t - L) 0 := by
  rcases le_total (y - t) 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith), min_eq_right hL]; ring
  · rw [max_eq_left h]
    rcases le_total (y - t) L with h' | h'
    · rw [min_eq_right h', max_eq_right (by linarith)]; ring
    · rw [min_eq_left h', max_eq_left (by linarith)]; ring

/-- (y-t)_+ = y - t + (t-y)_+. -/
theorem pos_part_identity (y t : ℝ) : max (y - t) 0 = y - t + max (t - y) 0 := by
  rcases le_total y t with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- `decr:lem-dual`: the rearrangement after taking expectations (psi = Psi(s-(n-1)t),
e = E(t-X)_+), and t + L = s - (n-1)t. -/
theorem dual_algebra (n μ t s e ψ : ℝ) (h : s - n * t ≤ n * (μ - t + e - ψ)) :
    n * ψ - n * e ≤ n * μ - s ∧ t + (s - n * t) = s - (n - 1) * t := by
  constructor
  · nlinarith
  · ring

/-- `limits:prop:dual` (a): c(x) = max{t, min{x,b}} = x - (x-b)_+ + (t-x)_+ when t <= b. -/
theorem clip_identity (x t b : ℝ) (htb : t ≤ b) :
    max t (min x b) = x - max (x - b) 0 + max (t - x) 0 := by
  rcases le_total x t with h | h
  · rw [min_eq_left (le_trans h htb), max_eq_left h, max_eq_right (by linarith),
      max_eq_left (by linarith)]; ring
  · rcases le_total x b with h' | h'
    · rw [min_eq_left h', max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h', max_eq_right htb, max_eq_left (by linarith),
        max_eq_right (by linarith)]; ring

/-- `limits:prop:dual` (a): with b = s - (n-1)t and n t < s, sum_i c(x_i) >= s whenever
sum_i x_i >= s. -/
theorem clip_pointwise {n : ℕ} (x : Fin n → ℝ) (t s : ℝ)
    (hts : n * t < s) (hS : s ≤ ∑ i, x i) :
    s ≤ ∑ i, max t (min (x i) (s - (n - 1) * t)) := by
  set b := s - (n - 1) * t with hb
  have htb : t < b := by rw [hb]; linarith
  by_cases hJ : ∃ j, b < x j
  · obtain ⟨j, hj⟩ := hJ
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i => max t (min (x i) b)) (Finset.mem_univ j)
    have hrest : ∑ i ∈ Finset.univ.erase j, t ≤ ∑ i ∈ Finset.univ.erase j, max t (min (x i) b) :=
      Finset.sum_le_sum (fun i _ => le_max_left _ _)
    have hcard : ((Finset.univ.erase j).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      have : 1 ≤ n := Nat.succ_le_of_lt j.pos
      push_cast [this]
      ring
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hrest
    have hj' : max t (min (x j) b) = b := by
      rw [min_eq_right hj.le, max_eq_right htb.le]
    rw [← hsplit, hj']
    linarith
  · have hJ' : ∀ i, x i ≤ b := fun i => not_lt.mp (fun h => hJ ⟨i, h⟩)
    have h1 : ∑ i, x i ≤ ∑ i, max t (min (x i) b) :=
      Finset.sum_le_sum (fun i _ => by rw [min_eq_left (hJ' i)]; exact le_max_right _ _)
    linarith

end HAteam.K3
