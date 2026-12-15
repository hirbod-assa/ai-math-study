/-
K1. Deterministic kernel of Proposition `limits:prop:bernoulli` (paper/sec_limits.tex, lines 70-85).

Note's text (proof, upper bound):
  "For real y and p in (0,1) we have floor(y) - floor(y-p) = 1{frac(y) < p} ...
   With y = U + i p this gives X_i = floor(U+ip) - floor(U+(i-1)p), and the sum telescopes:
   S = floor(U+np) - floor(U) = floor(U+np) >= floor(np), because 0 <= U < 1."
and the statement: X_i = 1{frac(U+ip) < p}, S = floor(U+np) >= floor(np), Delta_n = frac(np).

Correspondence:
* `floor_sub_floor_sub` : the identity floor(y) - floor(y-p) = 1{frac y < p}, for 0 < p < 1.
* `bernoulli_telescope` : for every real u (not only u in [0,1)), every p in (0,1) and n : ℕ,
      sum_{i=1}^n 1{frac(u + i p) < p} = floor(u + n p) - floor(u).
* `bernoulli_sum_floor` : for u in [0,1): the sum equals floor(u + n p) and is >= floor(n p).
* `bernoulli_deficit` : n p - floor(n p) = frac(n p) (the last display, Delta_n = n mu - W_n with
  mu = p and W_n = floor(np); the identification of W_n uses Theorem limits:thm:lattice(b) and the
  coupling, which are NOT formalised here).
Not formalised: that frac(U + i p) is uniform (probability), and W_n = floor(np) itself.
The indicator 1{.} is written `if _ then 1 else 0` with values in ℤ.
-/
import Mathlib

open Finset

namespace HAteam.K1

/-- `limits:prop:bernoulli`, proof: floor(y) - floor(y - p) = 1{frac(y) < p} for 0 < p < 1. -/
theorem floor_sub_floor_sub (y p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ⌊y⌋ - ⌊y - p⌋ = if Int.fract y < p then 1 else 0 := by
  have hy : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
  have hf0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hf1 : Int.fract y < 1 := Int.fract_lt_one y
  split_ifs with h
  · have : ⌊y - p⌋ = ⌊y⌋ - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    omega
  · have h' : p ≤ Int.fract y := not_lt.mp h
    have : ⌊y - p⌋ = ⌊y⌋ := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    omega

/-- `limits:prop:bernoulli`, proof: the telescoping sum, for every real `u`:
sum_{i=1}^n 1{frac(u + i p) < p} = floor(u + n p) - floor(u). -/
theorem bernoulli_telescope (u p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (∑ i ∈ Icc 1 n, (if Int.fract (u + i * p) < p then (1 : ℤ) else 0))
      = ⌊u + n * p⌋ - ⌊u⌋ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih,
      ← floor_sub_floor_sub (u + ((k + 1 : ℕ) : ℝ) * p) p hp0 hp1]
    have : u + ((k + 1 : ℕ) : ℝ) * p - p = u + (k : ℝ) * p := by push_cast; ring
    rw [this]
    ring

/-- `limits:prop:bernoulli`: for u in [0,1), S = floor(u + n p) >= floor(n p). -/
theorem bernoulli_sum_floor (u p : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) :
    (∑ i ∈ Icc 1 n, (if Int.fract (u + i * p) < p then (1 : ℤ) else 0)) = ⌊u + n * p⌋ ∧
      ⌊(n : ℝ) * p⌋ ≤ ∑ i ∈ Icc 1 n, (if Int.fract (u + i * p) < p then (1 : ℤ) else 0) := by
  have hfl : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hu0, hu1⟩
  have hS := bernoulli_telescope u p hp0 hp1 n
  rw [hfl, sub_zero] at hS
  refine ⟨hS, ?_⟩
  rw [hS]
  exact Int.floor_mono (by linarith)

/-- `limits:prop:bernoulli`: with mu = p and W_n = floor(n p), Delta_n = n mu - W_n = frac(n p). -/
theorem bernoulli_deficit (n : ℕ) (p : ℝ) :
    (n : ℝ) * p - (⌊(n : ℝ) * p⌋ : ℝ) = Int.fract ((n : ℝ) * p) := by
  rw [Int.fract]

end HAteam.K1
