/-
K5. Deterministic steps of Theorem `limits:thm:lattice` (b), (c) and Corollary `limits:cor:lattice` (a),
paper/sec_limits.tex lines 36-61 and 112-123.

(b) The note: "Let k be an element of the set [k in hZ, k >= 0, k + n E(X-k)_+ <= n mu]. As k <= n mu,
    E(X-k)_+ >= E(X-n mu)_+, so k <= n mu - n E(X - n mu)_+ = n mu - b_n; as k in hZ,
    k <= h floor((n mu - b_n)/h). Therefore D_n = n mu - W_n >= n mu - h floor((n mu - b_n)/h)
    = b_n + h frac((n mu - b_n)/h)", and "beta + frac(x - beta) >= frac(x)" for beta >= 0.
    Lean: the function y ↦ E(X-y)_+ is replaced by an abstract `Ψ : ℝ → ℝ` with the only two
    properties the step uses: Ψ >= 0 and Ψ antitone. b_n is `n * Ψ (n * μ)`. The inputs
    "W_n in hZ, W_n >= 0" (part (a)) and "W_n + n E(X - W_n)_+ <= n mu" (Lemma limits:lem:trunc)
    are hypotheses of `lattice_b`, exactly as the note uses them.
    * `lattice_floor_step` : k in hZ, k <= a  ==>  k <= h floor(a/h).
    * `sub_floor_eq_frac`  : a - h floor(a/h) = h frac(a/h).
    * `frac_shift`         : frac x <= beta + frac(x - beta) for beta >= 0.
    * `lattice_set_bound`  : every k in hZ with k + nΨ(k) <= n mu satisfies k <= h floor((nmu-b_n)/h)
                             (k >= 0 is not needed).
    * `lattice_b`          : D_n := n mu - W >= b_n + h frac((n mu - b_n)/h) >= h frac(n mu/h).
(c) "as both numbers lie in hZ, W_n <= n mu - h": `lattice_c`.
Cor (a): "dist(x-y,Z) <= dist(x,Z) + dist(y,Z)" and "h frac(a_n) >= h dist(a_n,Z)":
    `distZ_sub_le`, `distZ_le_fract`, with dist(x,Z) := |x - round x|; `distZ_le` shows this is
    <= |x - m| for every integer m, i.e. it is the note's min_m |x - m| (the min is attained at round x).
-/
import Mathlib

namespace HAteam.K5

/-- `limits:thm:lattice` (b): k in hZ, k <= a  ==>  k <= h floor(a/h). -/
theorem lattice_floor_step (h a k : ℝ) (hh : 0 < h) (hk : ∃ j : ℤ, k = h * j) (hka : k ≤ a) :
    k ≤ h * ⌊a / h⌋ := by
  obtain ⟨j, rfl⟩ := hk
  have hj : (j : ℝ) ≤ a / h := by rw [le_div_iff₀ hh]; linarith
  have : j ≤ ⌊a / h⌋ := Int.le_floor.mpr hj
  have : (j : ℝ) ≤ ⌊a / h⌋ := by exact_mod_cast this
  nlinarith

/-- a - h floor(a/h) = h frac(a/h). -/
theorem sub_floor_eq_frac (h a : ℝ) (hh : h ≠ 0) : a - h * ⌊a / h⌋ = h * Int.fract (a / h) := by
  rw [Int.fract]; field_simp

/-- beta + frac(x - beta) >= frac(x) for beta >= 0. -/
theorem frac_shift (x β : ℝ) (hβ : 0 ≤ β) : Int.fract x ≤ β + Int.fract (x - β) := by
  have : ⌊x - β⌋ ≤ ⌊x⌋ := Int.floor_mono (by linarith)
  have : (⌊x - β⌋ : ℝ) ≤ ⌊x⌋ := by exact_mod_cast this
  rw [Int.fract, Int.fract]; linarith

/-- `limits:thm:lattice` (b): every element k of the set defining k*_n is <= h floor((n mu - b_n)/h),
with b_n = n Ψ(n mu), Ψ >= 0 antitone. -/
theorem lattice_set_bound (h μ k : ℝ) (n : ℕ) (Ψ : ℝ → ℝ) (hh : 0 < h)
    (hΨ0 : ∀ y, 0 ≤ Ψ y) (hΨ : Antitone Ψ)
    (hk : ∃ j : ℤ, k = h * j) (hkset : k + n * Ψ k ≤ n * μ) :
    k ≤ h * ⌊(n * μ - n * Ψ (n * μ)) / h⌋ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk_le : k ≤ n * μ := by nlinarith [hΨ0 k]
  have hmono : Ψ (n * μ) ≤ Ψ k := hΨ hk_le
  apply lattice_floor_step h _ k hh hk
  nlinarith

/-- `limits:thm:lattice` (b), the chain of inequalities for D_n = n mu - W_n. -/
theorem lattice_b (h μ W : ℝ) (n : ℕ) (Ψ : ℝ → ℝ) (hh : 0 < h)
    (hΨ0 : ∀ y, 0 ≤ Ψ y) (hΨ : Antitone Ψ)
    (hW : ∃ j : ℤ, W = h * j) (hTr : W + n * Ψ W ≤ n * μ) :
    W ≤ h * ⌊(n * μ - n * Ψ (n * μ)) / h⌋ ∧
    n * Ψ (n * μ) + h * Int.fract ((n * μ - n * Ψ (n * μ)) / h) ≤ n * μ - W ∧
    h * Int.fract (n * μ / h) ≤ n * Ψ (n * μ) + h * Int.fract ((n * μ - n * Ψ (n * μ)) / h) := by
  have h1 := lattice_set_bound h μ W n Ψ hh hΨ0 hΨ hW hTr
  refine ⟨h1, ?_, ?_⟩
  · have := sub_floor_eq_frac h (n * μ - n * Ψ (n * μ)) hh.ne'
    linarith
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hβ : 0 ≤ n * Ψ (n * μ) / h := div_nonneg (mul_nonneg hn (hΨ0 _)) hh.le
    have := frac_shift (n * μ / h) (n * Ψ (n * μ) / h) hβ
    have e : n * μ / h - n * Ψ (n * μ) / h = (n * μ - n * Ψ (n * μ)) / h := by ring
    rw [e] at this
    have := mul_le_mul_of_nonneg_left this hh.le
    rw [mul_add, mul_div_cancel₀ _ hh.ne'] at this
    exact this

/-- `limits:thm:lattice` (c): W, n mu in hZ and W < n mu  ==>  W <= n mu - h. -/
theorem lattice_c (h W M : ℝ) (hh : 0 < h) (hW : ∃ j : ℤ, W = h * j) (hM : ∃ j : ℤ, M = h * j)
    (hlt : W < M) : W ≤ M - h := by
  obtain ⟨j, rfl⟩ := hW
  obtain ⟨m, rfl⟩ := hM
  have : (j : ℝ) < m := lt_of_mul_lt_mul_left hlt hh.le
  have : j < m := by exact_mod_cast this
  have : j + 1 ≤ m := this
  have : (j : ℝ) + 1 ≤ m := by exact_mod_cast this
  nlinarith

/-- dist(x, Z), realised as |x - round x|. -/
noncomputable def distZ (x : ℝ) : ℝ := |x - round x|

/-- distZ x is the minimum over integers m of |x - m|. -/
theorem distZ_le (x : ℝ) (m : ℤ) : distZ x ≤ |x - m| := round_le x m

/-- `limits:cor:lattice` (a): dist(x - y, Z) <= dist(x, Z) + dist(y, Z). -/
theorem distZ_sub_le (x y : ℝ) : distZ (x - y) ≤ distZ x + distZ y := by
  have h1 := distZ_le (x - y) (round x - round y)
  have h2 : |x - y - ((round x - round y : ℤ) : ℝ)| ≤ |x - round x| + |y - round y| := by
    have : x - y - ((round x - round y : ℤ) : ℝ) = (x - round x) - (y - round y) := by
      push_cast; ring
    rw [this]; exact abs_sub _ _
  exact h1.trans h2

/-- `limits:cor:lattice` (proof): frac(a) >= dist(a, Z). -/
theorem distZ_le_fract (x : ℝ) : distZ x ≤ Int.fract x := by
  have := distZ_le x ⌊x⌋
  rwa [abs_of_nonneg (by linarith [Int.floor_le x]), ← Int.fract] at this

end HAteam.K5
