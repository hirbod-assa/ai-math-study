/-
eq:rdu:tk (Proposition "shape of the one-parameter inverse-S weighting function with parameter 0.71").

Claim: w_g(p) = p^g/(p^g+(1-p)^g)^{1/g}, g = 0.71. (i) w_g is strictly increasing, strictly concave on
[0,p_i] and strictly convex on [p_i,1] with a unique p_i ∈ (0.452165545, 0.452165546). (ii) β, the unique
zero in (0,1) of 1 - w(p) - (1-p)w'(p), lies in (0.133382330, 0.133382331), wb = w_g on [0,β], wb is the
tangent line from (β,w(β)) to (1,1) on [β,1], w_g < wb on (β,1), and β = γ. (iii) w_g is not linear on any
[0,ε]. (iv) w_g = wb on [0,1/n] iff n ≥ 8, so H-RDU holds exactly for n ≥ 8.

Lean (EqTK: `wTK` = w_g with g = 71/100 written with Real.rpow; EqBase shape notions):
* `strictly_increasing` (part of (i), NEW): StrictMonoOn w_g [0,1] (EqTK.wTK_strictMono, mean value
  theorem on log w_g; no box covering needed);
* `not_linear` ((iii), NEW, FULL): for every ε > 0 and κ, w_g is not equal to κ·s on [0,ε]
  (w_g(x^100) ≥ x^71/3 beats κ x^100 for small x);
* `n_le_7_fails` ((iv), the "only if" half): if wb is the concave envelope (any concave majorant
  suffices), then w_g = wb on [0,1/n] fails for every 1 ≤ n ≤ 7 (from EqTK.n7_fails);
* eq_rdu_tk_brackets.lean (copied K1 file): sign of the polynomial G (= sign of w'' by a symbolic
  identity NOT checked in Lean) at the endpoints of the p_i bracket, sign of ψ at the endpoints of the
  β bracket (ψ written through the closed form K, identity NOT checked), 1/8 < 0.133382330 <
  0.133382331 < 1/7.
NOT formalised: strict concavity/convexity and uniqueness of p_i (needs the w'' identity and the covering
of (0,1) by 253 certified boxes), the envelope description and β = γ in (ii), and the "if" half of (iv)
(w_g = wb on [0,1/8], which needs (ii)). Verdict PARTIAL (improved: strict monotonicity and (iii) now full).
-/
import EqBase
import EqTK

open Set EqBase EqTK

namespace EqRduTk

theorem strictly_increasing : StrictMonoOn wTK (Icc 0 1) := wTK_strictMono

lemma rpow_100 {x : ℝ} (hx : 0 ≤ x) : (x ^ (100:ℕ)) ^ (71/100 : ℝ) = x ^ (71:ℕ) := by
  rw [← Real.rpow_natCast x 100, ← Real.rpow_mul hx, ← Real.rpow_natCast x 71]
  norm_num

/-- (iii): `w_g` is not linear on any `[0,ε]` -/
theorem not_linear (ε κ : ℝ) (hε : 0 < ε) : ¬ ∀ s ∈ Icc (0:ℝ) ε, wTK s = κ * s := by
  intro h
  set x := min (min ε 1 / 2) (1 / (3 * |κ| + 3)) with hxdef
  have hk : 0 < 3 * |κ| + 3 := by positivity
  have hx0 : 0 < x := lt_min (by positivity) (by positivity)
  have hx1 : x ≤ 1/2 := (min_le_left _ _).trans (by linarith [min_le_right ε 1])
  have hxe : x ≤ ε := (min_le_left _ _).trans (by linarith [min_le_left ε 1])
  have hxk : x ≤ 1 / (3 * |κ| + 3) := min_le_right _ _
  have hp1 : x ^ 100 ≤ x := pow_le_of_le_one hx0.le (by linarith) (by norm_num)
  have hpos : 0 < x ^ 100 := by positivity
  have heq := h (x ^ 100) ⟨hpos.le, hp1.trans hxe⟩
  -- lower bound w_g(x^100) ≥ x^71 / 3
  have hA : (x ^ (100:ℕ)) ^ (71/100 : ℝ) = x ^ 71 := rpow_100 hx0.le
  have hq : 0 ≤ 1 - x ^ 100 := by linarith
  have hB1 : (1 - x ^ 100) ^ (71/100 : ℝ) ≤ 1 := Real.rpow_le_one hq (by linarith) (by norm_num)
  have hB0 : 0 ≤ (1 - x ^ 100) ^ (71/100 : ℝ) := Real.rpow_nonneg hq _
  have hx71 : x ^ 71 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
  set S := x ^ 71 + (1 - x ^ 100) ^ (71/100 : ℝ)
  have hS0 : 0 < S := by have : 0 < x ^ 71 := by positivity
                         linarith
  have hS2 : S ≤ 2 := by linarith
  have hS3 : S ^ (100/71 : ℝ) ≤ 3 := by
    rw [ginv_eq]
    apply rpow_le _ _ 100 71 (by norm_num) hS0.le (by norm_num)
    calc S ^ 100 ≤ 2 ^ 100 := pow_le_pow_left₀ hS0.le hS2 100
      _ ≤ 3 ^ 71 := by norm_num
  have hSpos : 0 < S ^ (100/71 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have hw : x ^ 71 / 3 ≤ wTK (x ^ 100) := by
    unfold wTK; rw [hA]
    exact div_le_div_of_nonneg_left (by positivity) hSpos hS3
  -- κ x^100 < x^71 / 3
  have hx29 : x ^ 29 ≤ x := pow_le_of_le_one hx0.le (by linarith) (by norm_num)
  have hkx : 3 * |κ| * x < 1 := by
    rw [le_div_iff₀ hk] at hxk; nlinarith [abs_nonneg κ]
  have hkx29 : 3 * |κ| * x ^ 29 < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hx29 (by positivity)) hkx
  have hlt : κ * x ^ 100 < x ^ 71 / 3 := by
    have e : x ^ 100 = x ^ 71 * x ^ 29 := by rw [← pow_add]
    have h71 : 0 < x ^ 71 := by positivity
    calc κ * x ^ 100 ≤ |κ| * x ^ 100 := mul_le_mul_of_nonneg_right (le_abs_self κ) hpos.le
      _ = x ^ 71 * (|κ| * x ^ 29) := by rw [e]; ring
      _ < x ^ 71 * (1/3) := mul_lt_mul_of_pos_left (by linarith) h71
      _ = x ^ 71 / 3 := by ring
  linarith

/-- (iv), "only if": `w_g = wb` on `[0,1/n]` fails for `1 ≤ n ≤ 7` (for any concave majorant `wb`,
in particular the concave envelope) -/
theorem n_le_7_fails {wb : ℝ → ℝ} (hc : ConcaveOn ℝ (Icc 0 1) wb) (hw : ∀ s ∈ Icc (0:ℝ) 1, wTK s ≤ wb s)
    (n : ℕ) (hn1 : 1 ≤ n) (hn7 : n ≤ 7) : ¬ ∀ s ∈ Icc (0:ℝ) (1 / (n:ℝ)), wTK s = wb s := by
  intro h
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn' : (n:ℝ) ≤ 7 := by exact_mod_cast hn7
  have h17 : (1:ℝ)/7 ≤ 1 / n := one_div_le_one_div_of_le (by linarith) hn'
  have := h (1/7) ⟨by norm_num, h17⟩
  have := n7_fails wb hc hw
  linarith

/-- the envelope of the claim satisfies the hypotheses of `n_le_7_fails` -/
theorem n_le_7_fails_env {wb : ℝ → ℝ} (henv : IsConcEnv wTK wb) (n : ℕ) (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    ¬ ∀ s ∈ Icc (0:ℝ) (1 / (n:ℝ)), wTK s = wb s :=
  n_le_7_fails henv.1 henv.2.1 n hn1 hn7

end EqRduTk

#print axioms EqRduTk.strictly_increasing
#print axioms EqRduTk.not_linear
#print axioms EqRduTk.n_le_7_fails_env
