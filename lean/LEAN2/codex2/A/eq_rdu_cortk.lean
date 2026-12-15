/-
eq:rdu:cortk (Corollary "the source's own parameters").

Claim: Assume ER and H-RDU with w = w_g, g = 0.71 (so n ≥ 8) and X ≡ x ∈ (0,x0]; let agent 1 have the
largest endowment mean. A competitive equilibrium exists iff E ξ_1 ≤ xβ or ξ_1 ≡ x, where
β = 0.13338233...; equivalently there is no equilibrium, at any price, whenever max_i E ξ_i > xβ and
P(ξ_1 < x) > 0.
Proof in the document: Proposition rdu:tk gives the hypotheses of Theorem rdu:gamma with γ = β > 0 and
w_g not linear on any [0,ε]; then (a), (c) give existence and (b) non-existence.

Lean: CONDITIONAL. The two inputs that are not formalised are explicit hypotheses:
* `hcrit` : the conclusion of Theorem rdu:gamma / Corollary rdu:cor(iii) for w_g (with b_i = E ξ_i/x):
  an equilibrium exists iff b_1 ≤ γ, or ξ_1 ≡ x, or w_g is linear (w = κ s, κ > 0) on [0,p*_γ], written
  as "on [0, b_j/(1-t_γ)] for every j ≠ 1" (the union of these intervals is [0,p*_γ]);
* `hγβ` : γ(w_g) = β with 0 < β < 1 (Proposition rdu:tk (ii), not formalised).
The genuinely new input, that w_g is linear on no [0,ε] (rdu:tk (iii)), is PROVED (EqRduTk.not_linear,
re-proved here inline through EqTK) and used. `hlt` encodes "P(ξ_1 < x) > 0 implies b_1 < 1".
Theorem `cortk`: under these hypotheses, existence ⟺ (b_1 ≤ β ∨ ξ_1 ≡ x).
-/
import EqBase
import EqTK

open Set EqBase EqTK

namespace EqRduCortk

lemma rpow_100 {x : ℝ} (hx : 0 ≤ x) : (x ^ (100:ℕ)) ^ (71/100 : ℝ) = x ^ (71:ℕ) := by
  rw [← Real.rpow_natCast x 100, ← Real.rpow_mul hx, ← Real.rpow_natCast x 71]
  norm_num

/-- `w_g` is not linear on any `[0,ε]` (same proof as EqRduTk.not_linear) -/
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

theorem cortk {n : ℕ} (b : Fin (n + 1) → ℝ) (hb0 : ∀ j, 0 ≤ b j) (hbs : ∑ j, b j = 1)
    (full Exists : Prop) (hlt : ¬ full → b 0 < 1) (γ β : ℝ) (hγβ : γ = β) (hβ0 : 0 < β)
    (hβ1 : β < 1)
    (hcrit : Exists ↔ (b 0 ≤ γ ∨ full ∨ ∃ κ > 0, ∀ j : Fin (n + 1), j ≠ 0 →
      ∀ s ∈ Icc (0:ℝ) (b j / (1 - (b 0 - γ) / (1 - γ))), wTK s = κ * s)) :
    Exists ↔ (b 0 ≤ β ∨ full) := by
  subst hγβ
  rw [hcrit]
  constructor
  · rintro (h | h | ⟨κ, -, hκ⟩)
    · exact Or.inl h
    · exact Or.inr h
    · by_contra hcon
      push_neg at hcon
      obtain ⟨hb, hf⟩ := hcon
      have hb1 := hlt hf
      -- some agent j ≠ 0 has b j > 0
      rw [Fin.sum_univ_succ] at hbs
      have hrest : 0 < ∑ i : Fin n, b i.succ := by linarith
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ => (0:ℝ)) (g := fun i : Fin n => b i.succ) (by simpa using hrest)
      have ht : 0 < 1 - (b 0 - γ) / (1 - γ) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      exact not_linear _ κ (div_pos hi ht) (hκ i.succ (Fin.succ_ne_zero i))
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end EqRduCortk

#print axioms EqRduCortk.not_linear
#print axioms EqRduCortk.cortk
