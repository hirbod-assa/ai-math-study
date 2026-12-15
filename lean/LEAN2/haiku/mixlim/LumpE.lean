/-
dep:mix:lim, part (ii): Δ_n and b_n along the subsequence n_k = ⌊z_k/μ⌋ (mixlim, 11 Dec 2026).

Lean definitions: `MixLim.nk j = ⌊zc j / MixWeak.mean lumpG⌋₊` (document: n_k = ⌊x_k/(2μ)⌋ in Lemma
depP:mix:setup-prop:bn and n_k = ⌊z_k/μ⌋ in Lemma depP:mix:limits-thm:lumpy; here with the Lean z_j).
Facts (document counterparts in brackets):
  * `delta_lower`: n(n-1)² q_k²/4 ≤ Δ_n when n q_k ≤ 1/16 and nμ ≤ z_k [document: Δ_{n_k} ≥ (1-w_0/2) n(n-1)²q_k²].
    Proof: pointwise capping of the sum (dual inequality, `dual_floor`) for every coupling, then sup.
  * `b_bounds`: 0 < b_n ≤ 112 ε_k [document: b_{n_k} ≤ (5+μ)/μ z_k^{-1/4}].
  * `nk_bounds`, `nk_lt`: nμ ≤ z_j < nμ + μ, and n_j strictly increasing.
-/

import LumpD

open MeasureTheory Set Filter
open scoped ENNReal

namespace MixLim

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

lemma ec_le_small {k : ℕ} (hk : 4 ≤ k) : ec k ≤ 1 / 128 := by
  induction k, hk using Nat.le_induction with
  | base => unfold ec; norm_num
  | succ m hm ih =>
    have h := ec_succ_le m (by omega)
    linarith [ec_nonneg m]

/-- **Lower bound on the deficit.** For `n` with `n q_k ≤ 1/16` and `nμ ≤ z_k`:
`Δ_n ≥ n (n-1)^2 q_k^2 / 4`. -/
theorem delta_lower (P : Measure Ω) [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P)
    (k n : ℕ) (hn : 1 ≤ n) (hnq : (n : ℝ) * qc k ≤ 1 / 16)
    (hnμ : (n : ℝ) * MixWeak.mean lumpG ≤ zc k) :
    (n : ℝ) * ((n : ℝ) - 1) ^ 2 * (qc k) ^ 2 / 4 ≤ MixWeak.Delta P lumpG n := by
  have hμ8 : 1 / 8 ≤ MixWeak.mean lumpG := mean_ge
  have hq0 : 0 ≤ qc k := qc_nonneg k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1' : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hfloor : ∀ s ∈ MixWeak.floors P lumpG n,
      s ≤ (n : ℝ) * MixWeak.mean lumpG - (n : ℝ) * ((n : ℝ) - 1) ^ 2 * (qc k) ^ 2 / 4 := by
    intro L hL
    have hLnμ : L ≤ (n : ℝ) * MixWeak.mean lumpG := by
      have h1 := MixWeak.floor_le lumpG_loss n hL
      have h2 := MixWeak.b_nonneg (G := lumpG) n
      linarith
    obtain ⟨X, hX, hsum⟩ := hL
    have ht0 : 0 ≤ ((n : ℝ) - 1) * qc k / 2 := div_nonneg (mul_nonneg hn1' hq0) (by norm_num)
    have hnq1 : ((n : ℝ) - 1) * qc k ≤ 1 / 16 := by nlinarith
    have ht_le : ((n : ℝ) - 1) * qc k / 2 ≤ 1 / 32 := by linarith
    have hsq : ((n : ℝ) - 1) ^ 2 * (qc k) ^ 2 ≤ 1 / 256 := by
      have h1 : (((n : ℝ) - 1) * qc k) ^ 2 ≤ (1 / 16) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hn1' hq0) hnq1 2
      nlinarith
    have hC : (n : ℝ) * ((n : ℝ) - 1) ^ 2 * (qc k) ^ 2 / 4 ≤ (n : ℝ) / 1024 := by
      have h2 := mul_le_mul_of_nonneg_left hsq hn0
      nlinarith
    rcases le_or_gt L ((n : ℝ) * (((n : ℝ) - 1) * qc k / 2)) with hcase | hcase
    · have hnt : (n : ℝ) * (((n : ℝ) - 1) * qc k / 2) ≤ (n : ℝ) / 32 := by
        have := mul_le_mul_of_nonneg_left ht_le hn0
        linarith
      have hnμ8 : (n : ℝ) / 8 ≤ (n : ℝ) * MixWeak.mean lumpG := by
        have := mul_le_mul_of_nonneg_left hμ8 hn0
        linarith
      linarith
    · have hdual := dual_floor lumpG_loss hX ht0 hsum hcase
      have hyc : ((n : ℝ) * MixWeak.mean lumpG - ((n : ℝ) - 1) * (((n : ℝ) - 1) * qc k / 2))
          + ((n : ℝ) - 1) * (((n : ℝ) - 1) * qc k / 2) ≤ zc k := by
        linarith
      have hc0 : 0 ≤ ((n : ℝ) - 1) * (((n : ℝ) - 1) * qc k / 2) := mul_nonneg hn1' ht0
      have hI1 : ((n : ℝ) - 1) * (((n : ℝ) - 1) * qc k / 2) * qc k ≤
          ∫ x, max (x - (L - ((n : ℝ) - 1) * (((n : ℝ) - 1) * qc k / 2))) 0 ∂lumpG := by
        refine le_trans (stop_ge_bump k hc0 hyc) (integral_mono (MixWeak.integrable_stop lumpG_loss _)
          (MixWeak.integrable_stop lumpG_loss _) fun x => max_le_max (by linarith) le_rfl)
      have hI2 := stop_left_le ht0 (ht_le.trans (by norm_num))
      have hnI1 := mul_le_mul_of_nonneg_left hI1 hn0
      have hnI2 := mul_le_mul_of_nonneg_left hI2 hn0
      have key : (n : ℝ) * (((n : ℝ) - 1) * (((n : ℝ) - 1) * qc k / 2) * qc k)
          - (n : ℝ) * (((n : ℝ) - 1) * qc k / 2 * (((n : ℝ) - 1) * qc k / 2))
          = (n : ℝ) * ((n : ℝ) - 1) ^ 2 * (qc k) ^ 2 / 4 := by ring
      linarith
  unfold MixWeak.Delta
  have hW : MixWeak.W P lumpG n ≤ (n : ℝ) * MixWeak.mean lumpG
      - (n : ℝ) * ((n : ℝ) - 1) ^ 2 * (qc k) ^ 2 / 4 :=
    csSup_le ⟨0, MixWeak.zero_mem_floors ha lumpG_loss n⟩ hfloor
  linarith

/-- **Upper and positive lower bounds on `b_n`** at `n` with `zc k - μ < nμ ≤ zc k`, `k ≥ 2`. -/
theorem b_bounds (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn1 : (n : ℝ) * MixWeak.mean lumpG ≤ zc k)
    (hn2 : zc k - MixWeak.mean lumpG < (n : ℝ) * MixWeak.mean lumpG) :
    0 < MixWeak.b lumpG n ∧ MixWeak.b lumpG n ≤ 112 * ec k := by
  have hμ8 : 1 / 8 ≤ MixWeak.mean lumpG := mean_ge
  have hμ5 : MixWeak.mean lumpG ≤ 5 := mean_le
  have hzk : (16 : ℝ) ≤ zc k := by
    have h2 : zc 2 = 16 := by unfold zc; norm_num
    rw [← h2]; exact zc_mono hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn_pos : (0 : ℝ) < n := by
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) hn0
    rw [h0, zero_mul] at hn2
    linarith [mean_ge]
  have hA1 : 1 ≤ (n : ℝ) * MixWeak.mean lumpG := by linarith
  have hAj : ∀ j, j < k → zc j + 1 ≤ (n : ℝ) * MixWeak.mean lumpG := fun j hj => by
    have := zc_gap hj hk
    linarith
  have hAk : zc k + 1 - (n : ℝ) * MixWeak.mean lumpG < 6 := by linarith
  have hU := stop_upper k hA1 hAj hAk
  have hpos := stop_pos k hn1
  have hb_def : MixWeak.b lumpG n = (n : ℝ) * ∫ x, max (x - (n : ℝ) * MixWeak.mean lumpG) 0 ∂lumpG :=
    rfl
  rw [hb_def]
  constructor
  · exact mul_pos hn_pos hpos
  · have hn8 : (n : ℝ) ≤ 8 * zc k := by
      have := mul_le_mul_of_nonneg_left hμ8 hn0
      linarith
    calc (n : ℝ) * ∫ x, max (x - (n : ℝ) * MixWeak.mean lumpG) 0 ∂lumpG
        ≤ (8 * zc k) * (14 * qc k) :=
          mul_le_mul hn8 hU hpos.le (by have := zc_pos k; positivity)
      _ = 112 * ec k := by rw [← qc_mul_zc]; ring

/-- the subsequence `n_j = ⌊z_j / μ⌋` -/
def nk (j : ℕ) : ℕ := ⌊zc j / MixWeak.mean lumpG⌋₊

lemma nk_bounds (j : ℕ) :
    (nk j : ℝ) * MixWeak.mean lumpG ≤ zc j ∧ zc j - MixWeak.mean lumpG < (nk j : ℝ) * MixWeak.mean lumpG := by
  have hμpos : 0 < MixWeak.mean lumpG := lumpG_mean_pos
  have hnn : 0 ≤ zc j / MixWeak.mean lumpG := div_nonneg (zc_pos j).le hμpos.le
  unfold nk
  constructor
  · have h := Nat.floor_le hnn
    have := mul_le_mul_of_nonneg_right h hμpos.le
    rwa [div_mul_cancel₀ _ hμpos.ne'] at this
  · have h := Nat.lt_floor_add_one (zc j / MixWeak.mean lumpG)
    have h2 := mul_lt_mul_of_pos_right h hμpos
    rw [div_mul_cancel₀ _ hμpos.ne', add_mul, one_mul] at h2
    linarith

lemma nk_lt (j : ℕ) (hj : 2 ≤ j) : nk j < nk (j + 1) := by
  have hμpos : 0 < MixWeak.mean lumpG := lumpG_mean_pos
  have hμ5 : MixWeak.mean lumpG ≤ 5 := mean_le
  have hzj : (16 : ℝ) ≤ zc j := by
    have h2 : zc 2 = 16 := by unfold zc; norm_num
    rw [← h2]; exact zc_mono hj
  have hstep : zc j / MixWeak.mean lumpG + 1 ≤ zc (j + 1) / MixWeak.mean lumpG := by
    rw [zc_succ]
    have hz : zc j + MixWeak.mean lumpG ≤ zc j ^ 2 := by nlinarith
    have : zc j / MixWeak.mean lumpG + 1 = (zc j + MixWeak.mean lumpG) / MixWeak.mean lumpG := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hz hμpos.le
  have hfl : ⌊zc j / MixWeak.mean lumpG⌋₊ + 1 ≤ ⌊zc (j + 1) / MixWeak.mean lumpG⌋₊ := by
    have h1 := Nat.floor_add_one (div_nonneg (zc_pos j).le hμpos.le)
    rw [← h1]
    exact Nat.floor_le_floor hstep
  unfold nk
  omega

end

end MixLim
