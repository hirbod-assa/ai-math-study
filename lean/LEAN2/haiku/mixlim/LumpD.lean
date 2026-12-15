/-
dep:mix:lim, part (ii): the bounds on b_n for the lumpy law (mixlim, 11 Dec 2026).

Lean definitions: from LumpA.lean; `MixWeak.b`, `MixWeak.Delta` from MixWeakA.lean (document: b_n = n E(X-nμ)_+,
Δ_n = nμ - W_n).
Facts proved here (document counterpart in brackets):
  * `sum_m_le`: Σ_j q_j · sup_{Ib_j} (x-A)_+ ≤ 14 q_k, for A with A ≥ 1 and zc_j + 1 ≤ A (j<k), zc_k + 1 - A < 6.
  * `stop_upper`: ∫(x-A)_+ dG ≤ 14 q_k under those conditions [document: b_{n_k} ≤ (5+μ)/μ · z_k^{-1/4}; here
    the bound is 14 q_k, with q_k = ε_k/z_k].
  * `stop_pos`: ∫(x-A)_+ dG > 0 when A ≤ z_k (gives b_n > 0).
No external result of the document is used.
-/

import LumpC

open MeasureTheory Set Filter
open scoped ENNReal

namespace MixLim

noncomputable section

lemma sum_m_le (k : ℕ) :
    ∑' j, ENNReal.ofReal (qc j) * (if j = k then ENNReal.ofReal 6
      else if k < j then ENNReal.ofReal (zc j + 1) else 0) ≤ ENNReal.ofReal (14 * qc k) := by
  set g : ℕ → ℝ := fun j => (if j = k then 6 * qc k else 0) + (if k < j then 2 * ec j else 0)
    with hg
  have hg_nonneg : ∀ j, 0 ≤ g j := by
    intro j
    simp only [hg]
    have := qc_nonneg k
    have := ec_nonneg j
    split_ifs <;> linarith
  have hg_sum_ite : Summable (fun j => if j = k then 6 * qc k else 0) :=
    (hasSum_ite_eq k (6 * qc k)).summable
  have hg_tail_sum : Summable (fun j : ℕ => if k < j then 2 * ec j else 0) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (summable_ec.mul_left 2)
    · split_ifs
      · exact mul_nonneg (by norm_num) (ec_nonneg j)
      · exact le_refl _
    · split_ifs
      · exact le_refl _
      · exact mul_nonneg (by norm_num) (ec_nonneg j)
  have hg_summable : Summable g := hg_sum_ite.add hg_tail_sum
  have hpt : ∀ j, ENNReal.ofReal (qc j) * (if j = k then ENNReal.ofReal 6
      else if k < j then ENNReal.ofReal (zc j + 1) else 0) ≤ ENNReal.ofReal (g j) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, ← ENNReal.ofReal_mul (qc_nonneg j)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : g j = 6 * qc j + 0 := by simp [hg]
      rw [h1]; linarith
    · by_cases hkj : k < j
      · rw [if_neg hjk, if_pos hkj, ← ENNReal.ofReal_mul (qc_nonneg j)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : g j = 0 + 2 * ec j := by simp [hg, hjk, hkj]
        rw [h1, zero_add]
        linarith [bump_term_le j]
      · rw [if_neg hjk, if_neg hkj, mul_zero]
        simp
  have htail : ∑' j : ℕ, (if k < j then 2 * ec j else 0) = 2 * ∑' j : ℕ, (if k < j then ec j else 0) := by
    rw [← tsum_mul_left]
    congr 1
    funext j
    split_ifs <;> ring
  have htsum : ∑' j, g j = 6 * qc k + ∑' j : ℕ, (if k < j then 2 * ec j else 0) := by
    simp only [hg]
    rw [Summable.tsum_add hg_sum_ite hg_tail_sum, (hasSum_ite_eq k (6 * qc k)).tsum_eq]
  have htail_le := sum_bump_tail_le k
  have hec := ec_succ k
  calc ∑' j, ENNReal.ofReal (qc j) * (if j = k then ENNReal.ofReal 6
        else if k < j then ENNReal.ofReal (zc j + 1) else 0)
      ≤ ∑' j, ENNReal.ofReal (g j) := ENNReal.tsum_le_tsum hpt
    _ = ENNReal.ofReal (∑' j, g j) := (ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_summable).symm
    _ ≤ ENNReal.ofReal (14 * qc k) := by
        apply ENNReal.ofReal_le_ofReal
        rw [htsum, htail, ec_succ] at *
        nlinarith [qc_nonneg k]

/-- the upper bound on the stop-loss integral `∫ (x - A)_+ dG` in terms of the bump `k` -/
lemma stop_upper (k : ℕ) {A : ℝ} (hA1 : 1 ≤ A) (hAj : ∀ j, j < k → zc j + 1 ≤ A)
    (hAk : zc k + 1 - A < 6) :
    ∫ x, max (x - A) 0 ∂lumpG ≤ 14 * qc k := by
  have hnn : ∀ x : ℝ, 0 ≤ max (x - A) 0 := fun x => le_max_right _ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn)
    (measurable_id.sub_const A |>.max measurable_const).aestronglyMeasurable]
  have hl := lumpG_lintegral_le (fun x => ENNReal.ofReal (max (x - A) 0)) 0
    (fun j => if j = k then ENNReal.ofReal 6 else if k < j then ENNReal.ofReal (zc j + 1) else 0)
    (fun x hx => by
      have h0 : max (x - A) 0 = 0 := max_eq_right (by linarith [hx.2])
      simp [h0])
    (fun j x hx => by
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl]
        apply ENNReal.ofReal_le_ofReal
        apply max_le
        · linarith [hx.2]
        · norm_num
      · by_cases hkj : k < j
        · rw [if_neg hjk, if_pos hkj]
          apply ENNReal.ofReal_le_ofReal
          apply max_le
          · linarith [hx.2, (zc_pos j).le]
          · linarith [two_le_zc j]
        · have hjk' : j < k := lt_of_le_of_ne (not_lt.mp hkj) hjk
          have hxA : x ≤ A := by linarith [hx.2, hAj j hjk']
          have h0 : max (x - A) 0 = 0 := max_eq_right (by linarith)
          rw [if_neg hjk, if_neg hkj]
          simp [h0])
  have hsum := sum_m_le k
  have hfin : ∫⁻ x, ENNReal.ofReal (max (x - A) 0) ∂lumpG ≤ ENNReal.ofReal (14 * qc k) := by
    refine hl.trans ?_
    rw [mul_zero, zero_add]
    exact hsum
  have hne : ENNReal.ofReal (14 * qc k) ≠ ⊤ := ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono hne hfin
  rwa [ENNReal.toReal_ofReal (by have := qc_nonneg k; linarith)] at this

/-- positivity of the stop-loss integral `∫ (x - A)_+ dG` when `A ≤ zc k` -/
lemma stop_pos (k : ℕ) {A : ℝ} (hA : A ≤ zc k) : 0 < ∫ x, max (x - A) 0 ∂lumpG := by
  set S := Icc (zc k + 1 / 2) (zc k + 1) with hS
  have hSm : MeasurableSet S := measurableSet_Icc
  have hint : Integrable (fun x => max (x - A) 0) lumpG := MixWeak.integrable_stop lumpG_loss A
  have hind : Integrable (S.indicator (fun _ => (1 / 2 : ℝ))) lumpG :=
    (integrable_const _).indicator hSm
  have hmono : ∫ x, S.indicator (fun _ => (1 / 2 : ℝ)) x ∂lumpG ≤ ∫ x, max (x - A) 0 ∂lumpG := by
    refine integral_mono hind hint fun x => ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have h1 : zc k + 1 / 2 ≤ x := hx.1
      exact le_trans (by linarith) (le_max_left _ _)
    · rw [indicator_of_notMem hx]
      exact le_max_right _ _
  rw [integral_indicator_const _ hSm, smul_eq_mul] at hmono
  have hSsub : S ∩ Ib k = S := inter_eq_left.mpr (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hvol : volume S = ENNReal.ofReal (1 / 2) := by
    rw [hS, Real.volume_Icc]; congr 1; ring
  have hgood := lumpG_real_ge_bump k hSm
  rw [hSsub, hvol, ENNReal.toReal_ofReal (by norm_num)] at hgood
  have hq := qc_pos k
  have : 0 < lumpG.real S := by nlinarith
  nlinarith

end

end MixLim
