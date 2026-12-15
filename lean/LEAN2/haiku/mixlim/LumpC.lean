/-
dep:mix:lim, part (ii): analytic facts about the lumpy law (mixlim, 11 Dec 2026).

Lean definitions: from LumpA.lean (`lumpG`, `zc`, `ec`, `qc`, `Ib`, `Iu`); see the docstring there for the
differences from the document's lumpy law (Lemma depP:mix:limits-thm:lumpy).
Facts proved here, with their document counterparts:
  * `lumpG_real_ge_bump`, `lumpG_real_Ib`, `surv_lumpG_zc`: G(Ib_k) ≥ q_k and Ḡ(z_k) ≥ q_k (document: P(X>z_k) ≥ q_k).
  * `Kinf_lumpG_top`: K_∞ = ∞ (document: z_k² q_k → ∞; here z_k² q_k = 2^k).
  * `stop_ge_bump`: E(X-y)_+ ≥ c q_k when y + c ≤ z_k (document: the bump term in the lower bound).
  * `stop_left_le`: E(t-X)_+ ≤ t² for 0 ≤ t ≤ 1 (document: ∫_0^t G(u) du = w_0 t²/2 ≤ t²/2; a cruder bound is used).
  * `sum_bump_tail_le`: Σ_{j>k} ε_j ≤ 2 ε_{k+1} (document: the tail of Σ z_j^{-1/4}).
  * `zc_gap`: z_j + 6 ≤ z_k for j < k, k ≥ 2 (used to see that bumps below nμ contribute nothing to b_n).
No external result of the document is used.
-/

import LumpB

open MeasureTheory Set Filter
open scoped ENNReal

namespace MixLim

noncomputable section

/-- the lumpy law is a law on `[0,∞)` with finite positive mean (document's convention) -/
lemma lumpG_mean_pos : 0 < MixWeak.mean lumpG := by linarith [mean_ge]

theorem lumpG_loss : MixWeak.LossLaw lumpG :=
  ⟨inferInstance, lumpG_Iio_zero, lumpG_integrable_id, lumpG_mean_pos⟩

lemma qc_pos (j : ℕ) : 0 < qc j := by unfold qc; positivity

lemma zc_mul_ec (j : ℕ) : zc j * ec j = (2 : ℝ) ^ j := by
  rw [ec_eq_div_zc]; field_simp [(zc_pos j).ne']

lemma zc_sq_qc (j : ℕ) : zc j ^ 2 * qc j = (2 : ℝ) ^ j := by
  have h := qc_mul_zc j
  calc zc j ^ 2 * qc j = zc j * (qc j * zc j) := by ring
    _ = zc j * ec j := by rw [h]
    _ = (2 : ℝ) ^ j := zc_mul_ec j

lemma zc_mono {i j : ℕ} (h : i ≤ j) : zc i ≤ zc j := by
  unfold zc
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

/-- gap between consecutive bumps -/
lemma zc_gap {j k : ℕ} (hjk : j < k) (hk : 2 ≤ k) : zc j + 6 ≤ zc k := by
  have hw : zc (k - 1) ≤ zc (k - 1) := le_refl _
  have hk' : k = (k - 1) + 1 := by omega
  have h4 : (4 : ℝ) ≤ zc (k - 1) := by
    have : zc 1 ≤ zc (k - 1) := zc_mono (by omega)
    have h1 : zc 1 = 4 := by unfold zc; norm_num
    linarith
  have hjw : zc j ≤ zc (k - 1) := zc_mono (by omega)
  have hsq : zc k = zc (k - 1) ^ 2 := by
    rw [hk']; exact zc_succ (k - 1)
  rw [hsq]
  nlinarith

/-! ### The measure as a density and its values on intervals -/

lemma lumpG_real_ge_bump (k : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    qc k * (volume (S ∩ Ib k)).toReal ≤ lumpG.real S := by
  have h := lumpG_ge_bump k hS
  have h2 := ENNReal.toReal_mono (lumpG_ne_top S) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (qc_nonneg k)] at h2
  rw [measureReal_def]
  exact h2

lemma lumpG_real_Ib (k : ℕ) : qc k ≤ lumpG.real (Ib k) := by
  have h := lumpG_real_ge_bump k (Ib_measurable k)
  rw [inter_self, Ib_volume, ENNReal.toReal_one, mul_one] at h
  exact h

lemma surv_lumpG_zc (k : ℕ) : qc k ≤ MixWeak.surv lumpG (zc k) := by
  unfold MixWeak.surv
  have hset : Ioi (zc k) ∩ Ib k = Ioc (zc k) (zc k + 1) := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, Ib, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1.le, h2⟩
  have h := lumpG_real_ge_bump k (measurableSet_Ioi (a := zc k))
  rw [hset, Real.volume_Ioc] at h
  simpa using h

/-- `K_∞ = ∞` -/
lemma Kinf_lumpG_top : MixWeak.Kinf lumpG = ⊤ := by
  unfold MixWeak.Kinf
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => ENNReal.ofReal (x ^ 2 * MixWeak.surv lumpG x)) := by
    isBoundedDefault
  refine le_limsup_of_frequently_le ?_ hbd
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨k, hk⟩ := exists_nat_ge (max a (r : ℝ))
  have hk1 : a ≤ (k : ℝ) := le_trans (le_max_left _ _) hk
  have hk2 : (r : ℝ) ≤ (k : ℝ) := le_trans (le_max_right _ _) hk
  have hlt : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hz : (2 : ℝ) ^ k ≤ zc k := by
    unfold zc
    exact pow_le_pow_right₀ (by norm_num) (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  refine ⟨zc k, le_trans hk1 (le_trans hlt.le hz), ?_⟩
  have hsurv := surv_lumpG_zc k
  have hsq : (2 : ℝ) ^ k ≤ zc k ^ 2 * MixWeak.surv lumpG (zc k) := by
    rw [← zc_sq_qc]
    exact mul_le_mul_of_nonneg_left hsurv (sq_nonneg _)
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-! ### Two bounds on the deficit integrals -/

/-- a lower bound on the stop-loss integral by the mass of a bump -/
lemma stop_ge_bump (k : ℕ) {y c : ℝ} (hc : 0 ≤ c) (hyc : y + c ≤ zc k) :
    c * qc k ≤ ∫ x, max (x - y) 0 ∂lumpG := by
  have hint : Integrable (fun x => max (x - y) 0) lumpG := MixWeak.integrable_stop lumpG_loss y
  have hind : Integrable ((Ib k).indicator (fun _ => c)) lumpG :=
    (integrable_const c).indicator (Ib_measurable k)
  have hmono : ∫ x, (Ib k).indicator (fun _ => c) x ∂lumpG ≤ ∫ x, max (x - y) 0 ∂lumpG := by
    refine integral_mono hind hint fun x => ?_
    by_cases hx : x ∈ Ib k
    · rw [indicator_of_mem hx]
      have h1 : zc k ≤ x := hx.1
      have h2 : c ≤ x - y := by linarith
      exact le_trans h2 (le_max_left _ _)
    · rw [indicator_of_notMem hx]
      exact le_max_right _ _
  rw [integral_indicator_const c (Ib_measurable k), smul_eq_mul] at hmono
  have := lumpG_real_Ib k
  nlinarith

/-- an upper bound on the integral `∫ (t - x)_+ dG` for `0 ≤ t ≤ 1` -/
lemma stop_left_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ x, max (t - x) 0 ∂lumpG ≤ t * t := by
  have hind : Integrable ((Iio t).indicator (fun _ => t)) lumpG :=
    (integrable_const t).indicator measurableSet_Iio
  have hint : Integrable (fun x => max (t - x) 0) lumpG :=
    ((integrable_const t).sub lumpG_integrable_id).pos_part
  have hmono : ∫ x, max (t - x) 0 ∂lumpG ≤ ∫ x, (Iio t).indicator (fun _ => t) x ∂lumpG := by
    refine integral_mono_ae hint hind ?_
    filter_upwards [lumpG_ae_nonneg] with x hx
    by_cases hxt : x < t
    · rw [indicator_of_mem (show x ∈ Iio t from hxt)]
      exact max_le (by linarith) ht0
    · rw [indicator_of_notMem (show x ∉ Iio t from hxt)]
      have : t - x ≤ 0 := by linarith [not_lt.mp hxt]
      rw [max_eq_right this]
  rw [integral_indicator_const t measurableSet_Iio, smul_eq_mul] at hmono
  have hG : lumpG.real (Iio t) ≤ t := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lumpG_Iio_le ht0 ht1)
    rw [ENNReal.toReal_ofReal ht0] at h
    rw [measureReal_def]; exact h
  nlinarith

/-! ### The upper bound for `b_n` -/

lemma sum_bump_tail_le (k : ℕ) : ∑' j, (if k < j then ec j else 0) ≤ 2 * ec (k + 1) := by
  set f : ℕ → ℝ := fun j => if k < j then ec j else 0 with hf
  have hsupp : Function.support f ⊆ Set.range (fun m : ℕ => m + (k + 1)) := by
    intro j hj
    have hkj : k < j := by
      by_contra h
      apply hj
      simp only [hf, if_neg h]
    exact ⟨j - (k + 1), by simp only; omega⟩
  have hinj : Function.Injective (fun m : ℕ => m + (k + 1)) := fun a b h => by
    simpa using h
  rw [← hinj.tsum_eq hsupp]
  have hterm : ∀ m : ℕ, f (m + (k + 1)) ≤ ec (k + 1) * (1 / 2) ^ m := by
    intro m
    have hk : k < m + (k + 1) := by omega
    simp only [hf, if_pos hk]
    induction m with
    | zero => simp
    | succ p ih =>
      have hstep : ec (p + 1 + (k + 1)) ≤ ec (p + (k + 1)) / 2 := by
        have h1 : p + 1 + (k + 1) = (p + (k + 1)) + 1 := by ring
        rw [h1]
        exact ec_succ_le _ (by omega)
      have ih' : ec (p + (k + 1)) ≤ ec (k + 1) * (1 / 2) ^ p := by
        have := ih (by omega)
        simpa [hf, if_pos (show k < p + (k + 1) by omega)] using this
      calc ec (p + 1 + (k + 1)) ≤ ec (p + (k + 1)) / 2 := hstep
        _ ≤ ec (k + 1) * (1 / 2) ^ p / 2 := by linarith
        _ = ec (k + 1) * (1 / 2) ^ (p + 1) := by ring
  have hgeom : Summable (fun m : ℕ => ec (k + 1) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_two).mul_left _
  have hsum : Summable (fun m : ℕ => f (m + (k + 1))) :=
    Summable.of_nonneg_of_le (fun m => by
      simp only [hf]; split_ifs
      · exact ec_nonneg _
      · exact le_refl _) hterm hgeom
  calc ∑' m : ℕ, f (m + (k + 1)) ≤ ∑' m : ℕ, ec (k + 1) * (1 / 2 : ℝ) ^ m :=
        hsum.tsum_le_tsum hterm hgeom
    _ = 2 * ec (k + 1) := by rw [tsum_mul_left, tsum_geometric_two]; ring

end

end MixLim
