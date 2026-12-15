/-
dep:mix:lim, part (ii): the lumpy law and its elementary facts (mixlim, 11 Dec 2026).

Statement (APPROACH/claims/dep.tex, dep:mix:lim (ii)): there is G with a bounded density, essential infimum 0
and K_∞ = ∞ such that Δ_n/b_n → ∞ along a subsequence. This file: definitions and the facts about the lumpy law
used later (masses, values on sets, lintegral bounds, the mean, the law property). The statement is in
MixLimII.lean.

Lean definitions against the document (APPROACH/proofs/dep.tex, depP:mix:limits-thm:lumpy):
  * `zc j` = z_j = 2^(2^j). Document: z_1 = 100, z_{k+1} = z_k^5.
    DIFFERENCE: the Lean bumps are indexed from j = 0 with this explicit z_j (the document's z_k is a different sequence).
  * `ec j` = z_j q_j = 2^j / 2^(2^j). Auxiliary (no document counterpart).
  * `qc j` = q_j = 2^j / 2^(2^(j+1)). Document: q_k = z_k^{-5/4}.
    DIFFERENCE: the masses are different; the Lean sequence has z_j q_j = ε_j with Σ ε_j ≤ 2 and ε_{j+1}/ε_j → 0 fast,
    which is what the proof needs (K_∞ = ∞, b small).
  * `wt` = w_0 = 1 - Σ_j q_j. Document: w_0 = 1 - Σ_k q_k. DIFFERENCE: the Lean sum starts at j = 0 (bump 0 is [2,3]).
  * `Iu` = [0,1] (document: [0,1]); `Ib j` = [z_j, z_j+1] (document: [z_k, z_k+1]).
  * `lumpG` = w_0 · Lebesgue|[0,1] + Σ_j q_j · Lebesgue|[z_j, z_j+1] (document: G = w_0 U[0,1] + Σ_k q_k U[z_k,z_k+1]).
    Same shape; the uniform U[a,b] is Lebesgue on [a,b] divided by b-a, here of length 1 (so the density is q_j).
Lean lemmas and their document counterparts: `lumpG_apply`, `lumpG_lintegral`, `lumpG_univ` (probability law),
`lumpG_Iio_zero` (support in [0,∞)), `lumpG_Iio_le`, `mean_le` (μ ≤ 5), `mean_ge` (μ ≥ 1/8),
`lumpG_integrable_id`, `summable_qc`, `tsum_qc_le` (Σ q_j ≤ 1/2, so w_0 ≥ 1/2). No document counterpart is needed
for the means: the document's μ ∈ (0.8, 0.83) is not used, only the bounds above.
-/

import MixWeakA

open MeasureTheory Set Filter
open scoped ENNReal

namespace MixLim

noncomputable section

/-- left end of the bump `j`: `z_j = 2^(2^j)` (document: `z_{k+1} = z_k^5`, `z_1 = 100`) -/
def zc (j : ℕ) : ℝ := (2 : ℝ) ^ (2 ^ j)

/-- `ε_j = z_j q_j = 2^j / 2^(2^j)` -/
def ec (j : ℕ) : ℝ := (2 : ℝ) ^ j / (2 : ℝ) ^ (2 ^ j)

/-- mass of the bump `j`: `q_j = ε_j / z_j = 2^j / 2^(2^(j+1))` (document: `q_k = z_k^{-5/4}`) -/
def qc (j : ℕ) : ℝ := (2 : ℝ) ^ j / (2 : ℝ) ^ (2 ^ (j + 1))

/-- mass of the uniform piece on `[0,1]` -/
def wt : ℝ := 1 - ∑' j, qc j

/-- the uniform piece `[0,1]` -/
def Iu : Set ℝ := Icc 0 1

/-- the bump `j`: `[z_j, z_j + 1]` -/
def Ib (j : ℕ) : Set ℝ := Icc (zc j) (zc j + 1)

/-- the lumpy law: `wt · U[0,1] + Σ_j q_j · U[z_j, z_j + 1]` -/
def lumpG : Measure ℝ :=
  ENNReal.ofReal wt • volume.restrict Iu +
    Measure.sum (fun j => ENNReal.ofReal (qc j) • volume.restrict (Ib j))

lemma two_le_zc (j : ℕ) : 2 ≤ zc j := by
  unfold zc
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ j) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)

lemma zc_succ (j : ℕ) : zc (j + 1) = zc j ^ 2 := by
  unfold zc
  rw [← pow_mul, pow_succ]

lemma qc_nonneg (j : ℕ) : 0 ≤ qc j := by unfold qc; positivity

lemma ec_nonneg (j : ℕ) : 0 ≤ ec j := by unfold ec; positivity

lemma zc_pos (j : ℕ) : 0 < zc j := by linarith [two_le_zc j]

lemma qc_mul_zc (j : ℕ) : qc j * zc j = ec j := by
  unfold qc zc ec
  have h : (2 : ℝ) ^ (2 ^ (j + 1)) = ((2 : ℝ) ^ (2 ^ j)) ^ 2 := by
    rw [← pow_mul, pow_succ]
  rw [h]
  field_simp

lemma ec_succ (j : ℕ) : ec (j + 1) = 2 * qc j := by
  unfold ec qc
  rw [pow_succ]
  ring

lemma two_mul_le_two_pow (j : ℕ) : 2 * j ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ m ih =>
    rcases Nat.lt_or_ge m 1 with h | h
    · interval_cases m; norm_num
    · rw [pow_succ]; omega

lemma ec_le_half_pow (j : ℕ) : ec j ≤ (1 / 2 : ℝ) ^ j := by
  unfold ec
  have key : (2 : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (2 ^ j) :=
    pow_le_pow_right₀ (by norm_num) (two_mul_le_two_pow j)
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add,
    ← two_mul]
  exact key

lemma qc_le (j : ℕ) : qc j ≤ (1 / 2 : ℝ) ^ (j + 2) := by
  unfold qc
  have hj : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have key : (2 : ℝ) ^ (2 * j + 2) ≤ (2 : ℝ) ^ (2 ^ (j + 1)) :=
    pow_le_pow_right₀ (by norm_num) (by rw [pow_succ]; omega)
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  have h2 : j + (j + 2) = 2 * j + 2 := by ring
  rw [h2]
  exact key

lemma summable_qc : Summable qc :=
  Summable.of_nonneg_of_le qc_nonneg qc_le
    ((summable_geometric_two).mul_left (1 / 4) |>.congr fun j => by
      rw [pow_add]; ring)

lemma tsum_qc_le : ∑' j, qc j ≤ 1 / 2 := by
  have h : ∑' j, (1 / 2 : ℝ) ^ (j + 2) = 1 / 2 := by
    have := tsum_geometric_two
    simp_rw [pow_add]
    rw [tsum_mul_right, tsum_geometric_two]
    norm_num
  calc ∑' j, qc j ≤ ∑' j, (1 / 2 : ℝ) ^ (j + 2) :=
        Summable.tsum_le_tsum qc_le summable_qc
          (Summable.of_nonneg_of_le (fun j => by positivity) (fun j => by
            rw [pow_add]; have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j; nlinarith)
            (summable_geometric_two))
    _ = 1 / 2 := h

lemma wt_ge : 1 / 2 ≤ wt := by
  unfold wt; linarith [tsum_qc_le]

lemma wt_le : wt ≤ 1 := by
  unfold wt; linarith [(tsum_nonneg (fun j => qc_nonneg j) : (0:ℝ) ≤ ∑' j, qc j)]

lemma wt_pos : 0 < wt := by linarith [wt_ge]

lemma summable_ec : Summable ec :=
  Summable.of_nonneg_of_le ec_nonneg ec_le_half_pow summable_geometric_two

lemma tsum_ec_le : ∑' j, ec j ≤ 2 := by
  calc ∑' j, ec j ≤ ∑' j, (1 / 2 : ℝ) ^ j :=
        Summable.tsum_le_tsum ec_le_half_pow summable_ec summable_geometric_two
    _ = 2 := tsum_geometric_two

lemma ec_eq_div_zc (j : ℕ) : ec j = (2 : ℝ) ^ j / zc j := rfl

lemma ec_succ_le (j : ℕ) (hj : 1 ≤ j) : ec (j + 1) ≤ ec j / 2 := by
  have h2j : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hz : (4 : ℝ) ≤ zc j := by
    unfold zc
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 ^ j) := pow_le_pow_right₀ (by norm_num) (by exact_mod_cast h2j)
  have hz0 : 0 < zc j := by linarith
  rw [ec_eq_div_zc, ec_eq_div_zc, zc_succ]
  have e1 : (2 : ℝ) ^ (j + 1) / zc j ^ 2 = (2 ^ j / zc j) * (2 / zc j) := by
    field_simp
    ring
  have h2z : 2 / zc j ≤ 1 / 2 := by
    rw [div_le_iff₀ hz0]; linarith
  rw [e1]
  have hnn : 0 ≤ (2 : ℝ) ^ j / zc j := by positivity
  calc (2 : ℝ) ^ j / zc j * (2 / zc j) ≤ 2 ^ j / zc j * (1 / 2) :=
        mul_le_mul_of_nonneg_left h2z hnn
    _ = 2 ^ j / zc j / 2 := by ring

/-! ### The measure -/

lemma lumpG_apply (s : Set ℝ) (hs : MeasurableSet s) :
    lumpG s = ENNReal.ofReal wt * volume (s ∩ Iu) +
      ∑' j, ENNReal.ofReal (qc j) * volume (s ∩ Ib j) := by
  unfold lumpG
  rw [Measure.add_apply, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]

lemma lumpG_lintegral (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂lumpG = ENNReal.ofReal wt * (∫⁻ x in Iu, f x) +
      ∑' j, ENNReal.ofReal (qc j) * (∫⁻ x in Ib j, f x) := by
  unfold lumpG
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]

lemma Iu_volume : volume Iu = 1 := by
  simp [Iu, Real.volume_Icc]

lemma Ib_volume (j : ℕ) : volume (Ib j) = 1 := by
  simp [Ib, Real.volume_Icc]

lemma Iu_measurable : MeasurableSet Iu := measurableSet_Icc

lemma Ib_measurable (j : ℕ) : MeasurableSet (Ib j) := measurableSet_Icc

lemma lumpG_univ : lumpG univ = 1 := by
  rw [lumpG_apply univ MeasurableSet.univ]
  simp only [univ_inter, Iu_volume, Ib_volume, mul_one]
  have hS : Summable qc := summable_qc
  have h1 : ∑' j, ENNReal.ofReal (qc j) = ENNReal.ofReal (∑' j, qc j) :=
    (ENNReal.ofReal_tsum_of_nonneg qc_nonneg hS).symm
  rw [h1, ← ENNReal.ofReal_add wt_pos.le (tsum_nonneg qc_nonneg)]
  unfold wt
  rw [sub_add_cancel, ENNReal.ofReal_one]

instance lumpG_isProb : IsProbabilityMeasure lumpG := ⟨lumpG_univ⟩

lemma lumpG_ge_bump (j : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    ENNReal.ofReal (qc j) * volume (S ∩ Ib j) ≤ lumpG S := by
  rw [lumpG_apply S hS]
  exact le_add_left (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (qc j) * volume (S ∩ Ib j)) j)

lemma lumpG_ge_unif {S : Set ℝ} (hS : MeasurableSet S) :
    ENNReal.ofReal wt * volume (S ∩ Iu) ≤ lumpG S := by
  rw [lumpG_apply S hS]
  exact le_self_add

/-- a real lower bound from an ENNReal one -/
lemma real_le_toReal_of_ofReal_le {a : ℝ} (ha : 0 ≤ a) {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (h : ENNReal.ofReal a ≤ x) : a ≤ x.toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hx).mp h

lemma lumpG_ne_top (S : Set ℝ) : lumpG S ≠ ⊤ := measure_ne_top _ _

/-- zero on the negative half-line -/
lemma lumpG_Iio_zero : lumpG (Iio 0) = 0 := by
  rw [lumpG_apply _ measurableSet_Iio]
  have h1 : volume (Iio (0:ℝ) ∩ Iu) = 0 := by
    have : Iio (0:ℝ) ∩ Iu = ∅ := by
      ext x; simp [Iu]; intro h1 h2; linarith
    simp [this]
  have h2 : ∀ j, volume (Iio (0:ℝ) ∩ Ib j) = 0 := fun j => by
    have : Iio (0:ℝ) ∩ Ib j = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iio, Ib, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith [two_le_zc j]
    simp [this]
  simp only [h1, h2, mul_zero, tsum_zero, add_zero]

/-- the mass of `(-∞, t)` for `0 ≤ t ≤ 1` is at most `t` -/
lemma lumpG_Iio_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : lumpG (Iio t) ≤ ENNReal.ofReal t := by
  rw [lumpG_apply _ measurableSet_Iio]
  have h2 : ∀ j, volume (Iio t ∩ Ib j) = 0 := fun j => by
    have : Iio t ∩ Ib j = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iio, Ib, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith [two_le_zc j]
    simp [this]
  simp only [h2, mul_zero, tsum_zero, add_zero]
  have h3 : volume (Iio t ∩ Iu) ≤ ENNReal.ofReal t := by
    have hsub : Iio t ∩ Iu ⊆ Icc 0 t := by
      intro x hx
      exact ⟨hx.2.1, le_of_lt hx.1⟩
    calc volume (Iio t ∩ Iu) ≤ volume (Icc 0 t) := measure_mono hsub
      _ = ENNReal.ofReal t := by simp [Real.volume_Icc]
  calc ENNReal.ofReal wt * volume (Iio t ∩ Iu) ≤ 1 * ENNReal.ofReal t := by
        apply mul_le_mul' _ h3
        exact ENNReal.ofReal_le_one.mpr wt_le
    _ = ENNReal.ofReal t := one_mul _

/-- a sum of nonnegative terms is bounded by the ENNReal image of the real sum -/
lemma tsum_ofReal_le_ofReal {a b : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j)
    (hb : Summable b) :
    ∑' j, ENNReal.ofReal (a j) ≤ ENNReal.ofReal (∑' j, b j) := by
  have hb0 : ∀ j, 0 ≤ b j := fun j => (ha j).trans (hab j)
  rw [ENNReal.ofReal_tsum_of_nonneg hb0 hb]
  exact ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hab j)

/-! ### Upper bounds for lintegrals against the lumpy law -/

lemma lumpG_lintegral_le (f : ℝ → ℝ≥0∞) (u0 : ℝ≥0∞) (m : ℕ → ℝ≥0∞)
    (hU : ∀ x ∈ Iu, f x ≤ u0) (hB : ∀ j, ∀ x ∈ Ib j, f x ≤ m j) :
    ∫⁻ x, f x ∂lumpG ≤ ENNReal.ofReal wt * u0 + ∑' j, ENNReal.ofReal (qc j) * m j := by
  have h1 : ∫⁻ x in Iu, f x ≤ u0 := by
    calc ∫⁻ x in Iu, f x ≤ ∫⁻ _ in Iu, u0 := setLIntegral_mono' Iu_measurable hU
      _ = u0 := by rw [setLIntegral_const, Iu_volume, mul_one]
  have h2 : ∀ j, ∫⁻ x in Ib j, f x ≤ m j := fun j => by
    calc ∫⁻ x in Ib j, f x ≤ ∫⁻ _ in Ib j, m j := setLIntegral_mono' (Ib_measurable j) (hB j)
      _ = m j := by rw [setLIntegral_const, Ib_volume, mul_one]
  rw [lumpG_lintegral]
  exact add_le_add (mul_le_mul' le_rfl h1) (ENNReal.tsum_le_tsum fun j => mul_le_mul' le_rfl (h2 j))

lemma lumpG_ae_nonneg : ∀ᵐ x ∂lumpG, 0 ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact lumpG_Iio_zero

/-- the bump sum `Σ q_j (z_j + 1)` is at most `4` -/
lemma bump_term_le (j : ℕ) : qc j * (zc j + 1) ≤ 2 * ec j := by
  have h1 : qc j * zc j = ec j := qc_mul_zc j
  have h2 : qc j ≤ ec j := by
    rw [← h1]; nlinarith [qc_nonneg j, two_le_zc j]
  nlinarith [qc_nonneg j]

lemma summable_bump : Summable (fun j => qc j * (zc j + 1)) :=
  Summable.of_nonneg_of_le (fun j => by have := two_le_zc j; have := qc_nonneg j; positivity)
    bump_term_le (summable_ec.mul_left 2)

lemma sum_qc_bump_le : ∑' j, qc j * (zc j + 1) ≤ 4 := by
  calc ∑' j, qc j * (zc j + 1) ≤ ∑' j, 2 * ec j :=
        Summable.tsum_le_tsum bump_term_le summable_bump (summable_ec.mul_left 2)
    _ ≤ 4 := by rw [tsum_mul_left]; linarith [tsum_ec_le]

lemma ofReal_bump_le : ∑' j, ENNReal.ofReal (qc j) * ENNReal.ofReal (zc j + 1) ≤
    ENNReal.ofReal 4 := by
  have hsum : Summable (fun j => qc j * (zc j + 1)) := summable_bump
  calc ∑' j, ENNReal.ofReal (qc j) * ENNReal.ofReal (zc j + 1)
      = ∑' j, ENNReal.ofReal (qc j * (zc j + 1)) := by
        refine tsum_congr fun j => ?_
        rw [ENNReal.ofReal_mul (qc_nonneg j)]
    _ ≤ ENNReal.ofReal (∑' j, qc j * (zc j + 1)) := by
        apply tsum_ofReal_le_ofReal (fun j => ?_) (fun j => le_refl _) hsum
        have := two_le_zc j; have := qc_nonneg j; positivity
    _ ≤ ENNReal.ofReal 4 := ENNReal.ofReal_le_ofReal sum_qc_bump_le

lemma lumpG_lintegral_ofReal_le : ∫⁻ x, ENNReal.ofReal x ∂lumpG ≤ ENNReal.ofReal 5 := by
  have h := lumpG_lintegral_le (fun x => ENNReal.ofReal x) 1 (fun j => ENNReal.ofReal (zc j + 1))
    (fun x hx => ENNReal.ofReal_le_one.mpr hx.2)
    (fun j x hx => ENNReal.ofReal_le_ofReal (by linarith [hx.2]))
  refine h.trans ?_
  have hm : ∀ j, ENNReal.ofReal (qc j) * ENNReal.ofReal (zc j + 1) = _ := fun j => rfl
  calc ENNReal.ofReal wt * 1 + ∑' j, ENNReal.ofReal (qc j) * ENNReal.ofReal (zc j + 1)
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal 4 :=
        add_le_add (by rw [mul_one]; exact ENNReal.ofReal_le_ofReal wt_le) ofReal_bump_le
    _ = ENNReal.ofReal 5 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

lemma lumpG_lintegral_norm_le : ∫⁻ x, ‖x‖ₑ ∂lumpG ≤ ENNReal.ofReal 5 := by
  have h := lumpG_lintegral_le (fun x => ‖x‖ₑ) 1 (fun j => ENNReal.ofReal (zc j + 1))
    (fun x hx => by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hx.1]
      exact ENNReal.ofReal_le_one.mpr hx.2)
    (fun j x hx => by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by linarith [two_le_zc j, hx.1])]
      exact ENNReal.ofReal_le_ofReal (by linarith [hx.2]))
  refine h.trans ?_
  calc ENNReal.ofReal wt * 1 + ∑' j, ENNReal.ofReal (qc j) * ENNReal.ofReal (zc j + 1)
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal 4 :=
        add_le_add (by rw [mul_one]; exact ENNReal.ofReal_le_ofReal wt_le) ofReal_bump_le
    _ = ENNReal.ofReal 5 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

lemma lumpG_integrable_id : Integrable (fun x : ℝ => x) lumpG := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  exact lt_of_le_of_lt lumpG_lintegral_norm_le ENNReal.ofReal_lt_top

/-- the mean of the lumpy law is the integral of `ofReal x` -/
lemma mean_eq_toReal : MixWeak.mean lumpG = (∫⁻ x, ENNReal.ofReal x ∂lumpG).toReal := by
  unfold MixWeak.mean
  rw [integral_eq_lintegral_of_nonneg_ae lumpG_ae_nonneg measurable_id.aestronglyMeasurable]

lemma mean_le : MixWeak.mean lumpG ≤ 5 := by
  rw [mean_eq_toReal]
  have h := lumpG_lintegral_ofReal_le
  have hne : ∫⁻ x, ENNReal.ofReal x ∂lumpG ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  calc (∫⁻ x, ENNReal.ofReal x ∂lumpG).toReal ≤ (ENNReal.ofReal 5).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = 5 := ENNReal.toReal_ofReal (by norm_num)

lemma mean_ge : 1 / 8 ≤ MixWeak.mean lumpG := by
  rw [mean_eq_toReal]
  have hS : MeasurableSet (Icc (1 / 2 : ℝ) 1) := measurableSet_Icc
  have hind : ∫⁻ x, (Icc (1 / 2 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (1 / 2)) x ∂lumpG
      ≤ ∫⁻ x, ENNReal.ofReal x ∂lumpG := by
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Icc (1 / 2 : ℝ) 1
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal hx.1
    · rw [indicator_of_notMem hx]; positivity
  rw [lintegral_indicator_const hS] at hind
  have hG : ENNReal.ofReal wt * volume (Icc (1 / 2 : ℝ) 1 ∩ Iu) ≤ lumpG (Icc (1 / 2 : ℝ) 1) :=
    lumpG_ge_unif hS
  have hvol : volume (Icc (1 / 2 : ℝ) 1 ∩ Iu) = ENNReal.ofReal (1 / 2) := by
    have : Icc (1 / 2 : ℝ) 1 ∩ Iu = Icc (1 / 2 : ℝ) 1 :=
      inter_eq_left.mpr (fun x hx => (⟨by linarith [hx.1], hx.2⟩ : x ∈ Iu))
    rw [this, Real.volume_Icc]; norm_num
  rw [hvol] at hG
  have hlow : ENNReal.ofReal (1 / 8) ≤ ∫⁻ x, ENNReal.ofReal x ∂lumpG := by
    refine le_trans ?_ hind
    have h4 : ENNReal.ofReal (1 / 8) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [h4]
    refine mul_le_mul' le_rfl ?_
    calc ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal wt * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul wt_pos.le]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [wt_ge])
      _ ≤ lumpG (Icc (1 / 2 : ℝ) 1) := hG
  exact real_le_toReal_of_ofReal_le (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    lumpG_lintegral_ofReal_le) hlow

end

end MixLim
