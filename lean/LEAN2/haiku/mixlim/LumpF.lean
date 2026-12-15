/-
dep:mix:lim, part (ii): the statement for the explicit lumpy law (mixlim, 11 Dec 2026).

Claim: there is G with a bounded density, essential infimum 0 and K_∞ = ∞ such that Δ_n/b_n → ∞ along a
subsequence. Lean (here): `MixLim.dep_mix_lim_ii` with witness `MixLim.lumpG`; `MixLimII.lean` states the
existential form and checks the axioms.
Lean definitions: `lumpDens` is the bounded density (ENNReal) of `lumpG` (bounded by 2); `lumpG_withDensity`
proves lumpG = volume.withDensity lumpDens. Essential infimum 0: `lumpG_essinf_pos` (G(Iio ε) > 0 for ε>0) and
LossLaw (G(Iio 0) = 0). K_∞: `Kinf_lumpG_top`. Subsequence: φ(k) = nk (k+4), `ratio_lower` gives
Δ_{φ k}/b_{φ k} ≥ 2^(k+4)/1792000.
Differences from the document: see the docstring of MixLimII.lean (explicit law with different constants; the
subsequence is shifted by 4; the document's external results are not used).
-/

import LumpE

open MeasureTheory Set Filter
open scoped ENNReal

namespace MixLim

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the density of `lumpG` (ENNReal-valued) -/
def lumpDens (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal wt * Iu.indicator (fun _ => (1 : ℝ≥0∞)) x +
    ∑' j, ENNReal.ofReal (qc j) * (Ib j).indicator (fun _ => (1 : ℝ≥0∞)) x

lemma lumpDens_le (x : ℝ) : lumpDens x ≤ ENNReal.ofReal 2 := by
  unfold lumpDens
  have hind : ∀ S : Set ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ 1 := fun S => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]; exact bot_le
  have hsum : ∑' j, ENNReal.ofReal (qc j) * (Ib j).indicator (fun _ => (1 : ℝ≥0∞)) x
      ≤ ∑' j, ENNReal.ofReal (qc j) := by
    refine ENNReal.tsum_le_tsum fun j => ?_
    exact le_trans (mul_le_mul' le_rfl (hind _)) (le_of_eq (mul_one _))
  have hS : ∑' j, ENNReal.ofReal (qc j) = ENNReal.ofReal (∑' j, qc j) :=
    (ENNReal.ofReal_tsum_of_nonneg qc_nonneg summable_qc).symm
  have hA : ENNReal.ofReal wt * Iu.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ ENNReal.ofReal wt :=
    le_trans (mul_le_mul' le_rfl (hind Iu)) (le_of_eq (mul_one _))
  calc ENNReal.ofReal wt * Iu.indicator (fun _ => (1 : ℝ≥0∞)) x
        + ∑' j, ENNReal.ofReal (qc j) * (Ib j).indicator (fun _ => (1 : ℝ≥0∞)) x
      ≤ ENNReal.ofReal wt + ∑' j, ENNReal.ofReal (qc j) := add_le_add hA hsum
    _ = ENNReal.ofReal wt + ENNReal.ofReal (∑' j, qc j) := by rw [hS]
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (1 / 2) :=
        add_le_add (ENNReal.ofReal_le_ofReal wt_le) (ENNReal.ofReal_le_ofReal tsum_qc_le)
    _ = ENNReal.ofReal (1 + 1 / 2) := (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by norm_num)

lemma measurable_ind_one (S : Set ℝ) (hS : MeasurableSet S) :
    Measurable (S.indicator (fun _ => (1 : ℝ≥0∞))) :=
  measurable_const.indicator hS

/-- `lumpG` has the bounded density `lumpDens` -/
theorem lumpG_withDensity : lumpG = volume.withDensity lumpDens := by
  ext s hs
  rw [withDensity_apply _ hs, lumpG_apply s hs]
  unfold lumpDens
  have hI : Measurable (Iu.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_ind_one Iu Iu_measurable
  have hB : ∀ j, Measurable ((Ib j).indicator (fun _ => (1 : ℝ≥0∞))) :=
    fun j => measurable_ind_one (Ib j) (Ib_measurable j)
  rw [lintegral_add_left (f := fun a => ENNReal.ofReal wt * Iu.indicator (fun _ => (1 : ℝ≥0∞)) a)
      (measurable_const.mul hI), lintegral_const_mul (ENNReal.ofReal wt) hI,
    lintegral_tsum (f := fun j a => ENNReal.ofReal (qc j) * (Ib j).indicator (fun _ => (1 : ℝ≥0∞)) a)
      (fun j => (measurable_const.mul (hB j)).aemeasurable)]
  have hU : ∫⁻ a in s, Iu.indicator (fun _ => (1 : ℝ≥0∞)) a = volume (s ∩ Iu) := by
    rw [lintegral_indicator_const Iu_measurable, one_mul, Measure.restrict_apply Iu_measurable,
      inter_comm]
  have hBj : ∀ j, ∫⁻ a in s, ENNReal.ofReal (qc j) * (Ib j).indicator (fun _ => (1 : ℝ≥0∞)) a
      = ENNReal.ofReal (qc j) * volume (s ∩ Ib j) := by
    intro j
    rw [lintegral_const_mul _ (hB j), lintegral_indicator_const (Ib_measurable j), one_mul,
      Measure.restrict_apply (Ib_measurable j), inter_comm]
  simp only [hU, hBj]

/-- essential infimum `0`: every interval `[0,ε)` has positive mass -/
lemma lumpG_essinf_pos {ε : ℝ} (hε : 0 < ε) : 0 < lumpG (Iio ε) := by
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have hsub : Icc 0 (min ε 1 / 2) ⊆ Iio ε ∩ Iu := by
    intro x hx
    refine ⟨?_, ?_⟩
    · show x < ε
      linarith [hx.2, min_le_left ε 1]
    · exact ⟨hx.1, by linarith [hx.2, min_le_right ε 1]⟩
  have hvol : 0 < volume (Iio ε ∩ Iu) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr wt_pos).ne' hvol.ne')
    (lumpG_ge_unif measurableSet_Iio)

/-- for `k ≥ 4`: the ratio `Δ_{n}/b_{n}` at `n = ⌊z_{k}/μ⌋` is at least `2^k / 1792000` -/
lemma ratio_lower (P : Measure Ω) [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P) (j : ℕ)
    (hj : 4 ≤ j) :
    (2 : ℝ) ^ j / 1792000 ≤ MixWeak.Delta P lumpG (nk j) / MixWeak.b lumpG (nk j) := by
  have hμ8 : 1 / 8 ≤ MixWeak.mean lumpG := mean_ge
  have hμ5 : MixWeak.mean lumpG ≤ 5 := mean_le
  have hn0 : (0 : ℝ) ≤ nk j := Nat.cast_nonneg _
  have hzj : (16 : ℝ) ≤ zc j := by
    have h2 : zc 2 = 16 := by unfold zc; norm_num
    rw [← h2]; exact zc_mono (by omega)
  obtain ⟨hn1, hn2⟩ := nk_bounds j
  have hn : 1 ≤ nk j := by
    by_contra h
    have h0 : nk j = 0 := by omega
    rw [h0] at hn2
    simp only [Nat.cast_zero, zero_mul] at hn2
    linarith
  have hn8 : (nk j : ℝ) ≤ 8 * zc j := by
    have := mul_le_mul_of_nonneg_left hμ8 hn0
    linarith
  have hnq : (nk j : ℝ) * qc j ≤ 1 / 16 := by
    have h1 : (nk j : ℝ) * qc j ≤ 8 * zc j * qc j :=
      mul_le_mul_of_nonneg_right hn8 (qc_nonneg j)
    have h2 : zc j * qc j = ec j := by rw [mul_comm]; exact qc_mul_zc j
    have h3 := ec_le_small hj
    nlinarith
  have hD := delta_lower P ha j (nk j) hn hnq hn1
  obtain ⟨hbpos, hble⟩ := b_bounds j (by omega) (nk j) hn1 hn2
  -- n ≥ z/10 and n - 1 ≥ z/20
  have hn10 : zc j / 10 ≤ (nk j : ℝ) := by
    have := mul_le_mul_of_nonneg_left hμ5 hn0
    linarith
  have hn20 : zc j / 20 ≤ (nk j : ℝ) - 1 := by
    have := mul_le_mul_of_nonneg_left hμ5 hn0
    linarith
  have hC : zc j * ec j ^ 2 / 16000 ≤ (nk j : ℝ) * ((nk j : ℝ) - 1) ^ 2 * qc j ^ 2 / 4 := by
    have hA : zc j / 10 * (zc j / 20) ^ 2 ≤ (nk j : ℝ) * ((nk j : ℝ) - 1) ^ 2 :=
      mul_le_mul hn10 (pow_le_pow_left₀ (by linarith [zc_pos j]) hn20 2) (by positivity) hn0
    have hB := mul_le_mul_of_nonneg_right hA (sq_nonneg (qc j))
    have e : zc j * ec j ^ 2 / 16000 = zc j / 10 * (zc j / 20) ^ 2 * qc j ^ 2 / 4 := by
      rw [← qc_mul_zc j]; ring
    rw [e]
    linarith
  -- conclude
  have hMb : (2 : ℝ) ^ j / 1792000 * MixWeak.b lumpG (nk j) ≤ (2 : ℝ) ^ j / 1792000 * (112 * ec j) :=
    mul_le_mul_of_nonneg_left hble (by positivity)
  have hE : (2 : ℝ) ^ j / 1792000 * (112 * ec j) = zc j * ec j ^ 2 / 16000 := by
    rw [← zc_mul_ec j]; ring
  rw [le_div_iff₀ hbpos]
  linarith

theorem dep_mix_lim_ii (P : Measure Ω) [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P) :
    (∃ g : ℝ → ℝ≥0∞, (∃ C : NNReal, ∀ x, g x ≤ C) ∧ lumpG = volume.withDensity g) ∧
    MixWeak.LossLaw lumpG ∧
    (∀ ε : ℝ, 0 < ε → 0 < lumpG (Iio ε)) ∧
    MixWeak.Kinf lumpG = ⊤ ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 0 < MixWeak.b lumpG (φ k)) ∧
      Tendsto (fun k => MixWeak.Delta P lumpG (φ k) / MixWeak.b lumpG (φ k)) atTop atTop := by
  refine ⟨⟨lumpDens, ⟨2, fun x => ?_⟩, lumpG_withDensity⟩, lumpG_loss,
    fun ε hε => lumpG_essinf_pos hε, Kinf_lumpG_top, ⟨fun k => nk (k + 4), ?_, ?_, ?_⟩⟩
  · have := lumpDens_le x
    rwa [ENNReal.ofReal_ofNat] at this
  · apply strictMono_nat_of_lt_succ
    intro k
    have h : k + 1 + 4 = k + 4 + 1 := by omega
    show nk (k + 4) < nk (k + 1 + 4)
    rw [h]
    exact nk_lt (k + 4) (by omega)
  · intro k
    exact (b_bounds (k + 4) (by omega) (nk (k + 4)) (nk_bounds (k + 4)).1
      (nk_bounds (k + 4)).2).1
  · have hlim : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 4) / 1792000) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num)
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 4))
    exact tendsto_atTop_mono (fun k => ratio_lower P ha (k + 4) (by omega)) hlim

end

end MixLim
