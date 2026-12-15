/-
# WassExp — the worst-case law `G_ε` for the benchmark `F_0 = Exp(1)` (rm:wass:thm)

(a) Content. Lemma rmP:wass:exp of APPROACH/proofs/rm.tex: for `F_0 = Exp(1)` the quantile of `G_ε` at
level `α ∈ [0,1)` is `Q = log(1/(1-α)) + W(ε/(1-α))`, where `W(z)` is the root `w ≥ 0` of
`w - 1 + e^{-w} = z`; and `r(y) = log y + O(1)`, i.e. `Ḡ(y) = ε/y + ε log y / y² + O(1/y²)`.
Checked here:
* `W` exists, is unique, monotone (`gW_W`, `W_gW`, `W_mono`);
* `qexp_solves`, `qexp_unique`: `qexp ε α` is the unique solution `q` of the document's defining
  equation `∫_α^1 (q - F_0^{-1}(u))_+ du = ε` with `F_0^{-1}(u) = -log(1-u)`;
* `Gexp ε`: the law whose quantile function is `qexp ε` (image of the uniform law on (0,1));
* `Gbar_param`: `Ḡ(w + log(g(w)/ε)) = ε/g(w)` for `w ≥ W(ε)`, and every `y ≥ W(ε)` is of this form;
* `tailHyp_exp`: the hypotheses `WassUL.TailHyp` hold with `ρlo = ε log y - K`, `ρhi = ε log y + K`.

(b) Lean definitions against the document.
* `gW w = w - 1 + exp(-w)`; `W z` = the root `w ≥ 0` of `gW w = z` for `z ≥ 0` (`0` for `z < 0`,
  never used): the document's `W(z)`.
* `qexp ε α = log(1/(1-α)) + W(ε/(1-α))`: the document's `Q(s)` at `s = 1-α`.
* `Gexp ε = (volume restricted to (0,1)).map (qexp ε)`: the law of `qexp ε (U)` with `U` uniform on
  (0,1), i.e. the law whose quantile function is `qexp ε` (non-decreasing, see `qexp_strictMonoOn`).
  The identification of `qexp ε α` with the pointwise supremum of the quantiles over the Wasserstein
  ball is a separate theorem (file WassIdent).

(c) Differences. None in content; the `O(1)` statements are made explicit with existential
constants.
-/
import rm_wass_parts
import WassUL
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Real Filter

namespace WassExp

noncomputable def gW (w : ℝ) : ℝ := w - 1 + exp (-w)

lemma gW_zero : gW 0 = 0 := by simp [gW]

lemma gW_cont : Continuous gW := by unfold gW; fun_prop

lemma gW_strictMonoOn : StrictMonoOn gW (Ici 0) := by
  intro u hu v hv huv
  simp only [mem_Ici] at hu hv
  simp only [gW]
  have hd : 0 < v - u := by linarith
  have h1 : 1 - (v - u) < exp (-(v - u)) := by
    have := add_one_lt_exp (x := -(v - u)) (by linarith); linarith
  have h2 : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h3 : exp (-v) = exp (-u) * exp (-(v - u)) := by rw [← exp_add]; ring_nf
  have hpos := exp_pos (-u)
  have e1 : exp (-u) * (1 - exp (-(v - u))) < exp (-u) * (v - u) :=
    mul_lt_mul_of_pos_left (by linarith) hpos
  have e2 : exp (-u) * (v - u) ≤ v - u := by nlinarith
  nlinarith

lemma gW_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ gW w := by
  rcases hw.lt_or_eq with h | h
  · exact (gW_zero ▸ gW_strictMonoOn (le_refl (0:ℝ)) (le_of_lt h) h).le
  · rw [← h, gW_zero]

lemma gW_ge (w : ℝ) : w - 1 ≤ gW w := by unfold gW; linarith [exp_pos (-w)]

lemma exists_W {z : ℝ} (hz : 0 ≤ z) : ∃ w, 0 ≤ w ∧ gW w = z := by
  have hle : gW 0 ≤ z := by rw [gW_zero]; exact hz
  have hge : z ≤ gW (z + 1) := by have := gW_ge (z + 1); linarith
  obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ z + 1)
    gW_cont.continuousOn ⟨hle, hge⟩
  exact ⟨w, hw.1, hwz⟩

/-- The document's `W(z)`: the root `w ≥ 0` of `w - 1 + e^{-w} = z`. -/
noncomputable def W (z : ℝ) : ℝ := if h : 0 ≤ z then Classical.choose (exists_W h) else 0

lemma W_nonneg (z : ℝ) : 0 ≤ W z := by
  unfold W; split_ifs with h
  · exact (Classical.choose_spec (exists_W h)).1
  · exact le_refl 0

lemma gW_W {z : ℝ} (hz : 0 ≤ z) : gW (W z) = z := by
  unfold W; rw [dif_pos hz]; exact (Classical.choose_spec (exists_W hz)).2

lemma W_gW {w : ℝ} (hw : 0 ≤ w) : W (gW w) = w :=
  gW_strictMonoOn.injOn (W_nonneg _) hw (gW_W (gW_nonneg hw))

lemma W_mono : Monotone W := by
  intro z z' hzz'
  by_cases hz : 0 ≤ z
  · by_contra hc; push Not at hc
    have := gW_strictMonoOn (W_nonneg z') (W_nonneg z) hc
    rw [gW_W hz, gW_W (hz.trans hzz')] at this; linarith
  · unfold W; rw [dif_neg hz]; exact W_nonneg z'

lemma W_meas : Measurable W := W_mono.measurable

lemma le_W_iff {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) : w ≤ W z ↔ gW w ≤ z := by
  constructor
  · intro h; rw [← gW_W hz]; exact gW_strictMonoOn.monotoneOn hw (W_nonneg z) h
  · intro h; rw [← W_gW hw]; exact W_mono h

/-- The quantile of `G_ε` at level `α`: `log(1/(1-α)) + W(ε/(1-α))`. -/
noncomputable def qexp (ε α : ℝ) : ℝ := log (1 / (1 - α)) + W (ε / (1 - α))

lemma qexp_meas (ε : ℝ) : Measurable (qexp ε) := by
  unfold qexp
  exact (measurable_log.comp (measurable_const.div (measurable_const.sub measurable_id))).add
    (W_meas.comp (measurable_const.div (measurable_const.sub measurable_id)))

lemma qexp_nonneg {ε α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) : 0 ≤ qexp ε α := by
  unfold qexp
  have : 0 ≤ log (1 / (1 - α)) := log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  linarith [W_nonneg (ε / (1 - α))]

lemma qexp_strictMonoOn {ε : ℝ} (hε : 0 < ε) : StrictMonoOn (qexp ε) (Iio 1) := by
  intro α hα β hβ hαβ
  simp only [mem_Iio] at hα hβ
  unfold qexp
  have h1 : log (1 / (1 - α)) < log (1 / (1 - β)) :=
    log_lt_log (by positivity) (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  have h2 : W (ε / (1 - α)) ≤ W (ε / (1 - β)) :=
    W_mono (div_le_div_of_nonneg_left hε.le (by linarith) (by linarith))
  linarith

/-- The defining equation: for `F_0 = Exp(1)`, `F_0^{-1}(u) = -log(1-u)`, `qexp ε α` solves
`∫_α^1 (q - F_0^{-1}(u))_+ du = ε`. -/
theorem qexp_solves {ε α : ℝ} (hε : 0 < ε) (h0 : 0 ≤ α) (h1 : α < 1) :
    ∫ u in α..1, max (qexp ε α - (-log (1 - u))) 0 = ε := by
  set s := 1 - α with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hα : α = 1 - s := by rw [hs]; ring
  have hW := gW_W (z := ε / s) (by positivity)
  have hint := RMWassParts.exp_defining_integral (s := s) (q := qexp ε α) hs0 hs1
    (by unfold qexp; rw [← hs]; linarith [W_nonneg (ε / s)])
  simp_rw [sub_neg_eq_add]
  rw [hα] at hint ⊢
  rw [hint]
  have : qexp ε (1 - s) = log (1 / s) + W (ε / s) := by unfold qexp; congr 2 <;> ring_nf
  rw [this, RMWassParts.exp_defining_equation_w hs0]
  unfold gW at hW
  rw [hW]; field_simp

/-- Uniqueness of the root. -/
theorem qexp_unique {ε α q : ℝ} (hε : 0 < ε) (h0 : 0 ≤ α) (h1 : α < 1)
    (hq : ∫ u in α..1, max (q - (-log (1 - u))) 0 = ε) : q = qexp ε α := by
  set s := 1 - α with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hα : α = 1 - s := by rw [hs]; ring
  simp_rw [sub_neg_eq_add] at hq
  rw [hα] at hq
  by_cases hql : log (1 / s) ≤ q
  · rw [RMWassParts.exp_defining_integral hs0 hs1 hql] at hq
    set w := q - log (1 / s) with hw
    have hw0 : 0 ≤ w := by rw [hw]; linarith
    have hqw : q = log (1 / s) + w := by rw [hw]; ring
    rw [hqw, RMWassParts.exp_defining_equation_w hs0] at hq
    have hg : gW w = ε / s := by unfold gW; field_simp; linarith
    have : W (ε / s) = w := by rw [← hg, W_gW hw0]
    have e : qexp ε α = log (1 / s) + W (ε / s) := by unfold qexp; rw [← hs]
    rw [e, this, hqw]
  · exfalso
    push Not at hql
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (1:ℝ) := by
      rw [ae_iff]; simp
    have hzero : ∫ u in (1 - s)..1, max (q + log (1 - u)) 0 = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
      · simp
      filter_upwards [hne] with u hu1 hu
      rw [uIoc_of_le (by linarith)] at hu
      have h : 0 < 1 - u := by
        rcases hu.2.lt_or_eq with h' | h'
        · linarith
        · exact absurd h' hu1
      apply max_eq_right
      have : log (1 - u) ≤ log s := log_le_log h (by linarith [hu.1])
      rw [one_div, log_inv] at hql; linarith
    linarith

/-- The worst-case law `G_ε` for `Exp(1)`: the law whose quantile function is `qexp ε`. -/
noncomputable def Gexp (ε : ℝ) : Measure ℝ := (volume.restrict (Ioo (0:ℝ) 1)).map (qexp ε)

instance unif_prob : IsProbabilityMeasure (volume.restrict (Ioo (0:ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]; simp⟩

instance (ε : ℝ) : IsProbabilityMeasure (Gexp ε) := by unfold Gexp; infer_instance

lemma Gexp_apply (ε : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    Gexp ε S = volume (qexp ε ⁻¹' S ∩ Ioo 0 1) := by
  rw [Gexp, Measure.map_apply (qexp_meas ε) hS, Measure.restrict_apply (qexp_meas ε hS)]

lemma Gexp_nonneg (ε : ℝ) : Gexp ε (Iio 0) = 0 := by
  rw [Gexp_apply ε measurableSet_Iio]
  have : qexp ε ⁻¹' Iio 0 ∩ Ioo 0 1 = ∅ := by
    ext α; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioo, mem_empty_iff_false,
      iff_false, not_and]
    intro h ha0 ha1; linarith [qexp_nonneg (ε := ε) ha0.le ha1]
  rw [this, measure_empty]

/-- `Ḡ(w + log(g(w)/ε)) = ε / g(w)` for `w ≥ W(ε)`. -/
theorem Gbar_param {ε w : ℝ} (hε : 0 < ε) (hw : W ε ≤ w) :
    WassUL.Gbar (Gexp ε) (w + log (gW w / ε)) = ε / gW w := by
  have hw0 : 0 ≤ w := (W_nonneg ε).trans hw
  have hgε : ε ≤ gW w := by
    have := gW_strictMonoOn.monotoneOn (W_nonneg ε) hw0 hw; rwa [gW_W hε.le] at this
  have hg0 : 0 < gW w := by linarith
  set α := 1 - ε / gW w with hα
  have hα0 : 0 ≤ α := by rw [hα, sub_nonneg, div_le_one hg0]; exact hgε
  have hα1 : α < 1 := by rw [hα]; have : 0 < ε / gW w := by positivity
                         linarith
  have h1α : 1 - α = ε / gW w := by rw [hα]; ring
  have hq : qexp ε α = w + log (gW w / ε) := by
    unfold qexp; rw [h1α]
    have e1 : ε / (ε / gW w) = gW w := by field_simp
    rw [e1, W_gW hw0, one_div, inv_div]; ring
  rw [← hq, WassUL.Gbar, measureReal_def, Gexp_apply ε measurableSet_Ioi]
  have hset : qexp ε ⁻¹' Ioi (qexp ε α) ∩ Ioo 0 1 = Ioo α 1 := by
    ext β; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h, hb0, hb1⟩
      refine ⟨?_, hb1⟩
      by_contra hc; push Not at hc
      have := (qexp_strictMonoOn hε).monotoneOn (show β ∈ Iio 1 from hb1)
        (show α ∈ Iio 1 from hα1) hc
      linarith
    · rintro ⟨hb0, hb1⟩
      exact ⟨(qexp_strictMonoOn hε) (show α ∈ Iio 1 from hα1) (show β ∈ Iio 1 from hb1) hb0,
        by linarith, hb1⟩
  rw [hset, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), ← h1α]

/-- Every `y ≥ W(ε)` is `w + log(g(w)/ε)` for some `w ≥ W(ε)`. -/
theorem param_surj {ε y : ℝ} (hε : 0 < ε) (hy : W ε ≤ y) :
    ∃ w, W ε ≤ w ∧ w + log (gW w / ε) = y := by
  have hWε : gW (W ε) = ε := gW_W hε.le
  have hgpos : ∀ w ∈ Icc (W ε) y, 0 < gW w / ε := by
    intro w hw
    have := gW_strictMonoOn.monotoneOn (W_nonneg ε) ((W_nonneg ε).trans hw.1) hw.1
    rw [hWε] at this; exact div_pos (by linarith) hε
  have hcont : ContinuousOn (fun w => w + log (gW w / ε)) (Icc (W ε) y) := by
    apply continuousOn_id.add
    apply ContinuousOn.log ((gW_cont.div_const ε).continuousOn)
    intro w hw; exact (hgpos w hw).ne'
  have hlo : W ε + log (gW (W ε) / ε) = W ε := by rw [hWε, div_self hε.ne', log_one, add_zero]
  have hhi : y ≤ y + log (gW y / ε) := by
    have := gW_strictMonoOn.monotoneOn (W_nonneg ε) ((W_nonneg ε).trans hy) hy
    rw [hWε] at this
    have : 0 ≤ log (gW y / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    linarith
  obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc hy hcont ⟨by rw [hlo]; exact hy, hhi⟩
  exact ⟨w, hw.1, hwy⟩

/-- The real-variable expansion `ε/(y-r) = ε/y + ε log y/y² + O(1/y²)`. -/
lemma expansion {ε C0 y r : ℝ} (hε : 0 < ε) (hy : 1 ≤ y) (hr0 : 0 ≤ r)
    (hr : |r - log y| ≤ C0) (hry : r ≤ y / 2) :
    ε / y + (ε * log y - 2 * ε * (2 * C0 + 4)) / y ^ 2 ≤ ε / (y - r) ∧
      ε / (y - r) ≤ ε / y + (ε * log y + 2 * ε * (2 * C0 + 4)) / y ^ 2 := by
  have hy0 : 0 < y := by linarith
  set L := log y with hL
  have hL0 : 0 ≤ L := log_nonneg hy
  have hC0 : 0 ≤ C0 := (abs_nonneg _).trans hr
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  have hLy : L ≤ y := (log_le_sub_one_of_pos hy0).trans (by linarith)
  have hL2 : L ^ 2 ≤ 4 * y := by
    have h := Real.log_le_rpow_div hy0.le (by norm_num : (0:ℝ) < 1 / 2)
    have hs : (y ^ (1/2:ℝ)) ^ 2 = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    have hL' : L ≤ 2 * y ^ (1/2:ℝ) := by rw [hL]; linarith
    nlinarith [hL0]
  have hyr : y / 2 ≤ y - r := by linarith
  have hyr0 : 0 < y - r := by linarith
  set N := (r - L) * y + r * L with hN
  have hE : ε / (y - r) - ε / y - ε * L / y ^ 2 = ε * N / (y ^ 2 * (y - r)) := by
    rw [hN]; field_simp; ring
  have hNup : N ≤ (2 * C0 + 4) * y := by
    have : r * L ≤ (L + C0) * L := mul_le_mul_of_nonneg_right (by linarith) hL0
    nlinarith
  have hNlo : -(C0 * y) ≤ N := by nlinarith [mul_nonneg hr0 hL0]
  have hden : 0 < y ^ 2 * (y - r) := by positivity
  constructor
  · have : -(2 * ε * (2 * C0 + 4)) / y ^ 2 ≤ ε * N / (y ^ 2 * (y - r)) := by
      rw [div_le_div_iff₀ (by positivity) hden]
      have h1 : ε * N * y ^ 2 ≥ -(ε * C0 * y) * y ^ 2 := by
        have := mul_le_mul_of_nonneg_left hNlo hε.le
        nlinarith [sq_nonneg y]
      have h2 : ε * C0 * y * y ^ 2 ≤ 2 * ε * (2 * C0 + 4) * (y ^ 2 * (y - r)) := by
        have hm := mul_le_mul_of_nonneg_left hyr (by positivity : (0:ℝ) ≤ 2 * ε * (2 * C0 + 4))
        have : ε * C0 * y ≤ 2 * ε * (2 * C0 + 4) * (y - r) := by nlinarith
        nlinarith [sq_nonneg y]
      nlinarith
    have e : ε / y + (ε * L - 2 * ε * (2 * C0 + 4)) / y ^ 2
        = ε / y + ε * L / y ^ 2 + -(2 * ε * (2 * C0 + 4)) / y ^ 2 := by ring
    rw [e]; linarith
  · have : ε * N / (y ^ 2 * (y - r)) ≤ 2 * ε * (2 * C0 + 4) / y ^ 2 := by
      rw [div_le_div_iff₀ hden (by positivity)]
      have h1 : ε * N ≤ ε * ((2 * C0 + 4) * y) := mul_le_mul_of_nonneg_left hNup hε.le
      have h2 : ε * ((2 * C0 + 4) * y) * y ^ 2 ≤ 2 * ε * (2 * C0 + 4) * (y ^ 2 * (y - r)) := by
        have hm := mul_le_mul_of_nonneg_left hyr (by positivity : (0:ℝ) ≤ 2 * ε * (2 * C0 + 4))
        have : ε * ((2 * C0 + 4) * y) ≤ 2 * ε * (2 * C0 + 4) * (y - r) := by nlinarith
        nlinarith [sq_nonneg y]
      nlinarith [sq_nonneg y]
    have e : ε / y + (ε * L + 2 * ε * (2 * C0 + 4)) / y ^ 2
        = ε / y + ε * L / y ^ 2 + 2 * ε * (2 * C0 + 4) / y ^ 2 := by ring
    rw [e]; linarith

/-- The hypotheses of the abstract tail bound hold for `G_ε`, `F_0 = Exp(1)`. -/
theorem tailHyp_exp {ε : ℝ} (hε : 0 < ε) : ∃ y0 K : ℝ,
    WassUL.TailHyp (Gexp ε) ε y0 (2 * ε + K) (1/2)
      (fun y => ε * log y - K) (fun y => ε * log y + K) ∧ 0 ≤ K := by
  set C0 := max (1 - log ε) (log (2 + ε)) with hC0
  set K := 2 * ε * (2 * C0 + 4) with hK
  have hC0' : 0 ≤ C0 := le_max_of_le_right (log_nonneg (by linarith))
  have hK0 : 0 ≤ K := by positivity
  have ev1 : ∀ᶠ y in atTop, log y + C0 ≤ y / 2 := by
    have h := isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1 / 4)
    filter_upwards [h, eventually_ge_atTop (4 * C0), eventually_ge_atTop (1:ℝ)] with y hy hy2 hy1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by simp only [id]; linarith : (0:ℝ) ≤ id y)] at hy
    have := le_abs_self (log y); simp only [id] at hy; linarith
  have ev2 : ∀ᶠ y in atTop, K / ε ≤ log y := tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨y1, hy1⟩ := eventually_atTop.mp (ev1.and ev2)
  set y0 := max (max y1 1) (W ε) with hy0
  have hy01 : 1 ≤ y0 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨y0, K, ?_, hK0⟩
  -- the representation at `y ≥ y0`
  have rep : ∀ y ≥ y0, ε / y + (ε * log y - K) / y ^ 2 ≤ WassUL.Gbar (Gexp ε) y ∧
      WassUL.Gbar (Gexp ε) y ≤ ε / y + (ε * log y + K) / y ^ 2 := by
    intro y hy
    have hyW : W ε ≤ y := (le_max_right _ _).trans hy
    have hyy1 : y1 ≤ y := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hy
    have hy1' : 1 ≤ y := hy01.trans hy
    obtain ⟨w, hwW, hwy⟩ := param_surj hε hyW
    have hw0 : 0 ≤ w := (W_nonneg ε).trans hwW
    have hgε : ε ≤ gW w := by
      have := gW_strictMonoOn.monotoneOn (W_nonneg ε) hw0 hwW; rwa [gW_W hε.le] at this
    have hg0 : 0 < gW w := by linarith
    set s := ε / gW w with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hg0]; exact hgε
    have hεs : ε / s = gW w := by rw [hs]; field_simp
    have hlog1s : log (1 / s) = log (gW w / ε) := by rw [hs, one_div, inv_div]
    have hwz : w - 1 + exp (-w) = ε / s := by rw [hεs]; rfl
    have hb := RMWassParts.exp_r_log_bound hε hs0 hs1 hw0 hwz
    rw [hlog1s, add_comm (log _) w, hwy] at hb
    rw [hεs] at hb
    set r := y - gW w with hr
    have hr0 : 0 ≤ r := by
      rw [hr, ← hwy]
      have hg : gW w = w - 1 + exp (-w) := rfl
      have : 0 ≤ log (gW w / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
      have : exp (-w) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      linarith
    have hry : r ≤ y / 2 := by
      have := (abs_le.mp hb).2; have := (hy1 y hyy1).1; linarith
    have hG : WassUL.Gbar (Gexp ε) y = ε / (y - r) := by
      rw [← hwy, Gbar_param hε hwW, hwy, hr]; ring_nf
    rw [hG]
    exact expansion hε hy1' hr0 hb hry
  refine
    { nonneg := Gexp_nonneg ε
      eps_pos := hε
      y0_ge := hy01
      K_nonneg := by positivity
      gam_lt := by norm_num
      lower := fun y hy => (rep y hy).1
      upper := fun y hy => (rep y hy).2
      lo_nonneg := ?_
      hi_mono := ?_
      hi_bound := ?_ }
  · intro y hy
    have hyy1 : y1 ≤ y := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hy
    have := (hy1 y hyy1).2
    rw [div_le_iff₀ hε] at this; linarith
  · intro u hu v hv huv
    simp only [mem_Ici] at hu
    have : log u ≤ log v := log_le_log (by linarith) huv
    nlinarith
  · intro y hy
    have hy1' : 1 ≤ y := hy01.trans hy
    have hy0 : 0 < y := by linarith
    have hlog := Real.log_le_rpow_div hy0.le (by norm_num : (0:ℝ) < 1 / 2)
    have hpow : 1 ≤ y ^ (1/2:ℝ) := Real.one_le_rpow hy1' (by norm_num)
    show ε * log y + K ≤ (2 * ε + K) * y ^ (1/2:ℝ)
    have e1 : ε * log y ≤ 2 * ε * y ^ (1/2:ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog hε.le
      calc ε * log y ≤ ε * (y ^ (1/2:ℝ) / (1/2)) := this
        _ = 2 * ε * y ^ (1/2:ℝ) := by ring
    have e2 : K ≤ K * y ^ (1/2:ℝ) := le_mul_of_one_le_right hK0 hpow
    nlinarith

end WassExp
