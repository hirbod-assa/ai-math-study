/-
# rm:wass:thm, further pieces (wave 4, 11 Dec 2026)

Claim (APPROACH/claims/rm.tex, current wording of 10 Dec): `G_ε` is the law whose quantile function is the
pointwise supremum, over the Wasserstein-1 ball of radius `ε` around `F_0`, of the quantile functions of the
members (in general not in the ball; for `Exp(λ)` at infinite `W_1` distance from `F_0`); its quantile `q`
at level `a ∈ [0,1)` solves `∫_a^1 (q - F_0^{-1}(u))_+ du = ε`. (a) `F_0 = Exp(1)`, `ε < 1`: for every
`θ ∈ (0,1)`, `D(θ,t) < 0` for all large `t`. (b) Pareto / lognormal: WUVS fails for every `ε > 0`.
(c) `F_0 = Exp(1)`, `ε ≥ 1`: `D(θ,t) > 0` for `t > W(ε)`.

Checked in this file (all real analysis, no probability):
* `exp_defining_integral`: for `F_0 = Exp(1)` (`F_0^{-1}(u) = -log(1-u)`), with tail probability
  `s = 1 - a ∈ (0,1]` and `q ≥ log(1/s)`:
  `∫_{1-s}^1 (q + log(1-u))_+ du = s (q - (1 + log(1/s))) + e^{-q}`; this is the document's equation of
  Lemma rmP:wass:rep with `ES_s = 1 + log(1/s)` and `π_0(q) = e^{-q}`. With `q = log(1/s) + w` it reads
  `s (w - 1 + e^{-w}) = ε` (`exp_defining_equation_w`), i.e. Lemma rmP:wass:exp.
* `exp_r_log_bound`: on that parametrisation (`w ≥ 0` the document's root `W(ε/s)`), `r(y) = y - ε/s`
  satisfies `|r(y) - log y| ≤ C` at ALL points (explicit `C = max (1 - log ε) (log (2+ε))`); this is
  "r(y) = log y + O(1)" of Lemma rmP:wass:exp.
* `wass_a_of_U` (part (a), CONDITIONAL): if the upper bound (U) of Lemma rmP:wass:UL holds eventually,
  with constant `C ≥ 0`, `η → 0`, `δ` as chosen in the proof (`(1-2ab)/(1-δ)^2 < 1 - 2abε`), and the bounds
  `R_a, R_b, R̂ ≤ log t + C₀`, `r(t) ≥ log t - C₀` for large `t` (taken as hypotheses: they follow by hand
  from `exp_r_log_bound`, as `R_c, R̂` are suprema of `r` over ranges `⊂ [t/2, t/min(a,b)]`), then
  `D(θ,t) < 0` eventually.
  `exists_delta`: such a `δ ∈ (0,1/2)` exists whenever `0 < ε < 1`, `a ∈ (0,1)`.
  Hypothesis kept explicit: inequality (U) itself (Lemma rmP:wass:UL, the probabilistic part).
* Part (b), arithmetic: `pow_sum_lt_one` (`a^{2-β} + b^{2-β} < 1` for `β < 1`) and
  `pareto_exponent` (`2 - α < 1/α` for `α > 1`), the two inequalities the criterion uses.
* Part (c), Step A arithmetic: `stepA_coeff_pos` (`a_n > 0` for `n ≥ 8`, the document's closed form) and
  `stepA_coeff_small` (the raw Taylor coefficients of `N(w)` vanish for `n ≤ 4` and are `30, 270, 1470`
  for `n = 5, 6, 7`; and equal the closed form for `n ≥ 8`).
NOT checked: Lemma rmP:wass:UL (the probabilistic two-sided bounds), the identification of the pointwise
supremum of quantile functions with the root of the defining equation, the regular-variation criterion and
the lognormal case of (b), and all of (c) beyond Step A's coefficient arithmetic (stable-law facts L1-L3 are
cited in the document; the interval-arithmetic certificate is not formalised).
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Real Filter Set intervalIntegral MeasureTheory
open scoped Topology

namespace RMWassParts

lemma max_eq_half (x : ℝ) : max x 0 = (x + |x|) / 2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring

/-- The defining integral of the quantile of `G_ε` for `F_0 = Exp(1)`. -/
theorem exp_defining_integral {s q : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hq : log (1/s) ≤ q) :
    ∫ u in (1-s)..1, max (q + log (1-u)) 0 = s * (q - (1 + log (1/s))) + exp (-q) := by
  set f : ℝ → ℝ := fun v => max (q + log v) 0 with hf
  have hsub : (∫ u in (1-s)..1, f (1-u)) = ∫ v in (0:ℝ)..s, f v := by
    rw [intervalIntegral.integral_comp_sub_left f 1]; norm_num
  change (∫ u in (1-s)..1, f (1-u)) = _
  rw [hsub]
  have he0 : 0 < exp (-q) := exp_pos _
  have hes : exp (-q) ≤ s := by
    have : -q ≤ log s := by rw [one_div, log_inv] at hq; linarith
    calc exp (-q) ≤ exp (log s) := exp_le_exp.mpr this
      _ = s := exp_log hs0
  have hfint : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    have h1 : IntervalIntegrable (fun v => q + log v) volume a b :=
      intervalIntegrable_const.add intervalIntegrable_log'
    have h2 := h1.abs
    have : f = fun v => ((q + log v) + |q + log v|) / 2 := by
      funext v; simp only [hf]; exact max_eq_half _
    rw [this]
    exact (h1.add h2).div_const 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfint 0 (exp (-q))) (hfint (exp (-q)) s)]
  have hA : (∫ v in (0:ℝ)..exp (-q), f v) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
    · simp
    · refine Eventually.of_forall (fun v hv => ?_)
      rw [uIoc_of_le he0.le] at hv
      have hv0 : 0 < v := hv.1
      have : log v ≤ -q := by
        calc log v ≤ log (exp (-q)) := log_le_log hv0 hv.2
          _ = -q := log_exp _
      simp only [hf]; exact max_eq_right (by linarith)
  have hB : (∫ v in exp (-q)..s, f v) = ∫ v in exp (-q)..s, (q + log v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hes] at hv
    have hv0 : 0 < v := he0.trans_le hv.1
    have : -q ≤ log v := by
      calc -q = log (exp (-q)) := (log_exp _).symm
        _ ≤ log v := log_le_log he0 hv.1
    simp only [hf]; exact max_eq_left (by linarith)
  rw [hA, hB, intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_log',
    integral_log, intervalIntegral.integral_const, log_exp, one_div, log_inv]
  simp only [smul_eq_mul]
  ring

/-- With `q = log(1/s) + w` the defining equation `= ε` is `s (w - 1 + e^{-w}) = ε`. -/
theorem exp_defining_equation_w {s w : ℝ} (hs0 : 0 < s) :
    s * ((log (1/s) + w) - (1 + log (1/s))) + exp (-(log (1/s) + w)) = s * (w - 1 + exp (-w)) := by
  rw [neg_add, exp_add, exp_neg (log (1/s)), exp_log (by positivity)]
  field_simp
  ring

/-- `r(y) = log y + O(1)` for `F_0 = Exp(1)`, with an explicit constant, from the parametrisation
`y = log(1/s) + w`, `w - 1 + e^{-w} = ε/s`, `r(y) = y - ε/s` of Lemma rmP:wass:exp. -/
theorem exp_r_log_bound {ε s w : ℝ} (hε : 0 < ε) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hw0 : 0 ≤ w) (hw : w - 1 + exp (-w) = ε / s) :
    |((log (1/s) + w) - ε / s) - log (log (1/s) + w)| ≤ max (1 - log ε) (log (2 + ε)) := by
  set L := log (1/s) with hL
  set z := ε / s with hz
  have hzpos : 0 < z := div_pos hε hs0
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
  have heL : exp L = 1/s := exp_log (by positivity)
  have hzeL : z = ε * exp L := by rw [heL, hz]; ring
  have hexp := exp_pos (-w)
  have hexp1 : exp (-w) ≤ 1 + 0 := by
    simpa using exp_le_one_iff.mpr (by linarith : -w ≤ 0)
  have hzw : z ≤ w := by linarith
  have hwz : w ≤ z + 1 := by linarith
  have hy0 : 0 < L + w := by linarith
  -- upper: log y ≥ log z = log ε + L
  have hlogz : log z = log ε + L := by
    rw [hzeL, log_mul hε.ne' (exp_pos L).ne', log_exp]
  have hup : log z ≤ log (L + w) := log_le_log hzpos (by linarith)
  -- lower: y ≤ (2+ε) e^L
  have hLe : L ≤ exp L := by have := add_one_le_exp L; linarith
  have h1e : 1 ≤ exp L := one_le_exp hL0
  have hyle : L + w ≤ (2 + ε) * exp L := by nlinarith
  have hlow : log (L + w) ≤ log (2 + ε) + L := by
    calc log (L + w) ≤ log ((2 + ε) * exp L) := log_le_log hy0 hyle
      _ = log (2 + ε) + L := by rw [log_mul (by linarith) (exp_pos L).ne', log_exp]
  rw [abs_le]
  constructor
  · have := le_max_right (1 - log ε) (log (2 + ε)); linarith
  · have := le_max_left (1 - log ε) (log (2 + ε)); linarith

/-- The choice of `δ` in the proof of (a). -/
theorem exists_delta {ε a : ℝ} (hε1 : ε < 1) (ha : 0 < a) (ha1 : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ (1 - 2*a*(1-a)) / (1-δ)^2 < 1 - 2*a*(1-a)*ε := by
  set p := 2*a*(1-a) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1/2 := by nlinarith [sq_nonneg (a - 1/2)]
  -- (1-p)/(1-δ)^2 → 1-p < 1-pε as δ → 0
  have hgap : 1 - p < 1 - p*ε := by nlinarith
  have hcont : Tendsto (fun δ : ℝ => (1 - p) / (1-δ)^2) (𝓝[>] 0) (𝓝 ((1-p)/(1-0)^2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    apply ContinuousAt.tendsto
    apply ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
  simp only [sub_zero, one_pow, div_one] at hcont
  have hev := hcont.eventually (gt_mem_nhds hgap)
  have hev2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo 0 (1/2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, h1, h2⟩ := (hev.and hev2).exists
  exact ⟨δ, h2.1, h2.2, h1⟩

/-- **Part (a), CONDITIONAL on inequality (U) of Lemma rmP:wass:UL.** `Ra, Rb, Rh` are the suprema of
`r` over the document's ranges; only the bound `r(y) ≤ log y + C₀` on them is used (as hypotheses
`hRa, hRb, hRh` stated for all large `t`, which follow from `exp_r_log_bound` since the ranges lie in
`[(1-δ)t/c, t/c]` resp. `[t/2, t/min(a,b)]`), together with `r(t) ≥ log t - C₀`. -/
theorem wass_a_of_U {ε a δ C C₀ : ℝ} (hε0 : 0 < ε) (ha : 0 < a) (ha1 : a < 1) (hC0 : 0 ≤ C)
    (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hδc : (1 - 2*a*(1-a)) / (1-δ)^2 < 1 - 2*a*(1-a)*ε)
    (D r η Ra Rb Rh : ℝ → ℝ)
    (hη : Tendsto η atTop (𝓝 0))
    (hRa : ∀ᶠ t in atTop, Ra t ≤ log t + C₀)
    (hRb : ∀ᶠ t in atTop, Rb t ≤ log t + C₀)
    (hRh : ∀ᶠ t in atTop, Rh t ≤ log t + C₀)
    (hr : ∀ᶠ t in atTop, log t - C₀ ≤ r t)
    (hU : ∀ᶠ t in atTop, t^2 * D t ≤ 2*a*(1-a)*ε^2 * log t
        + ε * (a^2 * Ra t + (1-a)^2 * Rb t) / ((1-δ)^2 * (1 - η t))
        - ε * r t + C + C * Rh t / (δ * t)) :
    ∀ᶠ t in atTop, D t < 0 := by
  set b := 1 - a with hb
  set p := 2*a*b with hp
  have hab : a^2 + b^2 = 1 - p := by rw [hp, hb]; ring
  have hp0 : 0 < p := by positivity
  have hd2 : 0 < (1-δ)^2 := by nlinarith
  -- gap κ > 0 with (1-p)/((1-δ)^2 (1-η)) ≤ 1 - pε - κ eventually
  set κ := ((1 - p*ε) - (1-p)/(1-δ)^2) / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hcont : Tendsto (fun t => (1-p) / ((1-δ)^2 * (1 - η t))) atTop
      (𝓝 ((1-p) / ((1-δ)^2 * (1 - 0)))) := by
    apply Tendsto.div tendsto_const_nhds (tendsto_const_nhds.mul (tendsto_const_nhds.sub hη))
    simp only [sub_zero, mul_one]; exact hd2.ne'
  simp only [sub_zero, mul_one] at hcont
  have hev1 : ∀ᶠ t in atTop, (1-p) / ((1-δ)^2 * (1 - η t)) < (1-p)/(1-δ)^2 + κ :=
    hcont.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ t in atTop, η t < 1/2 := hη.eventually (gt_mem_nhds (by norm_num))
  -- log t eventually large
  have hlog : Tendsto log atTop atTop := tendsto_log_atTop
  set M := (ε * (1-p) * |C₀| / ((1-δ)^2 * (1/2)) + ε * |C₀| + |C| + |C| * (1 + |C₀|) / δ + 1)
    / (ε * κ) with hM
  have hev3 : ∀ᶠ t in atTop, M < log t := hlog.eventually (eventually_gt_atTop M)
  have hev4 : ∀ᶠ t in atTop, (1:ℝ) < t := eventually_gt_atTop 1
  -- Rh t / t ≤ 1 + |C₀| eventually: log t ≤ t
  filter_upwards [hRa, hRb, hRh, hr, hU, hev1, hev2, hev3, hev4] with t hA hB hH hrt hUt h1 h2 h3 h4
  have ht0 : 0 < t := by linarith
  have hlt : 0 < log t := log_pos h4
  have heta : 0 < 1 - η t := by linarith
  have hden : 0 < (1-δ)^2 * (1 - η t) := mul_pos hd2 heta
  -- bound the residual term
  have hRsum : a^2 * Ra t + b^2 * Rb t ≤ (1-p) * (log t + C₀) := by
    have := mul_le_mul_of_nonneg_left hA (sq_nonneg a)
    have := mul_le_mul_of_nonneg_left hB (sq_nonneg b)
    nlinarith [hab]
  have hT2 : ε * (a^2 * Ra t + b^2 * Rb t) / ((1-δ)^2 * (1 - η t))
      ≤ ε * (1-p) * log t / ((1-δ)^2 * (1 - η t))
        + ε * (1-p) * |C₀| / ((1-δ)^2 * (1/2)) := by
    have hp1 : 0 ≤ 1 - p := by nlinarith [sq_nonneg a, sq_nonneg b]
    have e1 : ε * (a^2 * Ra t + b^2 * Rb t) ≤ ε * (1-p) * log t + ε * (1-p) * |C₀| := by
      have := mul_le_mul_of_nonneg_left hRsum hε0.le
      nlinarith [le_abs_self C₀, mul_nonneg hε0.le hp1]
    have e2 : ε * (1-p) * |C₀| / ((1-δ)^2 * (1 - η t)) ≤ ε * (1-p) * |C₀| / ((1-δ)^2 * (1/2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hd2.le
    calc ε * (a^2 * Ra t + b^2 * Rb t) / ((1-δ)^2 * (1 - η t))
        ≤ (ε * (1-p) * log t + ε * (1-p) * |C₀|) / ((1-δ)^2 * (1 - η t)) :=
          div_le_div_of_nonneg_right e1 hden.le
      _ = ε * (1-p) * log t / ((1-δ)^2 * (1 - η t))
            + ε * (1-p) * |C₀| / ((1-δ)^2 * (1 - η t)) := by rw [add_div]
      _ ≤ _ := by linarith
  have hfrac : ε * (1-p) * log t / ((1-δ)^2 * (1 - η t))
      = ε * log t * ((1-p) / ((1-δ)^2 * (1 - η t))) := by ring
  have hT2' : ε * log t * ((1-p) / ((1-δ)^2 * (1 - η t)))
      ≤ ε * log t * ((1-p)/(1-δ)^2 + κ) :=
    mul_le_mul_of_nonneg_left h1.le (by positivity)
  -- the Rh term
  have hlogle : log t ≤ t := (log_le_sub_one_of_pos ht0).trans (by linarith)
  have hRh' : C * Rh t / (δ * t) ≤ |C| * (1 + |C₀|) / δ := by
    have hRhle : Rh t ≤ t * (1 + |C₀|) := by
      have e1 : Rh t ≤ t + |C₀| := by linarith [le_abs_self C₀]
      have e2 : |C₀| ≤ t * |C₀| := le_mul_of_one_le_left (abs_nonneg C₀) h4.le
      linarith
    have hCR : C * Rh t ≤ C * (t * (1 + |C₀|)) := mul_le_mul_of_nonneg_left hRhle hC0
    rw [abs_of_nonneg hC0, div_le_div_iff₀ (by positivity) hδ]
    have := mul_le_mul_of_nonneg_right hCR hδ.le
    calc C * Rh t * δ ≤ C * (t * (1 + |C₀|)) * δ := this
      _ = C * (1 + |C₀|) * (δ * t) := by ring
  have hrt' : -(ε * r t) ≤ -(ε * log t) + ε * |C₀| := by
    have e1 := mul_le_mul_of_nonneg_left hrt hε0.le
    have e2 := mul_le_mul_of_nonneg_left (le_abs_self C₀) hε0.le
    linarith
  have hC : C ≤ |C| := le_abs_self C
  -- assemble
  have hmain : t^2 * D t ≤ ε * log t * (p*ε + (1-p)/(1-δ)^2 + κ - 1)
      + (ε * (1-p) * |C₀| / ((1-δ)^2 * (1/2)) + ε * |C₀| + |C| + |C| * (1 + |C₀|) / δ) := by
    have e3 : ε * log t * (p*ε + (1-p)/(1-δ)^2 + κ - 1)
        = p*ε^2*log t + ε*log t*((1-p)/(1-δ)^2 + κ) - ε*log t := by ring
    linarith [hUt, hT2, hfrac, hT2', hRh', hrt', hC, e3]
  have hbr : p*ε + (1-p)/(1-δ)^2 + κ - 1 = -κ := by rw [hκ]; ring
  rw [hbr] at hmain
  have hMl : (ε * (1-p) * |C₀| / ((1-δ)^2 * (1/2)) + ε * |C₀| + |C| + |C| * (1 + |C₀|) / δ + 1)
      < ε * κ * log t := by
    rw [hM, div_lt_iff₀ (by positivity)] at h3; linarith
  have : t^2 * D t < 0 := by linarith
  by_contra hD; push_neg at hD
  have := mul_nonneg (sq_nonneg t) hD
  linarith

/-- Part (b): `a^{2-β} + b^{2-β} < a + b = 1` for `β < 1`. -/
theorem pow_sum_lt_one {a β : ℝ} (ha : 0 < a) (ha1 : a < 1) (hβ : β < 1) :
    a ^ (2 - β) + (1 - a) ^ (2 - β) < 1 := by
  have h1 : a ^ (2 - β) < a ^ (1:ℝ) := rpow_lt_rpow_of_exponent_gt ha ha1 (by linarith)
  have h2 : (1-a) ^ (2 - β) < (1-a) ^ (1:ℝ) :=
    rpow_lt_rpow_of_exponent_gt (by linarith) (by linarith) (by linarith)
  rw [rpow_one] at h1 h2
  linarith

/-- Part (b), Pareto: `2 - α < 1/α` for `α > 1` (because `(α-1)^2 > 0`). -/
theorem pareto_exponent {α : ℝ} (hα : 1 < α) : 2 - α < 1 / α := by
  rw [lt_div_iff₀ (by linarith)]; nlinarith [sq_pos_of_pos (show 0 < α - 1 by linarith)]

/-- Raw Taylor coefficient of `w^n/n!` in
`N(w) = (e^w-1)^3 - 3w^2 e^w (e^w-1) + w^3 e^w (1+e^w)`, read off
`e^{3w} - 3e^{2w} + 3e^w - 1 - 3w^2(e^{2w} - e^w) + w^3(e^w + e^{2w})`. -/
def rawCoeff (n : ℕ) : ℚ :=
  (3:ℚ)^n - 3 * 2^n + 3 - 3 * (n * (n - 1 : ℚ)) * ((2:ℚ)^n / 4 - 1)
    + (n * (n - 1 : ℚ) * (n - 2 : ℚ)) * (1 + (2:ℚ)^n / 8)

/-- The document's closed form for `n ≥ 8`. -/
def closedCoeff (n : ℕ) : ℚ :=
  ((3:ℚ)^n - 3 * 2^n) + 3 + 3 * (n * (n - 1 : ℚ)) + n * (n - 1 : ℚ) * (n - 2 : ℚ)
    + n * (n - 1 : ℚ) * ((2:ℚ)^n / 8) * (n - 8 : ℚ)

theorem stepA_coeff_small :
    rawCoeff 1 = 0 ∧ rawCoeff 2 = 0 ∧ rawCoeff 3 = 0 ∧ rawCoeff 4 = 0 ∧
    rawCoeff 5 = 30 ∧ rawCoeff 6 = 270 ∧ rawCoeff 7 = 1470 ∧ ∀ n, rawCoeff n = closedCoeff n := by
  refine ⟨by norm_num [rawCoeff], by norm_num [rawCoeff], by norm_num [rawCoeff],
    by norm_num [rawCoeff], by norm_num [rawCoeff], by norm_num [rawCoeff], by norm_num [rawCoeff], ?_⟩
  intro n; unfold rawCoeff closedCoeff; ring

lemma three_pow_ge (n : ℕ) (hn : 3 ≤ n) : 3 * (2:ℚ)^n ≤ (3:ℚ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ]
    have : (0:ℚ) ≤ 2^m := by positivity
    nlinarith

theorem stepA_coeff_pos (n : ℕ) (hn : 8 ≤ n) : 0 < rawCoeff n := by
  rw [(stepA_coeff_small).2.2.2.2.2.2.2 n]
  unfold closedCoeff
  have h1 := three_pow_ge n (by omega)
  have hn' : (8:ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (0:ℚ) ≤ n * (n - 1 : ℚ) := by nlinarith
  have h3 : (0:ℚ) ≤ n * (n - 1 : ℚ) * (n - 2 : ℚ) := mul_nonneg h2 (by linarith)
  have h4 : (0:ℚ) ≤ n * (n - 1 : ℚ) * ((2:ℚ)^n / 8) * (n - 8 : ℚ) :=
    mul_nonneg (mul_nonneg h2 (by positivity)) (by linarith)
  linarith

end RMWassParts

#print axioms RMWassParts.exp_defining_integral
#print axioms RMWassParts.exp_defining_equation_w
#print axioms RMWassParts.exp_r_log_bound
#print axioms RMWassParts.exists_delta
#print axioms RMWassParts.wass_a_of_U
#print axioms RMWassParts.pow_sum_lt_one
#print axioms RMWassParts.pareto_exponent
#print axioms RMWassParts.stepA_coeff_small
#print axioms RMWassParts.stepA_coeff_pos
