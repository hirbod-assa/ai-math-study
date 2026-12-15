/-
DecrRatio (mixdecr, 11 Dec 2026): part (i) of Theorem dep:mix:decr (APPROACH/claims/dep.tex),
following Lemmas depP:mix:decr-lem-cn, depP:mix:decr-lem-M and depP:mix:decr-thm-ratio
(APPROACH/proofs/dep.tex, "Non-increasing densities").

(a) Statement proved (`ratio`): let G be a law on [0,inf) with finite mean mu > 0 and a non-increasing
  density, with unbounded support (Gbar(x) > 0 for all x). Assume (E1) (`HypE1`). Then on every
  atomless probability space, b_n > 0 for n >= 1 and Delta_n / b_n -> 1.

(b) Definitions: those of MixWeakA (W, Delta, b, surv, LossLaw), DecrBase (DecrDensity, Unbdd, Q) and
  DecrCoupling (H, I, J, HypE1). No new definition of a document quantity.

(c) Differences from the document's proof (not from the statement):
  * the document fixes c = c_n = inf{c : J(c) >= 0}; here any zero c of J in (0, Gbar(n mu/2)) is used,
    found by the intermediate value theorem (the document's Remark depP:mix:decr-rem-exact says any
    zero may be used; only W_n >= H(c) is needed, not the exact formula W_n = H(c));
  * epsilon = 1 in Lemma lem-cn, and the density bounds (a)-(c) of Lemma thm-ratio are replaced by the
    same bounds derived from the convexity of Q: Q(m) <= m mu / G(mu) (in place of m/f(mu)), and the
    tail bound ∫_{1-c}^1 (Q - x) >= c^2 x / (4 Gbar(x/2)) (in place of Psi(x) >= c^2/(2 f(x)) with
    f(x) <= 2 Gbar(x/2)/x); hence eps_n = 8 n Gbar(n mu/4)/G(mu);
  * the identity (decr-eq-M) is used only as the inequality delta (1 - nc) <= b_n + n ∫_0^m Q, proved
    directly in quantile form.
-/
import DecrCoupling

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace MixDecr
open MixWeak MixEng

variable {G : Measure ℝ} {f : ℝ → ℝ} {n : ℕ}

theorem F_cont (hG : LossLaw G) : Continuous (fun x => ∫ v in (0 : ℝ)..x, Q G v) :=
  intervalIntegral.continuous_primitive (fun a b => Q_ii hG a b) 0

theorem I_eq (hG : LossLaw G) (c : ℝ) :
    I G n c = (∫ v in (0 : ℝ)..1 - c, Q G v) - ∫ v in (0 : ℝ)..((n : ℝ) - 1) * c, Q G v := by
  rw [I, intervalIntegral.integral_interval_sub_left (Q_ii hG _ _) (Q_ii hG _ _)]

theorem I_cont (hG : LossLaw G) : Continuous (I G n) := by
  have : I G n = fun c => (∫ v in (0 : ℝ)..1 - c, Q G v) -
      ∫ v in (0 : ℝ)..((n : ℝ) - 1) * c, Q G v := funext (I_eq hG)
  rw [this]
  exact ((F_cont hG).comp (by fun_prop)).sub ((F_cont hG).comp (by fun_prop))

theorem J_contOn (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) :
    ContinuousOn (J G n) (Ioc 0 (1 / (n : ℝ))) :=
  (I_cont hG).continuousOn.sub ((continuousOn_const.sub continuousOn_id).mul (H_contOn hG hf hn))

theorem split3 (hG : LossLaw G) (m c' : ℝ) :
    mean G = (∫ v in (0 : ℝ)..m, Q G v) + (∫ v in m..c', Q G v) + ∫ v in c'..1, Q G v := by
  rw [← Q_mean hG, intervalIntegral.integral_add_adjacent_intervals (Q_ii hG _ _) (Q_ii hG _ _),
    intervalIntegral.integral_add_adjacent_intervals (Q_ii hG _ _) (Q_ii hG _ _)]

theorem low_nonneg (hG : LossLaw G) {m : ℝ} (hm : 0 ≤ m) : 0 ≤ ∫ v in (0 : ℝ)..m, Q G v :=
  intervalIntegral.integral_nonneg hm (fun u _ => Q_nonneg hG u)

theorem low_le (hG : LossLaw G) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    ∫ v in (0 : ℝ)..m, Q G v ≤ m * Q G m := by
  have h : ∫ v in (0 : ℝ)..m, Q G v ≤ ∫ _ in (0 : ℝ)..m, Q G m :=
    intervalIntegral.integral_mono_on_of_le_Ioo hm.1.le (Q_ii hG _ _) intervalIntegrable_const
      (fun u hu => Q_mono ⟨hu.1, hu.2.trans hm.2⟩ hm hu.2.le)
  simpa [intervalIntegral.integral_const] using h

theorem ii_pos (hG : LossLaw G) (y a b : ℝ) :
    IntervalIntegrable (fun v => max (Q G v - y) 0) volume a b := by
  have h := Q_ii hG a b
  exact ⟨(h.1.sub (integrable_const y)).pos_part, (h.2.sub (integrable_const y)).pos_part⟩

theorem top_le (hG : LossLaw G) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (y : ℝ) :
    ∫ v in 1 - c..1, Q G v ≤ c * y + ∫ v in (0 : ℝ)..1, max (Q G v - y) 0 := by
  have h1 : ∫ v in 1 - c..1, Q G v ≤ ∫ v in 1 - c..1, (y + max (Q G v - y) 0) :=
    intervalIntegral.integral_mono_on (by linarith) (Q_ii hG _ _)
      (intervalIntegrable_const.add (ii_pos hG y _ _)) (fun v _ => by
        have := le_max_left (Q G v - y) 0; linarith)
  rw [intervalIntegral.integral_add intervalIntegrable_const (ii_pos hG y _ _),
    intervalIntegral.integral_const, smul_eq_mul, show 1 - (1 - c) = c by ring] at h1
  have h2 : 0 ≤ ∫ v in (0 : ℝ)..1 - c, max (Q G v - y) 0 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => le_max_right _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_pos hG y 0 (1 - c))
    (ii_pos hG y (1 - c) 1)]
  linarith

theorem b_eq (hG : LossLaw G) (n : ℕ) :
    b G n = n * ∫ v in (0 : ℝ)..1, max (Q G v - n * mean G) 0 := by
  rw [b, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_Q_comp hG (f := fun x : ℝ => max (x - n * mean G) 0)
      ((measurable_id.sub_const _).max measurable_const)]

theorem b_pos (hG : LossLaw G) (hf : DecrDensity G f) (hu : Unbdd G) (hn : 1 ≤ n) : 0 < b G n := by
  have hμ := hG.pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N := (n : ℝ) * mean G
  have hN : 0 < N := by positivity
  have hm := cdf_mem hG hf hu hN
  rw [b_eq hG, ← intervalIntegral.integral_add_adjacent_intervals (ii_pos hG N 0 (cdf G N))
    (ii_pos hG N (cdf G N) 1)]
  have h1 : 0 ≤ ∫ v in (0 : ℝ)..cdf G N, max (Q G v - N) 0 :=
    intervalIntegral.integral_nonneg hm.1.le (fun _ _ => le_max_right _ _)
  have h2 : 0 < ∫ v in cdf G N..1, max (Q G v - N) 0 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (ii_pos hG N _ _) (fun v hv => by
      have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.trans hv.1, hv.2⟩
      have := lt_Q hG hv' hv.1
      exact lt_max_of_lt_left (by linarith)) hm.2
  have : (0 : ℝ) < n := by linarith
  positivity

/-- tail bound from the convexity of `Q`: `∫_{1-c}^1 (Q - x) ≥ c² x / (4 Ḡ(x/2))`, `x = Q(1-c)` -/
theorem tail_lower (hG : LossLaw G) (hf : DecrDensity G f) (hu : Unbdd G) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hx : 0 < Q G (1 - c)) :
    c ^ 2 * Q G (1 - c) / (4 * surv G (Q G (1 - c) / 2)) ≤
      ∫ v in 1 - c..1, (Q G v - Q G (1 - c)) := by
  set x := Q G (1 - c)
  have ht : 1 - c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hx2 : 0 < x / 2 := by positivity
  set u := cdf G (x / 2)
  have hum := cdf_mem hG hf hu hx2
  have hQu : Q G u = x / 2 := Q_cdf hG hf hu hx2
  have hcx : cdf G x = 1 - c := cdf_Q hG hf ht
  have hu1 : u < 1 - c := by rw [← hcx]; exact cdf_strict hG hf hu hx2.le (by linarith)
  have hsurv : surv G (x / 2) = 1 - u := surv_eq hG _
  set s := (x / 2) / (1 - u)
  have hs0 : 0 < 1 - u := by linarith [hum.2]
  have hslope : ∀ v ∈ Ioo (1 - c) 1, s * (v - (1 - c)) ≤ Q G v - x := by
    intro v hv
    have h := (Q_convex hG hf).slope_mono_adjacent (x := u) (y := 1 - c) (z := v)
      ⟨hum.1.le, hum.2⟩ ⟨by linarith [hv.1, ht.1], hv.2⟩ hu1 hv.1
    rw [hQu] at h
    have h' : s ≤ (x - x / 2) / (1 - c - u) := by
      have : x - x / 2 = x / 2 := by ring
      rw [this]
      exact div_le_div_of_nonneg_left hx2.le (by linarith) (by linarith [hc.1])
    have h'' := h'.trans h
    rw [le_div_iff₀ (by linarith [hv.1])] at h''
    linarith
  have hint := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith [hc.1] : 1 - c ≤ 1)
    ((by fun_prop : Continuous fun v => s * (v - (1 - c))).intervalIntegrable _ _)
    ((Q_ii hG _ _).sub intervalIntegrable_const) hslope
  have e : ∫ v in 1 - c..1, s * (v - (1 - c)) = s * (c ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun v => v) (1 - c), integral_id]
    ring
  rw [e] at hint
  rw [hsurv]
  calc c ^ 2 * x / (4 * (1 - u)) = s * (c ^ 2 / 2) := by
        simp only [s]; field_simp; ring
    _ ≤ _ := hint

/-- `nμ - H(c) = n ∫_0^m Q + n ∫_{1-c}^1 Q - n c H(c)` when `J(c) = 0` -/
theorem delta_eq (hG : LossLaw G) (hn : 2 ≤ n) {c : ℝ} (hJ : J G n c = 0) :
    n * mean G - H G n c = n * (∫ v in (0 : ℝ)..((n : ℝ) - 1) * c, Q G v) +
      n * (∫ v in 1 - c..1, Q G v) - n * c * H G n c := by
  obtain ⟨_, h0, _⟩ := n_facts hn
  have hJ' : I G n c = (1 / n - c) * H G n c := by unfold J at hJ; linarith
  have hs := split3 hG (((n : ℝ) - 1) * c) (1 - c)
  rw [show (∫ v in ((n : ℝ) - 1) * c..1 - c, Q G v) = I G n c from rfl, hJ'] at hs
  rw [hs]; field_simp; ring

/-- the per-`n` inequality behind Lemma depP:mix:decr-thm-ratio:
`δ (1 - nc - ε/(1-ε)) ≤ b_n` with `δ = nμ - H(c)` and `ε = 8 n Ḡ(nμ/4)/G(μ)` -/
theorem ratio_step (hG : LossLaw G) (hf : DecrDensity G f) (hu : Unbdd G) (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo 0 (1 / (n : ℝ))) (hJ : J G n c = 0)
    (hA : ((n : ℝ) - 1) * c ≤ cdf G (mean G))
    (hB : (n : ℝ) * mean G / 2 ≤ Q G (1 - c))
    (hC : 8 * n * surv G (n * mean G / 4) / cdf G (mean G) < 1) :
    (n * mean G - H G n c) *
      (1 - n * c - (8 * n * surv G (n * mean G / 4) / cdf G (mean G)) /
        (1 - 8 * n * surv G (n * mean G / 4) / cdf G (mean G))) ≤ b G n := by
  obtain ⟨h1, h0, _⟩ := n_facts hn
  have hμ := hG.pos
  set μ := mean G
  set m := ((n : ℝ) - 1) * c
  set x := Q G (1 - c)
  set t := Q G m
  set ε := 8 * n * surv G (n * μ / 4) / cdf G μ
  set δ := n * μ - H G n c
  have hc1 : c < 1 := hc.2.trans_le (by
    rw [div_le_one h0]; exact_mod_cast (show 1 ≤ n by omega))
  have hm := mem_m hn ⟨hc.1, hc.2.le⟩
  have hμc := cdf_mem hG hf hu hμ
  have hQμ : Q G (cdf G μ) = μ := Q_cdf hG hf hu hμ
  have hx0 : 0 < x := by have : 0 < (n : ℝ) * μ / 2 := by positivity
                         linarith
  -- the identity
  have hδ := delta_eq hG hn hJ
  have hH : H G n c = ((n : ℝ) - 1) * t + x := rfl
  -- upper half: δ (1 - n c) ≤ b_n + n m t
  have htop := top_le hG hc.1.le hc1.le (n * μ)
  rw [b_eq hG] at *
  set bb := ∫ v in (0 : ℝ)..1, max (Q G v - n * μ) 0
  have hlow := low_le hG hm
  have hlow0 := low_nonneg hG hm.1.le
  have hup : δ * (1 - n * c) ≤ n * bb + n * (m * t) := by
    have a1 : n * (∫ v in 1 - c..1, Q G v) ≤ n * (c * (n * μ)) + n * bb := by
      have := mul_le_mul_of_nonneg_left htop h0.le; linarith
    have a2 : n * (∫ v in (0 : ℝ)..m, Q G v) ≤ n * (m * t) := mul_le_mul_of_nonneg_left hlow h0.le
    have e : δ * (1 - n * c) = δ - (n * c * (n * μ) - n * c * H G n c) := by simp only [δ]; ring
    have e' : n * (c * (n * μ)) = n * c * (n * μ) := by ring
    rw [e]; linarith
  -- lower half: δ ≥ n Ψ' - n m t
  set Ψ' := ∫ v in 1 - c..1, (Q G v - x)
  have hΨe : ∫ v in 1 - c..1, Q G v = c * x + Ψ' := by
    simp only [Ψ']
    rw [intervalIntegral.integral_sub (Q_ii hG _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlowδ : n * Ψ' - n * (m * t) ≤ δ := by
    have e2 : n * c * H G n c = n * c * x + n * (m * t) := by rw [hH]; simp only [m]; ring
    have e3 : n * (∫ v in 1 - c..1, Q G v) = n * c * x + n * Ψ' := by rw [hΨe]; ring
    have := mul_nonneg h0.le hlow0
    linarith
  -- the tail bound
  have hΨ := tail_lower hG hf hu ⟨hc.1, hc1⟩ hx0
  -- t ≤ m μ / G(μ)
  have ht : t ≤ m / cdf G μ * μ := by
    have := Q_le_lin hG hf hm.1.le hA hμc.2 hμc.1; rwa [hQμ] at this
  have hm_le : m ≤ n * c := by simp only [m]; nlinarith [hc.1]
  -- Ḡ(x/2) ≤ Ḡ(nμ/4)
  have hsv : surv G (x / 2) ≤ surv G (n * μ / 4) := surv_antitone hG (by linarith)
  have hsx : 0 < surv G (x / 2) := hu _
  have hε0 : 0 ≤ ε := by have := surv_nonneg (G := G) (n * μ / 4); have := hμc.1; positivity
  -- n m t ≤ ε n Ψ'
  have hmt : n * (m * t) ≤ ε * (n * Ψ') := by
    have a1 : n * (m * t) ≤ n * (m * (m / cdf G μ * μ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hm.1.le) h0.le
    have a2 : n * (m * (m / cdf G μ * μ)) ≤ n * ((n * c) * ((n * c) / cdf G μ * μ)) := by
      apply mul_le_mul_of_nonneg_left _ h0.le
      apply mul_le_mul hm_le _ (mul_nonneg (div_nonneg hm.1.le hμc.1.le) hμ.le)
        (mul_nonneg h0.le hc.1.le)
      apply mul_le_mul_of_nonneg_right _ hμ.le
      exact div_le_div_of_nonneg_right hm_le hμc.1.le
    have a3 : ε * (n * (c ^ 2 * x / (4 * surv G (x / 2)))) ≤ ε * (n * Ψ') :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΨ h0.le) hε0
    set r := surv G (n * μ / 4) / surv G (x / 2)
    have hr : 1 ≤ r := by simp only [r]; rw [le_div_iff₀ hsx]; linarith
    have L : (n : ℝ) * ((n * c) * ((n * c) / cdf G μ * μ)) = (n ^ 3 * c ^ 2 * μ) / cdf G μ := by
      field_simp
    have R : ε * (n * (c ^ 2 * x / (4 * surv G (x / 2)))) =
        (2 * n ^ 2 * c ^ 2 * x * r) / cdf G μ := by
      simp only [ε, r]; field_simp; ring
    have a4 : n * ((n * c) * ((n * c) / cdf G μ * μ)) ≤
        ε * (n * (c ^ 2 * x / (4 * surv G (x / 2)))) := by
      rw [L, R]
      apply div_le_div_of_nonneg_right _ hμc.1.le
      have hx' : (n : ℝ) * μ ≤ 2 * x := by linarith
      have hpos : 0 ≤ 2 * (n : ℝ) ^ 2 * c ^ 2 * x := by positivity
      have h5 := mul_le_mul_of_nonneg_left hr hpos
      have h6 : (n : ℝ) ^ 3 * c ^ 2 * μ ≤ 2 * n ^ 2 * c ^ 2 * x := by
        have : (0 : ℝ) ≤ n ^ 2 * c ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hx' this]
      linarith
    linarith
  have hε1 : 0 < 1 - ε := by linarith
  have hP : n * Ψ' * (1 - ε) ≤ δ := by nlinarith
  have hmt2 : n * (m * t) ≤ ε * δ / (1 - ε) := by
    rw [le_div_iff₀ hε1]
    calc n * (m * t) * (1 - ε) ≤ ε * (n * Ψ') * (1 - ε) := mul_le_mul_of_nonneg_right hmt hε1.le
      _ = ε * (n * Ψ' * (1 - ε)) := by ring
      _ ≤ ε * δ := mul_le_mul_of_nonneg_left hP hε0
  have e4 : δ * (1 - n * c - ε / (1 - ε)) = δ * (1 - n * c) - ε * δ / (1 - ε) := by ring
  rw [e4]; linarith

/-! ### Asymptotics -/

/-- `y Ḡ(y) → 0` (finite mean) -/
theorem tendsto_mul_surv (hG : LossLaw G) : Tendsto (fun y => y * surv G y) atTop (𝓝 0) := by
  have := hG.prob
  have hcdf : Tendsto (fun y => cdf G y) atTop (𝓝 1) := tendsto_cdf_atTop G
  have hlim : Tendsto (fun y => (∫ v in (0 : ℝ)..1, Q G v) - ∫ v in (0 : ℝ)..cdf G y, Q G v)
      atTop (𝓝 0) := by
    have h := ((F_cont hG).tendsto 1).comp hcdf
    have h2 := (tendsto_const_nhds (x := ∫ v in (0 : ℝ)..1, Q G v)).sub h
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with y hy
    exact mul_nonneg hy (surv_nonneg y)
  · filter_upwards [eventually_ge_atTop 0] with y hy
    rw [intervalIntegral.integral_interval_sub_left (Q_ii hG _ _) (Q_ii hG _ _), surv_eq hG]
    have h1 : cdf G y ≤ 1 := cdf_le_one _ _
    have h := intervalIntegral.integral_mono_on_of_le_Ioo h1 intervalIntegrable_const
      (Q_ii hG _ _) (fun v hv => (lt_Q hG ⟨(cdf_nonneg _ _).trans_lt hv.1, hv.2⟩ hv.1).le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith

theorem tendsto_n_surv (hG : LossLaw G) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => (n : ℝ) * surv G (n * mean G / k)) atTop (𝓝 0) := by
  have hμ := hG.pos
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * mean G / k) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hμ).atTop_div_const hk
  have h2 := ((tendsto_mul_surv hG).comp h1).const_mul (k / mean G)
  rw [mul_zero] at h2
  refine h2.congr (fun n => ?_)
  simp only [Function.comp]
  field_simp

theorem tendsto_surv_zero (hG : LossLaw G) : Tendsto (surv G) atTop (𝓝 0) := by
  have := hG.prob
  have h : surv G = fun x => 1 - cdf G x := funext (surv_eq hG)
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop G)

theorem tendsto_top_int (hG : LossLaw G) :
    Tendsto (fun c => ∫ v in 1 - c..1, Q G v) (𝓝 0) (𝓝 0) := by
  have h : (fun c => ∫ v in 1 - c..1, Q G v) =
      fun c => (∫ v in (0 : ℝ)..1, Q G v) - ∫ v in (0 : ℝ)..1 - c, Q G v :=
    funext fun c => (intervalIntegral.integral_interval_sub_left (Q_ii hG _ _) (Q_ii hG _ _)).symm
  rw [h]
  have h1 : Tendsto (fun c : ℝ => ∫ v in (0 : ℝ)..1 - c, Q G v) (𝓝 0)
      (𝓝 (∫ v in (0 : ℝ)..1 - 0, Q G v)) :=
    ((F_cont hG).comp (continuous_const.sub continuous_id : Continuous fun c : ℝ => 1 - c)).tendsto 0
  have h2 := (tendsto_const_nhds (x := ∫ v in (0 : ℝ)..1, Q G v)).sub h1
  simpa using h2

/-- the lower bound for `J` at `c* = Ḡ(nμ/2)` (Lemma lem-cn, with `ε = 1`) -/
theorem J_star_lower (hG : LossLaw G) (hf : DecrDensity G f) (hu : Unbdd G) (hn : 2 ≤ n)
    (hc0 : n * surv G (n * mean G / 2) < 1)
    (hA : n * surv G (n * mean G / 2) ≤ cdf G (mean G)) :
    mean G / 2 - n * surv G (n * mean G / 2) * mean G / cdf G (mean G) -
      n * surv G (n * mean G / 2) * (n * surv G (n * mean G / 2) * mean G / cdf G (mean G)) -
      ∫ v in 1 - surv G (n * mean G / 2)..1, Q G v ≤ J G n (surv G (n * mean G / 2)) := by
  obtain ⟨h1, h0, _⟩ := n_facts hn
  have hμ := hG.pos
  set μ := mean G
  set y := (n : ℝ) * μ / 2
  have hy : 0 < y := by positivity
  set c := surv G y
  set a := (n : ℝ) * c
  have hcpos : 0 < c := hu y
  have hc : c ∈ Ioc 0 (1 / (n : ℝ)) := ⟨hcpos, by rw [le_div_iff₀ h0]; linarith⟩
  have hm := mem_m hn hc
  have ht1 := mem_top hn hc
  have h1c : 1 - c = cdf G y := by simp only [c]; rw [surv_eq hG]; ring
  have hx : Q G (1 - c) = y := by rw [h1c]; exact Q_cdf hG hf hu hy
  have hμc := cdf_mem hG hf hu hμ
  have hQμ : Q G (cdf G μ) = μ := Q_cdf hG hf hu hμ
  set m := ((n : ℝ) - 1) * c
  set t := Q G m
  have hma : m ≤ a := by simp only [m, a]; nlinarith
  have ht : t ≤ m / cdf G μ * μ := by
    have := Q_le_lin hG hf hm.1.le (hma.trans hA) hμc.2 hμc.1; rwa [hQμ] at this
  have ht' : t ≤ a * μ / cdf G μ := by
    refine ht.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hma hμ.le) hμc.1.le
  have ht0 : 0 ≤ t := Q_nonneg hG m
  have hlow := low_le hG hm
  have hlow' : ∫ v in (0 : ℝ)..m, Q G v ≤ a * (a * μ / cdf G μ) :=
    hlow.trans (mul_le_mul hma ht' ht0 (by positivity))
  have hs := split3 hG m (1 - c)
  have hH : H G n c = ((n : ℝ) - 1) * t + y := by rw [H, hx]
  have hHb : (1 / (n : ℝ) - c) * H G n c ≤ t + μ / 2 := by
    have hH0 : 0 ≤ H G n c := by rw [hH]; nlinarith
    have : (1 / (n : ℝ) - c) * H G n c ≤ 1 / n * H G n c :=
      mul_le_mul_of_nonneg_right (by linarith) hH0
    have e : 1 / (n : ℝ) * H G n c = (1 - 1 / n) * t + μ / 2 := by
      rw [hH]; simp only [y]; field_simp
    have : (1 - 1 / (n : ℝ)) * t ≤ t := by
      have : (0 : ℝ) < 1 / n := by positivity
      nlinarith
    linarith
  have hJ : J G n c = I G n c - (1 / n - c) * H G n c := rfl
  have hI : I G n c = ∫ v in m..1 - c, Q G v := rfl
  linarith

/-- a zero of `J` in `(0, Ḡ(nμ/2))` (intermediate value theorem) -/
theorem exists_zero (hG : LossLaw G) (hf : DecrDensity G f) (hu : Unbdd G) (hn : 2 ≤ n)
    (hc0 : n * surv G (n * mean G / 2) < 1) (hJ : 0 < J G n (surv G (n * mean G / 2))) :
    ∃ c ∈ Ioo 0 (surv G (n * mean G / 2)), J G n c = 0 := by
  obtain ⟨h1, h0, _⟩ := n_facts hn
  have hμ := hG.pos
  set μ := mean G
  set y := (n : ℝ) * μ / 2
  have hy : 0 < y := by positivity
  set cs := surv G y
  have hcs : 0 < cs := hu y
  have hcs1 : cs < 1 / n := by rw [lt_div_iff₀ h0]; linarith
  have hxs : Q G (1 - cs) = y := by
    have : 1 - cs = cdf G y := by simp only [cs]; rw [surv_eq hG]; ring
    rw [this]; exact Q_cdf hG hf hu hy
  set z := 2 * n * μ
  have hz := hu z
  set cl := min (1 / (2 * (n : ℝ))) (surv G z / 2)
  have hcl0 : 0 < cl := lt_min (by positivity) (by positivity)
  have hcl1 : cl ≤ 1 / (2 * (n : ℝ)) := min_le_left _ _
  have hcl2 : cl < surv G z := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcl_n : cl ≤ 1 / (n : ℝ) := hcl1.trans (by
    apply one_div_le_one_div_of_le h0; linarith)
  have hclI : cl ∈ Ioc 0 (1 / (n : ℝ)) := ⟨hcl0, hcl_n⟩
  have ht := mem_top hn hclI
  have hQz : z < Q G (1 - cl) := lt_Q hG ht (by rw [surv_eq hG] at hcl2; linarith)
  have hJl : J G n cl < 0 := by
    have hm := mem_m hn hclI
    have hs := split3 hG (((n : ℝ) - 1) * cl) (1 - cl)
    have hl0 := low_nonneg hG hm.1.le
    have ht0 : 0 ≤ ∫ v in 1 - cl..1, Q G v :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => Q_nonneg hG u)
    have hH : Q G (1 - cl) ≤ H G n cl := by
      unfold H; have := Q_nonneg hG (((n : ℝ) - 1) * cl); nlinarith
    have hd : 1 / (2 * (n : ℝ)) ≤ 1 / n - cl := by
      have : 1 / (n : ℝ) = 2 * (1 / (2 * n)) := by field_simp
      linarith
    have h2 : 1 / (2 * (n : ℝ)) * H G n cl ≤ (1 / n - cl) * H G n cl :=
      mul_le_mul_of_nonneg_right hd (by linarith [Q_nonneg hG (1 - cl)])
    have h3 : μ < 1 / (2 * (n : ℝ)) * H G n cl := by
      rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)]
      simp only [z] at hQz; linarith
    have hI : I G n cl = ∫ v in ((n : ℝ) - 1) * cl..1 - cl, Q G v := rfl
    unfold J; linarith
  have hlt : cl < cs := by
    by_contra h
    push Not at h
    have : Q G (1 - cl) ≤ Q G (1 - cs) :=
      Q_mono ht (mem_top hn ⟨hcs, hcs1.le⟩) (by linarith)
    rw [hxs] at this
    simp only [z, y] at hQz this
    nlinarith
  have hcont : ContinuousOn (J G n) (Icc cl cs) :=
    (J_contOn hG hf hn).mono (fun x hx => ⟨hcl0.trans_le hx.1, hx.2.trans hcs1.le⟩)
  obtain ⟨c, hc, hc0'⟩ := intermediate_value_Ioo hlt.le hcont ⟨hJl, hJ⟩
  exact ⟨c, ⟨hcl0.trans hc.1, hc.2⟩, hc0'⟩

/-- **Part (i)** (Lemma depP:mix:decr-thm-ratio), assuming (E1): under unbounded support,
`b_n > 0` for `n ≥ 1` and `Δ_n / b_n → 1`. -/
theorem ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hG : LossLaw G) (hf : DecrDensity G f) (hu : Unbdd G)
    (hE1 : HypE1) : Tendsto (fun n : ℕ => Delta P G n / b G n) atTop (𝓝 1) := by
  have hμ := hG.pos
  set μ := mean G
  have hμc := cdf_mem hG hf hu hμ
  set κ := cdf G μ
  set A : ℕ → ℝ := fun n => n * surv G (n * μ / 2)
  set E : ℕ → ℝ := fun n => 8 * (n * surv G (n * μ / 4)) / κ
  set T : ℕ → ℝ := fun n => ∫ v in 1 - surv G (n * μ / 2)..1, Q G v
  have hA0 : Tendsto A atTop (𝓝 0) := tendsto_n_surv hG (by norm_num)
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have := ((tendsto_n_surv hG (k := 4) (by norm_num)).const_mul 8).div_const κ
    simpa using this
  have hcs0 : Tendsto (fun n : ℕ => surv G (n * μ / 2)) atTop (𝓝 0) :=
    (tendsto_surv_zero hG).comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hμ).atTop_div_const (by norm_num))
  have hT0 : Tendsto T atTop (𝓝 0) := (tendsto_top_int hG).comp hcs0
  have hL : Tendsto (fun n => μ / 2 - A n * μ / κ - A n * (A n * μ / κ) - T n) atTop
      (𝓝 (μ / 2 - 0 * μ / κ - 0 * (0 * μ / κ) - 0)) :=
    ((((tendsto_const_nhds.sub ((hA0.mul_const μ).div_const κ))).sub
      (hA0.mul ((hA0.mul_const μ).div_const κ))).sub hT0)
  simp only [zero_mul, zero_div, sub_zero, mul_zero] at hL
  have hD : Tendsto (fun n => 1 - A n - 2 * E n) atTop (𝓝 (1 - 0 - 2 * 0)) :=
    (tendsto_const_nhds.sub hA0).sub (hE0.const_mul 2)
  simp only [mul_zero, sub_zero] at hD
  have hU : Tendsto (fun n => 1 / (1 - A n - 2 * E n)) atTop (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div hD one_ne_zero
  rw [div_one] at hU
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ Delta P G n / b G n ∧
      Delta P G n / b G n ≤ 1 / (1 - A n - 2 * E n) := by
    filter_upwards [eventually_ge_atTop 2, hA0.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 2) κ
      from lt_min (by norm_num) hμc.1)), hE0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
      hL.eventually (lt_mem_nhds (show (0 : ℝ) < μ / 2 by positivity))] with n hn hAn hEn hLn
    have hA2 : A n < 1 / 2 := lt_of_lt_of_le hAn (min_le_left _ _)
    have hA1 : A n < 1 := by linarith
    have hAk : A n ≤ κ := (lt_of_lt_of_le hAn (min_le_right _ _)).le
    obtain ⟨h1, h0, _⟩ := n_facts hn
    have hb := b_pos hG hf hu (show 1 ≤ n by omega)
    have hbD := b_le_Delta ha hG n
    have hJs := J_star_lower hG hf hu hn hA1 hAk
    obtain ⟨c, hc, hJ⟩ := exists_zero hG hf hu hn hA1 (by simp only [A, T] at hLn; linarith)
    have hcs1 : surv G (n * μ / 2) < 1 / n := by rw [lt_div_iff₀ h0]; simp only [A] at hA1; linarith
    have hcn : c ∈ Ioo 0 (1 / (n : ℝ)) := ⟨hc.1, hc.2.trans hcs1⟩
    have hW := W_ge_H ha hG hf hE1 hn hcn hJ
    have hΔ : Delta P G n ≤ n * μ - H G n c := by unfold Delta; linarith
    have hnc : (n : ℝ) * c ≤ A n := mul_le_mul_of_nonneg_left hc.2.le h0.le
    have hmA : ((n : ℝ) - 1) * c ≤ κ := by nlinarith [hc.1]
    have hB : (n : ℝ) * μ / 2 ≤ Q G (1 - c) := by
      have hy : 0 < (n : ℝ) * μ / 2 := by positivity
      have e : 1 - surv G (n * μ / 2) = cdf G (n * μ / 2) := by rw [surv_eq hG]; ring
      have := Q_mono (G := G) (mem_top hn ⟨hu _, hcs1.le⟩) (mem_top hn ⟨hcn.1, hcn.2.le⟩)
        (show 1 - surv G (n * μ / 2) ≤ 1 - c by linarith [hc.2])
      rwa [e, Q_cdf hG hf hu hy] at this
    have hEe : 8 * n * surv G (n * μ / 4) / κ = E n := by simp only [E]; ring
    have hstep := ratio_step hG hf hu hn hcn hJ hmA hB (by rw [hEe]; linarith)
    rw [hEe] at hstep
    have hE0' : 0 ≤ E n := by
      simp only [E]; have := surv_nonneg (G := G) (n * μ / 4); have := hμc.1; positivity
    have hd : 1 - A n - 2 * E n ≤ 1 - n * c - E n / (1 - E n) := by
      have : E n / (1 - E n) ≤ 2 * E n := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hdpos : 0 < 1 - A n - 2 * E n := by linarith
    have hδ0 : 0 ≤ n * μ - H G n c := by linarith
    have hfin : Delta P G n ≤ b G n / (1 - A n - 2 * E n) := by
      rw [le_div_iff₀ hdpos]
      calc Delta P G n * (1 - A n - 2 * E n) ≤ (n * μ - H G n c) * (1 - A n - 2 * E n) :=
            mul_le_mul_of_nonneg_right hΔ hdpos.le
        _ ≤ (n * μ - H G n c) * (1 - n * c - E n / (1 - E n)) :=
            mul_le_mul_of_nonneg_left hd hδ0
        _ ≤ b G n := hstep
    refine ⟨by rw [le_div_iff₀ hb]; linarith, ?_⟩
    rw [div_le_iff₀ hb]
    calc Delta P G n ≤ b G n / (1 - A n - 2 * E n) := hfin
      _ = 1 / (1 - A n - 2 * E n) * b G n := by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (hev.mono fun n h => h.1) (hev.mono fun n h => h.2)

end MixDecr

#print axioms MixDecr.ratio_step
#print axioms MixDecr.ratio
