import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Real Filter Topology Set

namespace DepAsym

/-- h(a) = -a log a - (1-a) log (1-a) is positive for a in (0,1). -/
lemma h_pos (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    0 < -a * log a - (1 - a) * log (1 - a) := by
  have hb : 0 < 1 - a := by linarith
  have h1 : log a < 0 := Real.log_neg ha ha1
  have h2 : log (1 - a) < 0 := Real.log_neg hb (by linarith)
  nlinarith [mul_pos ha (neg_pos.mpr h1), mul_pos hb (neg_pos.mpr h2)]

/-- (exp(c y) - 1)/y -> c as y -> 0 (y not 0). -/
lemma tendsto_expslope (c : ℝ) :
    Tendsto (fun y : ℝ => (exp (c * y) - 1) / y) (𝓝[≠] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun y : ℝ => exp (c * y)) c 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul c).exp
    simpa using this
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hd
  refine h.congr (fun y => ?_)
  simp only [smul_eq_mul, zero_add, mul_zero, exp_zero, div_eq_inv_mul]

/-- G2(y) = (1 - exp(-y))/y -> 1 as y -> 0 (y not 0). -/
lemma tendsto_G2 :
    Tendsto (fun y : ℝ => (1 - exp (-y)) / y) (𝓝[≠] 0) (𝓝 1) := by
  have h := (tendsto_expslope (-1)).neg
  rw [neg_neg] at h
  refine h.congr (fun y => ?_)
  rw [neg_one_mul]
  ring

/-- delta(eps)/eps -> h(a), where delta(eps) = 1 - a^(1+eps) - (1-a)^(1+eps). -/
lemma tendsto_delta_div (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun ε : ℝ => (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε)) / ε) (𝓝[≠] 0)
      (𝓝 (-a * log a - (1 - a) * log (1 - a))) := by
  have hb : 0 < 1 - a := by linarith
  have key : ∀ ε : ℝ, (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε)) / ε
      = -a * ((exp (log a * ε) - 1) / ε) - (1 - a) * ((exp (log (1 - a) * ε) - 1) / ε) := by
    intro ε
    have e1 : a ^ (1 + ε) = a * exp (log a * ε) := by
      rw [Real.rpow_add ha, Real.rpow_one, Real.rpow_def_of_pos ha]
    have e2 : (1 - a) ^ (1 + ε) = (1 - a) * exp (log (1 - a) * ε) := by
      rw [Real.rpow_add hb, Real.rpow_one, Real.rpow_def_of_pos hb]
    rw [e1, e2]
    ring
  have hA := (tendsto_expslope (log a)).const_mul (-a)
  have hB := (tendsto_expslope (log (1 - a))).const_mul (1 - a)
  have hsum := hA.sub hB
  exact hsum.congr (fun ε => (key ε).symm)

/-- m(eps) = (1+eps)^2 a (1-a)^(1+eps) + (1+eps) a^(1+eps) (1-a) -> 2 a (1-a) as eps -> 0+. -/
lemma tendsto_m (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun ε : ℝ => (1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
      (𝓝[>] 0) (𝓝 (2 * a * (1 - a))) := by
  have hb : 0 < 1 - a := by linarith
  have hc1 : Continuous fun ε : ℝ => (1 - a) ^ (1 + ε) :=
    Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl hb.ne')
  have hc2 : Continuous fun ε : ℝ => a ^ (1 + ε) :=
    Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl ha.ne')
  have hcont : Continuous fun ε : ℝ =>
      (1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a) := by
    fun_prop
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  convert hcont.tendsto 0 using 2
  simp only [add_zero, one_pow, Real.rpow_one, one_mul]
  ring

/-- -log eps -> +infinity as eps -> 0+. -/
lemma tendsto_negLog : Tendsto (fun ε : ℝ => -log ε) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- log(l)/l -> 0 where l = -log eps. -/
lemma tendsto_loglog_div :
    Tendsto (fun ε : ℝ => log (-log ε) / (-log ε)) (𝓝[>] 0) (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_negLog).tendsto_div_nhds_zero

/-- eps * log eps -> 0. -/
lemma tendsto_eps_logeps : Tendsto (fun ε : ℝ => ε * log ε) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x * log x) (𝓝 0) (𝓝 (0 * log 0)) :=
    Real.continuous_mul_log.tendsto 0
  have h' := h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ)))
  simpa using h'

/-- eps * log(-log eps) -> 0. -/
lemma tendsto_eps_loglog :
    Tendsto (fun ε : ℝ => ε * log (-log ε)) (𝓝[>] 0) (𝓝 0) := by
  have hup : Tendsto (fun ε : ℝ => -(ε * log ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_eps_logeps.neg
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < exp (-1) :=
    eventually_of_mem (Ioo_mem_nhdsGT (exp_pos (-1))) (fun ε hε => ⟨hε.1, hε.2⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hev] with ε hε
    have hl1 : log ε < -1 := by
      have := Real.log_lt_log hε.1 hε.2
      rwa [Real.log_exp] at this
    have hnn : 0 ≤ log (-log ε) := Real.log_nonneg (by linarith)
    exact mul_nonneg hε.1.le hnn
  · filter_upwards [hev] with ε hε
    have hl1 : log ε < -1 := by
      have := Real.log_lt_log hε.1 hε.2
      rwa [Real.log_exp] at this
    have hle : log (-log ε) ≤ -log ε - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hmul : ε * log (-log ε) ≤ ε * (-log ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.1.le
    linarith

/-- The crossing scale s(eps) = rho c eps / (-log eps). -/
noncomputable def sF (ρ c ε : ℝ) : ℝ := ρ * c * ε / (-log ε)

/-- The limit-relevant part of the expansion of (R(s)-1)/eps. -/
noncomputable def Qf (a ρ c ε : ℝ) : ℝ :=
  -((1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε)) / ε)
    + ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
      * (ρ * c * ((-log (sF ρ c ε)) / (-log ε)))
      * ((1 - exp (-(ε * (-log (sF ρ c ε))))) / (ε * (-log (sF ρ c ε))))

/-- Algebra: (s (1 - s^eps)/eps)/eps = (s/eps) (-log s) G2(eps (-log s)). -/
lemma key_identity (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (hs1 : s < 1) :
    (s * (1 - s ^ ε) / ε) / ε
      = (s / ε) * (-log s) * ((1 - exp (-(ε * (-log s)))) / (ε * (-log s))) := by
  have hx : 0 < -log s := by linarith [Real.log_neg hs hs1]
  have hpow : s ^ ε = exp (-(ε * (-log s))) := by
    rw [Real.rpow_def_of_pos hs]
    congr 1
    ring
  rw [hpow]
  have hx0 : -log s ≠ 0 := hx.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  generalize -log s = x at hx0 ⊢
  field_simp

lemma sF_eq (ρ c ε : ℝ) (hε : 0 < ε) (hl : -log ε ≠ 0) :
    sF ρ c ε / ε = ρ * c / (-log ε) := by
  unfold sF
  field_simp

/-- Main limit: under the expansion of R(s) - 1, (R(s)-1)/eps -> (rho - 1) H. -/
lemma core_limit (a H ρ c : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hH : H = -a * log a - (1 - a) * log (1 - a)) (hc : c = H / (2 * a * (1 - a)))
    (hρ : 0 < ρ) (Rf : ℝ → ℝ → ℝ)
    (hexp : ∃ C : ℝ, ∀ ε s : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < s → s ≤ 1 / 2 →
      |Rf ε s - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
        - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (s * (1 - s ^ ε) / ε)| ≤ C * s) :
    Tendsto (fun ε : ℝ => (Rf ε (sF ρ c ε) - 1) / ε) (𝓝[>] 0) (𝓝 ((ρ - 1) * H)) := by
  obtain ⟨C, hC⟩ := hexp
  have hb : 0 < 1 - a := by linarith
  have hH0 : 0 < H := hH ▸ h_pos a ha ha1
  have h2ab : 0 < 2 * a * (1 - a) := mul_pos (mul_pos two_pos ha) hb
  have hc0 : 0 < c := by rw [hc]; exact div_pos hH0 h2ab
  have hc2 : 2 * a * (1 - a) * c = H := by
    rw [hc]; field_simp
  have hρc : 0 < ρ * c := mul_pos hρ hc0
  have hEv : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 / 2 :=
    eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 2)) (fun ε hε => ⟨hε.1, hε.2⟩)
  have hsTend : Tendsto (fun ε : ℝ => sF ρ c ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ρ * c * ε) (𝓝[>] 0) (𝓝 0) := by
      have hcn : Continuous fun ε : ℝ => ρ * c * ε := continuous_const.mul continuous_id
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      convert hcn.tendsto (0:ℝ) using 2
      simp
    exact h1.div_atTop tendsto_negLog
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), sF ρ c ε ≤ 1 / 2 :=
    hsTend.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))
  have hlogℓ : ∀ ε : ℝ, 0 < ε → ε < 1 → 0 < -log ε := fun ε h0 h1 => by
    linarith [Real.log_neg h0 h1]
  have hspos : ∀ ε : ℝ, 0 < ε → ε < 1 → 0 < sF ρ c ε := fun ε h0 h1 =>
    div_pos (mul_pos hρc h0) (hlogℓ ε h0 h1)
  have hlog : ∀ ε : ℝ, 0 < ε → ε < 1 →
      log (sF ρ c ε) = log (ρ * c) + log ε - log (-log ε) := by
    intro ε h0 h1
    unfold sF
    rw [Real.log_div (mul_pos hρc h0).ne' (hlogℓ ε h0 h1).ne', Real.log_mul hρc.ne' h0.ne']
  -- eps * log s -> 0
  have hεlogs : Tendsto (fun ε : ℝ => ε * log (sF ρ c ε)) (𝓝[>] 0) (𝓝 0) := by
    have hA : Tendsto (fun ε : ℝ => ε * log (ρ * c)) (𝓝[>] 0) (𝓝 0) := by
      have hcn : Continuous fun ε : ℝ => ε * log (ρ * c) := continuous_id.mul continuous_const
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      convert hcn.tendsto (0:ℝ) using 2
      simp
    have hsum := (hA.add tendsto_eps_logeps).sub tendsto_eps_loglog
    have h0 : (0:ℝ) + 0 - 0 = 0 := by ring
    rw [h0] at hsum
    refine hsum.congr' ?_
    filter_upwards [hEv] with ε hε
    rw [hlog ε hε.1 (by linarith)]
    ring
  -- x / l -> 1 where x = -log s, l = -log eps
  have hxℓ : Tendsto (fun ε : ℝ => (-log (sF ρ c ε)) / (-log ε)) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Tendsto (fun ε : ℝ => log (ρ * c) / (-log ε)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_negLog
    have h1c : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1) := tendsto_const_nhds
    have h3 := (h1c.add tendsto_loglog_div).sub h2
    have h3' : (1:ℝ) + 0 - 0 = 1 := by ring
    rw [h3'] at h3
    refine h3.congr' ?_
    filter_upwards [hEv] with ε hε
    have hl0 : -log ε ≠ 0 := (hlogℓ ε hε.1 (by linarith)).ne'
    rw [hlog ε hε.1 (by linarith)]
    have hinv : (-log ε) * (-log ε)⁻¹ = 1 := mul_inv_cancel₀ hl0
    simp only [div_eq_mul_inv]
    linear_combination (-1 : ℝ) * hinv
  -- eps * x -> 0 (x = -log s), approached from the nonzero side
  have hεx : Tendsto (fun ε : ℝ => ε * (-log (sF ρ c ε))) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := hεlogs.neg
      rw [neg_zero] at h
      refine h.congr (fun ε => ?_)
      ring
    · filter_upwards [hEv, hsmall] with ε hε hs2
      have hs := hspos ε hε.1 (by linarith)
      have hs1 : sF ρ c ε < 1 := by linarith
      have hx : 0 < -log (sF ρ c ε) := by linarith [Real.log_neg hs hs1]
      exact (mul_pos hε.1 hx).ne'
  have hG2 : Tendsto (fun ε : ℝ => (1 - exp (-(ε * (-log (sF ρ c ε)))))
      / (ε * (-log (sF ρ c ε)))) (𝓝[>] 0) (𝓝 1) :=
    tendsto_G2.comp hεx
  have hδ : Tendsto (fun ε : ℝ => -((1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε)) / ε)) (𝓝[>] 0)
      (𝓝 (-H)) := by
    have h := ((tendsto_delta_div a ha ha1).mono_left
      (nhdsWithin_mono (0:ℝ) (fun x (hx : (0:ℝ) < x) => hx.ne'))).neg
    rw [hH]
    exact h
  have hm := tendsto_m a ha ha1
  have hr : Tendsto (fun ε : ℝ => ρ * c * ((-log (sF ρ c ε)) / (-log ε))) (𝓝[>] 0)
      (𝓝 (ρ * c * 1)) := hxℓ.const_mul (ρ * c)
  have hQ : Tendsto (fun ε : ℝ => Qf a ρ c ε) (𝓝[>] 0) (𝓝 ((ρ - 1) * H)) := by
    have h := hδ.add ((hm.mul hr).mul hG2)
    have hlim : -H + 2 * a * (1 - a) * (ρ * c * 1) * 1 = (ρ - 1) * H := by
      linear_combination ρ * hc2
    rw [hlim] at h
    exact h
  -- error term
  have hbound : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ‖(Rf ε (sF ρ c ε) - 1) / ε - Qf a ρ c ε‖ ≤ C * (ρ * c) / (-log ε) := by
    filter_upwards [hEv, hsmall] with ε hε hs2
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := by linarith [hε.2]
    have hs := hspos ε hε0 hε1
    have hs1 : sF ρ c ε < 1 := by linarith
    have hkey := hC ε (sF ρ c ε) hε0 hε.2.le hs hs2
    have hid := key_identity ε (sF ρ c ε) hε0 hs hs1
    have hsε := sF_eq ρ c ε hε0 (hlogℓ ε hε0 hε1).ne'
    have hl0 : -log ε ≠ 0 := (hlogℓ ε hε0 hε1).ne'
    -- Qf equals -delta/eps + m * (s/eps)(-log s) G2
    have hQeq : Qf a ρ c ε
        = -((1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε)) / ε)
          + ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * ((sF ρ c ε / ε) * (-log (sF ρ c ε)))
            * ((1 - exp (-(ε * (-log (sF ρ c ε))))) / (ε * (-log (sF ρ c ε)))) := by
      unfold Qf
      rw [hsε]
      ring
    have hmΦ : ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
          * (sF ρ c ε * (1 - (sF ρ c ε) ^ ε) / ε) / ε
        = ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * ((sF ρ c ε / ε) * (-log (sF ρ c ε)))
            * ((1 - exp (-(ε * (-log (sF ρ c ε))))) / (ε * (-log (sF ρ c ε)))) := by
      rw [mul_div_assoc, hid]
      ring
    have hdiff : (Rf ε (sF ρ c ε) - 1) / ε - Qf a ρ c ε
        = (Rf ε (sF ρ c ε) - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
            - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
              * (sF ρ c ε * (1 - (sF ρ c ε) ^ ε) / ε)) / ε := by
      rw [hQeq, ← hmΦ]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hε0]
    have hkey' : |Rf ε (sF ρ c ε) - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
        - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (sF ρ c ε * (1 - (sF ρ c ε) ^ ε) / ε)| ≤ C * sF ρ c ε := hkey
    calc |Rf ε (sF ρ c ε) - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
          - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (sF ρ c ε * (1 - (sF ρ c ε) ^ ε) / ε)| / ε
        ≤ C * sF ρ c ε / ε := div_le_div_of_nonneg_right hkey' hε0.le
      _ = C * (ρ * c) / (-log ε) := by
        rw [mul_div_assoc, hsε]
        ring
  have hbase : Tendsto (fun ε : ℝ => C * (ρ * c) / (-log ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_negLog
  have hE : Tendsto (fun ε : ℝ => (Rf ε (sF ρ c ε) - 1) / ε - Qf a ρ c ε) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' hbound hbase
  have hfin := hE.add hQ
  rw [zero_add] at hfin
  exact hfin.congr (fun ε => by ring)

lemma sF_log_eq (ρ c ε : ℝ) (hρc : 0 < ρ * c) (h0 : 0 < ε) (h1 : ε < 1) :
    log (sF ρ c ε) = log (ρ * c) + log ε - log (-log ε) := by
  have hl : 0 < -log ε := by linarith [Real.log_neg h0 h1]
  unfold sF
  rw [Real.log_div (mul_pos hρc h0).ne' hl.ne', Real.log_mul hρc.ne' h0.ne']

lemma sF_scale (ρ c ε : ℝ) : sF ρ c ε = ρ * sF 1 c ε := by
  unfold sF; ring

lemma sF_pos (ρ c ε : ℝ) (hρc : 0 < ρ * c) (h0 : 0 < ε) (h1 : ε < 1) :
    0 < sF ρ c ε := by
  unfold sF
  exact div_pos (mul_pos hρc h0) (by linarith [Real.log_neg h0 h1])

/-- eps * log s(eps) -> 0 for the scale s(eps) = rho c eps / (-log eps). -/
lemma tendsto_eps_log_sF (ρ c : ℝ) (hρc : 0 < ρ * c) :
    Tendsto (fun ε : ℝ => ε * log (sF ρ c ε)) (𝓝[>] 0) (𝓝 0) := by
  have hA : Tendsto (fun ε : ℝ => ε * log (ρ * c)) (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun ε : ℝ => ε * log (ρ * c) := continuous_id.mul continuous_const
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    convert hcn.tendsto (0:ℝ) using 2
    simp
  have hsum := (hA.add tendsto_eps_logeps).sub tendsto_eps_loglog
  have h0 : (0:ℝ) + 0 - 0 = 0 := by ring
  rw [h0] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_of_mem (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))
    (fun ε hε => hε)] with ε hε
  rw [sF_log_eq ρ c ε hρc hε.1 hε.2]
  ring

lemma pos_of_div_pos' (x e : ℝ) (he : 0 < e) (h : 0 < x / e) : 0 < x := by
  have := mul_pos h he
  rwa [div_mul_cancel₀ x he.ne'] at this

lemma neg_of_div_neg' (x e : ℝ) (he : 0 < e) (h : x / e < 0) : x < 0 := by
  have := mul_neg_of_neg_of_pos h he
  rwa [div_mul_cancel₀ x he.ne'] at this

/-- If (S - (1-eta) L) and ((1+eta) L - S) are controlled for every eta, then S/L -> 1. -/
lemma tendsto_ratio_one {S L : ℝ → ℝ}
    (hL : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < L ε)
    (h : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (1 - η) * L ε ≤ S ε ∧ S ε ≤ (1 + η) * L ε) :
    Tendsto (fun ε => S ε / L ε) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a' ha'
    have hη0 : 0 < min ((1 - a') / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hη1 : min ((1 - a') / 2) (1 / 2) < 1 :=
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    filter_upwards [h _ hη0 hη1, hL] with ε hε hLε
    have hle : 1 - min ((1 - a') / 2) (1 / 2) ≤ S ε / L ε := by
      rw [le_div_iff₀ hLε]; exact hε.1
    have hm := min_le_left ((1 - a') / 2) (1 / 2)
    linarith
  · intro b' hb'
    have hη0 : 0 < min ((b' - 1) / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hη1 : min ((b' - 1) / 2) (1 / 2) < 1 :=
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    filter_upwards [h _ hη0 hη1, hL] with ε hε hLε
    have hle : S ε / L ε ≤ 1 + min ((b' - 1) / 2) (1 / 2) := by
      rw [div_le_iff₀ hLε]; exact hε.2
    have hm := min_le_left ((b' - 1) / 2) (1 / 2)
    linarith

end DepAsym
