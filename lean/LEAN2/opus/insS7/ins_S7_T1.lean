/-
ins:thm:S, open point P1: an explicit instance in which `T'' = 0` on a closed nowhere dense set
`E1 ⊆ (1/20, 3/50)` of positive measure, while ALL standing assumptions hold (T twice
differentiable on (0,1) with T'' even continuous, T' strictly decreasing on (0,3/4) and strictly
increasing on (3/4,1), T'(0+) > 1, T'(1-) = +∞).

Construction (κ a normalising constant, χ(z) = min(1, dist(z,E1)/ρ), ρ = 1/200, T0 of ins_S7_T0):
  T1''(z) = T0''(z) χ(z) / κ,
  T1'(z)  = (T0'(z) - F(z)) / κ,       F(z) = ∫_0^z T0''(t)(1 - χ(t)) dt   (≤ 0, ≥ -12/175),
  T1(z)   = (T0(z) - ∫_0^z F) / κ,     κ = 1 - ∫_0^1 F ∈ [1, 187/175].
Utility u(y) = 1 - e^{-y}; arc start s0 = 1/25; tangent point a1 ∈ (1/10, 3/4);
loss density m = 2 max(A_T,0) + 1 (so A_u m - A_T > 0 everywhere).
-/
import ins_S7_T0

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsS7T1
open InsB InsS InsS6 InsS7 InsS7T0

/-! ## the flat set and the cut-off -/

lemma hfat : ∃ E : Set ℝ, IsClosed E ∧ E ⊆ Ioo (1/20) (3/50) ∧ 0 < volume E ∧
    ∀ x y : ℝ, x < y → 0 < volume (Ioo x y \ E) := exists_fat (by norm_num)

noncomputable def E1 : Set ℝ := hfat.choose
lemma E1_closed : IsClosed E1 := hfat.choose_spec.1
lemma E1_sub : E1 ⊆ Ioo (1/20) (3/50) := hfat.choose_spec.2.1
lemma E1_pos : 0 < volume E1 := hfat.choose_spec.2.2.1
lemma E1_nd : ∀ x y : ℝ, x < y → 0 < volume (Ioo x y \ E1) := hfat.choose_spec.2.2.2
lemma E1_ne : E1.Nonempty := nonempty_of_measure_ne_zero E1_pos.ne'

noncomputable def ρ : ℝ := 1/200

noncomputable def chi (z : ℝ) : ℝ := min 1 (Metric.infDist z E1 / ρ)

lemma chi_cont : Continuous chi :=
  continuous_const.min ((Metric.continuous_infDist_pt E1).div_const _)

lemma chi_nonneg (z : ℝ) : 0 ≤ chi z :=
  le_min zero_le_one (div_nonneg Metric.infDist_nonneg (by norm_num [ρ]))

lemma chi_le_one (z : ℝ) : chi z ≤ 1 := min_le_left _ _

lemma chi_pos {z : ℝ} (hz : z ∉ E1) : 0 < chi z :=
  lt_min one_pos (div_pos ((E1_closed.notMem_iff_infDist_pos E1_ne).1 hz) (by norm_num [ρ]))

lemma chi_zero {z : ℝ} (hz : z ∈ E1) : chi z = 0 := by
  unfold chi; rw [Metric.infDist_zero_of_mem hz, zero_div]; exact min_eq_right zero_le_one

/-- away from `[1/20 - ρ, 3/50 + ρ]` the cut-off is `1` -/
lemma chi_one {z : ℝ} (h : z ≤ 1/20 - ρ ∨ 3/50 + ρ ≤ z) : chi z = 1 := by
  unfold chi
  refine min_eq_left ?_
  rw [le_div_iff₀ (by norm_num [ρ]), one_mul]
  refine (Metric.le_infDist E1_ne).2 (fun e he => ?_)
  have he' := E1_sub he
  rw [Real.dist_eq]
  have hρ : (0:ℝ) < ρ := by norm_num [ρ]
  rcases h with h | h
  · rw [abs_of_neg (by linarith [he'.1])]; linarith [he'.1]
  · rw [abs_of_pos (by linarith [he'.2, show (0:ℝ) < ρ by norm_num [ρ]])]; linarith [he'.2]

lemma notin_E1 {z : ℝ} (h : z ≤ 1/20 ∨ 3/50 ≤ z) : z ∉ E1 := by
  intro hz; have := E1_sub hz
  rcases h with h | h
  · linarith [this.1]
  · linarith [this.2]

/-! ## the correction -/

lemma Tpp0_contOn : ContinuousOn Tpp0 (Iio 1) := by
  intro z hz
  have hz' : z < 1 := hz
  have hs : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith)
  have h1 : 0 < 1 - z := by linarith
  unfold Tpp0
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.sub (ContinuousAt.div continuousAt_const (by fun_prop) ?_) (by fun_prop)
  exact (mul_pos h1 hs).ne'

/-- `f = T0'' (1 - χ)` (written with `min z (1/2)` to make continuity on `ℝ` evident) -/
noncomputable def f (z : ℝ) : ℝ := Tpp0 (min z (1/2)) * (1 - chi z)

lemma f_cont : Continuous f := by
  unfold f
  refine Continuous.mul ?_ (continuous_const.sub chi_cont)
  exact Tpp0_contOn.comp_continuous (continuous_id.min continuous_const)
    (fun z => by show min z (1/2) < 1; linarith [min_le_right z (1/2:ℝ)])

lemma f_eq (z : ℝ) : f z = Tpp0 z * (1 - chi z) := by
  unfold f
  by_cases h : z ≤ 1/2
  · rw [min_eq_left h]
  · rw [chi_one (Or.inr (by norm_num [ρ]; linarith))]; simp

lemma f_zero {z : ℝ} (h : z ≤ 1/20 - ρ ∨ 3/50 + ρ ≤ z) : f z = 0 := by
  rw [f_eq, chi_one h]; simp

lemma f_bounds (z : ℝ) : -24/7 ≤ f z ∧ f z ≤ 0 := by
  by_cases h : z ≤ 1/20 - ρ ∨ 3/50 + ρ ≤ z
  · rw [f_zero h]; norm_num
  · push Not at h
    have hρ : ρ = 1/200 := rfl
    have hz0 : 0 < z := by linarith [h.1]
    have hz1 : z < 3/4 := by linarith [h.2]
    rw [f_eq]
    have hneg := Tpp0_neg hz1
    have hc0 := chi_nonneg z
    have hc1 := chi_le_one z
    have hlow : -24/7 ≤ Tpp0 z := by
      unfold Tpp0
      have hs : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith)
      have : 0 < 3/28 / ((1 - z) * Real.sqrt (1 - z)) := by
        have : 0 < 1 - z := by linarith
        positivity
      nlinarith
    constructor
    · nlinarith
    · nlinarith

noncomputable def F (z : ℝ) : ℝ := ∫ t in (0:ℝ)..z, f t

lemma F_deriv (z : ℝ) : HasDerivAt F (f z) z := (f_cont.integral_hasStrictDerivAt 0 z).hasDerivAt

lemma F_cont : Continuous F := continuous_iff_continuousAt.2 (fun z => (F_deriv z).continuousAt)

lemma F_sub (x y : ℝ) : F y - F x = ∫ t in x..y, f t := by
  unfold F
  rw [intervalIntegral.integral_interval_sub_left (f_cont.intervalIntegrable _ _)
    (f_cont.intervalIntegrable _ _)]

lemma F_le {x y : ℝ} (hxy : x ≤ y) : F y ≤ F x := by
  have h := F_sub x y
  have : ∫ t in x..y, f t ≤ ∫ t in x..y, (0:ℝ) :=
    intervalIntegral.integral_mono_on hxy (f_cont.intervalIntegrable _ _) intervalIntegrable_const
      (fun t _ => (f_bounds t).2)
  simp at this
  linarith

lemma F_zero : F 0 = 0 := by simp [F]

lemma F_nonpos {z : ℝ} (hz : 0 ≤ z) : F z ≤ 0 := by
  have := F_le hz; rw [F_zero] at this; exact this

noncomputable def r1 : ℝ := 3/50 + ρ

lemma F_r1 : -12/175 ≤ F r1 := by
  have hl : F (1/20 - ρ) = 0 := by
    have : F (1/20 - ρ) - F 0 = ∫ t in (0:ℝ)..(1/20 - ρ), f t := F_sub 0 _
    rw [F_zero, sub_zero] at this
    rw [this]
    have : ∫ t in (0:ℝ)..(1/20 - ρ), f t = ∫ t in (0:ℝ)..(1/20 - ρ), (0:ℝ) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le (by norm_num [ρ])] at ht
      exact f_zero (Or.inl ht.2)
    rw [this]; simp
  have h2 := F_sub (1/20 - ρ) r1
  have : ∫ t in (1/20 - ρ)..r1, (-24/7 : ℝ) ≤ ∫ t in (1/20 - ρ)..r1, f t :=
    intervalIntegral.integral_mono_on (by norm_num [r1, ρ]) intervalIntegrable_const
      (f_cont.intervalIntegrable _ _) (fun t _ => (f_bounds t).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  rw [hl] at h2
  have e : (r1 - (1/20 - ρ)) * (-24/7 : ℝ) = -12/175 := by norm_num [r1, ρ]
  linarith

lemma F_ge {z : ℝ} (hz : 0 ≤ z) : -12/175 ≤ F z := by
  rcases le_total z r1 with h | h
  · linarith [F_le h, F_r1]
  · have h2 := F_sub r1 z
    have : ∫ t in r1..z, f t = ∫ t in r1..z, (0:ℝ) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le h] at ht
      exact f_zero (Or.inr ht.1)
    rw [this] at h2; simp at h2
    linarith [F_r1]

noncomputable def κ : ℝ := 1 - ∫ z in (0:ℝ)..1, F z

lemma κ_ge : 1 ≤ κ := by
  have : ∫ z in (0:ℝ)..1, F z ≤ ∫ z in (0:ℝ)..1, (0:ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one (F_cont.intervalIntegrable _ _)
      intervalIntegrable_const (fun z hz => F_nonpos hz.1)
  simp at this; unfold κ; linarith

lemma κ_le : κ ≤ 187/175 := by
  have : ∫ z in (0:ℝ)..1, (-12/175 : ℝ) ≤ ∫ z in (0:ℝ)..1, F z :=
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (F_cont.intervalIntegrable _ _) (fun z hz => F_ge hz.1)
  simp at this; unfold κ; linarith

lemma κ_pos : 0 < κ := by linarith [κ_ge]

/-! ## the weighting function T1 -/

noncomputable def IF (z : ℝ) : ℝ := ∫ t in (0:ℝ)..z, F t
noncomputable def T1 (z : ℝ) : ℝ := (T0 z - IF z) / κ
noncomputable def Tp1 (z : ℝ) : ℝ := (Tp0 z - F z) / κ
noncomputable def Tpp1 (z : ℝ) : ℝ := Tpp0 z * chi z / κ

lemma IF_deriv (z : ℝ) : HasDerivAt IF (F z) z := (F_cont.integral_hasStrictDerivAt 0 z).hasDerivAt

lemma IF_nonpos {z : ℝ} (hz : 0 ≤ z) : IF z ≤ 0 := by
  have : ∫ t in (0:ℝ)..z, F t ≤ ∫ t in (0:ℝ)..z, (0:ℝ) :=
    intervalIntegral.integral_mono_on hz (F_cont.intervalIntegrable _ _) intervalIntegrable_const
      (fun t ht => F_nonpos ht.1)
  simp at this; exact this

lemma hasDerivAt_T1 {z : ℝ} (hz : z < 1) : HasDerivAt T1 (Tp1 z) z := by
  have h := ((hasDerivAt_T0 hz).fun_sub (IF_deriv z)).div_const κ
  exact h

lemma hasDerivAt_Tp1 {z : ℝ} (hz : z < 1) : HasDerivAt Tp1 (Tpp1 z) z := by
  have h := ((hasDerivAt_Tp0 hz).fun_sub (F_deriv z)).div_const κ
  rw [show Tp1 = fun x => (Tp0 x - F x) / κ from rfl]
  convert h using 1
  unfold Tpp1; rw [f_eq]; ring

lemma T1_cont : Continuous T1 := by
  have hIF : Continuous IF := continuous_iff_continuousAt.2 (fun z => (IF_deriv z).continuousAt)
  unfold T1; exact (T0_cont.sub hIF).div_const _

lemma T1_zero : T1 0 = 0 := by simp [T1, IF, T0_zero]

lemma T1_one : T1 1 = 1 := by
  unfold T1 IF; rw [T0_one]
  have := κ_pos
  unfold κ at this ⊢
  field_simp

lemma Tp1_ge {z : ℝ} (hz0 : 0 ≤ z) : Tp0 z / κ ≤ Tp1 z := by
  unfold Tp1
  exact div_le_div_of_nonneg_right (by linarith [F_nonpos hz0]) κ_pos.le

lemma Tp1_pos {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1) : 0 < Tp1 z :=
  lt_of_lt_of_le (div_pos (Tp0_pos hz) κ_pos) (Tp1_ge hz0)

lemma Tpp1_zero {z : ℝ} (hz : z ∈ E1) : Tpp1 z = 0 := by
  unfold Tpp1; rw [chi_zero hz]; simp

lemma Tpp1_neg {z : ℝ} (hz : z < 3/4) (hE : z ∉ E1) : Tpp1 z < 0 := by
  unfold Tpp1
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (Tpp0_neg hz) (chi_pos hE)) κ_pos

lemma Tpp1_nonpos {z : ℝ} (hz : z < 3/4) : Tpp1 z ≤ 0 := by
  unfold Tpp1
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (Tpp0_neg hz).le (chi_nonneg z)) κ_pos.le

lemma Tpp1_pos {z : ℝ} (hz : 3/4 < z) (hz1 : z < 1) : 0 < Tpp1 z := by
  unfold Tpp1
  exact div_pos (mul_pos (Tpp0_pos hz hz1) (chi_pos (notin_E1 (Or.inr (by linarith))))) κ_pos

lemma Tpp1_cont : ContinuousOn Tpp1 (Ioo 0 1) := by
  unfold Tpp1
  exact (Tpp0_cont.mul chi_cont.continuousOn).div_const _

lemma Tp1_anti : StrictAntiOn Tp1 (Ioo 0 (3/4)) := by
  have hcont : ContinuousOn Tp1 (Ioo 0 (3/4)) :=
    fun z hz => (hasDerivAt_Tp1 (by linarith [hz.2])).continuousAt.continuousWithinAt
  have hanti : AntitoneOn Tp1 (Ioo 0 (3/4)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (3/4)) hcont ?_ ?_
    · intro z hz
      rw [interior_Ioo] at hz
      exact (hasDerivAt_Tp1 (by linarith [hz.2])).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ioo] at hz
      rw [(hasDerivAt_Tp1 (by linarith [hz.2])).deriv]
      exact Tpp1_nonpos hz.2
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hanti hx hy hxy.le) (fun heq => ?_)
  have hconst : ∀ z ∈ Ioo x y, Tp1 z = Tp1 x := by
    intro z hz
    have hzI : z ∈ Ioo (0:ℝ) (3/4) := ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩
    exact le_antisymm (hanti hx hzI hz.1.le) (by rw [← heq]; exact hanti hzI hy hz.2.le)
  have hsub : Ioo x y ⊆ E1 := by
    intro z hz
    by_contra hzE
    have hloc : Tp1 =ᶠ[𝓝 z] fun _ => Tp1 x := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht using hconst t ht
    have h0 := (hasDerivAt_Tp1 (by linarith [hy.2, hz.2])).unique
      ((hasDerivAt_const z (Tp1 x)).congr_of_eventuallyEq hloc)
    exact (Tpp1_neg (by linarith [hy.2, hz.2]) hzE).ne h0
  have := E1_nd x y hxy
  rw [diff_eq_empty.2 hsub, measure_empty] at this
  exact lt_irrefl _ this

lemma Tp1_mono : StrictMonoOn Tp1 (Ioo (3/4) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (3/4) 1)
    (fun z hz => (hasDerivAt_Tp1 hz.2).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [interior_Ioo] at hz
  rw [(hasDerivAt_Tp1 hz.2).deriv]
  exact Tpp1_pos hz.1 hz.2

lemma Tp1_top : Tendsto Tp1 (𝓝[<] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ (Tp0_top.atTop_div_const κ_pos)
  have : Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [this] with z hz
  exact Tp1_ge hz.1.le

lemma Tp1_zero : Tp1 0 = 27/14 / κ := by simp [Tp1, Tp0_zero, F_zero]

lemma Tp1_zero_gt : 1 < Tp1 0 := by
  rw [Tp1_zero, lt_div_iff₀ κ_pos]; linarith [κ_le]

lemma Tp1_zero_lim : Tendsto Tp1 (𝓝[>] 0) (𝓝 (27/14 / κ)) := by
  have h := (hasDerivAt_Tp1 (by norm_num : (0:ℝ) < 1)).continuousAt.tendsto
  rw [Tp1_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma T1_strictMono : StrictMonoOn T1 (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) T1_cont.continuousOn ?_
  intro z hz
  rw [interior_Icc] at hz
  rw [(hasDerivAt_T1 hz.2).deriv]
  exact Tp1_pos hz.1.le hz.2

/-! ## the tangent point -/

/-- an auxiliary setup carrying only `T1` (used for the sign of `p` at `b`) -/
noncomputable def Spre : Setup where
  T := T1
  Tp := Tp1
  b := 3/4
  u := fun y => 1 - Real.exp (-y)
  u' := fun y => Real.exp (-y)
  m := fun _ => 1
  M := 1
  w := 2
  hb0 := by norm_num
  hb1 := by norm_num
  T_cont := T1_cont.continuousOn
  T1 := T1_one
  T_der := fun z hz => hasDerivAt_T1 hz.2
  Tp_cont := fun z hz => (hasDerivAt_Tp1 hz.2).continuousAt.continuousWithinAt
  Tp_pos := fun z hz => Tp1_pos hz.1.le hz.2
  Tp_anti := Tp1_anti
  Tp_mono := Tp1_mono
  u_der := by
    intro y _
    show HasDerivAt (fun y => 1 - Real.exp (-y)) (Real.exp (-y)) y
    have h := ((hasDerivAt_neg y).exp).const_sub (1:ℝ)
    convert h using 1
    ring
  u'_pos := fun y _ => Real.exp_pos _
  u'_anti := fun x _ y _ hxy => Real.exp_lt_exp.2 (by linarith)
  u'_cont := (Real.continuous_exp.comp continuous_neg).continuousOn
  m_int := intervalIntegrable_const
  m_nonneg := fun _ _ => zero_le_one
  M_eq := by simp
  wM := by norm_num

lemma exists_tangent1 : ∃ a ∈ Ioo (1/10 : ℝ) (3/4), Tp1 a * (1 - a) = 1 - T1 a := by
  set p : ℝ → ℝ := fun z => 1 - T1 z - (1 - z) * Tp1 z with hp
  have hc : ContinuousOn p (Icc (1/10) (3/4)) := by
    intro z hz
    have : ContinuousAt Tp1 z := (hasDerivAt_Tp1 (by linarith [hz.2])).continuousAt
    exact (continuousAt_const.sub T1_cont.continuousAt |>.sub
      ((continuousAt_const.sub continuousAt_id).mul this)).continuousWithinAt
  have hp1 : 0 < p (3/4) := by
    have := p_pos_right (S := Spre) (z := 3/4) le_rfl (by norm_num)
    exact this
  have hp0 : p (1/10) < 0 := by
    have hT : 0 ≤ T1 (1/10) := by
      unfold T1
      refine div_nonneg ?_ κ_pos.le
      have h1 : 0 ≤ T0 (1/10) := by
        unfold T0
        have : Real.sqrt (1 - 1/10) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
        nlinarith
      linarith [IF_nonpos (show (0:ℝ) ≤ 1/10 by norm_num)]
    have hTp : (972/700 : ℝ) / κ ≤ Tp1 (1/10) := by
      refine le_trans ?_ (Tp1_ge (by norm_num))
      refine div_le_div_of_nonneg_right ?_ κ_pos.le
      unfold Tp0
      have e : (1 - 1/10 : ℝ) = 9/10 := by norm_num
      rw [e]
      have : 0 < Real.sqrt (9/10) := Real.sqrt_pos.2 (by norm_num)
      have : 0 ≤ 3/14 / Real.sqrt (9/10) := by positivity
      have : (12/7 : ℝ) * (9/10)^2 = 972/700 := by norm_num
      linarith
    have hk : (972/700 : ℝ) / κ * (9/10) > 1 := by
      rw [div_mul_eq_mul_div, gt_iff_lt, lt_div_iff₀ κ_pos]; linarith [κ_le]
    show 1 - T1 (1/10) - (1 - 1/10) * Tp1 (1/10) < 0
    nlinarith
  obtain ⟨a, ha, hpa⟩ := intermediate_value_Ioo (by norm_num : (1/10:ℝ) ≤ 3/4) hc
    (show (0:ℝ) ∈ Ioo (p (1/10)) (p (3/4)) from ⟨hp0, hp1⟩)
  refine ⟨a, ha, ?_⟩
  simp only [hp] at hpa
  linarith

noncomputable def a1 : ℝ := exists_tangent1.choose
lemma a1_mem : a1 ∈ Ioo (1/10 : ℝ) (3/4) := exists_tangent1.choose_spec.1
lemma a1_eq : Tp1 a1 * (1 - a1) = 1 - T1 a1 := exists_tangent1.choose_spec.2

/-! ## the instance -/

noncomputable def A1 (z : ℝ) : ℝ := -Tpp1 z / Tp1 z

lemma A1_eq (z : ℝ) : A1 z = -(Tpp0 z * chi z) / (Tp0 z - F z) := by
  unfold A1 Tpp1 Tp1
  have := κ_pos
  rw [neg_div, neg_div, div_div_div_cancel_right₀ this.ne']

lemma A1_le {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1) : A1 z ≤ 16 := by
  rw [A1_eq]
  have hT2 := Tp0_ge hz0 hz
  have hF := F_nonpos hz0
  have hden : 3/14 ≤ Tp0 z - F z := by linarith
  have h1 : -Tpp0 z ≤ 24/7 := by
    unfold Tpp0
    have hs : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith)
    have : 0 < 3/28 / ((1 - z) * Real.sqrt (1 - z)) := by
      have : 0 < 1 - z := by linarith
      positivity
    nlinarith
  have hc0 := chi_nonneg z
  have hc1 := chi_le_one z
  rw [div_le_iff₀ (by linarith)]
  rcases le_total 0 (-Tpp0 z) with h | h
  · nlinarith
  · nlinarith

lemma A1_meas : Measurable A1 := by
  have h1 : Measurable Tpp0 := by unfold Tpp0; fun_prop
  have h2 : Measurable Tp0 := by unfold Tp0; fun_prop
  unfold A1 Tpp1 Tp1
  exact ((h1.mul chi_cont.measurable).div_const _).neg.div
    ((h2.sub F_cont.measurable).div_const _)

noncomputable def m1 (z : ℝ) : ℝ := 2 * max (A1 z) 0 + 1

lemma m1_ge (z : ℝ) : 1 ≤ m1 z := by unfold m1; have := le_max_right (A1 z) 0; linarith

lemma m1_int : IntervalIntegrable m1 volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := 33) measure_Ioc_lt_top.ne
    ((measurable_const.mul (A1_meas.max measurable_const)).add measurable_const).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [InsS.ae_ne' 1] with z h1 hz
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [m1_ge z])]
  have := A1_le hz.1.le (lt_of_le_of_ne hz.2 h1)
  unfold m1
  have : max (A1 z) 0 ≤ 16 := max_le this (by norm_num)
  linarith

noncomputable def M1 : ℝ := ∫ z in (0:ℝ)..1, m1 z

lemma M1_nonneg : 0 ≤ M1 :=
  intervalIntegral.integral_nonneg zero_le_one (fun z _ => by linarith [m1_ge z])

noncomputable def s1 : ℝ := 1/25
noncomputable def L1 : ℝ := Real.log (Tp1 s1) - Real.log (Tp1 a1)
noncomputable def w1 : ℝ := M1 + 2 * |L1| + 1

noncomputable def S1 : Setup where
  T := T1
  Tp := Tp1
  b := 3/4
  u := fun y => 1 - Real.exp (-y)
  u' := fun y => Real.exp (-y)
  m := m1
  M := M1
  w := w1
  hb0 := by norm_num
  hb1 := by norm_num
  T_cont := T1_cont.continuousOn
  T1 := T1_one
  T_der := fun z hz => hasDerivAt_T1 hz.2
  Tp_cont := fun z hz => (hasDerivAt_Tp1 hz.2).continuousAt.continuousWithinAt
  Tp_pos := fun z hz => Tp1_pos hz.1.le hz.2
  Tp_anti := Tp1_anti
  Tp_mono := Tp1_mono
  u_der := by
    intro y _
    show HasDerivAt (fun y => 1 - Real.exp (-y)) (Real.exp (-y)) y
    have h := ((hasDerivAt_neg y).exp).const_sub (1:ℝ)
    convert h using 1
    ring
  u'_pos := fun y _ => Real.exp_pos _
  u'_anti := fun x _ y _ hxy => Real.exp_lt_exp.2 (by linarith)
  u'_cont := (Real.continuous_exp.comp continuous_neg).continuousOn
  m_int := m1_int
  m_nonneg := fun z _ => by linarith [m1_ge z]
  M_eq := rfl
  wM := by unfold w1; have := abs_nonneg L1; linarith

noncomputable def R1 : Std S1 where
  Tpp := Tpp1
  hTpp := fun z hz => hasDerivAt_Tp1 hz.2
  Tp_top := Tp1_top
  u2 := fun y => -Real.exp (-y)
  hu2 := by
    intro y _
    show HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-y)) y
    have h := (hasDerivAt_neg y).exp
    convert h using 1
    ring
  u2_neg := fun y _ => neg_neg_of_pos (Real.exp_pos _)
  a := a1
  ha0 := by linarith [a1_mem.1]
  hab := a1_mem.2
  ha := a1_eq

lemma s1a : s1 < a1 := by unfold s1; linarith [a1_mem.1]

noncomputable def B1 : Base S1 R1 where
  α := 1
  hα := one_pos
  hu' := fun y => by show Real.exp (-y) = 1 * Real.exp (-1 * y); simp
  hTppc := Tpp1_cont
  s0 := s1
  hs0 := by norm_num [s1]
  hs0a := s1a
  hdom := by
    intro z hz
    show 0 < w1 - (1/1) * (Real.log (Tp1 s1) - Real.log (Tp1 z))
    have hz2 : z ≤ a1 := hz.2
    have hz1 : z < 3/4 := by linarith [a1_mem.2]
    have hz0 : 0 < z := by linarith [hz.1, show (0:ℝ) < s1 by norm_num [s1]]
    have hTz : Tp1 a1 ≤ Tp1 z := by
      rcases hz2.lt_or_eq with h | h
      · exact (Tp1_anti ⟨hz0, hz1⟩ ⟨by linarith [a1_mem.1], a1_mem.2⟩ h).le
      · rw [h]
    have hlog : Real.log (Tp1 a1) ≤ Real.log (Tp1 z) :=
      Real.log_le_log (Tp1_pos (by linarith [a1_mem.1]) (by linarith [a1_mem.2])) hTz
    have : Real.log (Tp1 s1) - Real.log (Tp1 z) ≤ |L1| := by
      unfold L1; exact le_trans (by linarith) (le_abs_self _)
    unfold w1
    have := M1_nonneg
    have := abs_nonneg L1
    linarith
  hH := by
    intro z _
    show A1 z ≤ 1 * m1 z
    rw [one_mul]; unfold m1
    have := le_max_left (A1 z) 0; have := le_max_right (A1 z) 0; linarith

/-- the P1 data: `T'' = 0` on `E1 ⊆ (1/20, 3/50)`, arc start `1/25`, tangent point `a1 > 1/10` -/
noncomputable def Fl1 : Flat B1 where
  y1 := 1/20
  x2 := 3/50
  E := E1
  hs0y1 := by show s1 < 1/20; norm_num [s1]
  hy1x2 := by norm_num
  hx2a := by show (3/50:ℝ) < a1; linarith [a1_mem.1]
  hEsub := E1_sub
  hEpos := E1_pos
  hflat := fun z hz => Tpp1_zero hz
  hApos := by
    intro z hz
    show 0 < A1 z
    have hzr : (s1 < z ∧ z < 1/20) ∨ (3/50 < z ∧ z < a1) := hz
    have hz0 : 0 < z := by
      rcases hzr with h | h
      · linarith [h.1, show (0:ℝ) < s1 by norm_num [s1]]
      · linarith [h.1]
    have hz1 : z < 3/4 := by
      rcases hzr with h | h
      · linarith [h.2]
      · linarith [h.2, a1_mem.2]
    have hE : z ∉ E1 := by
      rcases hzr with h | h
      · exact notin_E1 (Or.inl h.2.le)
      · exact notin_E1 (Or.inr h.1.le)
    unfold A1
    exact div_pos (by linarith [Tpp1_neg hz1 hE]) (Tp1_pos hz0.le (by linarith))
  hm := fun z _ => by show m1 z = 2 * max (A1 z) 0 / 1 + 1; rw [div_one]; rfl

/-- the instance satisfies the premium hypothesis `0 < Δ < E X = ∫ F⁻¹` -/
lemma Δ_lt : B1.Δ < ∫ z in (0:ℝ)..1, InsSF.Q S1 z := by
  set K := B1.K0
  have hQc : ContinuousOn (InsSF.Q S1) (Icc 0 1) := by
    have := (InsSF.Q_ac (S := S1)).continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  have hGc : ContinuousOn K.G (Icc 0 1) := K.adm.contOn S1
  have hs1 : s1 ∈ Icc (0:ℝ) 1 := ⟨by norm_num [s1], by norm_num [s1]⟩
  have hd : ContinuousOn (fun z => InsSF.Q S1 z - K.G z) (Icc 0 1) := hQc.sub hGc
  have hii : IntervalIntegrable (fun z => InsSF.Q S1 z - K.G z) volume 0 1 := ii_Icc hd
  have i1 : IntervalIntegrable (fun z => InsSF.Q S1 z - K.G z) volume 0 s1 :=
    hii.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hs1)
  have i2 : IntervalIntegrable (fun z => InsSF.Q S1 z - K.G z) volume s1 1 :=
    hii.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hs1 ⟨zero_le_one, le_rfl⟩)
  have hle : ∀ z ∈ Icc (0:ℝ) 1, K.G z ≤ InsSF.Q S1 z := fun z hz => (G_le_Q K hz).1
  have h2 : 0 ≤ ∫ z in s1..1, (InsSF.Q S1 z - K.G z) :=
    intervalIntegral.integral_nonneg hs1.2 (fun z hz => by
      linarith [hle z ⟨hs1.1.trans hz.1, hz.2⟩])
  have h1 : 0 < ∫ z in (0:ℝ)..s1, (InsSF.Q S1 z - K.G z) := by
    refine intervalIntegral_pos_of_pos_on i1 (fun z hz => ?_) (by norm_num [s1])
    have hG0 : K.G z = B1.F.Gs z := rfl
    rw [hG0, B1.F.Gs_lo (z := z) (by rw [B1.F_s0]; exact ⟨hz.1.le, hz.2.le⟩), sub_zero]
    have hzI : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le, by linarith [hz.2, hs1.2]⟩
    have hmi : IntervalIntegrable m1 volume 0 z := m1_int.mono_set
      (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hzI)
    have : ∫ t in (0:ℝ)..z, (1:ℝ) ≤ ∫ t in (0:ℝ)..z, m1 t :=
      intervalIntegral.integral_mono_on hz.1.le intervalIntegrable_const hmi (fun t _ => m1_ge t)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at this
    show 0 < ∫ t in (0:ℝ)..z, S1.m t
    exact lt_of_lt_of_le hz.1 this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have hQi : IntervalIntegrable (InsSF.Q S1) volume 0 1 := ii_Icc hQc
  have hGi : IntervalIntegrable K.G volume 0 1 := ii_Icc hGc
  rw [intervalIntegral.integral_sub hQi hGi] at hsplit
  have : B1.Δ = ∫ z in (0:ℝ)..1, K.G z := rfl
  linarith

/-- (eq4) with room for any loading `ρ ≤ 1`: `M + 2Δ < W_Δ` -/
lemma eq4 : S1.M + 2 * B1.Δ < S1.w := by
  set K := B1.K0
  have hL : ∀ z ∈ Icc (0:ℝ) 1, K.G z ≤ L1 := by
    intro z hz
    have h1 := G_mono K hz.1 hz.2 le_rfl
    have ha1 : B1.F.a ≤ 1 := by rw [B1.F_a]; show a1 ≤ 1; linarith [a1_mem.2]
    have h2 : K.G 1 = B1.F.Gh B1.F.a := B1.F.Gs_hi ⟨ha1, le_rfl⟩
    have h3 : B1.F.Gh B1.F.a = L1 := by
      rw [B1.F_a, B1.F_Gh R1.a ⟨s1a.le, le_rfl⟩]
      show 1/1 * (Real.log (Tp1 s1) - Real.log (Tp1 a1)) = L1
      rw [div_one, one_mul]; rfl
    linarith
  have hΔ : B1.Δ ≤ L1 := by
    have : B1.Δ = ∫ z in (0:ℝ)..1, K.G z := rfl
    rw [this]
    have h := intervalIntegral.integral_mono_on zero_le_one (ii_Icc (K.adm.contOn S1))
      intervalIntegrable_const hL
    simpa using h
  show M1 + 2 * B1.Δ < w1
  unfold w1
  have := le_abs_self L1
  linarith

lemma Q1_strictMono : StrictMonoOn (InsSF.Q S1) (Icc 0 1) := by
  intro x hx y hy hxy
  have hmi : IntervalIntegrable m1 volume x y := m1_int.mono_set
    (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hy)
  have hpos : 0 < ∫ t in x..y, m1 t :=
    intervalIntegral_pos_of_pos_on hmi (fun t _ => by linarith [m1_ge t]) hxy
  have hx0 : IntervalIntegrable m1 volume 0 x := m1_int.mono_set
    (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)
  have := intervalIntegral.integral_add_adjacent_intervals hx0 hmi
  show ∫ t in (0:ℝ)..x, m1 t < ∫ t in (0:ℝ)..y, m1 t
  linarith

end InsS7T1
