/-
ins:thm:S, open points P2 and P3: an explicit instance (all standing assumptions checked).

Weighting function (inverse-S, b = 3/4):
  T(z)   = 3/7 (1 - √(1-z)) + 4/7 (1 - (1-z)^3),
  T'(z)  = 3/14 /√(1-z) + 12/7 (1-z)^2,                 T'(0) = 27/14 > 1, T'(1-) = +∞,
  T''(z) = 3/28 /((1-z)√(1-z)) - 24/7 (1-z),             T'' < 0 on (0,3/4), > 0 on (3/4,1).
Utility u(y) = 1 - e^{-y} (α = 1).  Tangent point a = a0 ∈ (0,3/4) (intermediate value theorem).
Loss: quantile density m chosen as in `InsS7.Gap` with a closed nowhere dense set E of positive
measure (complement of an open set of small measure containing all rationals).
-/
import ins_S7_gen

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsS7T0
open InsB InsS InsS6 InsS7

/-! ## the weighting function -/

noncomputable def T0 (z : ℝ) : ℝ := 3/7 * (1 - Real.sqrt (1 - z)) + 4/7 * (1 - (1 - z)^3)
noncomputable def Tp0 (z : ℝ) : ℝ := 3/14 / Real.sqrt (1 - z) + 12/7 * (1 - z)^2
noncomputable def Tpp0 (z : ℝ) : ℝ := 3/28 / ((1 - z) * Real.sqrt (1 - z)) - 24/7 * (1 - z)

lemma hasDerivAt_T0 {z : ℝ} (hz : z < 1) : HasDerivAt T0 (Tp0 z) z := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1:ℝ)
  have hs : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith)
  have h2 := h1.sqrt (by linarith : (1:ℝ) - z ≠ 0)
  have h3 := h1.fun_pow 3
  have h := ((h2.const_sub 1).const_mul (3/7 : ℝ)).fun_add ((h3.const_sub 1).const_mul (4/7 : ℝ))
  have e : T0 = fun y => 3/7 * (1 - Real.sqrt (1 - y)) + 4/7 * (1 - (1 - y)^3) := rfl
  rw [e]
  convert h using 1
  unfold Tp0
  field_simp
  ring

lemma hasDerivAt_Tp0 {z : ℝ} (hz : z < 1) : HasDerivAt Tp0 (Tpp0 z) z := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1:ℝ)
  have hs : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have h2 := h1.sqrt (by linarith : (1:ℝ) - z ≠ 0)
  have h3 := (hasDerivAt_const z (3/14 : ℝ)).fun_div h2 hs.ne'
  have h4 := (h1.fun_pow 2).const_mul (12/7 : ℝ)
  have h := h3.fun_add h4
  have e : Tp0 = fun y => 3/14 / Real.sqrt (1 - y) + 12/7 * (1 - y)^2 := rfl
  rw [e]
  convert h using 1
  unfold Tpp0
  rw [hsq]
  field_simp
  ring

lemma sqrt_gt_half {z : ℝ} (hz : z < 3/4) : 1/2 < Real.sqrt (1 - z) := by
  rw [show (1:ℝ)/2 = Real.sqrt ((1/2)^2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

lemma sqrt_lt_half {z : ℝ} (hz : 3/4 < z) (hz1 : z < 1) : Real.sqrt (1 - z) < 1/2 := by
  rw [show (1:ℝ)/2 = Real.sqrt ((1/2)^2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

lemma Tpp0_form {z : ℝ} (hz : z < 1) :
    Tpp0 z = 3/28 / (Real.sqrt (1 - z) ^ 2 * Real.sqrt (1 - z)) - 24/7 * Real.sqrt (1 - z) ^ 2 := by
  rw [Real.sq_sqrt (by linarith)]; rfl

lemma Tpp0_neg {z : ℝ} (hz : z < 3/4) : Tpp0 z < 0 := by
  have hs := sqrt_gt_half hz
  set s := Real.sqrt (1 - z)
  have h5 : (1/2 : ℝ)^5 < s^5 := pow_lt_pow_left₀ hs (by norm_num) (by norm_num)
  rw [Tpp0_form (by linarith), sub_neg, div_lt_iff₀ (by positivity)]
  nlinarith

lemma Tpp0_pos {z : ℝ} (hz : 3/4 < z) (hz1 : z < 1) : 0 < Tpp0 z := by
  have hs := sqrt_lt_half hz hz1
  have hs0 : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith)
  set s := Real.sqrt (1 - z)
  have h5 : s^5 < (1/2 : ℝ)^5 := pow_lt_pow_left₀ hs hs0.le (by norm_num)
  rw [Tpp0_form hz1, sub_pos, lt_div_iff₀ (by positivity)]
  nlinarith

lemma Tp0_pos {z : ℝ} (hz : z < 1) : 0 < Tp0 z := by
  have hs : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith)
  unfold Tp0; positivity

lemma Tp0_ge {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1) : 3/14 ≤ Tp0 z := by
  have hs : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith)
  have hs1 : Real.sqrt (1 - z) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  unfold Tp0
  have : 3/14 ≤ 3/14 / Real.sqrt (1 - z) := by
    rw [le_div_iff₀ hs]; nlinarith
  have : 0 ≤ 12/7 * (1 - z)^2 := by positivity
  linarith

lemma Tp0_anti : StrictAntiOn Tp0 (Ioo 0 (3/4)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (3/4))
    (fun z hz => (hasDerivAt_Tp0 (by linarith [hz.2])).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [interior_Ioo] at hz
  rw [(hasDerivAt_Tp0 (by linarith [hz.2])).deriv]
  exact Tpp0_neg hz.2

lemma Tp0_mono : StrictMonoOn Tp0 (Ioo (3/4) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (3/4) 1)
    (fun z hz => (hasDerivAt_Tp0 hz.2).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [interior_Ioo] at hz
  rw [(hasDerivAt_Tp0 hz.2).deriv]
  exact Tpp0_pos hz.1 hz.2

lemma T0_cont : Continuous T0 := by unfold T0; fun_prop

lemma T0_zero : T0 0 = 0 := by simp [T0]
lemma T0_one : T0 1 = 1 := by norm_num [T0]

lemma Tp0_zero : Tp0 0 = 27/14 := by norm_num [Tp0]

lemma Tp0_top : Tendsto Tp0 (𝓝[<] 1) atTop := by
  have hsq : Tendsto (fun z : ℝ => Real.sqrt (1 - z)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous (fun z : ℝ => Real.sqrt (1 - z)) := by fun_prop
      have h := this.tendsto 1
      simp only [sub_self, Real.sqrt_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact Real.sqrt_pos.2 (by simp only [mem_Iio] at hz; linarith)
  have hinv := (tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop (by norm_num : (0:ℝ) < 3/14)
  refine tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with z hz
  show 3/14 * (Real.sqrt (1 - z))⁻¹ ≤ Tp0 z
  unfold Tp0
  have : 0 ≤ 12/7 * (1 - z)^2 := by positivity
  rw [← div_eq_mul_inv]
  linarith

lemma Tp0_zero_lim : Tendsto Tp0 (𝓝[>] 0) (𝓝 (27/14)) := by
  have : ContinuousAt Tp0 0 := (hasDerivAt_Tp0 (by norm_num)).continuousAt
  have h := this.tendsto
  rw [Tp0_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma Tpp0_cont : ContinuousOn Tpp0 (Ioo 0 1) := by
  intro z hz
  have hs : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith [hz.2])
  have h1 : 0 < 1 - z := by linarith [hz.2]
  unfold Tpp0
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.sub (ContinuousAt.div continuousAt_const (by fun_prop) ?_) (by fun_prop)
  exact (mul_pos h1 hs).ne'

/-- the tangent point: `T'(a)(1-a) = 1 - T(a)`, `a ∈ (0, 3/4)` -/
lemma exists_tangent : ∃ a ∈ Ioo (0:ℝ) (3/4), Tp0 a * (1 - a) = 1 - T0 a := by
  set p : ℝ → ℝ := fun z => 1 - T0 z - (1 - z) * Tp0 z with hp
  have hc : ContinuousOn p (Icc 0 (3/4)) := by
    intro z hz
    have : ContinuousAt Tp0 z := (hasDerivAt_Tp0 (by linarith [hz.2])).continuousAt
    exact (continuousAt_const.sub T0_cont.continuousAt |>.sub
      ((continuousAt_const.sub continuousAt_id).mul this)).continuousWithinAt
  have hp0 : p 0 = -13/14 := by simp only [hp, T0_zero, Tp0_zero]; norm_num
  have hs : Real.sqrt (1 - 3/4) = 1/2 := by
    rw [show (1:ℝ) - 3/4 = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp1 : p (3/4) = 10/112 := by
    simp only [hp, T0, Tp0, hs]; norm_num
  obtain ⟨a, ha, hpa⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 3/4) hc
    (show (0:ℝ) ∈ Ioo (p 0) (p (3/4)) by rw [hp0, hp1]; constructor <;> norm_num)
  refine ⟨a, ha, ?_⟩
  simp only [hp] at hpa
  linarith

noncomputable def a0 : ℝ := exists_tangent.choose
lemma a0_mem : a0 ∈ Ioo (0:ℝ) (3/4) := exists_tangent.choose_spec.1
lemma a0_eq : Tp0 a0 * (1 - a0) = 1 - T0 a0 := exists_tangent.choose_spec.2

/-! ## a closed nowhere dense set of positive measure -/

/-- in every `(l,r)` there is a closed set `E` of positive measure whose complement meets every
open interval in positive measure (hence `E` has empty interior) -/
lemma exists_fat {l r : ℝ} (hlr : l < r) : ∃ E : Set ℝ, IsClosed E ∧ E ⊆ Ioo l r ∧
    0 < volume E ∧ ∀ x y : ℝ, x < y → 0 < volume (Ioo x y \ E) := by
  set L := (r - l) / 4 with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  set Q : Set ℝ := range ((↑) : ℚ → ℝ)
  have hQ : (volume : Measure ℝ) Q = 0 :=
    Set.Countable.measure_zero (countable_range ((↑) : ℚ → ℝ)) (volume : Measure ℝ)
  obtain ⟨U, hQU, hUo, hUlt⟩ := Q.exists_isOpen_lt_of_lt (ENNReal.ofReal L)
    (by rw [hQ]; exact ENNReal.ofReal_pos.2 hL0)
  refine ⟨Icc (l + L) (r - L) \ U, isClosed_Icc.sdiff hUo, ?_, ?_, ?_⟩
  · intro z hz; exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  · by_contra h0
    have h0' : volume (Icc (l + L) (r - L) \ U) = 0 := le_antisymm (not_lt.1 h0) bot_le
    have hsub : Icc (l + L) (r - L) ⊆ (Icc (l + L) (r - L) \ U) ∪ U := by
      intro z hz; by_cases h : z ∈ U
      · exact Or.inr h
      · exact Or.inl ⟨hz, h⟩
    have h1 := (measure_mono (μ := volume) hsub).trans (measure_union_le (μ := volume) _ _)
    rw [h0', zero_add, Real.volume_Icc] at h1
    have h2 : ENNReal.ofReal L ≤ ENNReal.ofReal (r - L - (l + L)) :=
      ENNReal.ofReal_le_ofReal (by rw [hL]; linarith)
    exact absurd (lt_of_le_of_lt (h2.trans h1) hUlt) (lt_irrefl _)
  · intro x y hxy
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
    have hne : (Ioo x y ∩ U).Nonempty := ⟨q, ⟨hq1, hq2⟩, hQU ⟨q, rfl⟩⟩
    refine lt_of_lt_of_le ((isOpen_Ioo.inter hUo).measure_pos volume hne) (measure_mono ?_)
    intro z hz
    exact ⟨hz.1, fun h => h.2 hz.2⟩

/-! ## the instance -/

/-- parameters: arc start `s0`, gap `(y1,x2) ⊆ [s0,a0]`, and the set `E` -/
structure Par where
  s0 : ℝ
  y1 : ℝ
  x2 : ℝ
  E : Set ℝ
  hs0 : 0 < s0
  hs0y1 : s0 ≤ y1
  hy1x2 : y1 < x2
  hx2a : x2 ≤ a0
  hE : IsClosed E
  hEsub : E ⊆ Ioo y1 x2
  hEpos : 0 < volume E
  hEnd : ∀ x y : ℝ, x < y → 0 < volume (Ioo x y \ E)

noncomputable def A0 (z : ℝ) : ℝ := -Tpp0 z / Tp0 z

lemma A0_pos {z : ℝ} (hz : z < 3/4) : 0 < A0 z :=
  div_pos (by linarith [Tpp0_neg hz]) (Tp0_pos (by linarith))

lemma A0_le {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1) : A0 z ≤ 16 := by
  have hT := Tp0_pos hz
  have hT2 := Tp0_ge hz0 hz
  have hs : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith)
  have h1 : -Tpp0 z ≤ 24/7 := by
    unfold Tpp0
    have : 0 < 3/28 / ((1 - z) * Real.sqrt (1 - z)) := by
      have : 0 < 1 - z := by linarith
      positivity
    nlinarith
  unfold A0
  rw [div_le_iff₀ hT]
  nlinarith

lemma A0_meas : Measurable A0 := by
  unfold A0 Tpp0 Tp0
  fun_prop

namespace Par
variable (P : Par)

lemma ha : P.x2 ≤ a0 := P.hx2a
lemma a0_lt : a0 < 3/4 := a0_mem.2

open Classical in
/-- the quantile density -/
noncomputable def m (z : ℝ) : ℝ :=
  if z ∈ Ioo P.y1 P.x2 ∧ z ∉ P.E then A0 z else 2 * max (A0 z) 0 + 1

lemma gap_lt {z : ℝ} (hz : z ∈ Ioo P.y1 P.x2) : 0 < z ∧ z < 3/4 :=
  ⟨by linarith [hz.1, P.hs0, P.hs0y1], by linarith [hz.2, P.hx2a, a0_mem.2]⟩

lemma m_nonneg (z : ℝ) : 0 ≤ P.m z := by
  unfold m
  split_ifs with h
  · exact (A0_pos (P.gap_lt h.1).2).le
  · have := le_max_right (A0 z) 0; linarith

lemma m_le {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1) : P.m z ≤ 33 := by
  have := A0_le hz0 hz
  unfold m
  split_ifs with h
  · linarith
  · have : max (A0 z) 0 ≤ 16 := max_le (by linarith) (by norm_num)
    linarith

lemma m_meas : Measurable P.m := by
  unfold m
  refine Measurable.ite ?_ A0_meas ((measurable_const.mul (A0_meas.max measurable_const)).add
    measurable_const)
  exact measurableSet_Ioo.inter P.hE.measurableSet.compl

lemma m_int : IntervalIntegrable P.m volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := 33) measure_Ioc_lt_top.ne
    P.m_meas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [InsS.ae_ne' 1] with z h1 hz
  rw [Real.norm_eq_abs, abs_of_nonneg (P.m_nonneg z)]
  exact P.m_le hz.1.le (lt_of_le_of_ne hz.2 h1)

noncomputable def M : ℝ := ∫ z in (0:ℝ)..1, P.m z

lemma M_nonneg : 0 ≤ P.M :=
  intervalIntegral.integral_nonneg zero_le_one (fun z _ => P.m_nonneg z)

/-- `L = ln T'(s0) - ln T'(a0)`: the height of the arc -/
noncomputable def L : ℝ := Real.log (Tp0 P.s0) - Real.log (Tp0 a0)

noncomputable def w : ℝ := P.M + 2 * |P.L| + 1

noncomputable def S : Setup where
  T := T0
  Tp := Tp0
  b := 3/4
  u := fun y => 1 - Real.exp (-y)
  u' := fun y => Real.exp (-y)
  m := P.m
  M := P.M
  w := P.w
  hb0 := by norm_num
  hb1 := by norm_num
  T_cont := T0_cont.continuousOn
  T1 := T0_one
  T_der := fun z hz => hasDerivAt_T0 hz.2
  Tp_cont := fun z hz => (hasDerivAt_Tp0 hz.2).continuousAt.continuousWithinAt
  Tp_pos := fun z hz => Tp0_pos hz.2
  Tp_anti := Tp0_anti
  Tp_mono := Tp0_mono
  u_der := by
    intro y _
    show HasDerivAt (fun y => 1 - Real.exp (-y)) (Real.exp (-y)) y
    have h := ((hasDerivAt_neg y).exp).const_sub (1:ℝ)
    convert h using 1
    ring
  u'_pos := fun y _ => Real.exp_pos _
  u'_anti := fun x _ y _ hxy => Real.exp_lt_exp.2 (by linarith)
  u'_cont := (Real.continuous_exp.comp continuous_neg).continuousOn
  m_int := P.m_int
  m_nonneg := fun z _ => P.m_nonneg z
  M_eq := rfl
  wM := by unfold w; have := abs_nonneg P.L; linarith

noncomputable def R : Std P.S where
  Tpp := Tpp0
  hTpp := fun z hz => hasDerivAt_Tp0 hz.2
  Tp_top := Tp0_top
  u2 := fun y => -Real.exp (-y)
  hu2 := by
    intro y _
    show HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-y)) y
    have h := (hasDerivAt_neg y).exp
    convert h using 1
    ring
  u2_neg := fun y _ => neg_neg_of_pos (Real.exp_pos _)
  a := a0
  ha0 := a0_mem.1
  hab := a0_mem.2
  ha := a0_eq

lemma AT_eq (z : ℝ) : AT P.R z = A0 z := rfl

lemma s0a : P.s0 < a0 := by linarith [P.hs0y1, P.hy1x2, P.hx2a]

noncomputable def B : Base P.S P.R where
  α := 1
  hα := one_pos
  hu' := fun y => by show Real.exp (-y) = 1 * Real.exp (-1 * y); simp
  hTppc := Tpp0_cont
  s0 := P.s0
  hs0 := P.hs0
  hs0a := P.s0a
  hdom := by
    intro z hz
    show 0 < P.w - (1/1) * (Real.log (Tp0 P.s0) - Real.log (Tp0 z))
    have hz2 : z ≤ a0 := hz.2
    have hz1 : z < 3/4 := by linarith [a0_mem.2]
    have hTz : Tp0 a0 ≤ Tp0 z := by
      rcases hz2.lt_or_eq with h | h
      · exact (Tp0_anti ⟨by linarith [hz.1, P.hs0], hz1⟩ a0_mem h).le
      · rw [h]
    have hlog : Real.log (Tp0 a0) ≤ Real.log (Tp0 z) :=
      Real.log_le_log (Tp0_pos (by linarith [a0_mem.2])) hTz
    have : Real.log (Tp0 P.s0) - Real.log (Tp0 z) ≤ |P.L| := by
      unfold L; exact le_trans (by linarith) (le_abs_self _)
    unfold w
    have := P.M_nonneg
    have := abs_nonneg P.L
    linarith
  hH := by
    intro z hz
    show A0 z ≤ 1 * P.m z
    rw [one_mul]
    unfold m
    split_ifs with h
    · exact le_rfl
    · have := le_max_left (A0 z) 0; have := le_max_right (A0 z) 0; linarith

lemma B_s0 : P.B.s0 = P.s0 := rfl
lemma B_α : P.B.α = 1 := rfl

noncomputable def G : Gap P.B where
  y1 := P.y1
  x2 := P.x2
  E := P.E
  hs0y1 := P.hs0y1
  hy1x2 := P.hy1x2
  hx2a := P.hx2a
  hEsub := P.hEsub
  hEpos := P.hEpos
  hEnd := fun x y _ hxy _ => P.hEnd x y hxy
  hApos := fun z hz => A0_pos (by linarith [(show z < a0 from hz.2), a0_mem.2])
  hAne := by
    filter_upwards [InsS.ae_ne' (3/4)] with z h hz
    show A0 z ≠ 0
    rcases lt_or_gt_of_ne h with h' | h'
    · exact (A0_pos h').ne'
    · have := Tpp0_pos h' hz.2
      have := Tp0_pos hz.2
      unfold A0
      exact div_ne_zero (by linarith) this.ne'
  hm_gap := by
    intro z hz hE
    show P.m z = A0 z / 1
    unfold m; rw [if_pos ⟨hz, hE⟩, div_one]
  hm_else := by
    intro z _ hE
    show P.m z = 2 * max (A0 z) 0 / 1 + 1
    unfold m
    rw [if_neg (fun h => h.2 (hE h.1)), div_one]

/-- the instance satisfies the premium hypothesis `0 < Δ < E X = ∫ F^{-1}` -/
lemma Δ_lt : P.B.Δ < ∫ z in (0:ℝ)..1, InsSF.Q P.S z := by
  set K := P.B.K0
  have hQc : ContinuousOn (InsSF.Q P.S) (Icc 0 1) := by
    have := (InsSF.Q_ac (S := P.S)).continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  have hGc : ContinuousOn K.G (Icc 0 1) := K.adm.contOn P.S
  have hs1 : P.s0 ∈ Icc (0:ℝ) 1 := ⟨P.hs0.le, by linarith [P.s0a, a0_mem.2]⟩
  have hd : ContinuousOn (fun z => InsSF.Q P.S z - K.G z) (Icc 0 1) := hQc.sub hGc
  have hii : IntervalIntegrable (fun z => InsSF.Q P.S z - K.G z) volume 0 1 := ii_Icc hd
  have i1 : IntervalIntegrable (fun z => InsSF.Q P.S z - K.G z) volume 0 P.s0 :=
    hii.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hs1)
  have i2 : IntervalIntegrable (fun z => InsSF.Q P.S z - K.G z) volume P.s0 1 :=
    hii.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hs1 ⟨zero_le_one, le_rfl⟩)
  have hle : ∀ z ∈ Icc (0:ℝ) 1, K.G z ≤ InsSF.Q P.S z := fun z hz => (G_le_Q K hz).1
  have h2 : 0 ≤ ∫ z in P.s0..1, (InsSF.Q P.S z - K.G z) :=
    intervalIntegral.integral_nonneg hs1.2 (fun z hz => by
      linarith [hle z ⟨P.hs0.le.trans hz.1, hz.2⟩])
  have h1 : 0 < ∫ z in (0:ℝ)..P.s0, (InsSF.Q P.S z - K.G z) := by
    refine intervalIntegral_pos_of_pos_on i1 (fun z hz => ?_) P.hs0
    have hG0 : K.G z = P.B.F.Gs z := rfl
    rw [hG0, P.B.F.Gs_lo (z := z) (by rw [P.B.F_s0]; exact ⟨hz.1.le, hz.2.le⟩), sub_zero]
    -- Q z = ∫_0^z m ≥ z > 0, since m ≥ 1 below s0
    have hzI : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le, by linarith [hz.2, hs1.2]⟩
    have hmi : IntervalIntegrable P.m volume 0 z := P.m_int.mono_set
      (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hzI)
    have : ∫ t in (0:ℝ)..z, (1:ℝ) ≤ ∫ t in (0:ℝ)..z, P.m t := by
      refine intervalIntegral.integral_mono_on hz.1.le intervalIntegrable_const hmi (fun t ht => ?_)
      unfold m
      rw [if_neg (fun h => by linarith [h.1.1, ht.2, hz.2, P.hs0y1])]
      have := le_max_right (A0 t) 0; linarith
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at this
    show 0 < ∫ t in (0:ℝ)..z, P.S.m t
    exact lt_of_lt_of_le hz.1 this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have hQi : IntervalIntegrable (InsSF.Q P.S) volume 0 1 := ii_Icc hQc
  have hGi : IntervalIntegrable K.G volume 0 1 := ii_Icc hGc
  rw [intervalIntegral.integral_sub hQi hGi] at hsplit
  have : P.B.Δ = ∫ z in (0:ℝ)..1, K.G z := rfl
  linarith

/-- (eq4) with room for any loading `ρ ≤ 1`: `M + 2Δ < W_Δ` -/
lemma eq4 : P.S.M + 2 * P.B.Δ < P.S.w := by
  set K := P.B.K0
  have hL : ∀ z ∈ Icc (0:ℝ) 1, K.G z ≤ P.L := by
    intro z hz
    have h1 := G_mono K hz.1 hz.2 le_rfl
    have ha1 : P.B.F.a ≤ 1 := by rw [P.B.F_a]; show a0 ≤ 1; linarith [a0_mem.2]
    have h2 : K.G 1 = P.B.F.Gh P.B.F.a := P.B.F.Gs_hi ⟨ha1, le_rfl⟩
    have h3 : P.B.F.Gh P.B.F.a = P.L := by
      rw [P.B.F_a, P.B.F_Gh P.R.a ⟨P.s0a.le, le_rfl⟩]
      show 1/1 * (Real.log (Tp0 P.s0) - Real.log (Tp0 a0)) = P.L
      rw [div_one, one_mul]; rfl
    linarith
  have hΔ : P.B.Δ ≤ P.L := by
    have : P.B.Δ = ∫ z in (0:ℝ)..1, K.G z := rfl
    rw [this]
    have h := intervalIntegral.integral_mono_on zero_le_one (ii_Icc (K.adm.contOn P.S))
      intervalIntegrable_const hL
    simpa using h
  show P.M + 2 * P.B.Δ < P.w
  unfold w
  have := le_abs_self P.L
  linarith

/-- the loss quantile `F⁻¹ = Q` is strictly increasing (no atom except possibly at 0, `F`
continuous): `m > 0` on `[0,1)` -/
lemma m_pos {z : ℝ} (hz : z < 1) : 0 < P.m z := by
  unfold m
  split_ifs with h
  · exact A0_pos (P.gap_lt h.1).2
  · have := le_max_right (A0 z) 0; linarith

lemma Q_strictMono : StrictMonoOn (InsSF.Q P.S) (Icc 0 1) := by
  intro x hx y hy hxy
  have hmi : IntervalIntegrable P.m volume x y := P.m_int.mono_set
    (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hy)
  have hpos : 0 < ∫ t in x..y, P.m t :=
    intervalIntegral_pos_of_pos_on hmi (fun t ht => P.m_pos (by linarith [ht.2, hy.2])) hxy
  have hx0 : IntervalIntegrable P.m volume 0 x := P.m_int.mono_set
    (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)
  have := intervalIntegral.integral_add_adjacent_intervals hx0 hmi
  show ∫ t in (0:ℝ)..x, P.m t < ∫ t in (0:ℝ)..y, P.m t
  linarith

end Par

/-! ## the two concrete instances -/

/-- P2 instance: arc start `a0/4`, bands `(a0/4, a0/2)` and `(3a0/4, a0)`, gap `(a0/2, 3a0/4)` -/
noncomputable def P2 : Par :=
  have h : a0/2 < 3*a0/4 := by linarith [a0_mem.1]
  { s0 := a0/4, y1 := a0/2, x2 := 3*a0/4, E := (exists_fat h).choose
    hs0 := by linarith [a0_mem.1]
    hs0y1 := by linarith [a0_mem.1]
    hy1x2 := h
    hx2a := by linarith [a0_mem.1]
    hE := (exists_fat h).choose_spec.1
    hEsub := (exists_fat h).choose_spec.2.1
    hEpos := (exists_fat h).choose_spec.2.2.1
    hEnd := (exists_fat h).choose_spec.2.2.2 }

/-- P3 instance: arc start `a0/2`, gap = the whole arc `(a0/2, a0)` -/
noncomputable def P3 : Par :=
  have h : a0/2 < a0 := by linarith [a0_mem.1]
  { s0 := a0/2, y1 := a0/2, x2 := a0, E := (exists_fat h).choose
    hs0 := by linarith [a0_mem.1]
    hs0y1 := le_rfl
    hy1x2 := h
    hx2a := le_rfl
    hE := (exists_fat h).choose_spec.1
    hEsub := (exists_fat h).choose_spec.2.1
    hEpos := (exists_fat h).choose_spec.2.2.1
    hEnd := (exists_fat h).choose_spec.2.2.2 }

end InsS7T0
