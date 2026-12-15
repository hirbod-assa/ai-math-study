/-
eq:ups:C1 parts (i) and (ii) (copied from haiku/C1b/eq_ups_C1.lean, part (iii) moved to
C1W3/C1Core/C1iii; additions by opus/C1: `KU`, `KU_eq`, `KU_convex`, `C1_i_ER`).

Setting (claims file, "Setting and notation"): RDU agents U_i(Y) = ρ_w(u(Y)) with u(z) = min(z,1),
common weighting w, total wealth X ≡ 2, n = 2, arbitrary probability space.
`upsU μ w` = {(U_1(Y_1),U_2(Y_2)) : Y allocation of the constant 2} is the literal UPS of the
document for these agents (not a reduced model); `KU μ w` = UPS - R^2_+ is K.
* `reduction`  : U_1 ≥ w(c), U_2 ≥ w(1-c) with c = P(Y_1 > 1);
* (i)  `wC_weight`, `wC_cavex`, `wC_env`, `wC_gamma` (cavex, concave envelope, γ = 1/2);
       `C1_i` : (36/125,93/125) ∈ UPS (given an event of probability 1/5; `C1_i_ER` gets it from a
       uniform U), (1,0) ∈ UPS, the midpoint (161/250,93/250) ∉ UPS;
       `KU_convex` : K is convex (indeed K = (-∞,1]^2, `KU_eq`), for every weighting function;
* (ii) `C1_ii` : (1,0), (0,1) ∈ UPS and (1/2,1/2) ∉ UPS.
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqUpsC1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- UPS for two RDU agents, utility `min(·,1)`, weighting `w`, total wealth `2` -/
def upsU (μ : Measure Ω) (w : ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  {u | ∃ Y, IsAlloc (fun _ => (2:ℝ)) Y ∧ ∀ i, u i = rho μ w (fun ω => min (Y i ω) 1)}

/-- the reduction: `U_1 ≥ w(c)`, `U_2 ≥ w(1-c)` with `c = P(Y_1 > 1)` -/
theorem reduction {w : ℝ → ℝ} (hw : IsWeight w) {Y : Fin 2 → Ω → ℝ}
    (hY : IsAlloc (fun _ => (2:ℝ)) Y) :
    w (μ.real {ω | 1 < Y 0 ω}) ≤ rho μ w (fun ω => min (Y 0 ω) 1) ∧
    w (1 - μ.real {ω | 1 < Y 0 ω}) ≤ rho μ w (fun ω => min (Y 1 ω) 1) := by
  obtain ⟨hm, hn, hs⟩ := hY
  have sumω : ∀ ω, Y 0 ω + Y 1 ω = 2 := fun ω => by simpa [Fin.sum_univ_two] using hs ω
  set c := μ.real {ω | 1 < Y 0 ω}
  have hc : c ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hc' : 1 - c ∈ Icc (0:ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hcompl : μ.real {ω | Y 0 ω ≤ 1} = 1 - c := by
    have : {ω | Y 0 ω ≤ 1} = {ω | 1 < Y 0 ω}ᶜ := by ext ω; simp
    rw [this, probReal_compl_eq_one_sub (measurableSet_lt measurable_const (hm 0))]
  constructor
  · rw [rho_eq_interval hw.zero zero_le_one (fun ω => min_le_right _ _)]
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := (volume : Measure ℝ)) (a := (0:ℝ)) (b := 1)
      (f := fun _ => w c) (g := fun t => w (surv μ (fun ω => min (Y 0 ω) 1) t)) zero_le_one
      intervalIntegrable_const (wsurv_antitone hw _).intervalIntegrable (fun t ht => by
        refine hw.mono hc (surv_mem t) (measureReal_mono (fun ω (hω : 1 < Y 0 ω) => ?_))
        show t < min (Y 0 ω) 1
        exact lt_min (by linarith [ht.2]) ht.2)
    simpa using h
  · rw [rho_eq_interval hw.zero zero_le_one (fun ω => min_le_right _ _)]
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := (volume : Measure ℝ)) (a := (0:ℝ)) (b := 1)
      (f := fun _ => w (1 - c)) (g := fun t => w (surv μ (fun ω => min (Y 1 ω) 1) t)) zero_le_one
      intervalIntegrable_const (wsurv_antitone hw _).intervalIntegrable (fun t ht => by
        rw [← hcompl]
        refine hw.mono (hcompl ▸ hc') (surv_mem t) (measureReal_mono (fun ω (hω : Y 0 ω ≤ 1) => ?_))
        show t < min (Y 1 ω) 1
        exact lt_min (by linarith [sumω ω, ht.2]) ht.2)
    simpa using h

/-! Part (i). -/

noncomputable def wC (s : ℝ) : ℝ :=
  if s ≤ 1/2 then 8/5 * s - 4/5 * s^2 else 3/5 + 8/5 * (s - 1/2)^2

lemma wC_weight : IsWeight wC where
  mono := by
    intro a ha b hb hab
    obtain ⟨ha0, ha1⟩ := ha; obtain ⟨hb0, hb1⟩ := hb
    unfold wC
    split_ifs with h1 h2 h2
    · nlinarith
    · nlinarith
    · linarith
    · nlinarith
  zero := by norm_num [wC]
  one := by norm_num [wC]

lemma wC_cavex : IsCavex wC := by
  refine ⟨?_, 1/2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hc : Continuous wC := by
      unfold wC
      exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        (fun x hx => by rw [hx]; norm_num)
    exact hc.continuousOn
  · have hq : ConcaveOn ℝ (Icc 0 (1/2)) (fun s : ℝ => 8/5 * s - 4/5 * s^2) := by
      refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      have : b = 1 - a := by linarith
      subst this
      have key : 8/5 * (a * x + (1 - a) * y) - 4/5 * (a * x + (1 - a) * y)^2 -
          (a * (8/5 * x - 4/5 * x^2) + (1 - a) * (8/5 * y - 4/5 * y^2)) =
          4/5 * (a * (1 - a)) * (x - y)^2 := by ring
      have : 0 ≤ 4/5 * (a * (1 - a)) * (x - y)^2 := by positivity
      linarith
    exact hq.congr (fun s hs => by unfold wC; rw [if_pos hs.2])
  · have hr : ConvexOn ℝ (Icc (1/2) 1) (fun s : ℝ => 3/5 + 8/5 * (s - 1/2)^2) := by
      refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      have : b = 1 - a := by linarith
      subst this
      have key : a * (3/5 + 8/5 * (x - 1/2)^2) + (1 - a) * (3/5 + 8/5 * (y - 1/2)^2) -
          (3/5 + 8/5 * (a * x + (1 - a) * y - 1/2)^2) = 8/5 * (a * (1 - a)) * (x - y)^2 := by ring
      have : 0 ≤ 8/5 * (a * (1 - a)) * (x - y)^2 := by positivity
      linarith
    refine hr.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    unfold wC
    split_ifs with h
    · have : s = 1/2 := le_antisymm h h0
      subst this; norm_num
    · rfl

/-- envelope: `w_C` on `[0,1/2]`, tangent line `1/5 + 4/5 s` on `[1/2,1]` -/
noncomputable def wbC (s : ℝ) : ℝ := if s ≤ 1/2 then 8/5 * s - 4/5 * s^2 else 1/5 + 4/5 * s

/-- tangent line of the quadratic at `c` -/
noncomputable def T (c s : ℝ) : ℝ := (8/5 * c - 4/5 * c^2) + (8/5 - 8/5 * c) * (s - c)

lemma wbC_le_T {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1/2) : wbC s ≤ T c s := by
  unfold wbC T; split_ifs with h
  · nlinarith [sq_nonneg (s - c)]
  · nlinarith [sq_nonneg (1/2 - c)]

lemma wbC_eq_T {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : wbC s = T (min s (1/2)) s := by
  unfold wbC T
  split_ifs with h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right (by linarith)]; ring

theorem wC_env : IsConcEnv wC wbC := by
  refine ⟨⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩, ?_, ?_⟩
  · simp only [smul_eq_mul]
    have hm : a * x + b * y ∈ Icc (0:ℝ) 1 := ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
    set c := min (a * x + b * y) (1/2)
    have hc0 : 0 ≤ c := le_min hm.1 (by norm_num)
    have hc1 : c ≤ 1/2 := min_le_right _ _
    rw [wbC_eq_T hm.1 hm.2]
    have e1 := wbC_le_T (s := x) hc0 hc1
    have e2 := wbC_le_T (s := y) hc0 hc1
    have : a * T c x + b * T c y = T c (a * x + b * y) := by
      unfold T; have : b = 1 - a := by linarith
      subst this; ring
    nlinarith [mul_le_mul_of_nonneg_left e1 ha, mul_le_mul_of_nonneg_left e2 hb]
  · intro s ⟨h0, h1⟩
    unfold wC wbC; split_ifs with h
    · exact le_refl _
    · nlinarith [sq_nonneg (s - 1/2)]
  · intro h hh hw s ⟨h0, h1⟩
    by_cases hs : s ≤ 1/2
    · have := hw s ⟨h0, h1⟩; unfold wC at this; unfold wbC; rw [if_pos hs] at this ⊢; exact this
    · push_neg at hs
      have ch := concave_chord hh (x := 1/2) (y := 1) (s := s) (by norm_num) (by norm_num) le_rfl
        hs.le h1
      have a1 := hw (1/2) ⟨by norm_num, by norm_num⟩
      have a2 := hw 1 ⟨by norm_num, le_rfl⟩
      norm_num [wC] at a1 a2
      unfold wbC; rw [if_neg (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 1 - s by linarith),
        mul_le_mul_of_nonneg_left a2 (show (0:ℝ) ≤ s - 1/2 by linarith)]

theorem wC_gamma : IsGreatest (gammaSet wC wbC) (1/2) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, fun s hs => by
    unfold wC wbC; rw [if_pos hs.2, if_pos hs.2]⟩, ?_⟩
  rintro p ⟨⟨hp0, hp1⟩, hp⟩
  by_contra hlt; push_neg at hlt
  have := hp ((1/2 + p)/2) ⟨by linarith, by linarith⟩
  unfold wC wbC at this
  rw [if_neg (by linarith), if_neg (by linarith)] at this
  nlinarith

lemma alloc2 {E : Set Ω} (hE : MeasurableSet E) :
    IsAlloc (fun _ => (2:ℝ)) (![E.indicator (fun _ => 2), Eᶜ.indicator (fun _ => 2)]) := by
  refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
  · fin_cases i
    · exact measurable_const.indicator hE
    · exact measurable_const.indicator hE.compl
  · fin_cases i <;> by_cases h : ω ∈ E <;> simp [h]
  · by_cases h : ω ∈ E <;> simp [Fin.sum_univ_two, h]

lemma allToOne : IsAlloc (fun _ => (2:ℝ)) (![fun _ => 2, fun _ => 0] : Fin 2 → Ω → ℝ) := by
  refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
  · fin_cases i <;> exact measurable_const
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_two]

lemma allToTwo : IsAlloc (fun _ => (2:ℝ)) (![fun _ => 0, fun _ => 2] : Fin 2 → Ω → ℝ) := by
  refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
  · fin_cases i <;> exact measurable_const
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_two]

lemma min_ind (E : Set Ω) : (fun ω => min (E.indicator (fun _ => (2:ℝ)) ω) 1) =
    E.indicator (fun _ => 1) := by
  ext ω; by_cases h : ω ∈ E <;> simp [h]

lemma rho_min_const {w : ℝ → ℝ} (hw : IsWeight w) (c : ℝ) (hc : 0 ≤ c) :
    rho μ w (fun _ => min c 1) = min c 1 := rho_const hw (le_min hc zero_le_one)

/-- (i): `(1,0) ∈ UPS` (everything to agent 1) -/
theorem C1_i_one : (![1, 0] : Fin 2 → ℝ) ∈ upsU μ wC := by
  refine ⟨_, allToOne, fun i => ?_⟩
  fin_cases i
  · show (1 : ℝ) = rho μ wC (fun _ => min 2 1)
    rw [rho_min_const wC_weight 2 (by norm_num)]; norm_num
  · show (0 : ℝ) = rho μ wC (fun _ => min 0 1)
    rw [rho_min_const wC_weight 0 le_rfl]; norm_num

/-- (i): the midpoint `(161/250, 93/250)` is not in UPS (no assumption on the probability space) -/
theorem C1_i_mid :
    (1/2 : ℝ) • (![36/125, 93/125] : Fin 2 → ℝ) + (1/2 : ℝ) • ![1, 0] ∉ upsU μ wC := by
  rintro ⟨Y, hY, hu⟩
  obtain ⟨r0, r1⟩ := reduction (μ := μ) wC_weight hY
  have u0 := hu 0; have u1 := hu 1
  simp at u0 u1
  rw [← u0] at r0; rw [← u1] at r1
  set c := μ.real {ω | 1 < Y 0 ω}
  have hc0 : 0 ≤ c := measureReal_nonneg
  have hc1 : c ≤ 1 := measureReal_le_one
  -- w_C(1-c) ≤ 93/250 forces 1 - c < 3/10
  have h1 : 1 - c < 3/10 := by
    by_contra hcon; push_neg at hcon
    have := wC_weight.mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hcon
    have e : wC (3/10) = 51/125 := by norm_num [wC]
    rw [e] at this; linarith
  -- w_C(c) ≤ 161/250 forces c < 7/10
  have h2 : c < 7/10 := by
    by_contra hcon; push_neg at hcon
    have := wC_weight.mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hcon
    have e : wC (7/10) = 83/125 := by norm_num [wC]
    rw [e] at this; linarith
  linarith

theorem C1_i {E : Set Ω} (hE : MeasurableSet E) (hPE : μ.real E = 1/5) :
    (![36/125, 93/125] : Fin 2 → ℝ) ∈ upsU μ wC ∧ (![1, 0] : Fin 2 → ℝ) ∈ upsU μ wC ∧
    (1/2 : ℝ) • (![36/125, 93/125] : Fin 2 → ℝ) + (1/2 : ℝ) • ![1, 0] ∉ upsU μ wC := by
  have hc : μ.real Eᶜ = 4/5 := by rw [probReal_compl_eq_one_sub hE, hPE]; norm_num
  refine ⟨⟨_, alloc2 hE, fun i => ?_⟩, C1_i_one, C1_i_mid⟩
  fin_cases i
  · show (36/125 : ℝ) = rho μ wC (fun ω => min (E.indicator (fun _ => (2:ℝ)) ω) 1)
    rw [min_ind, rho_ind wC_weight E zero_le_one, hPE]; norm_num [wC]
  · show (93/125 : ℝ) = rho μ wC (fun ω => min (Eᶜ.indicator (fun _ => (2:ℝ)) ω) 1)
    rw [min_ind, rho_ind wC_weight Eᶜ zero_le_one, hc]; norm_num [wC]

/-! Part (ii). -/

noncomputable def w2 (s : ℝ) : ℝ :=
  if s ≤ 1/4 then 8/5 * s else if s ≤ 1/2 then 2/5 + 4/5 * (s - 1/4)
  else if s ≤ 3/4 then 3/5 + 1/5 * (s - 1/2) else 13/20 + 7/5 * (s - 3/4)

lemma w2_weight : IsWeight w2 where
  mono := by
    intro a _ b _ hab
    unfold w2
    split_ifs <;> linarith
  zero := by norm_num [w2]
  one := by norm_num [w2]

theorem C1_ii :
    (![1, 0] : Fin 2 → ℝ) ∈ upsU μ w2 ∧ (![0, 1] : Fin 2 → ℝ) ∈ upsU μ w2 ∧
    (![1/2, 1/2] : Fin 2 → ℝ) ∉ upsU μ w2 := by
  refine ⟨⟨_, allToOne, fun i => ?_⟩, ⟨_, allToTwo, fun i => ?_⟩, ?_⟩
  · fin_cases i
    · show (1 : ℝ) = rho μ w2 (fun _ => min 2 1)
      rw [rho_min_const w2_weight 2 (by norm_num)]; norm_num
    · show (0 : ℝ) = rho μ w2 (fun _ => min 0 1)
      rw [rho_min_const w2_weight 0 le_rfl]; norm_num
  · fin_cases i
    · show (0 : ℝ) = rho μ w2 (fun _ => min 0 1)
      rw [rho_min_const w2_weight 0 le_rfl]; norm_num
    · show (1 : ℝ) = rho μ w2 (fun _ => min 2 1)
      rw [rho_min_const w2_weight 2 (by norm_num)]; norm_num
  · rintro ⟨Y, hY, hu⟩
    obtain ⟨r0, r1⟩ := reduction (μ := μ) w2_weight hY
    have u0 := hu 0; have u1 := hu 1
    simp at u0 u1
    rw [← u0] at r0; rw [← u1] at r1
    set c := μ.real {ω | 1 < Y 0 ω}
    have hc0 : 0 ≤ c := measureReal_nonneg
    have hc1 : c ≤ 1 := measureReal_le_one
    -- w2(c) ≤ 1/2 iff c ≤ 3/8, and w2(1-c) ≤ 1/2 iff c ≥ 5/8
    unfold w2 at r0 r1
    split_ifs at r0 r1 <;> linarith

/-! K for the capped utility: `K = {v ≤ (1,1)}`, hence convex (claim (i): "K is convex"). -/

/-- `K = UPS - R^2_+` for the agents of (i)/(ii) -/
def KU (μ : Measure Ω) (w : ℝ → ℝ) : Set (Fin 2 → ℝ) := {v | ∃ u ∈ upsU μ w, v ≤ u}

lemma upsU_le_one {w : ℝ → ℝ} (hw : IsWeight w) {u : Fin 2 → ℝ} (hu : u ∈ upsU μ w) :
    u ≤ ![1, 1] := by
  obtain ⟨Y, hY, hu⟩ := hu
  intro i
  have hle : ∀ s ∈ Icc (0:ℝ) 1, w s ≤ 1 + 0 * s := fun s hs => by
    have := hw.mono hs ⟨zero_le_one, le_refl _⟩ hs.2
    rw [hw.one] at this; linarith
  have := rho_le_affine (μ := μ) hw hle ((hY.1 i).min measurable_const)
    (fun ω => le_min (hY.2.1 i ω) zero_le_one) (fun ω => min_le_right _ _)
  have h1 : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
  rw [h1, hu i]; linarith

lemma one_mem_upsU {w : ℝ → ℝ} (hw : IsWeight w) : (![1, 1] : Fin 2 → ℝ) ∈ upsU μ w := by
  refine ⟨fun _ _ => 1, ⟨fun _ => measurable_const, fun _ _ => zero_le_one, fun ω => ?_⟩, fun i => ?_⟩
  · simp
  · rw [show (fun ω => min ((fun (_ : Fin 2) (_ : Ω) => (1:ℝ)) i ω) 1) = fun _ => min 1 1 from rfl,
      rho_min_const hw 1 zero_le_one]
    fin_cases i <;> simp

theorem KU_eq {w : ℝ → ℝ} (hw : IsWeight w) : KU μ w = Iic ![1, 1] := by
  ext v; constructor
  · rintro ⟨u, hu, hvu⟩; exact le_trans hvu (upsU_le_one hw hu)
  · intro hv; exact ⟨_, one_mem_upsU hw, hv⟩

theorem KU_convex {w : ℝ → ℝ} (hw : IsWeight w) : Convex ℝ (KU μ w) := by
  rw [KU_eq hw]; exact convex_Iic _

/-- (i) with the event taken from a uniform random variable (ER for constant wealth) -/
theorem C1_i_ER {U : Ω → ℝ} (hU : Measurable U)
    (hunif : ∀ t ∈ Icc (0:ℝ) 1, μ.real {ω | U ω ≤ t} = t) :
    (![36/125, 93/125] : Fin 2 → ℝ) ∈ upsU μ wC ∧ (![1, 0] : Fin 2 → ℝ) ∈ upsU μ wC ∧
    (1/2 : ℝ) • (![36/125, 93/125] : Fin 2 → ℝ) + (1/2 : ℝ) • ![1, 0] ∉ upsU μ wC :=
  C1_i (E := {ω | U ω ≤ 1/5}) (measurableSet_le hU measurable_const)
    (hunif _ ⟨by norm_num, by norm_num⟩)

end EqUpsC1

#print axioms EqUpsC1.reduction
#print axioms EqUpsC1.wC_cavex
#print axioms EqUpsC1.wC_env
#print axioms EqUpsC1.wC_gamma
#print axioms EqUpsC1.C1_i
#print axioms EqUpsC1.C1_i_mid
#print axioms EqUpsC1.C1_ii
#print axioms EqUpsC1.KU_convex
#print axioms EqUpsC1.C1_i_ER
