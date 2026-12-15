/-
ins:prop:B56 (b), last assertion: the mean-field equilibrium "lies below I_0".

I_0 is the no-default optimum, the sign rule with Y ≡ 1 (expected-value premium):
m_0(t) = (1+ρ) S_X(t) - f(S_X(t)), full cession on {m_0 ≤ 0} and none on {m_0 > 0} (inside (0,M]),
I_0(x) = ∫_0^x 1{m_0 ≤ 0}.  We prove: I_0 minimises the no-default cost among all admissible
contracts (any distortion f), and every mean-field equilibrium I satisfies
  I(y) - I(x) ≤ I_0(y) - I_0(x) for 0 ≤ x ≤ y ≤ M (in particular I ≤ I_0 on [0,M]),
and its marginal indemnity I' vanishes a.e. on {m_0 > 0} (the proof's "h = 0 a.e. on {m_0 > 0}").
Proof: remove the cession of I on {m_0 > 0}; by comonotone additivity (Stieltjes representation)
and the density formula ρ_f(c(X)) = ∫ f(S_X) c', E c(X) = ∫ S_X c', the cost changes by at most
-∫ m_0 g ≤ 0 (g the removed cession); best-reply optimality forces ∫ m_0 g = 0, hence g = 0 a.e.
This route does not need the printed formula of Theorem A2 (nor continuity of f).
-/
import B56NPlayer
import Mathlib

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace InsB56

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {M : ℝ}

/-! ## Contracts given by a density -/

lemma ii_of_bound {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ t, |F t| ≤ C) (a b : ℝ) :
    IntervalIntegrable F volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hF.aestronglyMeasurable
    (Eventually.of_forall fun t => by show ‖F t‖ ≤ C; rw [Real.norm_eq_abs]; exact hC t)

lemma dens_ii {h : ℝ → ℝ} (hh : Measurable h) (h01 : ∀ t, h t ∈ Icc (0:ℝ) 1) (a b : ℝ) :
    IntervalIntegrable h volume a b :=
  ii_of_bound hh (fun t => by rw [abs_of_nonneg (h01 t).1]; exact (h01 t).2) a b

lemma st_density {h : ℝ → ℝ} (hh : Measurable h) (h01 : ∀ t, h t ∈ Icc (0:ℝ) 1)
    {c : ℝ → ℝ} (hcdef : ∀ x, c x = ∫ t in (0:ℝ)..x, h t) (hm : Monotone c) (hc : Continuous c) :
    (st c hm hc).measure = volume.withDensity (fun t => ((h t).toNNReal : ℝ≥0∞)) := by
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b hab => ?_)
  · rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
  · rw [StieltjesFunction.measure_Ioc, withDensity_apply _ measurableSet_Ioc]
    have e1 : (st c hm hc : ℝ → ℝ) b - (st c hm hc : ℝ → ℝ) a = ∫ t in Ioc a b, h t := by
      show c b - c a = _
      rw [hcdef, hcdef, intervalIntegral.integral_interval_sub_left (dens_ii hh h01 0 b)
        (dens_ii hh h01 0 a), intervalIntegral.integral_of_le hab.le]
    rw [e1, ofReal_integral_eq_lintegral_ofReal]
    · rfl
    · exact (dens_ii hh h01 a b).1
    · exact Eventually.of_forall fun t => (h01 t).1

/-- the density formula `∫_{(0,M]} f(P(X>t)) dc(t) = ∫_0^M f(P(X>t)) h(t) dt` for `c = ∫ h` -/
lemma Tc_density {f : ℝ → ℝ} (X : Ω → ℝ) (hM : 0 ≤ M) {h : ℝ → ℝ} (hh : Measurable h)
    (h01 : ∀ t, h t ∈ Icc (0:ℝ) 1) {c : ℝ → ℝ} (hcdef : ∀ x, c x = ∫ t in (0:ℝ)..x, h t)
    (hm : Monotone c) (hc : Continuous c) :
    Tc μ f X M c hm hc = ∫ t in (0:ℝ)..M, f (μ.real {ω | t < X ω}) * h t := by
  unfold Tc
  rw [st_density hh h01 hcdef hm hc, intervalIntegral.integral_of_le hM,
    restrict_withDensity measurableSet_Ioc,
    integral_withDensity_eq_integral_smul hh.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (h01 t).1]
  ring

lemma NAdm.deriv_mem {J : ℝ → ℝ} (hJ : NAdm M J) (t : ℝ) : deriv J t ∈ Icc (0:ℝ) 1 := by
  refine ⟨hJ.mono.deriv_nonneg, ?_⟩
  have := norm_deriv_le_of_lipschitz (x₀ := t) hJ.lipschitz
  rw [Real.norm_eq_abs, NNReal.coe_one] at this
  exact (le_abs_self _).trans this

lemma NAdm.ftc {J : ℝ → ℝ} (hJ : NAdm M J) (x : ℝ) : J x = ∫ t in (0:ℝ)..x, deriv J t := by
  rw [(hJ.lipschitz.lipschitzOnWith (s := uIcc 0 x)).absolutelyContinuousOnInterval.integral_deriv_eq_sub,
    hJ.zero, sub_zero]

lemma nadm_of_density (hM : 0 ≤ M) {h : ℝ → ℝ} (hh : Measurable h)
    (h01 : ∀ t, h t ∈ Icc (0:ℝ) 1) (hsupp : ∀ t, t ∉ Ioc 0 M → h t = 0) :
    NAdm M (fun x => ∫ t in (0:ℝ)..x, h t) where
  zero := intervalIntegral.integral_same
  mono := fun x y hxy => by
    show ∫ t in (0:ℝ)..x, h t ≤ ∫ t in (0:ℝ)..y, h t
    rw [← intervalIntegral.integral_add_adjacent_intervals (dens_ii hh h01 0 x)
      (dens_ii hh h01 x y)]
    have := intervalIntegral.integral_nonneg (μ := volume) hxy (fun t _ => (h01 t).1)
    linarith
  lip := fun x y hxy => by
    show (∫ t in (0:ℝ)..y, h t) - ∫ t in (0:ℝ)..x, h t ≤ y - x
    rw [intervalIntegral.integral_interval_sub_left (dens_ii hh h01 0 y) (dens_ii hh h01 0 x)]
    have := intervalIntegral.integral_mono_on hxy (dens_ii hh h01 x y) intervalIntegrable_const
      (fun t _ => (h01 t).2)
    simpa using this
  clamp := fun x => by
    show ∫ t in (0:ℝ)..x, h t = ∫ t in (0:ℝ)..(cl M x), h t
    rcases le_total x 0 with hx | hx
    · have e : cl M x = 0 := by unfold cl; rw [min_eq_left (hx.trans hM), max_eq_left hx]
      rw [e, intervalIntegral.integral_same]
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => ?_)]
      · simp
      · rw [uIcc_of_ge hx] at ht
        exact hsupp t (fun h' => by linarith [h'.1, ht.2])
    · rcases le_total x M with hxM | hxM
      · rw [cl_of_mem ⟨hx, hxM⟩]
      · have e : cl M x = M := by unfold cl; rw [min_eq_right hxM, max_eq_right hM]
        rw [e, ← intervalIntegral.integral_add_adjacent_intervals (dens_ii hh h01 0 M)
          (dens_ii hh h01 M x)]
        have : ∫ t in M..x, h t = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
          · simp
          · exact Eventually.of_forall fun t ht => by
              rw [uIoc_of_le hxM] at ht
              exact hsupp t (fun h' => by linarith [h'.2, ht.1])
        rw [this, add_zero]

/-- the layer-cake/density formula for the premium: `E c(X) = ∫_0^M P(X>t) h(t) dt` -/
lemma integral_density {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) (hM : 0 ≤ M)
    {h : ℝ → ℝ} (hh : Measurable h) (h01 : ∀ t, h t ∈ Icc (0:ℝ) 1) {c : ℝ → ℝ}
    (hcdef : ∀ x, c x = ∫ t in (0:ℝ)..x, h t) (hm : Monotone c) (hc : Continuous c) :
    ∫ ω, c (X ω) ∂μ = ∫ t in (0:ℝ)..M, μ.real {ω | t < X ω} * h t := by
  have hid : IsDist id := ⟨monotoneOn_id, rfl, rfl⟩
  have hc0 : c 0 = 0 := by rw [hcdef]; exact intervalIntegral.integral_same
  have hcM : c M ≤ M := by
    rw [hcdef]
    have := intervalIntegral.integral_mono_on hM (dens_ii hh h01 0 M) intervalIntegrable_const
      (fun t _ => (h01 t).2)
    simpa using this
  have hnn : ∀ ω, 0 ≤ c (X ω) := fun ω => hc0 ▸ hm (hXM ω).1
  have hle : ∀ ω, c (X ω) ≤ M := fun ω => (hm (hXM ω).2).trans hcM
  have hint : Integrable (fun ω => c (X ω)) μ :=
    Integrable.of_bound (hc.measurable.comp hX).aestronglyMeasurable M
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]; exact hle ω)
  rw [Integrable.integral_eq_integral_meas_lt hint (Eventually.of_forall hnn),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun t ht => ?_)]
  · rw [← intervalIntegral.integral_of_le hM]
    have := rhoF_eq_Tc μ hid X hM hXM hm hc hc0 hcM
    rw [Tc_density μ X hM hh h01 hcdef hm hc] at this
    simp only [rhoF, id] at this
    exact this
  · obtain ⟨ht0, ht1⟩ := ht
    have htM : M < t := by
      simp only [mem_Ioi] at ht0; simp only [mem_Ioc, not_and, not_le] at ht1; exact ht1 ht0
    have : {ω | t < c (X ω)} = ∅ := by
      ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]; linarith [hle ω]
    rw [this, measureReal_empty]

lemma Tc_add' {f : ℝ → ℝ} (hf : IsDist f) (V : Ω → ℝ) (B : ℝ) {c c1 c2 : ℝ → ℝ}
    (hsum : ∀ v, c v = c1 v + c2 v) (m : Monotone c) (k : Continuous c) (m1 : Monotone c1)
    (k1 : Continuous c1) (m2 : Monotone c2) (k2 : Continuous c2) :
    Tc μ f V B c m k = Tc μ f V B c1 m1 k1 + Tc μ f V B c2 m2 k2 := by
  have e : c = fun v => ((1:ℝ≥0):ℝ) * c1 v + ((1:ℝ≥0):ℝ) * c2 v := by
    funext v; rw [hsum v]; simp
  have m' := e ▸ m
  have k' := e ▸ k
  rw [Tc_congr μ f V B e m k m' k', Tc_add μ hf V B m1 k1 m2 k2 1 1 m' k']
  simp

/-! ## The no-default optimum `I_0` -/

/-- `m_0(t) = (1+ρ) S_X(t) - f(S_X(t))` -/
noncomputable def m0 (f : ℝ → ℝ) (ρ : ℝ) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  (1 + ρ) * μ.real {ω | t < X ω} - f (μ.real {ω | t < X ω})

/-- cession set of the no-default optimum -/
def F0 (f : ℝ → ℝ) (M ρ : ℝ) (X : Ω → ℝ) : Set ℝ := Ioc 0 M ∩ {t | m0 μ f ρ X t ≤ 0}

/-- the no-default optimum `I_0(x) = ∫_0^x 1{m_0 ≤ 0}` (sign rule with `Y ≡ 1`; full cover
where `m_0 ≤ 0`) -/
noncomputable def I0 (f : ℝ → ℝ) (M ρ : ℝ) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, (F0 μ f M ρ X).indicator 1 t

/-- the no-default cost `ρ_f(X - J(X)) + (1+ρ) E J(X)` -/
noncomputable def cost0X (f : ℝ → ℝ) (M ρ : ℝ) (X : Ω → ℝ) (J : ℝ → ℝ) : ℝ :=
  rhoF μ f M (fun ω => X ω - J (X ω)) + premX μ ρ X J

lemma S_meas (X : Ω → ℝ) : Measurable (fun t => μ.real {ω | t < X ω}) :=
  Antitone.measurable fun s t h => measureReal_mono (fun ω (hω : t < X ω) => lt_of_le_of_lt h hω)

lemma m0_meas {f : ℝ → ℝ} (hf : IsDist f) (ρ : ℝ) (X : Ω → ℝ) : Measurable (m0 μ f ρ X) :=
  (measurable_const.mul (S_meas μ X)).sub (surv_anti μ hf X).measurable

lemma m0_abs {f : ℝ → ℝ} (hf : IsDist f) {ρ : ℝ} (hρ : 0 ≤ ρ) (X : Ω → ℝ) (t : ℝ) :
    |m0 μ f ρ X t| ≤ (1 + ρ) + 1 := by
  unfold m0
  have h1 := surv_mem μ X t
  have h2 := hf.nonneg (surv_mem μ X t)
  have h3 := hf.le_one (surv_mem μ X t)
  have h4 : (1 + ρ) * μ.real {ω | t < X ω} ≤ (1 + ρ) := by nlinarith [h1.2]
  have h5 : 0 ≤ (1 + ρ) * μ.real {ω | t < X ω} := by nlinarith [h1.1]
  rw [abs_le]; constructor <;> linarith

/-- Representation of the no-default cost of a contract with density `h`:
`cost0(c) = ρ_f(X) + ∫_0^M m_0 h` (here `ρ_f(X)` appears as `Tc (cl M)`). -/
lemma cost0X_rep {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 ≤ M) {ρ : ℝ} {X : Ω → ℝ}
    (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) {c h : ℝ → ℝ} (hc : NAdm M c)
    (hh : Measurable h) (h01 : ∀ t, h t ∈ Icc (0:ℝ) 1) (hcdef : ∀ x, c x = ∫ t in (0:ℝ)..x, h t) :
    cost0X μ f M ρ X c = Tc μ f X M (cl M) (cl_mono M) (cl_cont M)
      + ∫ t in (0:ℝ)..M, m0 μ f ρ X t * h t := by
  set c1 : ℝ → ℝ := fun x => cl M x - c x with hc1
  have m1 : Monotone c1 := by
    intro x y hxy
    have := hc.lip (cl M x) (cl M y) (cl_mono M hxy)
    rw [← hc.clamp x, ← hc.clamp y] at this
    show cl M x - c x ≤ cl M y - c y
    linarith
  have k1 : Continuous c1 := (cl_cont M).sub hc.cont
  have h10 : c1 0 = 0 := by simp only [hc1, cl_zero hM, hc.zero, sub_zero]
  have h1M : c1 M ≤ M := by
    simp only [hc1, cl_self hM]; linarith [hc.nonneg M]
  have hr : rhoF μ f M (fun ω => X ω - c (X ω)) = Tc μ f X M c1 m1 k1 := by
    rw [← rhoF_eq_Tc μ hf X hM hXM m1 k1 h10 h1M]
    congr 1; funext ω; simp only [hc1, cl_of_mem (hXM ω)]
  have hsum := Tc_add' μ hf X M (c := cl M) (fun v => by simp only [hc1]; ring) (cl_mono M)
    (cl_cont M) m1 k1 hc.mono hc.cont
  have hT := Tc_density μ (f := f) X hM hh h01 hcdef hc.mono hc.cont
  have hP : premX μ ρ X c = (1 + ρ) * ∫ t in (0:ℝ)..M, μ.real {ω | t < X ω} * h t := by
    unfold premX; rw [integral_density μ hX hXM hM hh h01 hcdef hc.mono hc.cont]
  have i1 : IntervalIntegrable (fun t => μ.real {ω | t < X ω} * h t) volume 0 M :=
    ii_of_bound (F := fun t => μ.real {ω | t < X ω} * h t) ((S_meas μ X).mul hh) (C := 1) (fun t => by
      try dsimp only
      rw [abs_mul, abs_of_nonneg (surv_mem μ X t).1, abs_of_nonneg (h01 t).1]
      exact mul_le_one₀ (surv_mem μ X t).2 (h01 t).1 (h01 t).2) 0 M
  have i2 : IntervalIntegrable (fun t => f (μ.real {ω | t < X ω}) * h t) volume 0 M :=
    ii_of_bound (F := fun t => f (μ.real {ω | t < X ω}) * h t) ((surv_anti μ hf X).measurable.mul hh) (C := 1) (fun t => by
      try dsimp only
      rw [abs_mul, abs_of_nonneg (hf.nonneg (surv_mem μ X t)), abs_of_nonneg (h01 t).1]
      exact mul_le_one₀ (hf.le_one (surv_mem μ X t)) (h01 t).1 (h01 t).2) 0 M
  have hm : ∫ t in (0:ℝ)..M, m0 μ f ρ X t * h t
      = (1 + ρ) * (∫ t in (0:ℝ)..M, μ.real {ω | t < X ω} * h t)
        - ∫ t in (0:ℝ)..M, f (μ.real {ω | t < X ω}) * h t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i1.const_mul _) i2]
    congr 1; funext t; unfold m0; ring
  unfold cost0X
  rw [hr, hP, hm]
  linarith

lemma F0_meas {f : ℝ → ℝ} (hf : IsDist f) (ρ : ℝ) (X : Ω → ℝ) : MeasurableSet (F0 μ f M ρ X) :=
  measurableSet_Ioc.inter (measurableSet_le (m0_meas μ hf ρ X) measurable_const)

lemma ind_mem {s : Set ℝ} {u : ℝ → ℝ} (hu : ∀ t, u t ∈ Icc (0:ℝ) 1) (t : ℝ) :
    s.indicator u t ∈ Icc (0:ℝ) 1 := by
  by_cases ht : t ∈ s
  · rw [indicator_of_mem ht]; exact hu t
  · rw [indicator_of_notMem ht]; exact ⟨le_rfl, zero_le_one⟩

lemma I0_nadm {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 ≤ M) (ρ : ℝ) (X : Ω → ℝ) :
    NAdm M (I0 μ f M ρ X) :=
  nadm_of_density hM (measurable_const.indicator (F0_meas μ hf ρ X))
    (ind_mem (fun _ => ⟨zero_le_one, le_rfl⟩))
    (fun t ht => indicator_of_notMem (fun h' => ht h'.1) _)

/-- **`I_0` is a no-default optimum** among all admissible contracts (any distortion `f`). -/
theorem I0_optimal {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 < M) {ρ : ℝ} (hρ : 0 ≤ ρ) {X : Ω → ℝ}
    (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) {J : ℝ → ℝ} (hJ : Adm M J) :
    cost0X μ f M ρ X (I0 μ f M ρ X) ≤ cost0X μ f M ρ X J := by
  have hM0 := hM.le
  have hnJ := hJ.nadm hM0
  have e : cost0X μ f M ρ X J = cost0X μ f M ρ X (nrm M J) := by
    have hc : ∀ ω, cl M (X ω) = X ω := fun ω => cl_of_mem (hXM ω)
    simp only [cost0X, premX, nrm, hc]
  have hh0 : Measurable ((F0 μ f M ρ X).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator (F0_meas μ hf ρ X)
  rw [e, cost0X_rep μ hf hM0 hX hXM (I0_nadm μ hf hM0 ρ X) hh0
      (ind_mem (fun _ => ⟨zero_le_one, le_rfl⟩)) (fun x => rfl),
    cost0X_rep μ hf hM0 hX hXM hnJ (measurable_deriv _) hnJ.deriv_mem hnJ.ftc]
  refine add_le_add le_rfl ?_
  have hb : ∀ t, |m0 μ f ρ X t| ≤ (1 + ρ) + 1 := m0_abs μ hf hρ X
  rw [intervalIntegral.integral_of_le hM0, intervalIntegral.integral_of_le hM0]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc (fun t ht => ?_)
  · exact (ii_of_bound (F := fun t => m0 μ f ρ X t * (F0 μ f M ρ X).indicator 1 t)
      ((m0_meas μ hf ρ X).mul hh0) (C := (1 + ρ) + 1) (fun t => by
      try dsimp only
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by
        have := ind_mem (s := F0 μ f M ρ X) (u := (1 : ℝ → ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩) t
        rw [abs_of_nonneg this.1]; exact this.2)).trans (hb t)) 0 M).1
  · exact (ii_of_bound (F := fun t => m0 μ f ρ X t * deriv (nrm M J) t)
      ((m0_meas μ hf ρ X).mul (measurable_deriv _)) (C := (1 + ρ) + 1)
      (fun t => by
        try dsimp only
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (by
          rw [abs_of_nonneg (hnJ.deriv_mem t).1]; exact (hnJ.deriv_mem t).2)).trans (hb t)) 0 M).1
  · have hd := hnJ.deriv_mem t
    by_cases hm : m0 μ f ρ X t ≤ 0
    · rw [indicator_of_mem (show t ∈ F0 μ f M ρ X from ⟨ht, hm⟩)]
      simp only [Pi.one_apply, mul_one]
      nlinarith [hd.2]
    · rw [indicator_of_notMem (fun h' => hm h'.2), mul_zero]
      exact mul_nonneg (lt_of_not_ge hm).le hd.1

/-! ## The mean-field equilibrium lies below `I_0` -/

theorem below_core {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 < M) {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (ha : 0 < a) {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) {I : ℝ → ℝ}
    (hI : NAdm M I)
    (hbest : ∀ J, NAdm M J → costMF μ f M ρ a X I I ≤ costMF μ f M ρ a X I J) :
    (∀ x y, 0 ≤ x → x ≤ y → y ≤ M → I y - I x ≤ I0 μ f M ρ X y - I0 μ f M ρ X x) ∧
    (∀ᵐ t, t ∈ Ioc 0 M → 0 < m0 μ f ρ X t → deriv I t = 0) := by
  have hM0 := hM.le
  set E : Set ℝ := Ioc 0 M ∩ {t | 0 < m0 μ f ρ X t} with hE
  have hEm : MeasurableSet E :=
    measurableSet_Ioc.inter (measurableSet_lt measurable_const (m0_meas μ hf ρ X))
  have hFm := F0_meas μ hf ρ X (M := M)
  set g : ℝ → ℝ := E.indicator (deriv I) with hg
  set h2 : ℝ → ℝ := (F0 μ f M ρ X).indicator (deriv I) with hh2
  have gm : Measurable g := (measurable_deriv _).indicator hEm
  have h2m : Measurable h2 := (measurable_deriv _).indicator hFm
  have g01 : ∀ t, g t ∈ Icc (0:ℝ) 1 := ind_mem hI.deriv_mem
  have h201 : ∀ t, h2 t ∈ Icc (0:ℝ) 1 := ind_mem hI.deriv_mem
  set D : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, g t with hD
  set J : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, h2 t with hJ
  have hDn : NAdm M D := nadm_of_density hM0 gm g01
    (fun t ht => indicator_of_notMem (fun h' => ht h'.1) _)
  have hJn : NAdm M J := nadm_of_density hM0 h2m h201
    (fun t ht => indicator_of_notMem (fun h' => ht h'.1) _)
  -- I = J + D
  have hsplit : ∀ x, I x = J x + D x := by
    have key : ∀ y ∈ Icc 0 M, I y = J y + D y := by
      intro y hy
      rw [hI.ftc y]
      simp only [hJ, hD]
      rw [← intervalIntegral.integral_add (dens_ii h2m h201 0 y) (dens_ii gm g01 0 y)]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hy.1] at ht
      have htM : t ∈ Ioc 0 M := ⟨ht.1, ht.2.trans hy.2⟩
      by_cases hm : m0 μ f ρ X t ≤ 0
      · rw [hh2, hg, indicator_of_mem (show t ∈ F0 μ f M ρ X from ⟨htM, hm⟩),
          indicator_of_notMem (fun h' => by have := h'.2; simp only [mem_setOf_eq] at this; linarith),
          add_zero]
      · rw [hh2, hg, indicator_of_notMem (fun h' => hm h'.2),
          indicator_of_mem (show t ∈ E from ⟨htM, lt_of_not_ge hm⟩), zero_add]
    intro x
    rw [hI.clamp x, hJn.clamp x, hDn.clamp x]
    exact key _ (cl_mem hM0 x)
  -- the four retained-loss profiles
  have hφ1 := phiMF_le_one μ hρ ha hI (X := X)
  have hφa := phiMF_anti μ hρ ha hI (X := X)
  have hφc := phiMF_cont μ hρ ha hI (X := X)
  set Bf : ℝ → ℝ := fun x => (1 - phiMF μ ρ a X I x) * D x with hBf
  have mB : Monotone Bf := fun x y hxy =>
    mul_le_mul (by linarith [hφa hxy]) (hDn.mono hxy) (hDn.nonneg x) (by linarith [hφ1 y])
  have kB : Continuous Bf := (continuous_const.sub hφc).mul hDn.cont
  have mA := ret_mono μ hρ ha hI hJn (X := X)
  have kA := ret_cont μ hρ ha hI hJn (X := X)
  have mC := ret_mono μ hρ ha hI hI (X := X)
  have kC := ret_cont μ hρ ha hI hI (X := X)
  have hABCD : ∀ v, ret μ M ρ a X I J v + Bf v = ret μ M ρ a X I I v + D v := by
    intro v; simp only [ret, hBf, hsplit v]; ring
  have mAB : Monotone (fun v => ret μ M ρ a X I J v + Bf v) := mA.add mB
  have kAB : Continuous (fun v => ret μ M ρ a X I J v + Bf v) := kA.add kB
  have t1 := Tc_add' μ hf X M (c := fun v => ret μ M ρ a X I J v + Bf v) (fun v => rfl)
    mAB kAB mA kA mB kB
  have t2 := Tc_add' μ hf X M (c := fun v => ret μ M ρ a X I J v + Bf v) hABCD
    mAB kAB mC kC hDn.mono hDn.cont
  have tB := Tc_nonneg μ hf X M mB kB
  have tD := Tc_density μ (f := f) X hM0 gm g01 (fun x => rfl) hDn.mono hDn.cont
  have cA := costMF_eq_Tc μ hρ ha hI hJn hf hM0 hXM
  have cC := costMF_eq_Tc μ hρ ha hI hI hf hM0 hXM
  have hP : premX μ ρ X I = premX μ ρ X J
      + (1 + ρ) * ∫ t in (0:ℝ)..M, μ.real {ω | t < X ω} * g t := by
    unfold premX
    rw [← integral_density μ hX hXM hM0 gm g01 (fun x => rfl) hDn.mono hDn.cont]
    have : (fun ω => I (X ω)) = fun ω => J (X ω) + D (X ω) := funext fun ω => hsplit _
    rw [this, integral_add (hJn.integrable μ hM0 hX) (hDn.integrable μ hM0 hX)]
    ring
  have hb := hbest J hJn
  rw [cA, cC] at hb
  -- ∫ m0 g ≤ 0
  have i1 : IntervalIntegrable (fun t => μ.real {ω | t < X ω} * g t) volume 0 M :=
    ii_of_bound (F := fun t => μ.real {ω | t < X ω} * g t) ((S_meas μ X).mul gm) (C := 1) (fun t => by
      try dsimp only
      rw [abs_mul, abs_of_nonneg (surv_mem μ X t).1, abs_of_nonneg (g01 t).1]
      exact mul_le_one₀ (surv_mem μ X t).2 (g01 t).1 (g01 t).2) 0 M
  have i2 : IntervalIntegrable (fun t => f (μ.real {ω | t < X ω}) * g t) volume 0 M :=
    ii_of_bound (F := fun t => f (μ.real {ω | t < X ω}) * g t) ((surv_anti μ hf X).measurable.mul gm) (C := 1) (fun t => by
      try dsimp only
      rw [abs_mul, abs_of_nonneg (hf.nonneg (surv_mem μ X t)), abs_of_nonneg (g01 t).1]
      exact mul_le_one₀ (hf.le_one (surv_mem μ X t)) (g01 t).1 (g01 t).2) 0 M
  have hm : ∫ t in (0:ℝ)..M, m0 μ f ρ X t * g t
      = (1 + ρ) * (∫ t in (0:ℝ)..M, μ.real {ω | t < X ω} * g t)
        - ∫ t in (0:ℝ)..M, f (μ.real {ω | t < X ω}) * g t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i1.const_mul _) i2]
    congr 1; funext t; unfold m0; ring
  have hle : ∫ t in (0:ℝ)..M, m0 μ f ρ X t * g t ≤ 0 := by
    rw [hm, ← tD]; linarith
  have hnn : ∀ t, 0 ≤ m0 μ f ρ X t * g t := by
    intro t
    by_cases ht : t ∈ E
    · rw [hg, indicator_of_mem ht]; exact mul_nonneg ht.2.le (hI.deriv_mem t).1
    · rw [hg, indicator_of_notMem ht, mul_zero]
  have hmg_int : IntervalIntegrable (fun t => m0 μ f ρ X t * g t) volume 0 M :=
    ii_of_bound (F := fun t => m0 μ f ρ X t * g t) ((m0_meas μ hf ρ X).mul gm) (C := (1 + ρ) + 1) (fun t => by
      try dsimp only
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by
        rw [abs_of_nonneg (g01 t).1]; exact (g01 t).2)).trans (m0_abs μ hf hρ X t)) 0 M
  have hzero : ∫ t in (0:ℝ)..M, m0 μ f ρ X t * g t = 0 :=
    le_antisymm hle (intervalIntegral.integral_nonneg hM0 (fun t _ => hnn t))
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hM0
    (Eventually.of_forall hnn) hmg_int).1 hzero
  have hg0 : ∀ᵐ t ∂(volume.restrict (Ioc 0 M)), g t = 0 := by
    filter_upwards [hae] with t ht
    by_cases hE' : t ∈ E
    · have hpos := hE'.2
      have : m0 μ f ρ X t * g t = 0 := ht
      rcases mul_eq_zero.1 this with h | h
      · simp only [mem_setOf_eq] at hpos; linarith
      · exact h
    · rw [hg, indicator_of_notMem hE']
  have hD0 : ∀ x ∈ Icc 0 M, D x = 0 := by
    intro x hx
    show ∫ t in (0:ℝ)..x, g t = 0
    rw [intervalIntegral.integral_of_le hx.1]
    exact integral_eq_zero_of_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hx.2) hg0)
  have hh0 : Measurable ((F0 μ f M ρ X).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator hFm
  have h001 := ind_mem (s := F0 μ f M ρ X) (u := (1 : ℝ → ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩)
  refine ⟨fun x y hx hxy hy => ?_, ?_⟩
  · rw [hsplit x, hsplit y, hD0 x ⟨hx, hxy.trans hy⟩, hD0 y ⟨hx.trans hxy, hy⟩]
    simp only [add_zero, hJ, I0]
    rw [intervalIntegral.integral_interval_sub_left (dens_ii h2m h201 0 y) (dens_ii h2m h201 0 x),
      intervalIntegral.integral_interval_sub_left
        (dens_ii hh0 h001 0 y)
        (dens_ii hh0 h001 0 x)]
    refine intervalIntegral.integral_mono_on hxy (dens_ii h2m h201 x y)
      (dens_ii hh0 h001 x y)
      (fun t _ => ?_)
    exact indicator_le_indicator (hI.deriv_mem t).2
  · rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hg0, ae_restrict_mem measurableSet_Ioc] with t ht htI hpos
    have hE' : t ∈ E := ⟨htI, hpos⟩
    rw [hg, indicator_of_mem hE'] at ht
    exact ht

end InsB56

#print axioms InsB56.I0_optimal
#print axioms InsB56.below_core
