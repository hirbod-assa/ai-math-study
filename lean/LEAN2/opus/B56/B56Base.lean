/-
ins:prop:B56 (b), base module: distortions, the 1-Lipschitz property of rho_f for the sup
distance, the Stieltjes representation rho_f(c(X)) = ∫ f(P(X>v)) dc(v) for monotone continuous c
(copied, with the distortion as a plain function, from ins/insthmA1A2.lean, lemmas st,
countable_flat, push_st, Tc, rho_comp, Tc_add), admissible contracts, the mean-field recovery
phi_I(x) = min{1, (a + P(I))/I(x)} and the mean-field cost; joint Lipschitz estimate of the
mean-field cost and its affinity in the own contract.
-/
import InsB56a

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace InsB56

/-! ## Distortions -/

/-- A distortion: nondecreasing on `[0,1]`, `f 0 = 0`, `f 1 = 1` (no continuity, no concavity). -/
structure IsDist (f : ℝ → ℝ) : Prop where
  mono : MonotoneOn f (Icc 0 1)
  zero : f 0 = 0
  one : f 1 = 1

lemma IsDist.nonneg {f : ℝ → ℝ} (hf : IsDist f) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ f u := by
  have := hf.mono (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩) hu hu.1
  rwa [hf.zero] at this

lemma IsDist.le_one {f : ℝ → ℝ} (hf : IsDist f) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : f u ≤ 1 := by
  have := hf.mono hu (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩) hu.2
  rwa [hf.one] at this

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma surv_mem (Z : Ω → ℝ) (s : ℝ) : μ.real {ω | s < Z ω} ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

lemma surv_anti {f : ℝ → ℝ} (hf : IsDist f) (Z : Ω → ℝ) :
    Antitone (fun s => f (μ.real {ω | s < Z ω})) := by
  intro s t h
  exact hf.mono (surv_mem μ Z t) (surv_mem μ Z s)
    (measureReal_mono (fun ω (hω : t < Z ω) => lt_of_le_of_lt h hω))

/-! ## rho_f is 1-Lipschitz for the sup distance -/

lemma rhoF_le_add {f : ℝ → ℝ} (hf : IsDist f) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {Z Z' : Ω → ℝ} (hle : ∀ ω, Z' ω ≤ Z ω + δ) :
    rhoF μ f M Z' ≤ rhoF μ f M Z + δ := by
  set F : ℝ → ℝ := fun s => f (μ.real {ω | s < Z ω}) with hF
  have hFa : Antitone F := surv_anti μ hf Z
  have hFi : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hFa.intervalIntegrable
  have hF1 : ∀ s, F s ≤ 1 := fun s => hf.le_one (surv_mem μ Z s)
  have hF0 : ∀ s, 0 ≤ F s := fun s => hf.nonneg (surv_mem μ Z s)
  have hsh : Antitone (fun s => F (s - δ)) := fun s t h => hFa (by linarith)
  have step : rhoF μ f M Z' ≤ ∫ s in (0:ℝ)..M, F (s - δ) := by
    unfold rhoF
    refine intervalIntegral.integral_mono_on hM (surv_anti μ hf Z').intervalIntegrable
      hsh.intervalIntegrable (fun s _ => ?_)
    refine hf.mono (surv_mem μ Z' s) (surv_mem μ Z (s - δ)) (measureReal_mono ?_)
    intro ω (hω : s < Z' ω)
    show s - δ < Z ω
    linarith [hle ω]
  rw [intervalIntegral.integral_comp_sub_right F δ] at step
  have e1 : ∫ u in (0 - δ)..(M - δ), F u
      = (∫ u in (0 - δ)..0, F u) + ∫ u in (0:ℝ)..(M - δ), F u :=
    (intervalIntegral.integral_add_adjacent_intervals (hFi _ _) (hFi _ _)).symm
  have e2 : ∫ u in (0:ℝ)..M, F u = (∫ u in (0:ℝ)..(M - δ), F u) + ∫ u in (M - δ)..M, F u :=
    (intervalIntegral.integral_add_adjacent_intervals (hFi _ _) (hFi _ _)).symm
  have b1 : ∫ u in (0 - δ)..0, F u ≤ δ := by
    have : ∫ u in (0 - δ)..0, F u ≤ ∫ u in (0 - δ)..0, (1:ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hFi _ _) intervalIntegrable_const
        (fun u _ => hF1 u)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    linarith
  have b2 : 0 ≤ ∫ u in (M - δ)..M, F u :=
    intervalIntegral.integral_nonneg (by linarith) (fun u _ => hF0 u)
  have : rhoF μ f M Z = ∫ u in (0:ℝ)..M, F u := rfl
  linarith

lemma rhoF_abs_sub_le {f : ℝ → ℝ} (hf : IsDist f) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {Z Z' : Ω → ℝ} (h : ∀ ω, |Z ω - Z' ω| ≤ δ) :
    |rhoF μ f M Z - rhoF μ f M Z'| ≤ δ := by
  rw [abs_sub_le_iff]
  constructor
  · have := rhoF_le_add μ hf hM hδ (Z := Z') (Z' := Z)
      (fun ω => by linarith [(abs_sub_le_iff.1 (h ω)).1])
    linarith
  · have := rhoF_le_add μ hf hM hδ (Z := Z) (Z' := Z')
      (fun ω => by linarith [(abs_sub_le_iff.1 (h ω)).2])
    linarith

lemma rhoF_cut {f : ℝ → ℝ} (hf : IsDist f) {Z : Ω → ℝ} {N M : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M)
    (hZ : ∀ᵐ ω ∂μ, Z ω ≤ N) : rhoF μ f M Z = rhoF μ f N Z := by
  unfold rhoF
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s => f (μ.real {ω | s < Z ω})) volume a b :=
    fun a b => (surv_anti μ hf Z).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 N) (hi N M)]
  have : ∫ s in N..M, f (μ.real {ω | s < Z ω}) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le hNM] at hs
      have : μ {ω | s < Z ω} = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hZ)
        intro ω hω h
        exact absurd (lt_of_le_of_lt hs.1 hω) (not_lt.mpr h)
      simp [measureReal_def, this, hf.zero]
  rw [this, add_zero]


def st (c : ℝ → ℝ) (hm : Monotone c) (hc : Continuous c) : StieltjesFunction ℝ :=
  ⟨c, hm, fun _ => hc.continuousWithinAt⟩

lemma countable_flat {c : ℝ → ℝ} (hm : Monotone c) :
    (c '' {v | ∃ w, v < w ∧ c w = c v}).Countable := by
  have key : ∀ y ∈ c '' {v | ∃ w, v < w ∧ c w = c v}, ∃ q : ℚ, c q = y := by
    rintro y ⟨v, ⟨w, hvw, h⟩, rfl⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hvw
    exact ⟨q, le_antisymm (h ▸ hm h2.le) (hm h1.le)⟩
  choose q hq using key
  have : Countable (c '' {v | ∃ w, v < w ∧ c w = c v}) :=
    Function.Injective.countable (f := fun y => q y.1 y.2) (fun a b hab => by
      apply Subtype.ext
      rw [← hq a.1 a.2, ← hq b.1 b.2]
      exact congrArg (fun r : ℚ => c r) hab)
  exact this

lemma push_st {c : ℝ → ℝ} (hm : Monotone c) (hc : Continuous c) {B : ℝ} (hB : 0 ≤ B) :
    Measure.map c ((st c hm hc).measure.restrict (Ioc 0 B))
      = volume.restrict (Ioc (c 0) (c B)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (c 0) (c B))) := inferInstance
  refine (Measure.ext_of_Iic _ _ (fun s => ?_)).symm
  rw [Measure.map_apply hc.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic,
    Measure.restrict_apply (hc.measurable measurableSet_Iic)]
  rcases lt_or_ge s (c 0) with h0 | h0
  · have e1 : Iic s ∩ Ioc (c 0) (c B) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    have e2 : c ⁻¹' Iic s ∩ Ioc 0 B = ∅ := by
      ext v; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2, _⟩
      have := hm h2.le; linarith
    simp [e1, e2]
  -- the largest point of [0,B] with c v ≤ s
  set T := Icc 0 B ∩ c ⁻¹' Iic s with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
  have hTne : T.Nonempty := ⟨0, ⟨le_rfl, hB⟩, h0⟩
  obtain ⟨t, ht⟩ := hTc.exists_isGreatest hTne
  have ht0 : 0 ≤ t := ht.1.1.1
  have htB : t ≤ B := ht.1.1.2
  have hts : c t ≤ s := ht.1.2
  have hct : c t = min s (c B) := by
    refine le_antisymm (le_min hts (hm htB)) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv, hcv⟩ := intermediate_value_Icc htB hc.continuousOn
      ⟨hlt.le, min_le_right _ _⟩
    have : v ∈ T := ⟨⟨le_trans ht0 hv.1, hv.2⟩, show c v ≤ s from hcv ▸ min_le_left _ _⟩
    have hvt : v = t := le_antisymm (ht.2 this) hv.1
    rw [hvt] at hcv
    exact absurd hcv hlt.ne
  have e1 : Iic s ∩ Ioc (c 0) (c B) = Ioc (c 0) (c t) := by
    rw [hct]; ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  have e2 : c ⁻¹' Iic s ∩ Ioc 0 B = Ioc 0 t := by
    ext v; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, ht.2 ⟨⟨h2.le, h3⟩, h1⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨le_trans (hm h2) hts, h1, le_trans h2 htB⟩
  rw [e1, e2, Real.volume_Ioc, StieltjesFunction.measure_Ioc]
  rfl

noncomputable def Tc (f : ℝ → ℝ) (V : Ω → ℝ) (B : ℝ) (c : ℝ → ℝ) (hm : Monotone c)
    (hc : Continuous c) : ℝ :=
  ∫ v in Ioc 0 B, f (μ.real {ω | v < V ω}) ∂(st c hm hc).measure

lemma rho_comp {f : ℝ → ℝ} (hf : IsDist f) (V : Ω → ℝ) {B : ℝ} (hB : 0 ≤ B) {c : ℝ → ℝ} (hm : Monotone c)
    (hc : Continuous c) (h0 : c 0 = 0) :
    rhoF μ f (c B) (fun ω => c (V ω)) = Tc μ f V B c hm hc := by
  have hcB : 0 ≤ c B := h0 ▸ hm hB
  unfold rhoF Tc
  rw [intervalIntegral.integral_of_le hcB]
  have hp := push_st hm hc hB
  rw [h0] at hp
  rw [← hp, integral_map hc.measurable.aemeasurable
    ((surv_anti μ hf _).measurable.aestronglyMeasurable)]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  set E := {v : ℝ | ∃ w, v < w ∧ c w = c v} with hE
  have hnull : (st c hm hc).measure E = 0 := by
    have hcount := countable_flat hm
    rw [← hE] at hcount
    have : (st c hm hc).measure (c ⁻¹' (c '' E)) = 0 := by
      have hz : ∀ y : ℝ, (st c hm hc).measure (c ⁻¹' {y}) = 0 := by
        intro y
        -- every compact piece of a level set has measure zero
        have : ∀ n : ℕ, (st c hm hc).measure (c ⁻¹' {y} ∩ Icc (-(n:ℝ)) n) = 0 := by
          intro n
          set L := c ⁻¹' {y} ∩ Icc (-(n:ℝ)) n with hL
          rcases L.eq_empty_or_nonempty with he | hne
          · rw [he, measure_empty]
          have hLc : IsCompact L := isCompact_Icc.inter_left (isClosed_singleton.preimage hc)
          obtain ⟨a, ha⟩ := hLc.exists_isLeast hne
          obtain ⟨b, hb⟩ := hLc.exists_isGreatest hne
          have hsub : L ⊆ Icc a b := fun v hv => ⟨ha.2 hv, hb.2 hv⟩
          refine measure_mono_null hsub ?_
          rw [StieltjesFunction.measure_Icc]
          have h1 : (st c hm hc : ℝ → ℝ) b = y := hb.1.1
          have h2 : Function.leftLim (st c hm hc) a = y := by
            rw [ContinuousWithinAt.leftLim_eq]
            · exact ha.1.1
            · exact hc.continuousWithinAt
          rw [h1, h2, sub_self, ENNReal.ofReal_zero]
        have hU : c ⁻¹' {y} = ⋃ n : ℕ, c ⁻¹' {y} ∩ Icc (-(n:ℝ)) n := by
          ext v
          simp only [mem_iUnion, mem_inter_iff]
          constructor
          · intro hv
            obtain ⟨n, hn⟩ := exists_nat_ge |v|
            exact ⟨n, hv, abs_le.mp hn⟩
          · rintro ⟨_, hv, _⟩; exact hv
        rw [hU]
        exact measure_iUnion_null this
      have : c ⁻¹' (c '' E) = ⋃ y ∈ c '' E, c ⁻¹' {y} := by
        ext v
        simp only [mem_preimage, mem_image, mem_iUnion, mem_singleton_iff, exists_prop]
        constructor
        · rintro ⟨x, h1, h2⟩; exact ⟨_, ⟨x, h1, rfl⟩, h2.symm⟩
        · rintro ⟨y, ⟨x, h1, h2⟩, h3⟩; exact ⟨x, h1, h2.trans h3.symm⟩
      rw [this]
      exact (measure_biUnion_null_iff hcount).mpr (fun y _ => hz y)
    exact measure_mono_null (subset_preimage_image c E) this
  have : ∀ᵐ v ∂(st c hm hc).measure, v ∉ E := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [this] with v hv
  congr 2
  ext ω
  simp only [mem_ofPred_eq]
  constructor
  · intro h
    by_contra hle
    exact absurd (hm (not_lt.mp hle)) (not_le.mpr h)
  · intro h
    rcases (hm h.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd ⟨V ω, h, h'.symm⟩ hv

lemma Tc_add {f : ℝ → ℝ} (hf : IsDist f) (V : Ω → ℝ) (B : ℝ) {c1 c2 : ℝ → ℝ} (m1 : Monotone c1) (k1 : Continuous c1)
    (m2 : Monotone c2) (k2 : Continuous c2) (a b : NNReal)
    (m : Monotone (fun v => a * c1 v + b * c2 v)) (k : Continuous (fun v => a * c1 v + b * c2 v)) :
    Tc μ f V B _ m k = a * Tc μ f V B c1 m1 k1 + b * Tc μ f V B c2 m2 k2 := by
  have e : st _ m k = a • st c1 m1 k1 + b • st c2 m2 k2 := by
    refine StieltjesFunction.ext (fun x => ?_)
    rfl
  unfold Tc
  rw [e, StieltjesFunction.measure_add, StieltjesFunction.measure_smul,
    StieltjesFunction.measure_smul, Measure.restrict_add, Measure.restrict_smul,
    Measure.restrict_smul]
  have hint : ∀ (c : ℝ → ℝ) (m : Monotone c) (k : Continuous c),
      Integrable (fun v => f (μ.real {ω | v < V ω})) ((st c m k).measure.restrict (Ioc 0 B)) := by
    intro c m k
    haveI : IsFiniteMeasure ((st c m k).measure.restrict (Ioc 0 B)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound (surv_anti μ hf V).measurable.aestronglyMeasurable 1
      (Eventually.of_forall (fun v => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg (surv_mem μ V v))]
    exact hf.le_one (surv_mem μ V v)
  rw [integral_add_measure ((hint c1 m1 k1).smul_measure_nnreal)
    ((hint c2 m2 k2).smul_measure_nnreal)]
  have h1 : ∀ (r : NNReal) (ν : Measure ℝ) (g : ℝ → ℝ), ∫ x, g x ∂(r • ν) = r * ∫ x, g x ∂ν := by
    intro r ν g
    rw [integral_smul_nnreal_measure]
    rfl
  rw [h1, h1]

/-! ## MIFs, indemnities, comonotonicity -/

lemma Tc_congr (f : ℝ → ℝ) (V : Ω → ℝ) (B : ℝ) {c c' : ℝ → ℝ} (h : c = c') (hm : Monotone c)
    (hc : Continuous c) (hm' : Monotone c') (hc' : Continuous c') :
    Tc μ f V B c hm hc = Tc μ f V B c' hm' hc' := by
  subst h; rfl

lemma Tc_nonneg {f : ℝ → ℝ} (hf : IsDist f) (V : Ω → ℝ) (B : ℝ) {c : ℝ → ℝ} (hm : Monotone c)
    (hc : Continuous c) : 0 ≤ Tc μ f V B c hm hc :=
  integral_nonneg fun v => hf.nonneg (surv_mem μ V v)

/-- `rho_f(c(X)) = ∫_{(0,M]} f(P(X>v)) dc(v)` for monotone continuous `c` with `c 0 = 0`. -/
lemma rhoF_eq_Tc {f : ℝ → ℝ} (hf : IsDist f) (X : Ω → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ ω, X ω ∈ Icc 0 M) {c : ℝ → ℝ} (hm : Monotone c) (hc : Continuous c) (h0 : c 0 = 0)
    (hcM : c M ≤ M) :
    rhoF μ f M (fun ω => c (X ω)) = Tc μ f X M c hm hc := by
  have hc0 : 0 ≤ c M := h0 ▸ hm hM
  rw [← rho_comp μ hf X hM hm hc h0]
  exact rhoF_cut μ hf hc0 hcM (Eventually.of_forall fun ω => hm (hX ω).2)

/-! ## Contracts -/

/-- clamp to `[0,M]` -/
noncomputable def cl (M x : ℝ) : ℝ := max 0 (min x M)

lemma cl_mem {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : cl M x ∈ Icc 0 M :=
  ⟨le_max_left _ _, max_le hM (min_le_right _ _)⟩

lemma cl_nonneg (M x : ℝ) : 0 ≤ cl M x := le_max_left _ _

lemma cl_of_mem {M x : ℝ} (hx : x ∈ Icc 0 M) : cl M x = x := by
  unfold cl; rw [min_eq_left hx.2, max_eq_right hx.1]

lemma cl_mono (M : ℝ) : Monotone (cl M) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

lemma cl_lip (M : ℝ) {x y : ℝ} (h : x ≤ y) : cl M y - cl M x ≤ y - x := by
  unfold cl; simp only [max_def, min_def]; split_ifs <;> linarith

lemma cl_cont (M : ℝ) : Continuous (cl M) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma cl_zero {M : ℝ} (hM : 0 ≤ M) : cl M 0 = 0 := cl_of_mem ⟨le_rfl, hM⟩

lemma cl_self {M : ℝ} (hM : 0 ≤ M) : cl M M = M := cl_of_mem ⟨hM, le_rfl⟩

lemma cl_cl {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : cl M (cl M x) = cl M x := cl_of_mem (cl_mem hM x)

lemma cl_le_self {M x : ℝ} (hx : 0 ≤ x) : cl M x ≤ x := max_le hx (min_le_left _ _)

/-- The document's admissible indemnities `I : [0,M] → [0,M]`: `I 0 = 0`, `I` and `x - I x`
nondecreasing (on `[0,M]`; values off `[0,M]` are irrelevant). -/
def Adm (M : ℝ) (I : ℝ → ℝ) : Prop :=
  I 0 = 0 ∧ MonotoneOn I (Icc 0 M) ∧ MonotoneOn (fun x => x - I x) (Icc 0 M)

/-- Normalised admissible contracts: admissible and extended to `ℝ` by clamping. -/
structure NAdm (M : ℝ) (I : ℝ → ℝ) : Prop where
  zero : I 0 = 0
  mono : Monotone I
  lip : ∀ x y, x ≤ y → I y - I x ≤ y - x
  clamp : ∀ x, I x = I (cl M x)

/-- the normalisation of a contract -/
noncomputable def nrm (M : ℝ) (I : ℝ → ℝ) : ℝ → ℝ := fun x => I (cl M x)

variable {M : ℝ}

lemma NAdm.nonneg {I : ℝ → ℝ} (h : NAdm M I) (x : ℝ) : 0 ≤ I x := by
  rw [h.clamp x]
  have := h.mono (cl_nonneg M x)
  rwa [h.zero] at this

lemma NAdm.le_self {I : ℝ → ℝ} (h : NAdm M I) {x : ℝ} (hx : 0 ≤ x) : I x ≤ x := by
  have := h.lip 0 x hx
  rw [h.zero] at this
  linarith

lemma NAdm.le_M {I : ℝ → ℝ} (hM : 0 ≤ M) (h : NAdm M I) (x : ℝ) : I x ≤ M := by
  rw [h.clamp x]
  exact (h.le_self (cl_nonneg M x)).trans (cl_mem hM x).2

lemma NAdm.abs_sub {I : ℝ → ℝ} (h : NAdm M I) (x y : ℝ) : |I y - I x| ≤ |y - x| := by
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.2 (h.mono hxy)), abs_of_nonneg (sub_nonneg.2 hxy)]
    exact h.lip x y hxy
  · rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg (sub_nonneg.2 (h.mono hxy)),
      abs_of_nonneg (sub_nonneg.2 hxy)]
    exact h.lip y x hxy

lemma NAdm.lipschitz {I : ℝ → ℝ} (h : NAdm M I) : LipschitzWith 1 I :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm, abs_sub_comm x]
    exact h.abs_sub x y

lemma NAdm.cont {I : ℝ → ℝ} (h : NAdm M I) : Continuous I := h.lipschitz.continuous

lemma NAdm.meas {I : ℝ → ℝ} (h : NAdm M I) : Measurable I := h.mono.measurable

lemma Adm.nadm {I : ℝ → ℝ} (hM : 0 ≤ M) (h : Adm M I) : NAdm M (nrm M I) where
  zero := by simp only [nrm, cl_zero hM, h.1]
  mono := fun x y hxy => h.2.1 (cl_mem hM x) (cl_mem hM y) (cl_mono M hxy)
  lip := fun x y hxy => by
    have h1 := h.2.2 (cl_mem hM x) (cl_mem hM y) (cl_mono M hxy)
    have h2 := cl_lip M hxy
    simp only at h1
    show I (cl M y) - I (cl M x) ≤ y - x
    linarith
  clamp := fun x => by simp only [nrm, cl_cl hM]

lemma NAdm.adm {I : ℝ → ℝ} (h : NAdm M I) : Adm M I :=
  ⟨h.zero, fun x _ y _ hxy => h.mono hxy, fun x _ y _ hxy => by
    have := h.lip x y hxy
    show x - I x ≤ y - I y
    linarith⟩

lemma nrm_of_mem (I : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 M) : nrm M I x = I x := by
  simp only [nrm, cl_of_mem hx]

lemma NAdm.nrm_eq {I : ℝ → ℝ} (h : NAdm M I) : nrm M I = I := funext fun x => (h.clamp x).symm

lemma NAdm.comb {I1 I2 : ℝ → ℝ} (h1 : NAdm M I1) (h2 : NAdm M I2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : NAdm M (fun x => t * I1 x + (1 - t) * I2 x) where
  zero := by simp only [h1.zero, h2.zero, mul_zero, add_zero]
  mono := fun x y hxy => add_le_add (mul_le_mul_of_nonneg_left (h1.mono hxy) ht0)
    (mul_le_mul_of_nonneg_left (h2.mono hxy) (by linarith))
  lip := fun x y hxy => by
    have a1 := mul_le_mul_of_nonneg_left (h1.lip x y hxy) ht0
    have a2 := mul_le_mul_of_nonneg_left (h2.lip x y hxy) (by linarith : (0:ℝ) ≤ 1 - t)
    nlinarith
  clamp := fun x => by
    show t * I1 x + (1 - t) * I2 x = t * I1 (cl M x) + (1 - t) * I2 (cl M x)
    rw [← h1.clamp, ← h2.clamp]

/-! ## Premiums -/

/-- expected-value premium `(1+ρ) E I(X)` -/
noncomputable def premX (ρ : ℝ) (X : Ω → ℝ) (I : ℝ → ℝ) : ℝ := (1 + ρ) * μ[fun ω => I (X ω)]

lemma NAdm.integrable {I : ℝ → ℝ} (hM : 0 ≤ M) (h : NAdm M I) {X : Ω → ℝ} (hX : Measurable X) :
    Integrable (fun ω => I (X ω)) μ :=
  Integrable.of_bound (h.meas.comp hX).aestronglyMeasurable M (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _)]; exact h.le_M hM _)

lemma premX_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {I : ℝ → ℝ} (h : NAdm M I) (X : Ω → ℝ) :
    0 ≤ premX μ ρ X I :=
  mul_nonneg (by linarith) (integral_nonneg fun ω => h.nonneg _)

lemma premX_le {ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ) {I : ℝ → ℝ} (h : NAdm M I) {X : Ω → ℝ}
    (hX : Measurable X) : premX μ ρ X I ≤ (1 + ρ) * M := by
  unfold premX
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have : ∫ ω, I (X ω) ∂μ ≤ ∫ ω, M ∂μ :=
    integral_mono (h.integrable μ hM hX) (integrable_const M) (fun ω => h.le_M hM _)
  simpa using this

lemma premX_abs_sub {ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ) {I J : ℝ → ℝ} (hI : NAdm M I)
    (hJ : NAdm M J) {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) {δ : ℝ}
    (hd : ∀ x ∈ Icc 0 M, |I x - J x| ≤ δ) :
    |premX μ ρ X I - premX μ ρ X J| ≤ (1 + ρ) * δ := by
  unfold premX
  rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + ρ)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [← integral_sub (hI.integrable μ hM hX) (hJ.integrable μ hM hX)]
  calc |∫ ω, (I (X ω) - J (X ω)) ∂μ| ≤ ∫ ω, |I (X ω) - J (X ω)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, δ ∂μ := integral_mono (((hI.integrable μ hM hX).sub (hJ.integrable μ hM hX)).abs)
        (integrable_const δ) (fun ω => hd _ (hXM ω))
    _ = δ := by simp

/-! ## The mean-field recovery and cost -/

/-- The mean-field recovery `φ_I(x) = min{1, (a + P(I))/I(x)}` (fraction `1` if `I(x) = 0`). -/
noncomputable def phiMF (ρ a : ℝ) (X : Ω → ℝ) (I : ℝ → ℝ) (x : ℝ) : ℝ :=
  if I x = 0 then 1 else min 1 ((a + premX μ ρ X I) / I x)

/-- The mean-field cost of a player using `I'` when the population uses `I`:
`ρ_f(X - φ_I(X) I'(X)) + (1+ρ) E I'(X)`. -/
noncomputable def costMF (f : ℝ → ℝ) (M ρ a : ℝ) (X : Ω → ℝ) (I I' : ℝ → ℝ) : ℝ :=
  rhoF μ f M (fun ω => X ω - phiMF μ ρ a X I (X ω) * I' (X ω)) + premX μ ρ X I'

/-- A mean-field equilibrium: an admissible `I` that is a best reply (among all admissible
contracts) to its own recovery `φ_I`. -/
def IsMFE (f : ℝ → ℝ) (M ρ a : ℝ) (X : Ω → ℝ) (I : ℝ → ℝ) : Prop :=
  Adm M I ∧ ∀ I', Adm M I' → costMF μ f M ρ a X I I ≤ costMF μ f M ρ a X I I'

lemma costMF_nrm (f : ℝ → ℝ) (ρ a : ℝ) {X : Ω → ℝ} (hX : ∀ ω, X ω ∈ Icc 0 M) (I I' : ℝ → ℝ) :
    costMF μ f M ρ a X I I' = costMF μ f M ρ a X (nrm M I) (nrm M I') := by
  have hc : ∀ ω, cl M (X ω) = X ω := fun ω => cl_of_mem (hX ω)
  simp only [costMF, phiMF, premX, nrm, hc]

lemma phi_eq_div {K y : ℝ} (hK : 0 < K) (hy : 0 ≤ y) :
    (if y = 0 then 1 else min 1 (K / y)) = K / max K y := by
  split_ifs with h0
  · rw [h0, max_eq_left hK.le, div_self hK.ne']
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    rcases le_total y K with hyK | hyK
    · rw [max_eq_left hyK, div_self hK.ne', min_eq_left ((one_le_div hy').2 hyK)]
    · rw [max_eq_right hyK, min_eq_right ((div_le_one hy').2 hyK)]

section MF
variable {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a) {X : Ω → ℝ} {I : ℝ → ℝ} (hI : NAdm M I)
include hρ ha hI

lemma K_pos : 0 < a + premX μ ρ X I := by linarith [premX_nonneg μ hρ hI X]

lemma phiMF_eq (x : ℝ) :
    phiMF μ ρ a X I x = (a + premX μ ρ X I) / max (a + premX μ ρ X I) (I x) :=
  phi_eq_div (K_pos μ hρ ha hI) (hI.nonneg x)

lemma phiMF_pos (x : ℝ) : 0 < phiMF μ ρ a X I x := by
  rw [phiMF_eq μ hρ ha hI]
  have := K_pos μ hρ ha hI (X := X)
  exact div_pos this (lt_of_lt_of_le this (le_max_left _ _))

lemma phiMF_le_one (x : ℝ) : phiMF μ ρ a X I x ≤ 1 := by
  rw [phiMF_eq μ hρ ha hI]
  have := K_pos μ hρ ha hI (X := X)
  exact (div_le_one (lt_of_lt_of_le this (le_max_left _ _))).2 (le_max_left _ _)

lemma phiMF_anti : Antitone (phiMF μ ρ a X I) := by
  intro x y hxy
  rw [phiMF_eq μ hρ ha hI, phiMF_eq μ hρ ha hI]
  have := K_pos μ hρ ha hI (X := X)
  exact div_le_div_of_nonneg_left this.le (lt_of_lt_of_le this (le_max_left _ _))
    (max_le_max le_rfl (hI.mono hxy))

lemma phiMF_cont : Continuous (phiMF μ ρ a X I) := by
  have e : phiMF μ ρ a X I = fun x => (a + premX μ ρ X I) / max (a + premX μ ρ X I) (I x) :=
    funext (phiMF_eq μ hρ ha hI)
  rw [e]
  have := K_pos μ hρ ha hI (X := X)
  exact continuous_const.div (continuous_const.max hI.cont)
    (fun x => (lt_of_lt_of_le this (le_max_left _ _)).ne')

end MF

lemma psi_lip {a K K' y y' : ℝ} (ha : 0 < a) (hK : a ≤ K) (hK' : a ≤ K') :
    |K / max K y - K' / max K' y'| ≤ (2 * |K - K'| + |y - y'|) / a := by
  have hu : 0 < max K y := lt_of_lt_of_le (ha.trans_le hK) (le_max_left _ _)
  have hu' : 0 < max K' y' := lt_of_lt_of_le (ha.trans_le hK') (le_max_left _ _)
  have hau' : a ≤ max K' y' := hK'.trans (le_max_left _ _)
  have hKu : K ≤ max K y := le_max_left _ _
  have hmax : |max K' y' - max K y| ≤ |K - K'| + |y - y'| := by
    rw [abs_sub_comm]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  rw [div_sub_div _ _ hu.ne' hu'.ne', abs_div, abs_of_pos (mul_pos hu hu'),
    div_le_div_iff₀ (mul_pos hu hu') ha]
  have e : K * max K' y' - max K y * K' = K * (max K' y' - max K y) + max K y * (K - K') := by
    ring
  rw [e]
  have hK0 : 0 ≤ K := ha.le.trans hK
  have h1 : |K * (max K' y' - max K y) + max K y * (K - K')|
      ≤ max K y * (|K - K'| + |y - y'|) + max K y * |K - K'| := by
    calc _ ≤ |K * (max K' y' - max K y)| + |max K y * (K - K')| := abs_add_le _ _
      _ = K * |max K' y' - max K y| + max K y * |K - K'| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hK0, abs_of_pos hu]
      _ ≤ max K y * (|K - K'| + |y - y'|) + max K y * |K - K'| := by
          have := mul_le_mul hKu hmax (abs_nonneg _) hu.le
          linarith
  have h2 : 0 ≤ 2 * |K - K'| + |y - y'| := by positivity
  calc |K * (max K' y' - max K y) + max K y * (K - K')| * a
      ≤ (max K y * (|K - K'| + |y - y'|) + max K y * |K - K'|) * a :=
        mul_le_mul_of_nonneg_right h1 ha.le
    _ = max K y * (2 * |K - K'| + |y - y'|) * a := by ring
    _ ≤ max K y * (2 * |K - K'| + |y - y'|) * max K' y' :=
        mul_le_mul_of_nonneg_left hau' (mul_nonneg hu.le h2)
    _ = (2 * |K - K'| + |y - y'|) * (max K y * max K' y') := by ring

/-- the Lipschitz constant of the mean-field cost -/
noncomputable def Lc (M ρ a : ℝ) : ℝ := M * (3 + 2 * ρ) / a + (2 + ρ)

lemma Lc_nonneg {ρ a : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (ha : 0 < a) : 0 ≤ Lc M ρ a := by
  unfold Lc; positivity

/-- Joint Lipschitz estimate of the mean-field cost for the sup distance on `[0,M]`. -/
theorem costMF_lip {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 ≤ M) {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a)
    {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M)
    {I J I' J' : ℝ → ℝ} (hI : NAdm M I) (hJ : NAdm M J) (hI' : NAdm M I') (hJ' : NAdm M J')
    {δ1 δ2 : ℝ} (hδ1 : 0 ≤ δ1) (hδ2 : 0 ≤ δ2)
    (h1 : ∀ x ∈ Icc 0 M, |I x - J x| ≤ δ1) (h2 : ∀ x ∈ Icc 0 M, |I' x - J' x| ≤ δ2) :
    |costMF μ f M ρ a X I I' - costMF μ f M ρ a X J J'| ≤ Lc M ρ a * (δ1 + δ2) := by
  have hP := premX_abs_sub μ hM hρ hI hJ hX hXM h1 (ρ := ρ)
  have hP' := premX_abs_sub μ hM hρ hI' hJ' hX hXM h2 (ρ := ρ)
  set K1 : ℝ := M * (3 + 2 * ρ) / a with hK1
  have hK1n : 0 ≤ K1 := by positivity
  have hphi : ∀ x ∈ Icc 0 M, |phiMF μ ρ a X I x - phiMF μ ρ a X J x| ≤ (3 + 2 * ρ) * δ1 / a := by
    intro x hx
    rw [phiMF_eq μ hρ ha hI, phiMF_eq μ hρ ha hJ]
    refine (psi_lip ha (by linarith [premX_nonneg μ hρ hI X])
      (by linarith [premX_nonneg μ hρ hJ X])).trans ?_
    apply div_le_div_of_nonneg_right _ ha.le
    have : |a + premX μ ρ X I - (a + premX μ ρ X J)| = |premX μ ρ X I - premX μ ρ X J| := by
      congr 1; ring
    rw [this]
    nlinarith [h1 x hx]
  have hZ : ∀ ω, |(X ω - phiMF μ ρ a X I (X ω) * I' (X ω))
      - (X ω - phiMF μ ρ a X J (X ω) * J' (X ω))| ≤ K1 * δ1 + δ2 := by
    intro ω
    set x := X ω
    have e : (x - phiMF μ ρ a X I x * I' x) - (x - phiMF μ ρ a X J x * J' x)
        = -((phiMF μ ρ a X I x - phiMF μ ρ a X J x) * I' x
          + phiMF μ ρ a X J x * (I' x - J' x)) := by ring
    rw [e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hI'.nonneg x),
      abs_of_pos (phiMF_pos μ hρ ha hJ x)]
    have b1 : |phiMF μ ρ a X I x - phiMF μ ρ a X J x| * I' x ≤ (3 + 2 * ρ) * δ1 / a * M :=
      mul_le_mul (hphi x (hXM ω)) (hI'.le_M hM x) (hI'.nonneg x) (by positivity)
    have b2 : phiMF μ ρ a X J x * |I' x - J' x| ≤ 1 * δ2 :=
      mul_le_mul (phiMF_le_one μ hρ ha hJ x) (h2 x (hXM ω)) (abs_nonneg _) zero_le_one
    have e2 : (3 + 2 * ρ) * δ1 / a * M = K1 * δ1 := by rw [hK1]; ring
    linarith
  have hR := rhoF_abs_sub_le μ hf hM (by positivity) hZ
  unfold costMF
  have e3 : Lc M ρ a * (δ1 + δ2) = K1 * δ1 + (2 + ρ) * δ2 + (K1 * δ2 + (2 + ρ) * δ1) := by
    unfold Lc; rw [hK1]; ring
  rw [e3]
  have hx1 : 0 ≤ K1 * δ2 + (2 + ρ) * δ1 := by positivity
  rw [abs_le] at hR hP' ⊢
  constructor <;> nlinarith [hR.1, hR.2, hP'.1, hP'.2]

/-! ## Affinity of the mean-field cost in the own contract -/

/-- the retained loss as a function of the loss, extended to `ℝ` by clamping -/
noncomputable def ret (M ρ a : ℝ) (X : Ω → ℝ) (I I' : ℝ → ℝ) (x : ℝ) : ℝ :=
  cl M x - phiMF μ ρ a X I x * I' x

section Ret
variable {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a) {X : Ω → ℝ} {I I' : ℝ → ℝ} (hI : NAdm M I)
  (hI' : NAdm M I')
include hρ ha hI hI'

lemma ret_mono : Monotone (ret μ M ρ a X I I') := by
  intro x y hxy
  have e : ∀ z, ret μ M ρ a X I I' z
      = (cl M z - I' z) + (1 - phiMF μ ρ a X I z) * I' z := fun z => by unfold ret; ring
  rw [e x, e y]
  have h1 : cl M x - I' x ≤ cl M y - I' y := by
    have := hI'.lip (cl M x) (cl M y) (cl_mono M hxy)
    rw [← hI'.clamp x, ← hI'.clamp y] at this
    linarith
  have h2 : (1 - phiMF μ ρ a X I x) * I' x ≤ (1 - phiMF μ ρ a X I y) * I' y :=
    mul_le_mul (by linarith [phiMF_anti μ hρ ha hI (X := X) hxy]) (hI'.mono hxy) (hI'.nonneg x)
      (by linarith [phiMF_le_one μ hρ ha hI (X := X) y])
  linarith

lemma ret_cont : Continuous (ret μ M ρ a X I I') :=
  (cl_cont M).sub ((phiMF_cont μ hρ ha hI).mul hI'.cont)

lemma ret_zero (hM : 0 ≤ M) : ret μ M ρ a X I I' 0 = 0 := by
  simp only [ret, cl_zero hM, hI'.zero, mul_zero, sub_zero]

lemma ret_le (hM : 0 ≤ M) : ret μ M ρ a X I I' M ≤ M := by
  unfold ret
  rw [cl_self hM]
  have := mul_nonneg (phiMF_pos μ hρ ha hI (X := X) M).le (hI'.nonneg M)
  linarith

lemma costMF_eq_Tc {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 ≤ M) (hXM : ∀ ω, X ω ∈ Icc 0 M) :
    costMF μ f M ρ a X I I' = Tc μ f X M (ret μ M ρ a X I I') (ret_mono μ hρ ha hI hI')
      (ret_cont μ hρ ha hI hI') + premX μ ρ X I' := by
  unfold costMF
  rw [← rhoF_eq_Tc μ hf X hM hXM _ _ (ret_zero μ hρ ha hI hI' hM) (ret_le μ hρ ha hI hI' hM)]
  have : (fun ω => X ω - phiMF μ ρ a X I (X ω) * I' (X ω))
      = fun ω => ret μ M ρ a X I I' (X ω) := by
    funext ω; unfold ret; rw [cl_of_mem (hXM ω)]
  rw [this]

end Ret

/-- The mean-field cost is affine in the own contract (comonotone additivity of `ρ_f`). -/
theorem costMF_affine {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 ≤ M) {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (ha : 0 < a) {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) {I I1 I2 : ℝ → ℝ}
    (hI : NAdm M I) (h1 : NAdm M I1) (h2 : NAdm M I2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    costMF μ f M ρ a X I (fun x => t * I1 x + (1 - t) * I2 x)
      = t * costMF μ f M ρ a X I I1 + (1 - t) * costMF μ f M ρ a X I I2 := by
  have h12 := h1.comb h2 ht0 ht1
  have ht1' : (0:ℝ) ≤ 1 - t := by linarith
  rw [costMF_eq_Tc μ hρ ha hI h12 hf hM hXM, costMF_eq_Tc μ hρ ha hI h1 hf hM hXM,
    costMF_eq_Tc μ hρ ha hI h2 hf hM hXM]
  have e : ret μ M ρ a X I (fun x => t * I1 x + (1 - t) * I2 x)
      = fun v => ((t.toNNReal : ℝ≥0) : ℝ) * ret μ M ρ a X I I1 v
        + (((1 - t).toNNReal : ℝ≥0) : ℝ) * ret μ M ρ a X I I2 v := by
    funext v
    rw [Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ ht1']
    simp only [ret]
    ring
  have hm := e ▸ ret_mono μ hρ ha hI h12
  have hk := e ▸ ret_cont μ hρ ha hI h12
  rw [Tc_congr μ f X M e _ _ hm hk, Tc_add μ hf X M (ret_mono μ hρ ha hI h1)
    (ret_cont μ hρ ha hI h1) (ret_mono μ hρ ha hI h2) (ret_cont μ hρ ha hI h2) _ _ hm hk,
    Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ ht1']
  have hp : premX μ ρ X (fun x => t * I1 x + (1 - t) * I2 x)
      = t * premX μ ρ X I1 + (1 - t) * premX μ ρ X I2 := by
    unfold premX
    rw [integral_add ((h1.integrable μ hM hX).const_mul t)
      ((h2.integrable μ hM hX).const_mul (1 - t)), integral_const_mul, integral_const_mul]
    ring
  rw [hp]
  ring

end InsB56

#print axioms InsB56.costMF_lip
#print axioms InsB56.costMF_affine
