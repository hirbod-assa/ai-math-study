/-
EqCheapest: optimal demands are cost-efficient (counter-monotone with the price density).
Infrastructure for eq:rdu:price (Lemmas "cheapest rearrangement" eqP:rdu:cost and "optimal demands are
cost-minimal" eqP:rdu:cm of APPROACH/proofs/eq.tex). Claude, wave 5, 11 Dec 2026.

Setting (the document's, Section eq:rdu with x = 1): P a probability, atomless (EqAtomless.Atomless);
Q a probability with Q << P, price density q = dQ/dP (Mathlib rnDeriv, as a real function);
w : IsWeight with (W0) w p < 1 for p in [0,1); rho = EqBase.rho P w (distortion functional under P);
choice set {measurable Z, 0 <= Z <= 1}; budget int Z dQ <= b.

Proved:
* `bathtub` : if P(E) = P(G), G lies (a.s.) in {q <= c} and its complement in {q >= c}, then
  Q(G) <= Q(E), with the exact difference formula (used for strictness).
* `cost_efficient` : if Y maximises rho over the budget set and P(Y < 1) > 0, then for all reals s, t
  either P(q > s, Y > t) = 0 or P(q <= s, Y <= t) = 0. This is the equality case of the document's
  cheapest-rearrangement lemma, in the form its proof uses.
* `countermonotone` : consequently there is a P-null set N such that
  (q ω - q ω')(Y ω - Y ω') <= 0 for all ω, ω' outside N.
Proof: as in the document (Y* = F_Y^{-1}(V) with V uniform and counter-monotone with q, from
EqQuantile applied to -q; cost compared layer by layer by the bathtub principle and the layer-cake
formula E_Q Y = int_0^1 Q(Y > x) dx; a strictly cheaper Y* of the same law is improved by the shift
min(1, Y* + delta) of EqRduSingFix.shift_gain, using (W0)).
-/
import EqBase
import EqAtomless
import EqUniformLaw
import EqQuantile
import eq_rdu_sing_fix
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

open MeasureTheory Set Filter ProbabilityTheory EqBase
open scoped ENNReal Topology

namespace EqCheapest

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

/-- bathtub principle with the exact difference -/
lemma bathtub_eq {q : Ω → ℝ} (hqi : Integrable q P)
    (hQ : ∀ s, MeasurableSet s → Q.real s = ∫ x in s, q x ∂P)
    {E G : Set Ω} (hE : MeasurableSet E) (hG : MeasurableSet G) (hPEG : P.real E = P.real G)
    (c : ℝ) :
    Q.real E - Q.real G = (∫ x in E \ G, (q x - c) ∂P) + ∫ x in G \ E, (c - q x) ∂P := by
  have h1 := measureReal_sdiff_add_inter (μ := Q) (s := E) hG
  have h2 := measureReal_sdiff_add_inter (μ := Q) (s := G) hE
  have h3 := measureReal_sdiff_add_inter (μ := P) (s := E) hG
  have h4 := measureReal_sdiff_add_inter (μ := P) (s := G) hE
  rw [inter_comm] at h2 h4
  have hP : P.real (E \ G) = P.real (G \ E) := by linarith
  rw [integral_sub hqi.integrableOn (integrable_const c), integral_sub (integrable_const c)
    hqi.integrableOn, setIntegral_const, setIntegral_const, ← hQ _ (hE.diff hG),
    ← hQ _ (hG.diff hE), smul_eq_mul, smul_eq_mul, hP]
  linarith

lemma bathtub {q : Ω → ℝ} (hqi : Integrable q P)
    (hQ : ∀ s, MeasurableSet s → Q.real s = ∫ x in s, q x ∂P)
    {E G : Set Ω} (hE : MeasurableSet E) (hG : MeasurableSet G) (hPEG : P.real E = P.real G)
    {c : ℝ} (hin : ∀ᵐ ω ∂P, ω ∈ G → q ω ≤ c) (hout : ∀ᵐ ω ∂P, ω ∉ G → c ≤ q ω) :
    0 ≤ (∫ x in E \ G, (q x - c) ∂P) ∧ 0 ≤ ∫ x in G \ E, (c - q x) ∂P := by
  constructor
  · refine setIntegral_nonneg_of_ae_restrict ?_
    rw [EventuallyLE, ae_restrict_iff' (hE.diff hG)]
    filter_upwards [hout] with ω h hω
    simpa using h hω.2
  · refine setIntegral_nonneg_of_ae_restrict ?_
    rw [EventuallyLE, ae_restrict_iff' (hG.diff hE)]
    filter_upwards [hin] with ω h hω
    simpa using h hω.1

/-- strict positivity of a part of the bathtub difference -/
lemma part_pos {g : Ω → ℝ} (hgi : Integrable g P) {D S : Set Ω} (hD : MeasurableSet D)
    (hnn : ∀ᵐ ω ∂P, ω ∈ D → 0 ≤ g ω) (hSD : S ⊆ D) (hSpos : ∀ ω ∈ S, 0 < g ω)
    (hS : 0 < P.real S) : 0 < ∫ x in D, g x ∂P := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hgi.integrableOn]
  · have : 0 < P S := by
      rw [measureReal_def] at hS; exact ENNReal.toReal_pos_iff.1 hS |>.1
    exact this.trans_le (measure_mono fun ω hω => ⟨(hSpos ω hω).ne', hSD hω⟩)
  · rw [EventuallyLE, ae_restrict_iff' hD]
    filter_upwards [hnn] with ω h hω using h hω

/-- the price density `q = dQ/dP` as a real function -/
noncomputable def dens (Q P : Measure Ω) (ω : Ω) : ℝ := (Q.rnDeriv P ω).toReal

lemma dens_meas : Measurable (dens Q P) := (Measure.measurable_rnDeriv Q P).ennreal_toReal

lemma dens_int : Integrable (dens Q P) P := Measure.integrable_toReal_rnDeriv

lemma dens_nonneg (ω : Ω) : 0 ≤ dens Q P ω := ENNReal.toReal_nonneg

lemma dens_set (hQP : Q ≪ P) (s : Set Ω) : Q.real s = ∫ x in s, dens Q P x ∂P :=
  (Measure.setIntegral_toReal_rnDeriv hQP s).symm

/-- `ρ` depends only on the law -/
lemma rho_eq_of_map {w : ℝ → ℝ} {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h : P.map X = P.map Y) : rho P w X = rho P w Y := by
  have hs : ∀ t, surv P X t = surv P Y t := by
    intro t
    show P.real (X ⁻¹' Ioi t) = P.real (Y ⁻¹' Ioi t)
    rw [← map_measureReal_apply hX measurableSet_Ioi, ← map_measureReal_apply hY measurableSet_Ioi, h]
  unfold rho; simp only [hs]

lemma quant_mem {Y : Ω → ℝ} (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1)
    (u : ℝ) : 0 ≤ EqUniformLaw.quantile (P.map Y) u ∧ EqUniformLaw.quantile (P.map Y) u ≤ 1 := by
  by_cases hu : u ∈ Ioo (0:ℝ) 1
  · have hql := fun x => EqUniformLaw.quantile_le (P.map Y) (x := x) hu
    simp only [EqQuantile.cdf_map hYm] at hql
    constructor
    · by_contra hc
      push_neg at hc
      have h := (hql _).1 le_rfl
      have he : {ω | Y ω ≤ EqUniformLaw.quantile (P.map Y) u} = ∅ := by
        ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
        exact hc.trans_le (hY0 ω)
      rw [he] at h; simp at h; linarith [hu.1]
    · rw [hql]
      have he : {ω | Y ω ≤ 1} = univ := by ext ω; simp [hY1 ω]
      rw [he, probReal_univ]; exact hu.2.le
  · simp [EqUniformLaw.quantile, hu]

/-- **Cost efficiency.** An optimal demand that is not a.s. `1` is counter-monotone with the price
density, in the form: for all `s, t`, `P(q > s, Y > t) = 0` or `P(q ≤ s, Y ≤ t) = 0`. -/
theorem cost_efficient (ha : EqAtomless.Atomless P) (hQP : Q ≪ P) {w : ℝ → ℝ} (hw : IsWeight w)
    (hW0 : ∀ p ∈ Ico (0:ℝ) 1, w p < 1) {b : ℝ} {Y : Ω → ℝ} (hYm : Measurable Y)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) (hYb : ∫ ω, Y ω ∂Q ≤ b)
    (hopt : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂Q ≤ b → rho P w Z ≤ rho P w Y)
    (hlt : 0 < P.real {ω | Y ω < 1}) (s t : ℝ) :
    P {ω | s < dens Q P ω ∧ t < Y ω} = 0 ∨ P {ω | dens Q P ω ≤ s ∧ Y ω ≤ t} = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hA, hB⟩ := hcon
  set q := dens Q P with hqdef
  have hqm : Measurable q := dens_meas
  -- step 1: a strict gap
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P {ω | s + 1/((n:ℝ)+1) < q ω ∧ t + 1/((n:ℝ)+1) < Y ω} ≠ 0 := by
    by_contra h
    push_neg at h
    apply hA
    refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null h)
    obtain ⟨h1, h2⟩ := hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · have := min_le_left (q ω - s) (Y ω - t); show _ < _; linarith
    · have := min_le_right (q ω - s) (Y ω - t); show _ < _; linarith
  set ε := 1/((n:ℝ)+1) with hε
  have hε0 : 0 < ε := by positivity
  set S1 := {ω | s + ε < q ω ∧ t + ε < Y ω} with hS1
  set S2 := {ω | q ω ≤ s ∧ Y ω ≤ t} with hS2
  have hS1m : MeasurableSet S1 :=
    (measurableSet_lt measurable_const hqm).inter (measurableSet_lt measurable_const hYm)
  have hS2m : MeasurableSet S2 :=
    (measurableSet_le hqm measurable_const).inter (measurableSet_le hYm measurable_const)
  have hS1p : 0 < P.real S1 := ENNReal.toReal_pos hn (measure_ne_top P _)
  have hS2p : 0 < P.real S2 := ENNReal.toReal_pos hB (measure_ne_top P _)
  have ht0 : 0 ≤ t := by
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hB
    exact (hY0 ω).trans hω.2
  have ht1 : t + ε < 1 := by
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hn
    exact hω.2.trans_le (hY1 ω)
  -- step 2: a uniform `V` counter-monotone with `q`
  obtain ⟨V, hVm, hVlaw, hVb, hthr⟩ := EqQuantile.exists_coupling (P := P) ha hqm.neg
  have hVle : ∀ a, 0 ≤ a → a ≤ 1 → P.real {ω | V ω ≤ a} = a := by
    intro a h0 h1
    show P.real (V ⁻¹' Iic a) = a
    rw [← map_measureReal_apply hVm measurableSet_Iic, hVlaw,
      measureReal_restrict_apply measurableSet_Iic]
    apply le_antisymm
    · calc volume.real (Iic a ∩ Ioo (0:ℝ) 1) ≤ volume.real (Ioc (0:ℝ) a) :=
            measureReal_mono (fun u hu => ⟨hu.2.1, hu.1⟩) (by simp [Real.volume_Ioc])
        _ = a := by rw [Real.volume_real_Ioc_of_le h0, sub_zero]
    · calc a = volume.real (Ioo (0:ℝ) a) := by rw [Real.volume_real_Ioo_of_le h0, sub_zero]
        _ ≤ volume.real (Iic a ∩ Ioo (0:ℝ) 1) :=
            measureReal_mono (fun u hu => ⟨show u ≤ a from hu.2.le, hu.1, hu.2.trans_le h1⟩)
              (measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Ioo]))
  have hVeq : ∀ a, P {ω | V ω = a} = 0 := by
    intro a
    show P (V ⁻¹' {a}) = 0
    rw [← Measure.map_apply hVm (measurableSet_singleton a), hVlaw,
      Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null inter_subset_left Real.volume_singleton
  have hVin : ∀ᵐ ω ∂P, V ω ∈ Ioo (0:ℝ) 1 := by
    have : P (V ⁻¹' (Ioo 0 1)ᶜ) = 0 := by
      rw [← Measure.map_apply hVm measurableSet_Ioo.compl, hVlaw,
        Measure.restrict_apply measurableSet_Ioo.compl]; simp
    exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun ω h => by simpa using h
  have hVgt : ∀ a, 0 ≤ a → a ≤ 1 → P.real {ω | a < V ω} = 1 - a := by
    intro a h0 h1
    have hc : {ω | a < V ω} = {ω | V ω ≤ a}ᶜ := by ext ω; simp
    rw [hc, measureReal_compl (measurableSet_le hVm measurable_const), probReal_univ, hVle a h0 h1]
  -- step 3: the cheapest rearrangement `Y* = F_Y^{-1}(V)`
  set F := EqUniformLaw.quantile (P.map Y) with hF
  set Ys : Ω → ℝ := fun ω => F (V ω) with hYs
  have hYsm : Measurable Ys := (EqUniformLaw.measurable_quantile _).comp hVm
  have hYs0 : ∀ ω, 0 ≤ Ys ω := fun ω => (quant_mem hYm hY0 hY1 (V ω)).1
  have hYs1 : ∀ ω, Ys ω ≤ 1 := fun ω => (quant_mem hYm hY0 hY1 (V ω)).2
  have hlaw : P.map Ys = P.map Y := by
    have : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
    rw [show Ys = F ∘ V from rfl, ← Measure.map_map (EqUniformLaw.measurable_quantile _) hVm,
      hVlaw, EqUniformLaw.quantile_map]
  have hrho : rho P w Ys = rho P w Y := rho_eq_of_map hYsm hYm hlaw
  -- layers of `Y*`
  have hlayer : ∀ x, {ω | x < Ys ω} =ᵐ[P] {ω | P.real {ω' | Y ω' ≤ x} < V ω} := by
    intro x
    filter_upwards [hVin] with ω hω
    have h := EqUniformLaw.quantile_le (P.map Y) (x := x) hω
    rw [EqQuantile.cdf_map hYm] at h
    show (x < F (V ω)) = (P.real {ω' | Y ω' ≤ x} < V ω)
    apply propext
    rw [← not_le, h, not_le]
  -- step 4: layer-by-layer comparison
  set h : ℝ → ℝ := fun x => surv Q Y x - surv Q Ys x with hh
  have hsurvYs : ∀ x, surv Q Ys x = Q.real {ω | P.real {ω' | Y ω' ≤ x} < V ω} :=
    fun x => measureReal_congr (hQP.ae_le (hlayer x))
  have hPE : ∀ x, P.real {ω | x < Y ω} = 1 - P.real {ω | Y ω ≤ x} := by
    intro x
    have hc : {ω | x < Y ω} = {ω | Y ω ≤ x}ᶜ := by ext ω; simp
    rw [hc, measureReal_compl (measurableSet_le hYm measurable_const), probReal_univ]
  -- the core comparison for a level `a ∈ (0,1)`
  have core : ∀ x, 0 < P.real {ω | Y ω ≤ x} → P.real {ω | Y ω ≤ x} < 1 → ∃ c : ℝ,
      h x = (∫ ω in {ω | x < Y ω} \ {ω | P.real {ω' | Y ω' ≤ x} < V ω}, (q ω - c) ∂P) +
        ∫ ω in {ω | P.real {ω' | Y ω' ≤ x} < V ω} \ {ω | x < Y ω}, (c - q ω) ∂P ∧
      (∀ ω, P.real {ω' | Y ω' ≤ x} < V ω → q ω ≤ c) ∧
      (∀ᵐ ω ∂P, ¬ P.real {ω' | Y ω' ≤ x} < V ω → c ≤ q ω) ∧
      (∀ ω, V ω < P.real {ω' | Y ω' ≤ x} → c ≤ q ω) := by
    intro x h0 h1
    set a := P.real {ω | Y ω ≤ x}
    obtain ⟨c', hc1, hc2⟩ := hthr a h0 h1
    have hin : ∀ ω, a < V ω → q ω ≤ -c' := fun ω hω => by
      have := hc2 ω hω; simp only [Pi.neg_apply] at this; linarith
    have hlo : ∀ ω, V ω < a → -c' ≤ q ω := fun ω hω => by
      have := hc1 ω hω; simp only [Pi.neg_apply] at this; linarith
    have hout : ∀ᵐ ω ∂P, ¬ a < V ω → -c' ≤ q ω := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hVeq a)] with ω hne hω
      exact hlo ω (lt_of_le_of_ne (not_lt.1 hω) hne)
    refine ⟨-c', ?_, hin, hout, hlo⟩
    rw [hh]; simp only
    rw [hsurvYs x]
    exact bathtub_eq dens_int (fun s _ => dens_set hQP s) (measurableSet_lt measurable_const hYm)
      (measurableSet_lt measurable_const hVm)
      (by rw [hPE x, hVgt a measureReal_nonneg measureReal_le_one]) (-c')
  have hnn : ∀ x, 0 ≤ h x := by
    intro x
    set a := P.real {ω | Y ω ≤ x} with hadef
    rcases (measureReal_nonneg : 0 ≤ a).lt_or_eq with h0 | h0
    · rcases (measureReal_le_one : a ≤ 1).lt_or_eq with h1 | h1
      · obtain ⟨c, heq, hin, hout, -⟩ := core x h0 h1
        rw [heq]
        have hb := bathtub dens_int (fun s _ => dens_set hQP s) (measurableSet_lt measurable_const hYm)
          (measurableSet_lt measurable_const hVm)
          (by rw [hPE x, hVgt a measureReal_nonneg measureReal_le_one])
          (Eventually.of_forall hin) hout
        linarith [hb.1, hb.2]
      · -- `P(G) = 0`, so `Q(G) = 0`
        have hG : P {ω | a < V ω} = 0 := by
          have := hVgt a measureReal_nonneg measureReal_le_one
          rw [← h1, sub_self, measureReal_eq_zero_iff] at this; exact this
        have : surv Q Ys x = 0 := by
          rw [hsurvYs x, measureReal_def, hQP hG, ENNReal.toReal_zero]
        rw [hh]; simp only; rw [this, sub_zero]; exact surv_nonneg x
    · -- `P(E) = 1`, so `Q(E) = 1`
      have hEc : P {ω | Y ω ≤ x} = 0 := by
        have : P.real {ω | Y ω ≤ x} = 0 := h0.symm
        exact (measureReal_eq_zero_iff (μ := P)).1 this
      have hQE : surv Q Y x = 1 := by
        show Q.real {ω | x < Y ω} = 1
        have hc : {ω | x < Y ω} = {ω | Y ω ≤ x}ᶜ := by ext ω; simp
        rw [hc, measureReal_compl (measurableSet_le hYm measurable_const), probReal_univ,
          measureReal_def, hQP hEc, ENNReal.toReal_zero, sub_zero]
      rw [hh]; simp only; rw [hQE]; linarith [surv_le_one (μ := Q) (Y := Ys) x]
  have hpos : ∀ x ∈ Ioo t (t + ε), 0 < h x := by
    intro x hx
    set a := P.real {ω | Y ω ≤ x} with hadef
    have h0 : 0 < a := hS2p.trans_le (measureReal_mono fun ω hω => show Y ω ≤ x from
      hω.2.trans hx.1.le)
    have h1 : a < 1 := by
      have : P.real S1 ≤ P.real {ω | x < Y ω} :=
        measureReal_mono fun ω hω => show x < Y ω from hx.2.trans hω.2
      rw [hPE x] at this; linarith
    obtain ⟨c, heq, hin, hout, hlo⟩ := core x h0 h1
    have hb := bathtub dens_int (fun s _ => dens_set hQP s) (measurableSet_lt measurable_const hYm)
      (measurableSet_lt measurable_const hVm)
      (by rw [hPE x, hVgt a measureReal_nonneg measureReal_le_one])
      (Eventually.of_forall hin) hout
    rw [heq]
    have hEm : MeasurableSet {ω | x < Y ω} := measurableSet_lt measurable_const hYm
    have hGm : MeasurableSet {ω | a < V ω} := measurableSet_lt measurable_const hVm
    rcases le_or_gt c s with hcs | hcs
    · have hp : 0 < ∫ ω in {ω | x < Y ω} \ {ω | a < V ω}, (q ω - c) ∂P := by
        refine part_pos (dens_int.sub (integrable_const c)) (hEm.diff hGm) ?_ (S := S1) ?_ ?_ hS1p
        · filter_upwards [hout] with ω h hω; exact sub_nonneg.2 (h hω.2)
        · intro ω hω
          refine ⟨show x < Y ω from hx.2.trans hω.2, fun hG => ?_⟩
          have := hin ω hG; linarith [hω.1]
        · intro ω hω; have := hω.1; show 0 < q ω - c; linarith
      linarith [hb.2]
    · set S3 := S2 ∩ {ω | V ω ≠ a}
      have hS3p : 0 < P.real S3 := by
        have hsub : S2 ⊆ S3 ∪ {ω | V ω = a} := by
          intro ω hω
          by_cases hv : V ω = a
          · exact Or.inr hv
          · exact Or.inl ⟨hω, hv⟩
        have h1 := (measureReal_mono hsub).trans (measureReal_union_le (μ := P) S3 _)
        have h2 : P.real {ω | V ω = a} = 0 := by rw [measureReal_def, hVeq a, ENNReal.toReal_zero]
        linarith
      have hp : 0 < ∫ ω in {ω | a < V ω} \ {ω | x < Y ω}, (c - q ω) ∂P := by
        refine part_pos ((integrable_const c).sub dens_int) (hGm.diff hEm) ?_ (S := S3) ?_ ?_ hS3p
        · exact Eventually.of_forall fun ω hω => sub_nonneg.2 (hin ω hω.1)
        · intro ω hω
          refine ⟨?_, fun hE => ?_⟩
          · rcases lt_or_gt_of_ne hω.2 with hv | hv
            · have := hlo ω hv; linarith [hω.1.1]
            · exact hv
          · have : x < Y ω := hE
            linarith [hω.1.2, hx.1]
        · intro ω hω; have := hω.1.1; show 0 < c - q ω; linarith
      linarith [hb.1]
  -- step 5: integrate over the layers
  have hint : ∀ u v : ℝ, IntervalIntegrable h volume u v := fun u v =>
    (surv_antitone (μ := Q) Y).intervalIntegrable.sub (surv_antitone (μ := Q) Ys).intervalIntegrable
  have hdiff : ∫ ω, Y ω ∂Q - ∫ ω, Ys ω ∂Q = ∫ x in (0:ℝ)..1, h x := by
    rw [integral_eq_surv hYm hY0 zero_le_one hY1, integral_eq_surv hYsm hYs0 zero_le_one hYs1,
      intervalIntegral.integral_sub (surv_antitone (μ := Q) Y).intervalIntegrable
        (surv_antitone (μ := Q) Ys).intervalIntegrable]
  have hgap : 0 < ∫ ω, Y ω ∂Q - ∫ ω, Ys ω ∂Q := by
    rw [hdiff, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint t (t+ε)) (hint (t+ε) 1)]
    have e1 := intervalIntegral.integral_nonneg ht0 (fun u _ => hnn u) (f := h) (μ := volume)
    have e2 := intervalIntegral.intervalIntegral_pos_of_pos_on (hint t (t+ε)) hpos (by linarith)
    have e3 := intervalIntegral.integral_nonneg ht1.le (fun u _ => hnn u) (f := h) (μ := volume)
    linarith
  -- step 6: a strictly cheaper payoff of the same law can be improved
  set η := ∫ ω, Y ω ∂Q - ∫ ω, Ys ω ∂Q
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < P.real {ω | Y ω ≤ 1 - 1 / ((m:ℝ) + 2)} := by
    by_contra hcon
    push_neg at hcon
    have hnull : ∀ m : ℕ, P {ω | Y ω ≤ 1 - 1 / ((m:ℝ) + 2)} = 0 := fun m => by
      have h0 := le_antisymm (hcon m) measureReal_nonneg
      rwa [measureReal_eq_zero_iff] at h0
    have hU : {ω | Y ω < 1} ⊆ ⋃ m : ℕ, {ω | Y ω ≤ 1 - 1 / ((m:ℝ) + 2)} := by
      intro ω hω
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (show Y ω < 1 from hω))
      refine mem_iUnion.mpr ⟨m, ?_⟩
      show Y ω ≤ 1 - 1 / ((m:ℝ) + 2)
      have : 1 / ((m:ℝ) + 2) ≤ 1 / ((m:ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have h0 : P {ω | Y ω < 1} = 0 := measure_mono_null hU (measure_iUnion_null hnull)
    simp [measureReal_def, h0] at hlt
  set δ := min (1 / ((m:ℝ) + 2)) η with hδdef
  have hδ : 0 < δ := lt_min (by positivity) hgap
  have hδa : δ ≤ 1 / ((m:ℝ) + 2) := min_le_left _ _
  have hδb : δ ≤ η := min_le_right _ _
  have hδ1 : δ ≤ 1 := hδa.trans (by
    rw [div_le_one (by positivity)]; linarith [show (0:ℝ) ≤ m from m.cast_nonneg])
  have hposYs : 0 < P.real {ω | Ys ω ≤ 1 - δ} := by
    have heq : P.real {ω | Ys ω ≤ 1 - δ} = P.real {ω | Y ω ≤ 1 - δ} := by
      show P.real (Ys ⁻¹' Iic (1 - δ)) = P.real (Y ⁻¹' Iic (1 - δ))
      rw [← map_measureReal_apply hYsm measurableSet_Iic,
        ← map_measureReal_apply hYm measurableSet_Iic, hlaw]
    rw [heq]
    exact lt_of_lt_of_le hm (measureReal_mono fun ω (h : Y ω ≤ 1 - 1 / ((m:ℝ) + 2)) =>
      show Y ω ≤ 1 - δ by linarith)
  have hZm : Measurable (fun ω => min 1 (Ys ω + δ)) := measurable_const.min (hYsm.add measurable_const)
  have hZ0 : ∀ ω, 0 ≤ min 1 (Ys ω + δ) := fun ω => le_min zero_le_one (by linarith [hYs0 ω])
  have hZ1 : ∀ ω, min 1 (Ys ω + δ) ≤ 1 := fun ω => min_le_left _ _
  have hcost : ∫ ω, min 1 (Ys ω + δ) ∂Q ≤ b := by
    have hYsi := integrable_of_bounded (μ := Q) hYsm hYs0 hYs1
    calc ∫ ω, min 1 (Ys ω + δ) ∂Q ≤ ∫ ω, (Ys ω + δ) ∂Q :=
          integral_mono (integrable_of_bounded hZm hZ0 hZ1) (hYsi.add (integrable_const δ))
            (fun ω => min_le_right _ _)
      _ = ∫ ω, Ys ω ∂Q + δ := by
          rw [integral_add hYsi (integrable_const δ), integral_const, probReal_univ, smul_eq_mul,
            one_mul]
      _ ≤ b := by linarith
  have hgain := EqRduSingFix.shift_gain hw hW0 hYsm hYs0 hYs1 hδ hδ1 hposYs
  have hle := hopt _ hZm hZ0 hZ1 hcost
  linarith

/-- from the rational form to pointwise counter-monotonicity outside a null set -/
lemma countermonotone {q Y : Ω → ℝ}
    (H : ∀ s t : ℝ, P {ω | s < q ω ∧ t < Y ω} = 0 ∨ P {ω | q ω ≤ s ∧ Y ω ≤ t} = 0) :
    ∃ N : Set Ω, P N = 0 ∧
      ∀ ω ω', ω ∉ N → ω' ∉ N → (q ω - q ω') * (Y ω - Y ω') ≤ 0 := by
  classical
  let bad : ℚ × ℚ → Set Ω := fun p =>
    if P {ω | (p.1:ℝ) < q ω ∧ (p.2:ℝ) < Y ω} = 0 then {ω | (p.1:ℝ) < q ω ∧ (p.2:ℝ) < Y ω}
    else {ω | q ω ≤ p.1 ∧ Y ω ≤ p.2}
  have hbad : ∀ p, P (bad p) = 0 := by
    intro p
    simp only [bad]
    split_ifs with h
    · exact h
    · exact (H p.1 p.2).resolve_left h
  refine ⟨⋃ p, bad p, measure_iUnion_null hbad, ?_⟩
  -- one ordered pair cannot be strictly comonotone
  have key : ∀ ω ω', ω ∉ ⋃ p, bad p → ω' ∉ ⋃ p, bad p → q ω < q ω' → ¬ Y ω < Y ω' := by
    intro ω ω' hω hω' hq hY
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hq
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hY
    have h1 : ω ∉ bad (s, t) := fun h => hω (mem_iUnion.2 ⟨(s, t), h⟩)
    have h2 : ω' ∉ bad (s, t) := fun h => hω' (mem_iUnion.2 ⟨(s, t), h⟩)
    simp only [bad] at h1 h2
    split_ifs at h1 h2
    · exact h2 ⟨hs2, ht2⟩
    · exact h1 ⟨hs1.le, ht1.le⟩
  intro ω ω' hω hω'
  by_contra hc
  push_neg at hc
  rcases lt_trichotomy (q ω) (q ω') with h | h | h
  · have : Y ω - Y ω' < 0 := by
      by_contra h'; push_neg at h'
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h.le) h'; linarith
    exact key ω ω' hω hω' h (by linarith)
  · rw [h, sub_self, zero_mul] at hc; exact lt_irrefl _ hc
  · have : 0 < Y ω - Y ω' := by
      by_contra h'; push_neg at h'
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h.le) h'; linarith
    exact key ω' ω hω' hω h (by linarith)

#print axioms bathtub_eq
#print axioms cost_efficient
#print axioms countermonotone

end EqCheapest
