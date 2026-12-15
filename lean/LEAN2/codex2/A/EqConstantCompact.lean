/-
Compactness of constant-wealth distortion utility vectors (eqP:ups:comp).
An allocation law is a probability measure on the standard simplex.
Law-level utility is EqBase.rho of the coordinate projection. The transfer
back to a specified space assumes that all simplex-valued laws can be
realised on that space.
-/
import EqBase
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter EqBase
open scoped Topology

namespace EqConstantCompact

abbrev Simplex (n : ℕ) := ↥(stdSimplex ℝ (Fin n))

instance (n : ℕ) : CompactSpace (Simplex n) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin n))

private lemma simplex_coord (n : ℕ) (i : Fin n) : Continuous (fun p : Simplex n => p.val i) :=
  (continuous_apply i).comp continuous_subtype_val

private lemma simplex_meas (n : ℕ) (i : Fin n) : Measurable (fun p : Simplex n => p.val i) :=
  (simplex_coord n i).measurable

namespace Law

noncomputable def utility {n : ℕ} (w : ℝ → ℝ) (i : Fin n)
    (P : ProbabilityMeasure (Simplex n)) : ℝ :=
  rho P.toMeasure w (fun p => p.val i)

theorem utility_continuous {n : ℕ} {w : ℝ → ℝ} (hw : IsWeight w)
    (hc : ContinuousOn w (Icc 0 1)) (i : Fin n) :
    Continuous (utility w i) := by
  apply continuous_iff_seqContinuous.mpr
  intro Ps P hPs
  let Z (p : Simplex n) := p.val i
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hz : ∀ p : Simplex n, Z p ≤ 1 := fun p => (mem_Icc_of_mem_stdSimplex p.property i).2
  have he (Q : ProbabilityMeasure (Simplex n)) : utility w i Q =
      ∫ t, w (surv Q.toMeasure Z t) ∂ν := by
    unfold utility
    rw [rho_eq_interval hw.zero zero_le_one hz, intervalIntegral.integral_of_le zero_le_one]
  simp only [Function.comp_def, he]
  have hlim : ∀ᵐ t ∂ν, Tendsto (fun n => w (surv (Ps n).toMeasure Z t)) atTop
      (𝓝 (w (surv P.toMeasure Z t))) := by
    filter_upwards [meas_le_ae_eq_meas_lt P.toMeasure ν Z] with t ht
    let E := Z ⁻¹' Ioi t
    have hnull : P.toMeasure (frontier E) = 0 := by
      have hsub : frontier E ⊆ {p | Z p = t} := by
        have h := (simplex_coord n i).frontier_preimage_subset (Ioi t)
        rwa [frontier_Ioi] at h
      have hzero : P.toMeasure {p | Z p = t} = 0 := by
        rw [show {p | Z p = t} = {p | t ≤ Z p} \ {p | t < Z p} by
          ext p
          simp [le_antisymm_iff, and_comm, not_lt]]
        have hle : {p | t < Z p} ⊆ {p | t ≤ Z p} := fun p hp => show t ≤ Z p from le_of_lt (show t < Z p from hp)
        have hme : MeasurableSet {p | t < Z p} :=
          measurableSet_lt measurable_const (simplex_meas n i)
        rw [measure_sdiff hle hme.nullMeasurableSet (measure_ne_top P.toMeasure _), ht, tsub_self]
      exact measure_mono_null hsub hzero
    have htail : Tendsto (fun n => surv (Ps n).toMeasure Z t) atTop
        (𝓝 (surv P.toMeasure Z t)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P.toMeasure E)).tendsto.comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hPs hnull)
    exact (hc _ (surv_mem t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htail
        (Eventually.of_forall fun _ => surv_mem t))
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro j
    exact (wsurv_antitone hw Z).measurable.aestronglyMeasurable
  · exact integrable_const _
  · intro j
    filter_upwards with t
    have h : surv (Ps j).toMeasure Z t ∈ Icc (0:ℝ) 1 := surv_mem t
    have h0 := hw.mono (by simp) h h.1
    have h1 := hw.mono h (by simp) h.2
    rw [hw.zero] at h0
    rw [hw.one] at h1
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  · exact hlim

theorem dominating_law {n : ℕ} {w : ℝ → ℝ} (hw : IsWeight w)
    (hc : ContinuousOn w (Icc 0 1)) (P : ProbabilityMeasure (Simplex n)) :
    ∃ Q : ProbabilityMeasure (Simplex n), (∀ i, utility w i P ≤ utility w i Q) ∧
      ¬ ∃ R : ProbabilityMeasure (Simplex n), (∀ i, utility w i Q ≤ utility w i R) ∧
        ∃ i, utility w i Q < utility w i R := by
  let S := {Q | ∀ i, utility w i P ≤ utility w i Q}
  have hs : IsClosed S := by
    change IsClosed {Q | ∀ i, utility w i P ≤ utility w i Q}
    rw [show {Q | ∀ i, utility w i P ≤ utility w i Q} =
      ⋂ i, {Q | utility w i P ≤ utility w i Q} by ext; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (utility_continuous hw hc i)
  have hsum : Continuous (fun Q : ProbabilityMeasure (Simplex n) => ∑ i, utility w i Q) :=
    continuous_finsetSum _ fun i _ => utility_continuous hw hc i
  obtain ⟨Q,hQ,hmax⟩ := hs.isCompact.exists_isMaxOn ⟨P,fun _ => le_rfl⟩ hsum.continuousOn
  refine ⟨Q,hQ,?_⟩
  rintro ⟨R,hR,i,hi⟩
  have hr : R ∈ S := fun j => (hQ j).trans (hR j)
  exact (not_lt_of_ge (hmax hr)) (Finset.sum_lt_sum (fun j _ => hR j) ⟨i,Finset.mem_univ _,hi⟩)

end Law

variable {Ω : Type*} [MeasurableSpace Ω]

def RealisesAll (μ : Measure Ω) (n : ℕ) : Prop :=
  ∀ P : ProbabilityMeasure (Simplex n), ∃ Z : Ω → Simplex n,
    Measurable Z ∧ μ.map Z = P.toMeasure

private theorem law_util {n : ℕ} {μ : Measure Ω} (w : ℝ → ℝ)
    {Z : Ω → Simplex n} (hZ : Measurable Z) {P : ProbabilityMeasure (Simplex n)}
    (hP : μ.map Z = P.toMeasure) (i : Fin n) :
    Law.utility w i P = rho μ w (fun ω => (Z ω).val i) := by
  unfold Law.utility rho
  congr 1
  funext t
  congr 1
  unfold surv
  rw [← hP, measureReal_def, measureReal_def,
    Measure.map_apply hZ (measurableSet_lt measurable_const (simplex_meas n i))]
  rfl

theorem dominating_allocation {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℝ → ℝ} (hw : IsWeight w) (hc : ContinuousOn w (Icc 0 1))
    (hr : RealisesAll μ n) (Y : Fin n → Ω → ℝ) (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∃ W, IsPO μ w (fun _ => (1:ℝ)) W ∧ ∀ i, rho μ w (Y i) ≤ rho μ w (W i) := by
  let liftA (V : Fin n → Ω → ℝ) (hV : IsAlloc (fun _ => (1:ℝ)) V) (ω : Ω) : Simplex n :=
    ⟨fun i => V i ω, fun i => hV.2.1 i ω, hV.2.2 ω⟩
  have liftM (V : Fin n → Ω → ℝ) (hV : IsAlloc (fun _ => (1:ℝ)) V) :
      Measurable (liftA V hV) := by
    let U : Ω → (Fin n → ℝ) := fun ω i => V i ω
    have hu : Measurable U := Measurable.of_eval hV.1
    have hmem (ω) : U ω ∈ stdSimplex ℝ (Fin n) :=
      ⟨fun i => hV.2.1 i ω, hV.2.2 ω⟩
    have hs : MeasurableSet (stdSimplex ℝ (Fin n)) := (isCompact_stdSimplex ℝ (Fin n)).isClosed.measurableSet
    exact (MeasurableEmbedding.subtype_coe hs).measurable_comp_iff.mp hu
  let lawA (V : Fin n → Ω → ℝ) (hV : IsAlloc (fun _ => (1:ℝ)) V) :
      ProbabilityMeasure (Simplex n) := ⟨μ.map (liftA V hV), (Measure.isProbabilityMeasure_map_iff (liftM V hV).aemeasurable).2 inferInstance⟩
  have hscore (V : Fin n → Ω → ℝ) (hV : IsAlloc (fun _ => (1:ℝ)) V) (i : Fin n) :
      Law.utility w i (lawA V hV) = rho μ w (V i) := law_util w (liftM V hV) rfl i
  obtain ⟨Q,hQ,hmax⟩ := Law.dominating_law hw hc (lawA Y hY)
  obtain ⟨Z,hZm,hZQ⟩ := hr Q
  let W (i : Fin n) (ω : Ω) := (Z ω).val i
  have hW : IsAlloc (fun _ => (1:ℝ)) W :=
    ⟨fun i => (simplex_meas n i).comp hZm, fun i ω => (Z ω).property.1 i, fun ω => (Z ω).property.2⟩
  have hWQ (i : Fin n) : Law.utility w i Q = rho μ w (W i) := law_util w hZm hZQ i
  refine ⟨W,⟨hW,?_⟩,fun i => (hscore Y hY i) ▸ (hWQ i) ▸ hQ i⟩
  rintro ⟨V,hV,hdom,i,hi⟩
  exact hmax ⟨lawA V hV,fun j => by simpa only [hWQ j,hscore V hV j] using hdom j,
    i,by simpa only [hWQ i,hscore V hV i] using hi⟩

#print axioms Law.utility_continuous
#print axioms Law.dominating_law
#print axioms dominating_allocation
end EqConstantCompact
