/-
Law realisation for ER: a uniform random variable on (0,1) can realise
every probability law on a nonempty standard Borel space. Uniform's
law is Lebesgue measure restricted to (0,1), equivalent to the paper's
[0,1] law since the endpoints have measure zero.
-/
import EqAtomless
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace EqUniformLaw

noncomputable def quantile (P : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0:ℝ) 1 then sInf {x | u ≤ cdf P x} else 0

theorem quantile_le (P : Measure ℝ) {u x : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    quantile P u ≤ x ↔ u ≤ cdf P x := by
  have hn : {x | u ≤ cdf P x}.Nonempty := by
    have h := (tendsto_cdf_atTop (μ := P)).eventually (lt_mem_nhds hu.2)
    obtain ⟨y,hy⟩ := h.exists
    exact ⟨y,hy.le⟩
  have hb : BddBelow {x | u ≤ cdf P x} := by
    have h := (tendsto_cdf_atBot (μ := P)).eventually (gt_mem_nhds hu.1)
    obtain ⟨y,hy⟩ := h.exists
    exact ⟨y,fun z hz => le_of_not_gt fun hzy => (not_le_of_gt hy)
      (hz.trans (monotone_cdf P hzy.le))⟩
  rw [quantile, ite_eq_left hu]
  constructor
  · intro hx
    by_contra! h
    have he := ((cdf P).right_continuous x).mono Ioi_subset_Ici_self
    have hf := he.tendsto.eventually (gt_mem_nhds h)
    obtain ⟨y,hy,hxy⟩ := (hf.and self_mem_nhdsWithin).exists
    have hl : y ≤ sInf {z | u ≤ cdf P z} :=
      le_csInf hn fun z hz => le_of_not_gt fun hyz =>
        (not_le_of_gt hy) (hz.trans (monotone_cdf P hyz.le))
    exact (not_lt_of_ge (hl.trans hx)) hxy
  · exact csInf_le hb

theorem measurable_quantile (P : Measure ℝ) : Measurable (quantile P) := by
  apply measurable_of_Iic
  intro x
  have he : quantile P ⁻¹' Iic x = (Ioo 0 1 ∩ Iic (cdf P x)) ∪
      (if 0 ≤ x then (Ioo 0 1)ᶜ else ∅) := by
    ext u
    by_cases h : u ∈ Ioo (0:ℝ) 1
    · rw [mem_preimage, mem_Iic, quantile_le P h]
      by_cases hx : 0 ≤ x <;> simp [h,hx]
    · by_cases hx : 0 ≤ x <;> simp [quantile,h,hx]
  rw [he]
  refine (measurableSet_Ioo.inter measurableSet_Iic).union ?_
  split_ifs
  · exact measurableSet_Ioo.compl
  · exact MeasurableSet.empty

theorem quantile_map (P : Measure ℝ) [IsProbabilityMeasure P] :
    ((volume : Measure ℝ).restrict (Ioo 0 1)).map (quantile P) = P := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_quantile P) measurableSet_Iic,
    Measure.restrict_apply (measurable_quantile P measurableSet_Iic)]
  rw [show quantile P ⁻¹' Iic x ∩ Ioo (0:ℝ) 1 = Ioo 0 1 ∩ Iic (cdf P x) by
    ext u
    by_cases hu : u ∈ Ioo (0:ℝ) 1
    · simp [hu, show quantile P u ≤ x ↔ _ from quantile_le P hu]
    · simp [hu]]
  have ha : cdf P x ≤ 1 := cdf_le_one P x
  have hh : volume (Ioo (0:ℝ) 1 ∩ Iic (cdf P x)) = ENNReal.ofReal (cdf P x) := by
    by_cases h : cdf P x = 1
    · rw [h, inter_eq_left.mpr (show Ioo (0:ℝ) 1 ⊆ Iic 1 from fun _ hx => hx.2.le)]
      norm_num [Real.volume_Ioo]
    · have hlt : cdf P x < 1 := lt_of_le_of_ne ha h
      rw [show Ioo (0:ℝ) 1 ∩ Iic (cdf P x) = Ioc 0 (cdf P x) by
        ext u
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt hlt⟩,h.2⟩⟩,
        Real.volume_Ioc, sub_zero]
  rw [hh, ofReal_cdf]

theorem realise {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A] {μ : Measure Ω}
    (U : Ω → ℝ) (hUm : Measurable U) (hU : μ.map U = volume.restrict (Ioo 0 1))
    (P : Measure A) [IsProbabilityMeasure P] :
    ∃ Z : Ω → A, Measurable Z ∧ μ.map Z = P := by
  obtain ⟨e,he⟩ := exists_measurableEmbedding_real A
  let Q := P.map e
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
  let Z := he.invFun ∘ quantile Q ∘ U
  have hq := measurable_quantile Q
  refine ⟨Z, he.measurable_invFun.comp (hq.comp hUm), ?_⟩
  change μ.map (he.invFun ∘ (quantile Q ∘ U)) = P
  rw [← Measure.map_map he.measurable_invFun (hq.comp hUm), ← Measure.map_map hq hUm,
    hU, quantile_map]
  change (P.map e).map he.invFun = P
  rw [Measure.map_map he.measurable_invFun he.measurable,
    show he.invFun ∘ e = id from funext he.leftInverse_invFun, Measure.map_id]

#print axioms quantile_le
#print axioms quantile_map
#print axioms realise

theorem atomless_of_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (hUm : Measurable U)
    (hU : μ.map U = volume.restrict (Ioo 0 1)) : EqAtomless.Atomless μ := by
  intro s hs hp
  let f (x : ℝ) := μ.real (s ∩ U ⁻¹' Iic x)
  have fmono : Monotone f := fun a b hab => measureReal_mono
    (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.mpr hab)))
  have fdiff {a b : ℝ} (hab : a ≤ b) : f b - f a ≤ b - a := by
    have hu : (s ∩ U ⁻¹' Iic a) ∪ (s ∩ U ⁻¹' Ioc a b) = s ∩ U ⁻¹' Iic b := by
      ext ω
      change ((ω ∈ s ∧ U ω ≤ a) ∨ (ω ∈ s ∧ a < U ω ∧ U ω ≤ b)) ↔ ω ∈ s ∧ U ω ≤ b
      constructor
      · rintro (⟨hs,hwa⟩ | ⟨hs,_,hwb⟩)
        · exact ⟨hs,hwa.trans hab⟩
        · exact ⟨hs,hwb⟩
      · rintro ⟨hs,hwb⟩
        rcases le_or_gt (U ω) a with h | h
        · exact Or.inl ⟨hs,h⟩
        · exact Or.inr ⟨hs,h,hwb⟩
    have hdis : Disjoint (s ∩ U ⁻¹' Iic a) (s ∩ U ⁻¹' Ioc a b) :=
      disjoint_left.mpr fun _ h₁ h₂ => h₂.2.1.not_ge h₁.2
    have he := measureReal_union (μ := μ) hdis (hs.inter (hUm measurableSet_Ioc))
    rw [hu] at he
    have hle : μ.real (s ∩ U ⁻¹' Ioc a b) ≤ b-a := by
      calc
        _ ≤ μ.real (U ⁻¹' Ioc a b) := measureReal_mono inter_subset_right
        _ = (volume.restrict (Ioo 0 1)).real (Ioc a b) := by
          simp only [measureReal_def]
          rw [← Measure.map_apply hUm measurableSet_Ioc, hU]
        _ ≤ volume.real (Ioc a b) := by
          rw [measureReal_restrict_apply measurableSet_Ioc]
          exact measureReal_mono inter_subset_left (by simp [Real.volume_Ioc])
        _ = _ := by simp [measureReal_def, Real.volume_Ioc,sub_nonneg.mpr hab]
    change f b = f a + _ at he
    linarith
  have hf : Continuous f := by
    apply (show LipschitzWith 1 f from ?_).continuous
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rcases le_total a b with h | h
    · rw [dist_comm (f a), dist_comm a, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (fmono h)), abs_of_nonneg (sub_nonneg.mpr h)]
      simpa using fdiff h
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (fmono h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      simpa using fdiff h
  have hnull (t : Set ℝ) (ht : MeasurableSet t) (hd : Disjoint t (Ioo 0 1)) :
      μ (U ⁻¹' t) = 0 := by
    rw [← Measure.map_apply hUm ht,hU,Measure.restrict_apply ht,hd.inter_eq,measure_empty]
  have h0 : f 0 = 0 := by
    have he : μ (U ⁻¹' Iic 0) = 0 := hnull _ measurableSet_Iic
      (disjoint_left.2 fun _ h₁ h₂ => h₂.1.not_ge h₁)
    change (μ (s ∩ U ⁻¹' Iic 0)).toReal = 0
    rw [measure_mono_null inter_subset_right he, ENNReal.toReal_zero]
  have h1 : f 1 = μ.real s := by
    have he : μ (U ⁻¹' Ioi 1) = 0 := hnull _ measurableSet_Ioi
      (disjoint_left.2 fun _ h₁ h₂ => h₂.2.not_ge h₁.le)
    have hae : ∀ᵐ ω ∂μ, U ω ≤ 1 := by simpa [ae_iff, not_le, preimage] using he
    apply measureReal_congr
    filter_upwards [hae] with ω hω
    simp [hω]
  have hhalf : μ.real s / 2 ∈ Icc (f 0) (f 1) := by
    rw [h0,h1]
    constructor <;> linarith
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf.continuousOn hhalf
  refine ⟨s ∩ U ⁻¹' Iic x, inter_subset_left,hs.inter (hUm measurableSet_Iic),?_,?_⟩
  · change 0 < f x
    linarith
  · change f x < μ.real s
    linarith

#print axioms atomless_of_uniform
end EqUniformLaw
