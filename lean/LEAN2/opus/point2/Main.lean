/-
dep:point:thm (opus/point2), module 5: the main statements (part (i), finite-range case).

Modelling of "standard atomless probability space": the model is `μ₀ = Leb|[0,1)` as a measure
on `ℝ` (the document, (F1), proves everything on `([0,1), Leb)`); an abstract `(Ω, P)` is
"standard atomless" when it comes with a measurable equivalence `e : Ω ≃ᵐ ℝ` carrying `P`
to `μ₀` (the content of (F1)).

Main results:
* `model_finite_range`: on the model, every measurable `f` whose law has finitely many atoms and
  no atomless part (`f ∈ s` a.e. for a finite `s`), with `∫ f = 0` and `f ∈ [l,u]` a.e.,
  has an invertible measure-preserving `S` (with a.e.-inverse `T`) and measurable
  `G : ℝ → [l,u]` with `f = G - G ∘ S` a.e.  (Theorem dep:point:thm (i), finite-range case,
  sharp range: taking `l = essinf f`, `u = esssup f` gives `model_finite_range_ess`.)
* `standard_finite_range`: the same on an abstract standard atomless space.
-/
import PointSol
import CumMap
import Rotation
import Pairing

open MeasureTheory Set Filter
open scoped BigOperators

namespace DepPoint

/-- The model space: `[0,1)` with Lebesgue measure, as a measure on `ℝ`. -/
noncomputable def μ₀ : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, Measure.restrict_apply_univ]⟩

variable {f : ℝ → ℝ} {l u : ℝ}

/-- A function with a.e. values in a finite set is a.e. a finite sum of indicator functions. -/
theorem ae_eq_sum_indicator {s : Finset ℝ} (hs : ∀ᵐ x ∂μ₀, f x ∈ s) :
    f =ᵐ[μ₀] fun x => ∑ w ∈ s, (f ⁻¹' {w}).indicator (fun _ => w) x := by
  classical
  filter_upwards [hs] with x hx
  show f x = ∑ w ∈ s, (f ⁻¹' {w}).indicator (fun _ => w) x
  rw [Finset.sum_eq_single (f x)]
  · simp [indicator]
  · intro w _ hw
    simp [indicator, Ne.symm hw]
  · intro h; exact absurd hx h

theorem integrable_of_finite_range (hf : Measurable f) {s : Finset ℝ}
    (hs : ∀ᵐ x ∂μ₀, f x ∈ s) : Integrable f μ₀ := by
  refine (integrable_finset_sum s fun w _ => ?_).congr (ae_eq_sum_indicator hs).symm
  exact (integrable_const w).indicator (hf (measurableSet_singleton w))

theorem integral_eq_sum_finite_range (hf : Measurable f) {s : Finset ℝ}
    (hs : ∀ᵐ x ∂μ₀, f x ∈ s) :
    ∫ x, f x ∂μ₀ = ∑ w ∈ s, (μ₀ (f ⁻¹' {w})).toReal * w := by
  rw [integral_congr_ae (ae_eq_sum_indicator hs), integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro w _
    rw [integral_indicator_const w (hf (measurableSet_singleton w)), smul_eq_mul, measureReal_def]
  · intro w _
    exact (integrable_const w).indicator (hf (measurableSet_singleton w))

/-- Theorem dep:point:thm (i) on the model, for a law with finitely many atoms and no atomless
part: `f ∈ s` a.e. (`s` finite), `∫ f = 0`, `f ∈ [l,u]` a.e. -/
theorem model_finite_range (hf : Measurable f) {s : Finset ℝ} (hs : ∀ᵐ x ∂μ₀, f x ∈ s)
    (hint : ∫ x, f x ∂μ₀ = 0) (hlu : ∀ᵐ x ∂μ₀, f x ∈ Icc l u) : Sol μ₀ f l u := by
  classical
  have hfi : Integrable f μ₀ := integrable_of_finite_range hf hs
  have hl : l ≤ 0 := by
    have := integral_mono_ae (integrable_const l) hfi (hlu.mono fun x hx => hx.1)
    rwa [integral_const, probReal_univ, one_smul, hint] at this
  have hu : 0 ≤ u := by
    have := integral_mono_ae hfi (integrable_const u) (hlu.mono fun x hx => hx.2)
    rwa [integral_const, probReal_univ, one_smul, hint] at this
  -- the atoms
  set A : ℝ → Set ℝ := fun w => Ico 0 1 ∩ f ⁻¹' {w} with hAdef
  have hAm : ∀ w, MeasurableSet (A w) := fun w =>
    measurableSet_Ico.inter (hf (measurableSet_singleton w))
  have hAsub : ∀ w, A w ⊆ Ico 0 1 := fun w => inter_subset_left
  have hAfin : ∀ w, volume (A w) ≠ ⊤ := fun w => volB_ne_top (hAsub w)
  set s' := s.filter (fun w => 0 < (volume (A w)).toReal) with hs'def
  set L := s'.image (fun w => (A w, w)) with hLdef
  have hinj : Function.Injective (fun w : ℝ => (A w, w)) := fun a b h => by
    simpa using congrArg Prod.snd h
  have hmemL : ∀ q ∈ L, ∃ w ∈ s', q = (A w, w) := fun q hq => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨w, hw, rfl⟩
  have hnull_lu : volume {x | x ∈ Ico 0 1 ∧ f x ∉ Icc l u} = 0 := by
    have := hlu
    unfold μ₀ at this
    rw [ae_restrict_iff' measurableSet_Ico, ae_iff] at this
    simpa only [not_imp] using this
  have hnull_s : volume {x | x ∈ Ico 0 1 ∧ f x ∉ s} = 0 := by
    have := hs
    unfold μ₀ at this
    rw [ae_restrict_iff' measurableSet_Ico, ae_iff] at this
    simpa only [not_imp] using this
  have hF : Fam L f l u := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq; obtain ⟨w, _, rfl⟩ := hmemL q hq; exact hAm w
    · intro q hq; obtain ⟨w, _, rfl⟩ := hmemL q hq; exact hAsub w
    · intro q hq; obtain ⟨w, hw, rfl⟩ := hmemL q hq; exact (Finset.mem_filter.1 hw).2
    · intro q hq q' hq' hne
      obtain ⟨w, _, rfl⟩ := hmemL q hq
      obtain ⟨w', _, rfl⟩ := hmemL q' hq'
      have hww' : w ≠ w' := fun h => hne (by rw [h])
      show Disjoint (A w) (A w')
      rw [Set.disjoint_left]
      rintro x ⟨_, hx⟩ ⟨_, hx'⟩
      simp only [mem_preimage, mem_singleton_iff] at hx hx'
      exact hww' (hx.symm.trans hx')
    · intro q hq x hx
      obtain ⟨w, _, rfl⟩ := hmemL q hq
      exact hx.2
    · intro q hq
      obtain ⟨w, hw, rfl⟩ := hmemL q hq
      by_contra h
      have hsub : A w ⊆ {x | x ∈ Ico 0 1 ∧ f x ∉ Icc l u} := by
        rintro x ⟨hx1, hx2⟩
        simp only [mem_preimage, mem_singleton_iff] at hx2
        exact ⟨hx1, by rw [hx2]; exact h⟩
      have := (Finset.mem_filter.1 hw).2
      rw [measure_mono_null hsub hnull_lu] at this
      simp at this
    · rw [hLdef, Finset.sum_image (fun a _ b _ h => hinj h), hs'def, Finset.sum_filter_of_ne]
      · rw [← hint, integral_eq_sum_finite_range hf hs]
        apply Finset.sum_congr rfl
        intro w _
        show (volume (A w)).toReal * w = (μ₀ (f ⁻¹' {w})).toReal * w
        unfold μ₀
        rw [Measure.restrict_apply (hf (measurableSet_singleton w)), Set.inter_comm]
      · intro w _ hw
        rcases (ENNReal.toReal_nonneg : 0 ≤ (volume (A w)).toReal).lt_or_eq with h | h
        · exact h
        · exfalso; apply hw
          show (volume (A w)).toReal * w = 0
          rw [← h, zero_mul]
  have hsol := sol_fam hl hu L.card L rfl hF
  refine hsol.restrict_congr ?_
  rw [ae_eq_set]
  constructor
  · have : (⋃ q ∈ L, q.1) \ Ico 0 1 = ∅ := by
      rw [diff_eq_empty]
      intro x hx
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨q, hq, hx⟩ := hx
      obtain ⟨w, _, rfl⟩ := hmemL q hq
      exact hAsub w hx
    rw [this, measure_empty]
  · apply measure_mono_null (t := {x | x ∈ Ico 0 1 ∧ f x ∉ s} ∪
      ⋃ w ∈ s.filter (fun w => ¬ 0 < (volume (A w)).toReal), A w)
    · rintro x ⟨hx1, hx2⟩
      by_cases hfs : f x ∈ s
      · right
        simp only [mem_iUnion, exists_prop]
        refine ⟨f x, Finset.mem_filter.2 ⟨hfs, fun hpos => hx2 ?_⟩, hx1, rfl⟩
        simp only [mem_iUnion, exists_prop]
        exact ⟨(A (f x), f x), Finset.mem_image.2 ⟨f x, Finset.mem_filter.2 ⟨hfs, hpos⟩, rfl⟩,
          hx1, rfl⟩
      · exact Or.inl ⟨hx1, hfs⟩
    · apply measure_union_null hnull_s
      rw [← Finset.set_biUnion_coe, measure_biUnion_null_iff (Finset.countable_toSet _)]
      intro w hw
      have hw : w ∈ s.filter (fun w => ¬ 0 < (volume (A w)).toReal) := hw
      have h := (Finset.mem_filter.1 hw).2
      rw [not_lt] at h
      have := le_antisymm h ENNReal.toReal_nonneg
      rwa [ENNReal.toReal_eq_zero_iff, or_iff_left (hAfin w)] at this

/-- A.e. finite-valued functions are a.e. bounded above and below. -/
theorem isBoundedUnder_of_finite_range {s : Finset ℝ} (hs : ∀ᵐ x ∂μ₀, f x ∈ s) :
    IsBoundedUnder (· ≤ ·) (ae μ₀) f ∧ IsBoundedUnder (· ≥ ·) (ae μ₀) f := by
  constructor
  · refine ⟨∑ w ∈ s, |w|, Filter.eventually_map.2 ?_⟩
    filter_upwards [hs] with x hx
    calc f x ≤ |f x| := le_abs_self _
      _ ≤ ∑ w ∈ s, |w| := Finset.single_le_sum (fun w _ => abs_nonneg w) hx
  · refine ⟨-∑ w ∈ s, |w|, Filter.eventually_map.2 ?_⟩
    filter_upwards [hs] with x hx
    have : |f x| ≤ ∑ w ∈ s, |w| := Finset.single_le_sum (fun w _ => abs_nonneg w) hx
    have h2 := neg_abs_le (f x)
    show -∑ w ∈ s, |w| ≤ f x
    linarith

/-- Theorem dep:point:thm (i) on the model with the sharp range `[essinf f, esssup f]`
(finite-range case). -/
theorem model_finite_range_ess (hf : Measurable f) {s : Finset ℝ} (hs : ∀ᵐ x ∂μ₀, f x ∈ s)
    (hint : ∫ x, f x ∂μ₀ = 0) : Sol μ₀ f (essInf f μ₀) (essSup f μ₀) := by
  obtain ⟨hb1, hb2⟩ := isBoundedUnder_of_finite_range hs
  refine model_finite_range hf hs hint ?_
  filter_upwards [ae_le_essSup hb1, ae_essInf_le hb2] with x h1 h2
  exact ⟨h2, h1⟩

/-- Theorem dep:point:thm (i) on an abstract standard atomless probability space `(Ω, P)`,
modelled by a measurable equivalence `e : Ω ≃ᵐ ℝ` carrying `P` to `μ₀ = Leb|[0,1)` (this is (F1));
finite-range case. -/
theorem standard_finite_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω ≃ᵐ ℝ) (he : MeasurePreserving e P μ₀)
    {g : Ω → ℝ} (hg : Measurable g) {s : Finset ℝ} (hs : ∀ᵐ x ∂P, g x ∈ s)
    (hint : ∫ x, g x ∂P = 0) {l u : ℝ} (hlu : ∀ᵐ x ∂P, g x ∈ Icc l u) : Sol P g l u := by
  have hes : MeasurePreserving e.symm μ₀ P := he.symm e
  set ft : ℝ → ℝ := fun y => g (e.symm y) with hftdef
  have hftm : Measurable ft := hg.comp e.symm.measurable
  have hfts : ∀ᵐ y ∂μ₀, ft y ∈ s := hes.quasiMeasurePreserving.ae hs
  have hftlu : ∀ᵐ y ∂μ₀, ft y ∈ Icc l u := hes.quasiMeasurePreserving.ae hlu
  have hftint : ∫ y, ft y ∂μ₀ = 0 := by
    rw [← he.integral_comp' ft, ← hint]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [hftdef]
  have hsol := model_finite_range hftm hfts hftint hftlu
  refine hsol.conj he e.symm.measurable (Eventually.of_forall fun x => e.symm_apply_apply x)
    (Eventually.of_forall fun y => e.apply_symm_apply y) (Eventually.of_forall fun x => ?_)
  simp [hftdef]

/-- The same with the sharp range `[essinf g, esssup g]`. -/
theorem standard_finite_range_ess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω ≃ᵐ ℝ) (he : MeasurePreserving e P μ₀)
    {g : Ω → ℝ} (hg : Measurable g) {s : Finset ℝ} (hs : ∀ᵐ x ∂P, g x ∈ s)
    (hint : ∫ x, g x ∂P = 0) : Sol P g (essInf g P) (essSup g P) := by
  haveI : IsProbabilityMeasure P := by
    constructor
    have h := he.measure_preimage MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at h
    rw [h]
    exact measure_univ
  refine standard_finite_range e he hg hs hint ?_
  have hb1 : IsBoundedUnder (· ≤ ·) (ae P) g := by
    refine ⟨∑ w ∈ s, |w|, Filter.eventually_map.2 ?_⟩
    filter_upwards [hs] with x hx
    calc g x ≤ |g x| := le_abs_self _
      _ ≤ ∑ w ∈ s, |w| := Finset.single_le_sum (fun w _ => abs_nonneg w) hx
  have hb2 : IsBoundedUnder (· ≥ ·) (ae P) g := by
    refine ⟨-∑ w ∈ s, |w|, Filter.eventually_map.2 ?_⟩
    filter_upwards [hs] with x hx
    have : |g x| ≤ ∑ w ∈ s, |w| := Finset.single_le_sum (fun w _ => abs_nonneg w) hx
    have h2 := neg_abs_le (g x)
    show -∑ w ∈ s, |w| ≤ g x
    linarith
  filter_upwards [ae_le_essSup hb1, ae_essInf_le hb2] with x h1 h2
  exact ⟨h2, h1⟩

/-- Unfolded form of the conclusion of `standard_finite_range`, as in the claim:
an invertible measure-preserving `S` (bijection between full-measure sets, with measurable
inverse `T`) and a measurable `G : Ω → [l,u]` with `g = G - G ∘ S` a.e. -/
theorem standard_finite_range' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω ≃ᵐ ℝ) (he : MeasurePreserving e P μ₀)
    {g : Ω → ℝ} (hg : Measurable g) {s : Finset ℝ} (hs : ∀ᵐ x ∂P, g x ∈ s)
    (hint : ∫ x, g x ∂P = 0) {l u : ℝ} (hlu : ∀ᵐ x ∂P, g x ∈ Icc l u) :
    ∃ S T : Ω → Ω, ∃ G : Ω → ℝ, Measurable S ∧ Measurable T ∧ Measurable G ∧
      MeasurePreserving S P P ∧ (∀ᵐ x ∂P, T (S x) = x) ∧ (∀ᵐ x ∂P, S (T x) = x) ∧
      (∀ x, G x ∈ Icc l u) ∧ (∀ᵐ x ∂P, g x = G x - G (S x)) :=
  standard_finite_range e he hg hs hint hlu

end DepPoint
