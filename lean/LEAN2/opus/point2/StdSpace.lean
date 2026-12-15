/-
dep:point:thm (opus/point2), module 11: standard atomless probability spaces, literally.

* `exists_mod0_iso`: fact (F1) in its mod-0 form, PROVED: a standard Borel space `Ω` with an
  atomless Borel probability measure `P` is isomorphic mod 0 to `μ₀ = Leb|[0,1)`
  (measurable `Ψ : Ω → ℝ` carrying `P` to `μ₀`, measurable `Φ : ℝ → Ω` with `Φ ∘ Ψ = id` a.e.).
* `InvMP μ S`: Definition depP:point:defimp (invertible measure-preserving map: `S` is a bijection
  between two measurable sets of full measure, with measurable inverse, and preserves measure).
* `dep_point_thm_i_finite`: Theorem dep:point:thm (i) for laws with finitely many atoms and
  no atomless part, on any standard Borel atomless probability space. Unconditional.
* `dep_point_thm_i_of_eps`: Theorem dep:point:thm (i) for every bounded measurable `g`,
  CONDITIONAL on `EpsRange` (Lemma depP:point:thmA).
-/
import PointSol
import CumMap
import Rotation
import Pairing
import Main
import Countable
import Level
import Piece
import Sharp
import Cdf

open MeasureTheory Set Filter

namespace DepPoint

/-- A continuous injection of `ℝ` into `(0,1)`. -/
noncomputable def sig (x : ℝ) : ℝ := Real.arctan x / Real.pi + 1 / 2

theorem sig_mem (x : ℝ) : sig x ∈ Ioo (0:ℝ) 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan x
  have h2 := Real.arctan_lt_pi_div_two x
  have hpi := Real.pi_pos
  unfold sig
  constructor
  · have h3 : -(1 / 2 : ℝ) < Real.arctan x / Real.pi := by
      rw [lt_div_iff₀ hpi]; linarith
    linarith
  · have h3 : Real.arctan x / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hpi]; linarith
    linarith

theorem sig_continuous : Continuous sig := by
  unfold sig
  exact (Real.continuous_arctan.div_const _).add continuous_const

theorem sig_injective : Function.Injective sig := by
  intro x y h
  unfold sig at h
  have h1 : Real.arctan x / Real.pi = Real.arctan y / Real.pi := by linarith
  exact Real.arctan_injective ((div_left_inj' Real.pi_pos.ne').1 h1)

/-- Fact (F1), mod-0 form: a standard Borel space with an atomless probability measure is
isomorphic mod 0 to `([0,1), Leb)`. -/
theorem exists_mod0_iso {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    ∃ Ψ : Ω → ℝ, ∃ Φ : ℝ → Ω, MeasurePreserving Ψ P μ₀ ∧ Measurable Φ ∧
      ∀ᵐ x ∂P, Φ (Ψ x) = x := by
  haveI : Nonempty Ω := by
    by_contra hne
    have hemp : (univ : Set Ω) = ∅ :=
      Set.subset_empty_iff.1 (fun x _ => (hne ⟨x⟩).elim)
    have h1 : P univ = 1 := measure_univ
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  have hσ : MeasurableEmbedding sig := sig_continuous.measurableEmbedding sig_injective
  have hι : MeasurableEmbedding (sig ∘ embeddingReal Ω) :=
    hσ.comp (measurableEmbedding_embeddingReal Ω)
  set ι : Ω → ℝ := sig ∘ embeddingReal Ω with hιdef
  set ρ : Measure ℝ := Measure.map ι P with hρdef
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hι.measurable.aemeasurable).2 inferInstance
  haveI : NullSingletonClass ρ := ⟨fun y => by
    rw [hρdef, hι.map_apply]
    exact Set.Subsingleton.measure_zero (fun a ha b hb => hι.injective (ha.trans hb.symm)) P⟩
  have hsup : ρ (Ioo 0 1)ᶜ = 0 := by
    rw [hρdef, hι.map_apply]
    have hemp : ι ⁻¹' (Ioo (0:ℝ) 1)ᶜ = ∅ :=
      Set.subset_empty_iff.1 (fun ω h => (h (sig_mem _)).elim)
    rw [hemp, measure_empty]
  refine ⟨cdf ρ ∘ ι, hι.invFun ∘ cq ρ, ?_, hι.measurable_invFun.comp (cq_measurable hsup), ?_⟩
  · have h1 : MeasurePreserving ι P ρ := ⟨hι.measurable, rfl⟩
    have h2 : MeasurePreserving (cdf ρ) ρ μ₀ := ⟨(cdf_mono ρ).measurable, map_cdf hsup⟩
    exact h2.comp h1
  · have h : ∀ᵐ ω ∂P, cq ρ (cdf ρ (ι ω)) = ι ω :=
      ae_of_ae_map hι.measurable.aemeasurable (ae_cq_cdf hsup)
    filter_upwards [h] with ω hω
    show hι.invFun (cq ρ (cdf ρ (ι ω))) = ω
    rw [hω]
    exact hι.leftInverse_invFun ω

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Ψ : Ω → ℝ} {Φ : ℝ → Ω}

/-- Transfer of a model solution along a mod-0 isomorphism. -/
theorem Sol.of_model (hΨ : MeasurePreserving Ψ P μ₀) (hΦ : Measurable Φ)
    (hΦΨ : ∀ᵐ x ∂P, Φ (Ψ x) = x) {g : Ω → ℝ} {l u : ℝ}
    (h : Sol μ₀ (fun y => g (Φ y)) l u) : Sol P g l u := by
  refine h.conj hΨ hΦ hΦΨ (ae_right_inverse hΨ hΦ hΦΨ) ?_
  filter_upwards [hΦΨ] with x hx
  show g x = g (Φ (Ψ x))
  rw [hx]

theorem integral_model (hΨ : MeasurePreserving Ψ P μ₀) (hΦ : Measurable Φ)
    (hΦΨ : ∀ᵐ x ∂P, Φ (Ψ x) = x) {g : Ω → ℝ} (hg : Measurable g) :
    ∫ y, g (Φ y) ∂μ₀ = ∫ x, g x ∂P := by
  have h := integral_map (μ := P) (φ := Ψ) hΨ.measurable.aemeasurable
    (f := fun y => g (Φ y)) (hg.comp hΦ).aestronglyMeasurable
  rw [hΨ.map_eq] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [hΦΨ] with x hx
  show g (Φ (Ψ x)) = g x
  rw [hx]

end Transfer

/-- A.e. bounded functions lie a.e. between their essential infimum and supremum. -/
theorem ae_mem_Icc_ess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ}
    (hbdd : ∃ C : ℝ, ∀ᵐ x ∂P, |g x| ≤ C) :
    ∀ᵐ x ∂P, g x ∈ Icc (essInf g P) (essSup g P) := by
  obtain ⟨C, hC⟩ := hbdd
  have hb1 : IsBoundedUnder (· ≤ ·) (ae P) g :=
    ⟨C, Filter.eventually_map.2 (hC.mono fun x hx => (le_abs_self _).trans hx)⟩
  have hb2 : IsBoundedUnder (· ≥ ·) (ae P) g :=
    ⟨-C, Filter.eventually_map.2 (hC.mono fun x hx => by
      show -C ≤ g x
      have := neg_abs_le (g x)
      linarith)⟩
  filter_upwards [ae_le_essSup hb1, ae_essInf_le hb2] with x h1 h2
  exact ⟨h2, h1⟩

/-- Definition depP:point:defimp: an invertible measure-preserving map of `(X, μ)`.
`S` restricts to a bijection `X₀ → X₁` between measurable sets of full measure, its inverse there
is (the restriction of) a measurable `T`, and `μ(S⁻¹E) = μ(E)` for measurable `E ⊆ X₁`. -/
def InvMP {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : X → X) : Prop :=
  Measurable S ∧ ∃ X₀ X₁ : Set X, MeasurableSet X₀ ∧ MeasurableSet X₁ ∧ μ X₀ᶜ = 0 ∧ μ X₁ᶜ = 0 ∧
    BijOn S X₀ X₁ ∧ (∃ T : X → X, Measurable T ∧ InvOn T S X₀ X₁) ∧
    ∀ E : Set X, MeasurableSet E → E ⊆ X₁ → μ (X₀ ∩ S ⁻¹' E) = μ E

/-- The (S, T) form used in `Sol` gives an invertible measure-preserving map in the sense of
Definition depP:point:defimp. -/
theorem invMP_of_ae {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    {S T : X → X} (hS : Measurable S) (hT : Measurable T) (hSP : MeasurePreserving S μ μ)
    (hTS : ∀ᵐ x ∂μ, T (S x) = x) (hST : ∀ᵐ x ∂μ, S (T x) = x) : InvMP μ S := by
  have hι := measurableEmbedding_embeddingReal X
  have hmeq : ∀ {F : X → X}, Measurable F → MeasurableSet {x | F x = x} := by
    intro F hF
    have hset : {x | F x = x} = {x | embeddingReal X (F x) = embeddingReal X x} := by
      ext x
      exact ⟨fun h => congrArg _ h, fun h => hι.injective h⟩
    rw [hset]
    exact measurableSet_eq_fun (hι.measurable.comp hF) hι.measurable
  have hX₀ : μ {x | T (S x) = x}ᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hTS.mono fun x hx hx' => hx' hx)
  have hX₁ : μ {y | S (T y) = y}ᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hST.mono fun x hx hx' => hx' hx)
  refine ⟨hS, {x | T (S x) = x}, {y | S (T y) = y}, hmeq (hT.comp hS), hmeq (hS.comp hT),
    hX₀, hX₁, ⟨?_, ?_, ?_⟩, ⟨T, hT, ?_, ?_⟩, ?_⟩
  · intro x hx
    have hx1 : T (S x) = x := hx
    show S (T (S x)) = S x
    rw [hx1]
  · intro x hx x' hx' h
    have hx1 : T (S x) = x := hx
    have hx2 : T (S x') = x' := hx'
    exact hx1.symm.trans ((congrArg T h).trans hx2)
  · intro y hy
    have hy' : S (T y) = y := hy
    refine ⟨T y, ?_, hy'⟩
    show T (S (T y)) = T y
    rw [hy']
  · intro x hx
    exact hx
  · intro y hy
    exact hy
  · intro E hE _
    have h1 : μ ({x | T (S x) = x} ∩ S ⁻¹' E) = μ (S ⁻¹' E) := by
      apply measure_congr
      filter_upwards [hTS] with x hx
      exact propext ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [h1, hSP.measure_preimage hE.nullMeasurableSet]

/-- **Theorem dep:point:thm (i), laws with finitely many atoms and no atomless part.**
`Ω` standard Borel, `P` an atomless probability measure, `g` measurable with `g ∈ s` a.e.
for a finite set `s`, `∫ g dP = 0`.  Then there are an invertible measure-preserving `S` and a
measurable `G : Ω → [essinf g, esssup g]` with `g = G - G ∘ S` a.e. -/
theorem dep_point_thm_i_finite {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P] {g : Ω → ℝ} (hg : Measurable g)
    {s : Finset ℝ} (hs : ∀ᵐ x ∂P, g x ∈ s) (hint : ∫ x, g x ∂P = 0) :
    ∃ S : Ω → Ω, ∃ G : Ω → ℝ, InvMP P S ∧ Measurable G ∧
      (∀ x, G x ∈ Icc (essInf g P) (essSup g P)) ∧ ∀ᵐ x ∂P, g x = G x - G (S x) := by
  obtain ⟨Ψ, Φ, hΨ, hΦ, hΦΨ⟩ := exists_mod0_iso P
  have hΦP : MeasurePreserving Φ μ₀ P := measurePreserving_inverse hΨ hΦ hΦΨ
  have hbdd : ∃ C : ℝ, ∀ᵐ x ∂P, |g x| ≤ C :=
    ⟨∑ w ∈ s, |w|, hs.mono fun x hx => Finset.single_le_sum (fun w _ => abs_nonneg w) hx⟩
  have hlu := ae_mem_Icc_ess hbdd
  have hi : ∫ y, g (Φ y) ∂μ₀ = 0 := by rw [integral_model hΨ hΦ hΦΨ hg]; exact hint
  have hmodel : Sol μ₀ (fun y => g (Φ y)) (essInf g P) (essSup g P) :=
    model_finite_range (hg.comp hΦ) (hΦP.quasiMeasurePreserving.ae hs) hi
      (hΦP.quasiMeasurePreserving.ae hlu)
  obtain ⟨S, T, G, hS, hT, hG, hSP, hTS, hST, hGb, hEq⟩ := Sol.of_model hΨ hΦ hΦΨ hmodel
  exact ⟨S, G, invMP_of_ae hS hT hSP hTS hST, hG, hGb, hEq⟩

/-- **Theorem dep:point:thm (i), every bounded `g`, CONDITIONAL on `EpsRange`**
(Lemma depP:point:thmA, the ε-range version on the model `([0,1), Leb)`). -/
theorem dep_point_thm_i_of_eps (H : EpsRange) {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P] {g : Ω → ℝ}
    (hg : Measurable g) (hbdd : ∃ C : ℝ, ∀ᵐ x ∂P, |g x| ≤ C) (hint : ∫ x, g x ∂P = 0) :
    ∃ S : Ω → Ω, ∃ G : Ω → ℝ, InvMP P S ∧ Measurable G ∧
      (∀ x, G x ∈ Icc (essInf g P) (essSup g P)) ∧ ∀ᵐ x ∂P, g x = G x - G (S x) := by
  obtain ⟨Ψ, Φ, hΨ, hΦ, hΦΨ⟩ := exists_mod0_iso P
  have hΦP : MeasurePreserving Φ μ₀ P := measurePreserving_inverse hΨ hΦ hΦΨ
  have hlu := ae_mem_Icc_ess hbdd
  have hi : ∫ y, g (Φ y) ∂μ₀ = 0 := by rw [integral_model hΨ hΦ hΦΨ hg]; exact hint
  have hmodel : Sol μ₀ (fun y => g (Φ y)) (essInf g P) (essSup g P) :=
    sharp_of_eps H (hg.comp hΦ) (hΦP.quasiMeasurePreserving.ae hlu) hi
  obtain ⟨S, T, G, hS, hT, hG, hSP, hTS, hST, hGb, hEq⟩ := Sol.of_model hΨ hΦ hΦΨ hmodel
  exact ⟨S, G, invMP_of_ae hS hT hSP hTS hST, hG, hGb, hEq⟩

end DepPoint
