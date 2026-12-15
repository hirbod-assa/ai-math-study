/-
dep:point:thm (opus/point2), module 1: the solution predicate.

`Sol μ f l u` says: there are measurable `S T : X → X` with `S` measure preserving for `μ`,
`T ∘ S = id` and `S ∘ T = id` `μ`-a.e. (so `S` is an invertible measure-preserving map in the
sense of Definition depP:point:defimp: a bijection between full-measure sets with measurable
inverse), and a measurable `G : X → [l,u]` with `f = G - G ∘ S` `μ`-a.e.

Generic lemmas: a.e.-congruence in `f`, monotonicity in `[l,u]`, the zero solution, negation,
inverse of a measure-preserving map with a.e.-inverse, conjugation by a mod-0 isomorphism,
and gluing of two solutions on disjoint invariant pieces.
-/
import Mathlib

open MeasureTheory Set Filter

namespace DepPoint

/-- Invertible measure-preserving `S` (with a.e.-inverse `T`) and `G : X → [l,u]`
with `f = G - G ∘ S` a.e. -/
def Sol {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (l u : ℝ) : Prop :=
  ∃ S T : X → X, ∃ G : X → ℝ, Measurable S ∧ Measurable T ∧ Measurable G ∧
    MeasurePreserving S μ μ ∧ (∀ᵐ x ∂μ, T (S x) = x) ∧ (∀ᵐ x ∂μ, S (T x) = x) ∧
    (∀ x, G x ∈ Icc l u) ∧ (∀ᵐ x ∂μ, f x = G x - G (S x))

theorem le_or_lt' (a b : ℝ) : a ≤ b ∨ b < a := by
  by_cases h : a ≤ b
  · exact Or.inl h
  · exact Or.inr (not_le.1 h)

theorem lt_or_le' (a b : ℝ) : a < b ∨ b ≤ a := by
  by_cases h : a < b
  · exact Or.inl h
  · exact Or.inr (not_lt.1 h)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {l u : ℝ}

theorem Sol.congr_ae (h : Sol μ f l u) (hfg : f =ᵐ[μ] g) : Sol μ g l u := by
  obtain ⟨S, T, G, hS, hT, hG, hSP, hTS, hST, hGb, hEq⟩ := h
  refine ⟨S, T, G, hS, hT, hG, hSP, hTS, hST, hGb, ?_⟩
  filter_upwards [hEq, hfg] with x hx hx'
  rw [← hx', hx]

theorem Sol.mono (h : Sol μ f l u) {l' u' : ℝ} (hl : l' ≤ l) (hu : u ≤ u') : Sol μ f l' u' := by
  obtain ⟨S, T, G, hS, hT, hG, hSP, hTS, hST, hGb, hEq⟩ := h
  exact ⟨S, T, G, hS, hT, hG, hSP, hTS, hST,
    fun x => ⟨hl.trans (hGb x).1, (hGb x).2.trans hu⟩, hEq⟩

theorem sol_zero (hf : ∀ᵐ x ∂μ, f x = 0) (hl : l ≤ 0) (hu : 0 ≤ u) : Sol μ f l u := by
  refine ⟨id, id, fun _ => 0, measurable_id, measurable_id, measurable_const,
    MeasurePreserving.id μ, Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => rfl,
    fun _ => ⟨hl, hu⟩, ?_⟩
  filter_upwards [hf] with x hx
  simp [hx]

theorem Sol.neg (h : Sol μ f l u) : Sol μ (fun x => -f x) (-u) (-l) := by
  obtain ⟨S, T, G, hS, hT, hG, hSP, hTS, hST, hGb, hEq⟩ := h
  refine ⟨S, T, fun x => -G x, hS, hT, hG.neg, hSP, hTS, hST,
    fun x => ⟨neg_le_neg (hGb x).2, neg_le_neg (hGb x).1⟩, ?_⟩
  filter_upwards [hEq] with x hx
  show -f x = -G x - -G (S x)
  rw [hx]; ring

/-- A measure-preserving map with a measurable a.e. left inverse: the inverse is
measure preserving too. -/
theorem measurePreserving_inverse {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {Ψ : X → Y} {Φ : Y → X} (hΨ : MeasurePreserving Ψ μ ν) (hΦ : Measurable Φ)
    (hΦΨ : ∀ᵐ x ∂μ, Φ (Ψ x) = x) : MeasurePreserving Φ ν μ := by
  refine ⟨hΦ, ?_⟩
  ext E hE
  rw [Measure.map_apply hΦ hE, ← hΨ.map_eq, Measure.map_apply hΨ.measurable (hΦ hE)]
  apply measure_congr
  filter_upwards [hΦΨ] with x hx
  simp only [mem_preimage, hx]

/-- A measure-preserving map with a measurable a.e. left inverse is also an a.e. right inverse,
when equality of points in the target is a measurable relation. -/
theorem ae_right_inverse {Y : Type*} [MeasurableSpace Y] [AddGroup Y] [MeasurableSingletonClass Y]
    [MeasurableSub₂ Y] {ν : Measure Y}
    {Ψ : X → Y} {Φ : Y → X} (hΨ : MeasurePreserving Ψ μ ν) (hΦ : Measurable Φ)
    (hΦΨ : ∀ᵐ x ∂μ, Φ (Ψ x) = x) : ∀ᵐ y ∂ν, Ψ (Φ y) = y := by
  have hm : MeasurableSet {y | Ψ (Φ y) = y} :=
    measurableSet_eq_fun (hΨ.measurable.comp hΦ) measurable_id
  rw [← hΨ.map_eq, ae_map_iff hΨ.measurable.aemeasurable hm]
  filter_upwards [hΦΨ] with x hx
  simp only [hx]

/-- Conjugation of a solution by a mod-0 isomorphism `Ψ : (X,μ) → (Y,ν)` with inverse `Φ`. -/
theorem Sol.conj {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ft : Y → ℝ}
    (h : Sol ν ft l u) {Ψ : X → Y} {Φ : Y → X} (hΨ : MeasurePreserving Ψ μ ν) (hΦ : Measurable Φ)
    (hΦΨ : ∀ᵐ x ∂μ, Φ (Ψ x) = x) (hΨΦ : ∀ᵐ y ∂ν, Ψ (Φ y) = y)
    (hf : ∀ᵐ x ∂μ, f x = ft (Ψ x)) : Sol μ f l u := by
  obtain ⟨S, T, G, hS, hT, hG, hSP, hTS, hST, hGb, hEq⟩ := h
  have hΦP : MeasurePreserving Φ ν μ := measurePreserving_inverse hΨ hΦ hΦΨ
  have hSΨ : MeasurePreserving (fun x => S (Ψ x)) μ ν := hSP.comp hΨ
  have hTP : MeasurePreserving T ν ν := measurePreserving_inverse hSP hT hTS
  have hTΨ : MeasurePreserving (fun x => T (Ψ x)) μ ν := hTP.comp hΨ
  refine ⟨fun x => Φ (S (Ψ x)), fun x => Φ (T (Ψ x)), fun x => G (Ψ x),
    hΦ.comp (hS.comp hΨ.measurable), hΦ.comp (hT.comp hΨ.measurable), hG.comp hΨ.measurable,
    hΦP.comp hSΨ, ?_, ?_, fun x => hGb _, ?_⟩
  · -- T (S x) = x
    have h1 : ∀ᵐ x ∂μ, Ψ (Φ (S (Ψ x))) = S (Ψ x) := hSΨ.quasiMeasurePreserving.ae hΨΦ
    have h2 : ∀ᵐ x ∂μ, T (S (Ψ x)) = Ψ x := hΨ.quasiMeasurePreserving.ae hTS
    filter_upwards [h1, h2, hΦΨ] with x hx1 hx2 hx3
    simp only [hx1, hx2, hx3]
  · -- S (T x) = x
    have h1 : ∀ᵐ x ∂μ, Ψ (Φ (T (Ψ x))) = T (Ψ x) := hTΨ.quasiMeasurePreserving.ae hΨΦ
    have h2 : ∀ᵐ x ∂μ, S (T (Ψ x)) = Ψ x := hΨ.quasiMeasurePreserving.ae hST
    filter_upwards [h1, h2, hΦΨ] with x hx1 hx2 hx3
    simp only [hx1, hx2, hx3]
  · -- the equation
    have h1 : ∀ᵐ x ∂μ, Ψ (Φ (S (Ψ x))) = S (Ψ x) := hSΨ.quasiMeasurePreserving.ae hΨΦ
    have h2 : ∀ᵐ x ∂μ, ft (Ψ x) = G (Ψ x) - G (S (Ψ x)) := hΨ.quasiMeasurePreserving.ae hEq
    filter_upwards [h1, h2, hf] with x hx1 hx2 hx3
    show f x = G (Ψ x) - G (Ψ (Φ (S (Ψ x))))
    rw [hx3, hx2, hx1]

/-- Gluing two solutions on disjoint measurable pieces. -/
theorem Sol.glue {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (h1 : Sol (μ.restrict A) f l u) (h2 : Sol (μ.restrict B) f l u) :
    Sol (μ.restrict (A ∪ B)) f l u := by
  classical
  obtain ⟨S₁, T₁, G₁, hS₁, hT₁, hG₁, hSP₁, hTS₁, hST₁, hGb₁, hEq₁⟩ := h1
  obtain ⟨S₂, T₂, G₂, hS₂, hT₂, hG₂, hSP₂, hTS₂, hST₂, hGb₂, hEq₂⟩ := h2
  have hres : μ.restrict (A ∪ B) = μ.restrict A + μ.restrict B := Measure.restrict_union hAB hB
  -- a.e. facts on each piece
  have hmemA : ∀ᵐ x ∂μ.restrict A, x ∈ A := ae_restrict_mem hA
  have hmemB : ∀ᵐ x ∂μ.restrict B, x ∈ B := ae_restrict_mem hB
  have hSA : ∀ᵐ x ∂μ.restrict A, S₁ x ∈ A := hSP₁.quasiMeasurePreserving.ae hmemA
  have hSB : ∀ᵐ x ∂μ.restrict B, S₂ x ∈ B := hSP₂.quasiMeasurePreserving.ae hmemB
  have hTA : ∀ᵐ x ∂μ.restrict A, T₁ x ∈ A :=
    (measurePreserving_inverse hSP₁ hT₁ hTS₁).quasiMeasurePreserving.ae hmemA
  have hTB : ∀ᵐ x ∂μ.restrict B, T₂ x ∈ B :=
    (measurePreserving_inverse hSP₂ hT₂ hTS₂).quasiMeasurePreserving.ae hmemB
  have hnotA : ∀ x, x ∈ B → x ∉ A := fun x hx hxA => Set.disjoint_left.1 hAB hxA hx
  refine ⟨A.piecewise S₁ S₂, A.piecewise T₁ T₂, A.piecewise G₁ G₂,
    Measurable.piecewise hA hS₁ hS₂, Measurable.piecewise hA hT₁ hT₂,
    Measurable.piecewise hA hG₁ hG₂, ⟨Measurable.piecewise hA hS₁ hS₂, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- measure preservation
    rw [hres, Measure.map_add _ _ (Measurable.piecewise hA hS₁ hS₂)]
    have e1 : Measure.map (A.piecewise S₁ S₂) (μ.restrict A) = μ.restrict A := by
      rw [Measure.map_congr (g := S₁), hSP₁.map_eq]
      filter_upwards [hmemA] with x hx
      exact piecewise_eq_of_mem A S₁ S₂ hx
    have e2 : Measure.map (A.piecewise S₁ S₂) (μ.restrict B) = μ.restrict B := by
      rw [Measure.map_congr (g := S₂), hSP₂.map_eq]
      filter_upwards [hmemB] with x hx
      exact piecewise_eq_of_notMem A S₁ S₂ (hnotA x hx)
    rw [e1, e2]
  · -- T (S x) = x
    rw [ae_restrict_union_iff]
    constructor
    · filter_upwards [hmemA, hSA, hTS₁] with x hx hx' hx''
      rw [piecewise_eq_of_mem A S₁ S₂ hx, piecewise_eq_of_mem A T₁ T₂ hx', hx'']
    · filter_upwards [hmemB, hSB, hTS₂] with x hx hx' hx''
      rw [piecewise_eq_of_notMem A S₁ S₂ (hnotA x hx),
        piecewise_eq_of_notMem A T₁ T₂ (hnotA _ hx'), hx'']
  · -- S (T x) = x
    rw [ae_restrict_union_iff]
    constructor
    · filter_upwards [hmemA, hTA, hST₁] with x hx hx' hx''
      rw [piecewise_eq_of_mem A T₁ T₂ hx, piecewise_eq_of_mem A S₁ S₂ hx', hx'']
    · filter_upwards [hmemB, hTB, hST₂] with x hx hx' hx''
      rw [piecewise_eq_of_notMem A T₁ T₂ (hnotA x hx),
        piecewise_eq_of_notMem A S₁ S₂ (hnotA _ hx'), hx'']
  · -- bounds
    intro x
    by_cases hx : x ∈ A
    · rw [piecewise_eq_of_mem A G₁ G₂ hx]; exact hGb₁ x
    · rw [piecewise_eq_of_notMem A G₁ G₂ hx]; exact hGb₂ x
  · -- the equation
    rw [ae_restrict_union_iff]
    constructor
    · filter_upwards [hmemA, hSA, hEq₁] with x hx hx' hx''
      rw [piecewise_eq_of_mem A G₁ G₂ hx, piecewise_eq_of_mem A S₁ S₂ hx,
        piecewise_eq_of_mem A G₁ G₂ hx', hx'']
    · filter_upwards [hmemB, hSB, hEq₂] with x hx hx' hx''
      rw [piecewise_eq_of_notMem A G₁ G₂ (hnotA x hx), piecewise_eq_of_notMem A S₁ S₂ (hnotA x hx),
        piecewise_eq_of_notMem A G₁ G₂ (hnotA _ hx'), hx'']

/-- `Sol` on a restriction only depends on the set up to null sets. -/
theorem Sol.restrict_congr {A B : Set X} (hAB : A =ᵐ[μ] B) (h : Sol (μ.restrict A) f l u) :
    Sol (μ.restrict B) f l u := by
  rwa [Measure.restrict_congr_set hAB] at h

end DepPoint
