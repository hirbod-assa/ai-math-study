/-
CxRestGlue (dep:cxmin:rest part (ii), transport bound; haiku/cxrest, 11 Dec 2026).

Statements in words.
* `measurable_piK`: for kernels κ_1..κ_n from ℝ to ℝ, the map y ↦ (κ_1(y_1) ⊗ ... ⊗ κ_n(y_n)) (the
  product measure of the kernels evaluated at the coordinates of y) is measurable.
* `glue`: let π be a probability law on ℝ^n and, for each i, γ_i a probability law on ℝ × ℝ whose
  first marginal is the i-th marginal of π. Then there is a probability law ρ on ℝ^n × ℝ^n whose first
  marginal is π and whose (i-th coordinate pair) marginal is γ_i for every i.
  Construction: ρ = π ⊗ K with K(y) = ⊗_i κ_i(y_i), where κ_i is the disintegration of γ_i
  (conditional law of the second coordinate given the first).

Definitions against the document.
* The document builds the transfer on an atomless space (Lemma "transfer", proof by the distributional
  transform). Here the joint law is built on the product space ℝ^n × ℝ^n with Mathlib's conditional
  kernels `Measure.condKernel`; the pair (Y_i, Y_i') then has law γ_i for every i, which is the only
  property the transfer uses.

Differences from the document.
* The second coordinates are conditionally independent given the first (product kernel). Only the
  pair marginals of ρ are used later, through the triangle inequality for |Σ Y' - Σ Y|.
-/
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CxRest

theorem measurable_piK {n : ℕ} (κ : Fin n → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun y : Fin n → ℝ => Measure.pi (fun i => κ i (y i))) := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => Measurable (fun y : Fin n → ℝ => Measure.pi (fun i => κ i (y i)) s))
    generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_ s hs
  · simp only [measure_empty]
    exact measurable_const
  · rintro t ⟨A, hA, rfl⟩
    have hAm : ∀ i, MeasurableSet (A i) := fun i => hA i (mem_univ i)
    simp only [Measure.pi_pi]
    refine Finset.measurable_prod _ (fun i _ => ?_)
    exact (Kernel.measurable_coe (κ i) (hAm i)).comp (measurable_pi_apply i)
  · intro t htm ih
    simp only [prob_compl_eq_one_sub htm]
    exact measurable_const.sub ih
  · intro f hd hfm ih
    have e : (fun y : Fin n → ℝ => Measure.pi (fun i => κ i (y i)) (⋃ i, f i)) =
        fun y => ∑' i, Measure.pi (fun i => κ i (y i)) (f i) :=
      funext fun y => measure_iUnion hd hfm
    rw [e]
    exact Measurable.ennreal_tsum ih

/-- The product kernel y ↦ ⊗_i κ_i(y_i). -/
noncomputable def piK {n : ℕ} (κ : Fin n → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  ⟨fun y => Measure.pi (fun i => κ i (y i)), measurable_piK κ⟩

instance {n : ℕ} (κ : Fin n → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piK κ) :=
  ⟨fun y => by
    show IsProbabilityMeasure (Measure.pi fun i => κ i (y i))
    infer_instance⟩

theorem piK_apply_preimage {n : ℕ} (κ : Fin n → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)]
    (y : Fin n → ℝ) (i : Fin n) {B : Set ℝ} (hB : MeasurableSet B) :
    piK κ y ((fun z : Fin n → ℝ => z i) ⁻¹' B) = κ i (y i) B := by
  show Measure.pi (fun j => κ j (y j)) ((fun z : Fin n → ℝ => z i) ⁻¹' B) = κ i (y i) B
  rw [← Measure.map_apply (measurable_pi_apply i) hB, Measure.pi_map_eval]
  simp

/-- Gluing: the joint law ρ = π ⊗ piK of π and the conditional kernels of the γ_i. -/
theorem glue {n : ℕ} (π : Measure (Fin n → ℝ)) [IsProbabilityMeasure π]
    (γ : Fin n → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (γ i)]
    (hγ : ∀ i, (γ i).map Prod.fst = π.map (fun y => y i)) :
    ∃ ρ : Measure ((Fin n → ℝ) × (Fin n → ℝ)), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = π ∧ ∀ i, ρ.map (fun p => (p.1 i, p.2 i)) = γ i := by
  let κ : Fin n → Kernel ℝ ℝ := fun i => (γ i).condKernel
  have hκ : ∀ i, (γ i).fst ⊗ₘ κ i = γ i := fun i => Measure.disintegrate (γ i) (γ i).condKernel
  refine ⟨π ⊗ₘ piK κ, inferInstance, Measure.fst_compProd _ _, ?_⟩
  intro i
  have hq : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1 i, p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hmain : (π ⊗ₘ piK κ).map (fun p => (p.1 i, p.2 i)) = (π.map (fun y => y i)) ⊗ₘ κ i := by
    refine MeasureTheory.ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA0, B, hB0, rfl⟩
      have hA : MeasurableSet A := hA0
      have hB : MeasurableSet B := hB0
      have hAi : MeasurableSet ((fun z : Fin n → ℝ => z i) ⁻¹' A) := measurable_pi_apply i hA
      have hBi : MeasurableSet ((fun z : Fin n → ℝ => z i) ⁻¹' B) := measurable_pi_apply i hB
      have hpre : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1 i, p.2 i)) ⁻¹' (A ×ˢ B) =
          ((fun z : Fin n → ℝ => z i) ⁻¹' A) ×ˢ ((fun z : Fin n → ℝ => z i) ⁻¹' B) := rfl
      rw [Measure.map_apply hq (hA.prod hB), hpre, Measure.compProd_apply_prod hAi hBi]
      have hcongr : ∀ y : Fin n → ℝ, piK κ y ((fun z : Fin n → ℝ => z i) ⁻¹' B) = κ i (y i) B :=
        fun y => piK_apply_preimage κ y i hB
      simp only [hcongr]
      rw [Measure.compProd_apply_prod hA hB]
      rw [setLIntegral_map hA (Kernel.measurable_coe (κ i) hB) (measurable_pi_apply i)]
    · simp [Measure.map_apply hq MeasurableSet.univ]
  calc (π ⊗ₘ piK κ).map (fun p => (p.1 i, p.2 i))
      = (π.map (fun y => y i)) ⊗ₘ κ i := hmain
    _ = (γ i).fst ⊗ₘ κ i := by rw [Measure.fst, hγ i]
    _ = γ i := hκ i

#print axioms measurable_piK
#print axioms glue

end CxRest
