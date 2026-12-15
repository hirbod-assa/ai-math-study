/-
eq:ups:Q, module 3 of 4: law transfer under ER (proof file, Lemma "layer formula and two
convexity facts" (d), used for (i)).

`transfer_mix`: under ER (U uniform on [0,1], independent of X), for any two random elements
`Y, Z` of a standard Borel space and weights `a + b = 1` there is a random element `T`
(a measurable function of `(X, U)`) with
  law(X, T) = a · law(X, Y) + b · law(X, Z).
Construction: the mixture `a κ_Y + b κ_Z` of the conditional laws `condDistrib Y X`,
`condDistrib Z X` is realised from the uniform variable by Mathlib's randomisation lemma
`Kernel.exists_measurable_map_eq_unitInterval` (Kallenberg, Lemma 4.22).
-/
import QBase
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace EqUpsQFull

variable {β : Type*} [MeasurableSpace β]

/-- mixture of two kernels with weights `a, b` -/
noncomputable def mixK (a b : ℝ≥0∞) (κ η : Kernel ℝ β) : Kernel ℝ β where
  toFun x := a • κ x + b • η x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ((κ.measurable_coe hs).const_mul a).add ((η.measurable_coe hs).const_mul b)

lemma mixK_apply (a b : ℝ≥0∞) (κ η : Kernel ℝ β) (x : ℝ) :
    mixK a b κ η x = a • κ x + b • η x := rfl

lemma mixK_markov (a b : ℝ≥0∞) (hab : a + b = 1) (κ η : Kernel ℝ β) [IsMarkovKernel κ]
    [IsMarkovKernel η] : IsMarkovKernel (mixK a b κ η) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [mixK_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

variable [StandardBorelSpace β] [Nonempty β]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- the uniform law on `[0,1]` is the image of the volume of `unitInterval` -/
lemma restrict_Icc_eq_map :
    (volume.restrict (Icc (0:ℝ) 1)) = (volume : Measure unitInterval).map Subtype.val :=
  unitInterval.measurePreserving_coe.map_eq.symm

theorem transfer_mix {X U : Ω → ℝ} (hX : Measurable X) (hER : ER μ X U)
    {Y Z : Ω → β} (hY : Measurable Y) (hZ : Measurable Z) {a b : ℝ≥0∞} (hab : a + b = 1) :
    ∃ T : Ω → β, Measurable T ∧
      μ.map (fun ω => (X ω, T ω)) =
        a • μ.map (fun ω => (X ω, Y ω)) + b • μ.map (fun ω => (X ω, Z ω)) := by
  obtain ⟨hU, hind, hlaw⟩ := hER
  have := mixK_markov a b hab (condDistrib Y X μ) (condDistrib Z X μ)
  set κ := mixK a b (condDistrib Y X μ) (condDistrib Z X μ)
  obtain ⟨f, hf, hfκ⟩ := κ.exists_measurable_map_eq_unitInterval
  set p : ℝ → unitInterval := Set.projIcc (0:ℝ) 1 zero_le_one
  have hp : Measurable p := continuous_projIcc.measurable
  set φ : ℝ × ℝ → ℝ × β := fun q => (q.1, f q.1 (p q.2))
  have hφ : Measurable φ := measurable_fst.prodMk (hf.comp (measurable_fst.prodMk (hp.comp measurable_snd)))
  refine ⟨fun ω => f (X ω) (p (U ω)), hf.comp (hX.prodMk (hp.comp hU)), ?_⟩
  have hXU : μ.map (fun ω => (X ω, U ω)) = (μ.map X).prod (volume.restrict (Icc (0:ℝ) 1)) := by
    rw [← hlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable).mp hind
  have h1 : μ.map (fun ω => (X ω, f (X ω) (p (U ω)))) =
      ((μ.map X).prod (volume.restrict (Icc (0:ℝ) 1))).map φ := by
    rw [← hXU, Measure.map_map hφ (hX.prodMk hU)]
    rfl
  rw [h1, ← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
    ← compProd_map_condDistrib hX.aemeasurable hZ.aemeasurable]
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.prod_apply (hφ hs), Measure.add_apply,
    Measure.smul_apply, Measure.smul_apply, Measure.compProd_apply hs, Measure.compProd_apply hs,
    smul_eq_mul, smul_eq_mul]
  have hin : ∀ x, (volume.restrict (Icc (0:ℝ) 1)) (Prod.mk x ⁻¹' (φ ⁻¹' s)) =
      a * condDistrib Y X μ x (Prod.mk x ⁻¹' s) + b * condDistrib Z X μ x (Prod.mk x ⁻¹' s) := by
    intro x
    have hmeas : MeasurableSet (Prod.mk x ⁻¹' (φ ⁻¹' s)) := measurable_prodMk_left (hφ hs)
    rw [restrict_Icc_eq_map, Measure.map_apply measurable_subtype_coe hmeas]
    have e : Subtype.val ⁻¹' (Prod.mk x ⁻¹' (φ ⁻¹' s)) = f x ⁻¹' (Prod.mk x ⁻¹' s) := by
      ext t
      simp only [mem_preimage, φ, p, Set.projIcc_val]
    rw [e, ← Measure.map_apply (hf.of_uncurry_left (x := x)) (measurable_prodMk_left hs), hfκ x,
      mixK_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul]
  simp_rw [hin]
  rw [lintegral_add_left ((Kernel.measurable_kernel_prodMk_left hs).const_mul a),
    lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs),
    lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)]

#print axioms transfer_mix

end EqUpsQFull
