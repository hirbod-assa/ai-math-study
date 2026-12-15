-- Verbatim copy of haiku/cxattain/dep_cxmin_attain.lean (module name CxAttain), compiled here as a library.
/-
dep:cxmin:rest (i): attainment of the stop-loss minima via compactness.

Setting. Margins F : ι → ProbabilityMeasure ℝ (ι finite, n = card ι). The coupling
set is marg F, the probability laws ν on ι → ℝ whose i-th coordinate law is F i.
S = ∑ i, x i is the sum. The stop-loss value is sl ν t = E(S - t)_+ (in [0,∞]).

Proved here, with no hypothesis assuming attainment or compactness:
* marg F is tight (marginal tightness plus a union bound), closed, nonempty,
  hence compact (Prokhorov, Mathlib `isCompact_closure_of_isTightMeasureSet`).
* ν ↦ sl ν t is lower semicontinuous (truncation by bounded continuous functions).
* every problem min over marg F of sl · t is attained.
* a cx-minimum (one ν attaining all minima at once) exists iff stopMin is attained
  simultaneously; the equivalence is proved.

Finite means are not used: attainment holds in [0,∞] for any margins. Finite means
only make the minimum finite.
-/
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

open MeasureTheory Set
open scoped ENNReal NNReal

namespace CxAttain

variable {ι : Type*} [Fintype ι]

/-- Couplings: probability laws on `ι → ℝ` whose i-th marginal is `F i`. -/
def marg (F : ι → ProbabilityMeasure ℝ) : Set (ProbabilityMeasure (ι → ℝ)) :=
  {ν | ∀ i, ν.map (fun x : ι → ℝ => x i) = F i}

/-- Stop-loss of the sum: E(S - t)_+ with S = ∑ i, x i, in [0, ∞]. -/
noncomputable def sl (ν : ProbabilityMeasure (ι → ℝ)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (∑ i, x i - t) ∂(ν : Measure (ι → ℝ))

/-- The minimum over couplings of the stop-loss at level `t`. -/
noncomputable def stopMin (F : ι → ProbabilityMeasure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨅ ν ∈ marg F, sl ν t

/-! ### Lower semicontinuity of integrals of nonnegative continuous functions -/

section lsc

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Truncation `min (g, k)` of a continuous real function, as a bounded continuous
nonnegative-real function. -/
noncomputable def truncBCF (g : X → ℝ) (hg : Continuous g) (k : ℕ) :
    BoundedContinuousFunction X ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.toNNReal (min (g x) k), by fun_prop⟩ (k : ℝ)
    (fun x y => by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : 0 ≤ max (min (g x) k) 0 := le_max_right _ _
      have h2 : max (min (g x) k) 0 ≤ k := max_le (min_le_right _ _) hk
      have h3 : 0 ≤ max (min (g y) k) 0 := le_max_right _ _
      have h4 : max (min (g y) k) 0 ≤ k := max_le (min_le_right _ _) hk
      rw [NNReal.dist_eq]
      show |((Real.toNNReal (min (g x) k) : ℝ≥0) : ℝ) -
        ((Real.toNNReal (min (g y) k) : ℝ≥0) : ℝ)| ≤ (k : ℝ)
      rw [Real.coe_toNNReal', Real.coe_toNNReal', abs_sub_le_iff]
      constructor <;> linarith)

lemma truncBCF_apply (g : X → ℝ) (hg : Continuous g) (k : ℕ) (x : X) :
    truncBCF g hg k x = Real.toNNReal (min (g x) k) := rfl

/-- The integral of a nonnegative continuous function is lower semicontinuous in the
weak topology on probability measures. -/
lemma lsc_lintegral_ofReal (g : X → ℝ) (hg : Continuous g) :
    LowerSemicontinuous fun ν : ProbabilityMeasure X =>
      ∫⁻ x, ENNReal.ofReal (g x) ∂(ν : Measure X) := by
  have hcont : ∀ k : ℕ, Continuous fun ν : ProbabilityMeasure X =>
      ∫⁻ x, ((truncBCF g hg k x : ℝ≥0) : ℝ≥0∞) ∂(ν : Measure X) := fun k =>
    ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (truncBCF g hg k)
  have hpt : ∀ x, ENNReal.ofReal (g x) = ⨆ k : ℕ, ((truncBCF g hg k x : ℝ≥0) : ℝ≥0∞) := by
    intro x
    apply le_antisymm
    · obtain ⟨k, hk⟩ := exists_nat_ge (g x)
      refine le_iSup_of_le k ?_
      rw [truncBCF_apply, min_eq_left hk]
      exact le_rfl
    · refine iSup_le fun k => ?_
      rw [truncBCF_apply]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have heq : (fun ν : ProbabilityMeasure X => ∫⁻ x, ENNReal.ofReal (g x) ∂(ν : Measure X)) =
      fun ν : ProbabilityMeasure X => ⨆ k : ℕ, ∫⁻ x, ((truncBCF g hg k x : ℝ≥0) : ℝ≥0∞) ∂(ν : Measure X) := by
    funext ν
    simp only [hpt]
    rw [lintegral_iSup]
    · intro k
      exact (ENNReal.continuous_coe.comp (truncBCF g hg k).continuous).measurable
    · intro k m hkm x
      show ((Real.toNNReal (min (g x) k) : ℝ≥0) : ℝ≥0∞) ≤
        ((Real.toNNReal (min (g x) m) : ℝ≥0) : ℝ≥0∞)
      exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal
        (min_le_min_left _ (Nat.cast_le.2 hkm)))
  rw [heq]
  exact lowerSemicontinuous_iSup fun k => (hcont k).lowerSemicontinuous

end lsc

/-! ### Tightness, closedness and compactness of the coupling set -/

lemma tight_marg (F : ι → ProbabilityMeasure ℝ) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (ι → ℝ)) : Measure (ι → ℝ)) | μ ∈ marg F} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hδ : ∀ i, ∃ K : Set ℝ, IsCompact K ∧
      ((F i : ProbabilityMeasure ℝ) : Measure ℝ) Kᶜ ≤ ε / (Fintype.card ι : ℝ≥0∞) := by
    intro i
    obtain ⟨K, hK, hK'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := ((F i : ProbabilityMeasure ℝ) : Measure ℝ)))
      (ε / (Fintype.card ι : ℝ≥0∞)) (ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _))
    exact ⟨K, hK, hK' _ rfl⟩
  choose K hKc hK using hδ
  refine ⟨Set.univ.pi K, isCompact_univ_pi hKc, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i, (fun x : ι → ℝ => x i) ⁻¹' (K i)ᶜ := by
    intro x hx
    rw [Set.mem_compl_iff, Set.mem_univ_pi] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  calc ((ν : ProbabilityMeasure (ι → ℝ)) : Measure (ι → ℝ)) (Set.univ.pi K)ᶜ
      ≤ ((ν : ProbabilityMeasure (ι → ℝ)) : Measure (ι → ℝ))
          (⋃ i, (fun x : ι → ℝ => x i) ⁻¹' (K i)ᶜ) := measure_mono hsub
    _ ≤ ∑ i, ((ν : ProbabilityMeasure (ι → ℝ)) : Measure (ι → ℝ))
          ((fun x : ι → ℝ => x i) ⁻¹' (K i)ᶜ) := measure_iUnion_fintype_le _ _
    _ = ∑ i, ((F i : ProbabilityMeasure ℝ) : Measure ℝ) (K i)ᶜ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hν i]
        exact (ProbabilityMeasure.map_apply' ν (measurable_pi_apply i).aemeasurable
          ((hKc i).isClosed.measurableSet.compl)).symm
    _ ≤ ∑ i, ε / (Fintype.card ι : ℝ≥0∞) := Finset.sum_le_sum fun i _ => hK i
    _ = (Fintype.card ι : ℝ≥0∞) * (ε / (Fintype.card ι : ℝ≥0∞)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ε := ENNReal.mul_div_le

lemma marg_closed (F : ι → ProbabilityMeasure ℝ) : IsClosed (marg F) := by
  have h : marg F = ⋂ i, (fun ν : ProbabilityMeasure (ι → ℝ) =>
      ν.map (fun x : ι → ℝ => x i)) ⁻¹' {F i} := by
    ext ν
    simp [marg]
  rw [h]
  exact isClosed_iInter fun i =>
    (isClosed_singleton).preimage (ProbabilityMeasure.continuous_map (continuous_apply i))

lemma marg_compact (F : ι → ProbabilityMeasure ℝ) : IsCompact (marg F) := by
  have h := isCompact_closure_of_isTightMeasureSet (tight_marg F)
  rwa [(marg_closed F).closure_eq] at h

lemma marg_nonempty (F : ι → ProbabilityMeasure ℝ) : (marg F).Nonempty := by
  classical
  refine ⟨⟨Measure.pi fun i => ((F i : ProbabilityMeasure ℝ) : Measure ℝ), inferInstance⟩,
    fun i => ?_⟩
  apply Subtype.ext
  show (Measure.pi fun j => ((F j : ProbabilityMeasure ℝ) : Measure ℝ)).map
      (fun x : ι → ℝ => x i) = ((F i : ProbabilityMeasure ℝ) : Measure ℝ)
  simp [Measure.pi_map_eval, measure_univ]

/-! ### Attainment and the cx-minimum equivalence -/

lemma sl_lsc (t : ℝ) : LowerSemicontinuous fun ν : ProbabilityMeasure (ι → ℝ) => sl ν t :=
  lsc_lintegral_ofReal (fun x : ι → ℝ => ∑ i, x i - t) (by fun_prop)

/-- Each problem min over couplings of E(S - t)_+ is attained. -/
theorem stopMin_attained (F : ι → ProbabilityMeasure ℝ) (t : ℝ) :
    ∃ ν ∈ marg F, sl ν t = stopMin F t := by
  obtain ⟨ν, hν, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn (marg_nonempty F)
    (marg_compact F) ((sl_lsc t).lowerSemicontinuousOn _)
  refine ⟨ν, hν, le_antisymm ?_ ?_⟩
  · exact le_iInf₂ fun ν' hν' => isMinOn_iff.1 hmin ν' hν'
  · exact iInf₂_le ν hν

/-- A cx-minimum: one coupling attaining the minimum at every level `t`. -/
def IsCxMin (F : ι → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure (ι → ℝ)) : Prop :=
  ∀ t, IsMinOn (fun ν' => sl ν' t) (marg F) ν

/-- dep:cxmin:rest (i) equivalence: a cx-minimum exists iff some coupling attains
every stopMin simultaneously. -/
theorem cxMin_iff_attains_all (F : ι → ProbabilityMeasure ℝ) :
    (∃ ν ∈ marg F, IsCxMin F ν) ↔ (∃ ν ∈ marg F, ∀ t, sl ν t = stopMin F t) := by
  constructor
  · rintro ⟨ν, hν, h⟩
    refine ⟨ν, hν, fun t => le_antisymm ?_ ?_⟩
    · exact le_iInf₂ fun ν' hν' => isMinOn_iff.1 (h t) ν' hν'
    · exact iInf₂_le ν hν
  · rintro ⟨ν, hν, h⟩
    refine ⟨ν, hν, fun t => isMinOn_iff.2 fun ν' hν' => ?_⟩
    show sl ν t ≤ sl ν' t
    rw [h t]
    exact iInf₂_le ν' hν'

/-- Combined: every stopMin is attained, and a cx-minimum exists iff one coupling
attains all of them. -/
theorem cxmin_attain (F : ι → ProbabilityMeasure ℝ) :
    (∀ t, ∃ ν ∈ marg F, sl ν t = stopMin F t) ∧
      ((∃ ν ∈ marg F, IsCxMin F ν) ↔ (∃ ν ∈ marg F, ∀ t, sl ν t = stopMin F t)) :=
  ⟨fun t => stopMin_attained F t, cxMin_iff_attains_all F⟩

#print axioms CxAttain.tight_marg
#print axioms CxAttain.marg_compact
#print axioms CxAttain.marg_nonempty
#print axioms CxAttain.lsc_lintegral_ofReal
#print axioms CxAttain.sl_lsc
#print axioms CxAttain.stopMin_attained
#print axioms CxAttain.cxMin_iff_attains_all
#print axioms CxAttain.cxmin_attain

end CxAttain
