/-
CxSpace (dep:cxmin:rest; Lemma depP:cxmin:lem:space "the space does not matter";
opus/cxmin, 11 Dec 2026).

On an atomless probability space (Ω, μ) (`EqAtomless.Atomless μ`, i.e. every set of positive
measure has a subset of strictly smaller positive measure), the claim's
  S_n(F_1,...,F_n) = { X_1 + ... + X_n : X_i : Ω → ℝ measurable, law of X_i = F_i }
(`SumSet μ F`) has exactly the laws { sumLaw π : π ∈ Coup F } (`laws_eq`).  Uses
`AtomlessUniform.realise_atomless` (wave5/B, compiled in haiku/cxrest/lib): every law on a
standard Borel space is the law of a measurable map on an atomless space.

Consequences proved here, in the random-variable formulation:
* `mmRV_eq` : inf_{S ∈ S_n} E(S-t)_+ = mm F t;  `gapRV_eq` : the RV gap functional = gap F;
* `exists_cxMinRV_iff` : S_n has a cx-minimum (random variables, convex order of laws) iff
  some coupling is a cx-minimum (`IsCxMinimum`);
* `dep_cxmin_rest_i_rv` : part (i) verbatim for random variables on Ω.
-/
import CxMinI
import AtomlessUniform

open MeasureTheory ProbabilityTheory Set

namespace CxMin
open CxRest

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- S_n(F) on (Ω, μ): sums of random variables with the given laws -/
def SumSet (μ : Measure Ω) (F : Fin n → Measure ℝ) : Set (Ω → ℝ) :=
  {S | ∃ X : Fin n → Ω → ℝ, (∀ i, Measurable (X i) ∧ μ.map (X i) = F i) ∧
    S = fun ω => ∑ i, X i ω}

/-- cx-minimum of S_n(F) on (Ω, μ), in the convex order (of laws) -/
def IsCxMinRV (μ : Measure Ω) (F : Fin n → Measure ℝ) (S : Ω → ℝ) : Prop :=
  S ∈ SumSet μ F ∧ ∀ S' ∈ SumSet μ F, CxLe (μ.map S) (μ.map S')

/-- E(S - t)_+ -/
noncomputable def slRV (μ : Measure Ω) (S : Ω → ℝ) (t : ℝ) : ℝ := ∫ ω, max (S ω - t) 0 ∂μ

/-- m(t) = inf over S_n(F) of E(S-t)_+ -/
noncomputable def mmRV (μ : Measure Ω) (F : Fin n → Measure ℝ) (t : ℝ) : ℝ :=
  sInf ((fun S => slRV μ S t) '' SumSet μ F)

/-- G(F) = inf over S_n(F) of sup_t [E(S-t)_+ - m(t)] -/
noncomputable def gapRV (μ : Measure Ω) (F : Fin n → Measure ℝ) : ℝ :=
  sInf ((fun S => ⨆ t : ℝ, (slRV μ S t - mmRV μ F t)) '' SumSet μ F)

lemma measurable_of_mem {μ : Measure Ω} {F : Fin n → Measure ℝ} {S : Ω → ℝ}
    (hS : S ∈ SumSet μ F) : Measurable S := by
  obtain ⟨X, hX, rfl⟩ := hS
  exact Finset.measurable_sum _ fun i _ => (hX i).1

lemma law_mem (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Fin n → Measure ℝ) {S : Ω → ℝ}
    (hS : S ∈ SumSet μ F) : ∃ π ∈ Coup F, μ.map S = sumLaw π := by
  obtain ⟨X, hX, rfl⟩ := hS
  have hm : Measurable (fun ω i => X i ω) := measurable_pi_iff.2 fun i => (hX i).1
  refine ⟨μ.map (fun ω i => X i ω), ⟨inferInstance, fun i => ?_⟩, ?_⟩
  · rw [Measure.map_map (measurable_pi_apply i) hm]; exact (hX i).2
  · unfold sumLaw; rw [Measure.map_map measurable_sumf hm]; rfl

lemma law_of_coup (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    (F : Fin n → Measure ℝ) {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F) :
    ∃ S ∈ SumSet μ F, μ.map S = sumLaw π := by
  have := hπ.1
  obtain ⟨Z, hZ, hmap⟩ := AtomlessUniform.realise_atomless ha π
  refine ⟨fun ω => ∑ i, Z ω i,
    ⟨fun i ω => Z ω i, fun i => ⟨(measurable_pi_apply i).comp hZ, ?_⟩, rfl⟩, ?_⟩
  · show μ.map (fun ω => Z ω i) = F i
    have e : (fun ω => Z ω i) = (fun y : Fin n → ℝ => y i) ∘ Z := rfl
    rw [e, ← Measure.map_map (measurable_pi_apply i) hZ, hmap, hπ.2 i]
  · unfold sumLaw; rw [← hmap, Measure.map_map measurable_sumf hZ]; rfl

/-- Lemma "the space does not matter". -/
theorem laws_eq (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    (F : Fin n → Measure ℝ) : (fun S => μ.map S) '' SumSet μ F = sumLaw '' Coup F := by
  ext P
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨π, hπ, e⟩ := law_mem μ F hS
    exact ⟨π, hπ, e.symm⟩
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨S, hS, e⟩ := law_of_coup μ ha F hπ
    exact ⟨S, hS, e⟩

lemma slRV_eq (μ : Measure Ω) {S : Ω → ℝ} (hS : Measurable S) {π : Measure (Fin n → ℝ)}
    (e : μ.map S = sumLaw π) (t : ℝ) : slRV μ S t = stop π t := by
  rw [← slr_sumLaw, ← e]
  unfold slRV slr
  rw [integral_map hS.aemeasurable
    (by fun_prop : Continuous (fun x : ℝ => max (x - t) 0)).aestronglyMeasurable]

lemma slRV_image (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    (F : Fin n → Measure ℝ) (t : ℝ) :
    (fun S => slRV μ S t) '' SumSet μ F = (fun π => stop π t) '' Coup F := by
  ext x
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨π, hπ, e⟩ := law_mem μ F hS
    exact ⟨π, hπ, (slRV_eq μ (measurable_of_mem hS) e t).symm⟩
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨S, hS, e⟩ := law_of_coup μ ha F hπ
    exact ⟨S, hS, slRV_eq μ (measurable_of_mem hS) e t⟩

theorem mmRV_eq (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    (F : Fin n → Measure ℝ) (t : ℝ) : mmRV μ F t = mm F t := by
  unfold mmRV mm
  rw [slRV_image μ ha F t]

theorem gapRV_eq (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    (F : Fin n → Measure ℝ) : gapRV μ F = gap F := by
  unfold gapRV gap
  congr 1
  ext x
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨π, hπ, e⟩ := law_mem μ F hS
    refine ⟨π, hπ, ?_⟩
    beta_reduce
    refine iSup_congr fun t => ?_
    rw [slRV_eq μ (measurable_of_mem hS) e t, mmRV_eq μ ha F t]
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨S, hS, e⟩ := law_of_coup μ ha F hπ
    refine ⟨S, hS, ?_⟩
    beta_reduce
    refine iSup_congr fun t => ?_
    rw [slRV_eq μ (measurable_of_mem hS) e t, mmRV_eq μ ha F t]

/-- cx-minima of S_n(F) on an atomless space correspond to cx-minimal couplings. -/
theorem exists_cxMinRV_iff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ha : EqAtomless.Atomless μ) (F : Fin n → Measure ℝ) :
    (∃ S, IsCxMinRV μ F S) ↔ ∃ π, IsCxMinimum F π := by
  constructor
  · rintro ⟨S, hS, hmin⟩
    obtain ⟨π, hπ, e⟩ := law_mem μ F hS
    refine ⟨π, hπ, fun π' hπ' => ?_⟩
    obtain ⟨S', hS', e'⟩ := law_of_coup μ ha F hπ'
    have := hmin S' hS'
    rwa [e, e'] at this
  · rintro ⟨π, hπ, hmin⟩
    obtain ⟨S, hS, e⟩ := law_of_coup μ ha F hπ
    refine ⟨S, hS, fun S' hS' => ?_⟩
    obtain ⟨π', hπ', e'⟩ := law_mem μ F hS'
    rw [e, e']
    exact hmin π' hπ'

/-- Proposition dep:cxmin:rest (i), for sums of random variables on an atomless space. -/
theorem dep_cxmin_rest_i_rv (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ha : EqAtomless.Atomless μ) (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) :
    (∀ t, ∃ S ∈ SumSet μ F, slRV μ S t = mmRV μ F t) ∧
      ((∃ S, IsCxMinRV μ F S) ↔ ∃ S ∈ SumSet μ F, ∀ t, slRV μ S t = mmRV μ F t) := by
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨π, hπ, h⟩ := mm_attained F hF t
    obtain ⟨S, hS, e⟩ := law_of_coup μ ha F hπ
    exact ⟨S, hS, by rw [slRV_eq μ (measurable_of_mem hS) e t, mmRV_eq μ ha F t, h]⟩
  · rw [exists_cxMinRV_iff μ ha F, exists_cxMin_iff F hF]
    constructor
    · rintro ⟨π, hπ, hall⟩
      obtain ⟨S, hS, e⟩ := law_of_coup μ ha F hπ
      exact ⟨S, hS, fun t => by rw [slRV_eq μ (measurable_of_mem hS) e t, mmRV_eq μ ha F t, hall]⟩
    · rintro ⟨S, hS, hall⟩
      obtain ⟨π, hπ, e⟩ := law_mem μ F hS
      exact ⟨π, hπ, fun t => by
        rw [← slRV_eq μ (measurable_of_mem hS) e t, ← mmRV_eq μ ha F t, hall]⟩

end CxMin

#print axioms CxMin.laws_eq
#print axioms CxMin.mmRV_eq
#print axioms CxMin.gapRV_eq
#print axioms CxMin.exists_cxMinRV_iff
#print axioms CxMin.dep_cxmin_rest_i_rv
