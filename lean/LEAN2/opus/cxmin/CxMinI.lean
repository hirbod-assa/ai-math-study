/-
CxMinI (dep:cxmin:rest part (i), faithful form; opus/cxmin, 11 Dec 2026).

Setting (as in haiku/cxrest/CxRestGap.lean): margins F : Fin n → Measure ℝ, probability laws
with finite means (`Integrable id`).  `Coup F` = laws π on ℝ^n with i-th marginal F i; a sum
S = Σ X_i with X_i ~ F_i is represented by its coupling π, the law of S being
`sumLaw π = π.map (y ↦ Σ y_i)`.  (The proof text's Lemma "the space does not matter"
identifies these laws with the laws of sums on an atomless space; that lemma is not re-proved.)

* `stop π t = ∫ (Σ y_i - t)_+ dπ` (= E(S-t)_+), `mm F t = inf over Coup F` (from CxRestGap).
* `IsCxMinimum F π` : π ∈ Coup F and sumLaw π ≤_cx sumLaw π' for every π' ∈ Coup F, with
  the convex order `CxLe` of CxLink (every convex φ, extended-value comparison).
  `IsCxMinimumW` uses the weak reading `CxLeW`.

Proved:
* `mm_attained`  : each min over couplings of E(S-t)_+ is attained (real-valued, finite means).
* `exists_cxMin_iff` : a cx-minimum (convex order) exists iff some π ∈ Coup F has
  stop π t = mm F t for all t.  Same for the weak reading (`exists_cxMinW_iff`).
* `cxMin_unique_stop` : any two cx-minima have the same stop-loss transform.
-/
import CxRestGap
import CxAttain
import CxLink

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace CxMin
open CxRest

variable {n : ℕ}

/-- the law of the sum Σ y_i under the coupling π -/
noncomputable def sumLaw (π : Measure (Fin n → ℝ)) : Measure ℝ := π.map (fun y => ∑ i, y i)

/-- a cx-minimum of S_n(F), in the convex order -/
def IsCxMinimum (F : Fin n → Measure ℝ) (π : Measure (Fin n → ℝ)) : Prop :=
  π ∈ Coup F ∧ ∀ π' ∈ Coup F, CxLe (sumLaw π) (sumLaw π')

/-- the same with the weak reading of the convex order -/
def IsCxMinimumW (F : Fin n → Measure ℝ) (π : Measure (Fin n → ℝ)) : Prop :=
  π ∈ Coup F ∧ ∀ π' ∈ Coup F, CxLeW (sumLaw π) (sumLaw π')

lemma measurable_sumf : Measurable (fun y : Fin n → ℝ => ∑ i, y i) := by fun_prop

instance isProb_sumLaw (π : Measure (Fin n → ℝ)) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (sumLaw π) :=
  by unfold sumLaw; infer_instance

lemma integrable_sumLaw {F : Fin n → Measure ℝ} {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F)
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) : Integrable (fun x : ℝ => x) (sumLaw π) := by
  unfold sumLaw
  refine (integrable_map_measure (g := fun x : ℝ => x)
    (by fun_prop : Measurable fun x : ℝ => x).aestronglyMeasurable
    measurable_sumf.aemeasurable).2 ?_
  exact integrable_finsetSum _ (fun i _ => integrable_coord hπ hF i)

lemma slr_sumLaw (π : Measure (Fin n → ℝ)) (t : ℝ) : slr (sumLaw π) t = stop π t := by
  unfold slr sumLaw stop
  rw [integral_map measurable_sumf.aemeasurable
    (by fun_prop : Continuous (fun x : ℝ => max (x - t) 0)).aestronglyMeasurable]

lemma mean_sumLaw {F : Fin n → Measure ℝ} {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F)
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) : ∫ x, x ∂(sumLaw π) = mean F := by
  unfold sumLaw
  rw [integral_map (f := fun x : ℝ => x) measurable_sumf.aemeasurable
    (by fun_prop : Measurable fun x : ℝ => x).aestronglyMeasurable]
  exact integral_sum_coord hπ hF

/-! ### Bridge to the compactness file (CxAttain) -/

/-- the margins as probability measures -/
def Fp (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)] :
    Fin n → ProbabilityMeasure ℝ := fun i => ⟨F i, inferInstance⟩

lemma mem_marg_iff (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (ν : ProbabilityMeasure (Fin n → ℝ)) :
    ν ∈ CxAttain.marg (Fp F) ↔ (ν : Measure (Fin n → ℝ)) ∈ Coup F := by
  constructor
  · intro h
    refine ⟨inferInstance, fun i => ?_⟩
    have := congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) (h i)
    exact this
  · rintro ⟨_, h⟩ i
    exact Subtype.ext (h i)

lemma sl_eq {F : Fin n → Measure ℝ} (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i))
    {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F) (t : ℝ) :
    CxAttain.sl (⟨π, hπ.1⟩ : ProbabilityMeasure (Fin n → ℝ)) t = ENNReal.ofReal (stop π t) := by
  have := hπ.1
  show ∫⁻ x, ENNReal.ofReal (∑ i, x i - t) ∂π = ENNReal.ofReal (∫ y, max ((∑ i, y i) - t) 0 ∂π)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_stop_fun hπ hF t)
    (Eventually.of_forall fun y => le_max_right _ _)]
  congr 1
  funext y
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

lemma mm_nonneg {F : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (t : ℝ) : 0 ≤ mm F t :=
  (le_max_right _ _).trans (mm_ge hF t)

/-! ### Part (i) -/

/-- (i a) Each problem min { E(S-t)_+ : S ∈ S_n(F) } is attained. -/
theorem mm_attained (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (t : ℝ) :
    ∃ π ∈ Coup F, stop π t = mm F t := by
  obtain ⟨ν, hν, hmin⟩ := CxAttain.stopMin_attained (Fp F) t
  have hπ : (ν : Measure (Fin n → ℝ)) ∈ Coup F := (mem_marg_iff F ν).1 hν
  refine ⟨ν, hπ, le_antisymm ?_ (mm_le_stop hπ t)⟩
  apply le_csInf ⟨_, Set.mem_image_of_mem _ hπ⟩
  rintro _ ⟨π', hπ', rfl⟩
  have h1 : CxAttain.sl ν t ≤ CxAttain.sl ⟨π', hπ'.1⟩ t := by
    rw [hmin]; exact iInf₂_le _ ((mem_marg_iff F ⟨π', hπ'.1⟩).2 hπ')
  have e1 : CxAttain.sl ν t = ENNReal.ofReal (stop (ν : Measure (Fin n → ℝ)) t) := sl_eq hF hπ t
  rw [e1, sl_eq hF hπ' t] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (stop_nonneg _ _)).1 h1

lemma stop_le_of_cxMin {F : Fin n → Measure ℝ} (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i))
    {π : Measure (Fin n → ℝ)} (h : IsCxMinimum F π) {π' : Measure (Fin n → ℝ)}
    (hπ' : π' ∈ Coup F) (t : ℝ) : stop π t ≤ stop π' t := by
  have := hπ'.1
  have := h.1.1
  rw [← slr_sumLaw, ← slr_sumLaw]
  exact slr_le_of_cxLe (integrable_sumLaw hπ' hF) (h.2 π' hπ') t

lemma stop_le_of_cxMinW {F : Fin n → Measure ℝ} (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i))
    {π : Measure (Fin n → ℝ)} (h : IsCxMinimumW F π) {π' : Measure (Fin n → ℝ)}
    (hπ' : π' ∈ Coup F) (t : ℝ) : stop π t ≤ stop π' t := by
  have := hπ'.1
  have := h.1.1
  rw [← slr_sumLaw, ← slr_sumLaw]
  exact h.2 π' hπ' _ (convex_hinge t) (integrable_slr_fun (integrable_sumLaw h.1 hF) t)
    (integrable_slr_fun (integrable_sumLaw hπ' hF) t)

/-- (i b) A cx-minimum exists iff one coupling attains all the stop-loss minima. -/
theorem exists_cxMin_iff (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) :
    (∃ π, IsCxMinimum F π) ↔ ∃ π ∈ Coup F, ∀ t, stop π t = mm F t := by
  constructor
  · rintro ⟨π, h⟩
    refine ⟨π, h.1, fun t => le_antisymm ?_ (mm_le_stop h.1 t)⟩
    apply le_csInf ⟨_, Set.mem_image_of_mem _ h.1⟩
    rintro _ ⟨π', hπ', rfl⟩
    exact stop_le_of_cxMin hF h hπ' t
  · rintro ⟨π, hπ, hall⟩
    refine ⟨π, hπ, fun π' hπ' => ?_⟩
    have := hπ.1
    have := hπ'.1
    apply cxLe_of_slr (integrable_sumLaw hπ hF) (integrable_sumLaw hπ' hF)
      (by rw [mean_sumLaw hπ hF, mean_sumLaw hπ' hF])
    intro t
    rw [slr_sumLaw, slr_sumLaw, hall t]
    exact mm_le_stop hπ' t

/-- (i b), weak reading of the convex order. -/
theorem exists_cxMinW_iff (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) :
    (∃ π, IsCxMinimumW F π) ↔ ∃ π ∈ Coup F, ∀ t, stop π t = mm F t := by
  constructor
  · rintro ⟨π, h⟩
    refine ⟨π, h.1, fun t => le_antisymm ?_ (mm_le_stop h.1 t)⟩
    apply le_csInf ⟨_, Set.mem_image_of_mem _ h.1⟩
    rintro _ ⟨π', hπ', rfl⟩
    exact stop_le_of_cxMinW hF h hπ' t
  · rintro ⟨π, hπ, hall⟩
    refine ⟨π, hπ, fun π' hπ' => ?_⟩
    have := hπ.1
    have := hπ'.1
    apply (cxLeW_iff_slr (integrable_sumLaw hπ hF) (integrable_sumLaw hπ' hF)
      (by rw [mean_sumLaw hπ hF, mean_sumLaw hπ' hF])).2
    intro t
    rw [slr_sumLaw, slr_sumLaw, hall t]
    exact mm_le_stop hπ' t

/-- Two cx-minima have the same stop-loss transform. -/
theorem cxMin_unique_stop {F : Fin n → Measure ℝ} (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i))
    {π π' : Measure (Fin n → ℝ)} (h : IsCxMinimum F π) (h' : IsCxMinimum F π') (t : ℝ) :
    stop π t = stop π' t :=
  le_antisymm (stop_le_of_cxMin hF h h'.1 t) (stop_le_of_cxMin hF h' h.1 t)

/-- Proposition dep:cxmin:rest (i). -/
theorem dep_cxmin_rest_i (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) :
    (∀ t, ∃ π ∈ Coup F, stop π t = mm F t) ∧
      ((∃ π, IsCxMinimum F π) ↔ ∃ π ∈ Coup F, ∀ t, stop π t = mm F t) :=
  ⟨mm_attained F hF, exists_cxMin_iff F hF⟩

end CxMin

#print axioms CxMin.cxLe_iff_slr
#print axioms CxMin.cxLeW_iff_slr
#print axioms CxMin.mm_attained
#print axioms CxMin.exists_cxMin_iff
#print axioms CxMin.exists_cxMinW_iff
#print axioms CxMin.dep_cxmin_rest_i
