/-
CxMinMain: Proposition dep:cxmin:rest, assembled for sums of random variables on an
atomless probability space (opus/cxmin, 11 Dec 2026).

(i)   every min_S E(S-t)_+ is attained; a cx-minimum exists iff one S attains all of them.
(ii)  G(F) = min_S sup_t [E(S-t)_+ - m(t)] is attained, G(F) = 0 iff a cx-minimum exists,
      |G(F) - G(F')| ≤ 2 Σ_i W_1(F_i, F_i'); existence is closed and non-existence open in W_1.
(iii) only the two named failures: no cx-minimum for n = 3 and the uniform law on
      {0,1,5,7,13}, nor on {0,1,4,5,7,12}.  The exhaustive counts (0 failures for k ≤ 4,
      833 for k = 5,6,7) and the minimality ("smallest") of these two laws are NOT proved.
-/
import CxSpace
import CxMinII
import CxMinIII

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace CxMin
open CxRest

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- (ii a) the gap functional is attained (random-variable form). -/
theorem gapRV_attained (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) :
    ∃ S ∈ SumSet μ F, (⨆ t : ℝ, (slRV μ S t - mmRV μ F t)) = gapRV μ F := by
  obtain ⟨π, hπ, hv⟩ := gap_attained F hF
  obtain ⟨S, hS, e⟩ := law_of_coup μ ha F hπ
  refine ⟨S, hS, ?_⟩
  rw [gapRV_eq μ ha F, ← hv]
  unfold val
  refine iSup_congr fun t => ?_
  rw [slRV_eq μ (measurable_of_mem hS) e t, mmRV_eq μ ha F t]

/-- (ii b) G = 0 iff a cx-minimum exists (random-variable form). -/
theorem gapRV_eq_zero_iff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ha : EqAtomless.Atomless μ) (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) :
    gapRV μ F = 0 ↔ ∃ S, IsCxMinRV μ F S := by
  rw [gapRV_eq μ ha F, exists_cxMinRV_iff μ ha F, gap_eq_zero_iff F hF]

/-- (ii c) the transport bound (random-variable form). -/
theorem gapRV_transport (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    (F F' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    [∀ i, IsProbabilityMeasure (F' i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hF' : ∀ i, Integrable (id : ℝ → ℝ) (F' i)) :
    ENNReal.ofReal |gapRV μ F - gapRV μ F'| ≤ 2 * ∑ i, W1 (F i) (F' i) := by
  rw [gapRV_eq μ ha F, gapRV_eq μ ha F']
  exact gap_transport F F' hF hF'

/-- (ii d) existence is closed under margin-wise W_1 convergence (random-variable form). -/
theorem cxMinRV_closed (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    {F : Fin n → Measure ℝ} {Fk : ℕ → Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] [∀ k i, IsProbabilityMeasure (Fk k i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hFk : ∀ k i, Integrable (id : ℝ → ℝ) (Fk k i))
    (hlim : ∀ i, Tendsto (fun k => W1 (Fk k i) (F i)) atTop (𝓝 0))
    (hex : ∀ k, ∃ S, IsCxMinRV μ (Fk k) S) : ∃ S, IsCxMinRV μ F S := by
  rw [exists_cxMinRV_iff μ ha]
  exact cxMin_closed hF hFk hlim fun k => (exists_cxMinRV_iff μ ha (Fk k)).1 (hex k)

/-- (ii e) non-existence is open in W_1 (random-variable form). -/
theorem noCxMinRV_open (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    {F : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hno : ¬ ∃ S, IsCxMinRV μ F S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F' : Fin n → Measure ℝ, ∀ _hp : (∀ i, IsProbabilityMeasure (F' i)),
      (∀ i, Integrable (id : ℝ → ℝ) (F' i)) → ∑ i, W1 (F i) (F' i) < ENNReal.ofReal ε →
        ¬ ∃ S, IsCxMinRV μ F' S := by
  rw [exists_cxMinRV_iff μ ha] at hno
  obtain ⟨ε, hε, h⟩ := noCxMin_open hF hno
  refine ⟨ε, hε, fun F' hp hF' hlt => ?_⟩
  rw [exists_cxMinRV_iff μ ha]
  exact h F' hp hF' hlt

/-- (iii) the two named failures, on every atomless probability space. -/
theorem no_cxMinRV_laws (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ha : EqAtomless.Atomless μ) :
    (¬ ∃ S, IsCxMinRV μ (fun _ : Fin 3 => unifM (fun j => (a1 j : ℝ))) S) ∧
      (¬ ∃ S, IsCxMinRV μ (fun _ : Fin 3 => unifM (fun j => (a2 j : ℝ))) S) := by
  rw [exists_cxMinRV_iff μ ha, exists_cxMinRV_iff μ ha]
  exact ⟨no_cxMin_law1, no_cxMin_law2⟩

/-- the atoms of the two laws, as stated in the claim -/
example : (fun j => (a1 j : ℝ)) = ![0, 1, 5, 7, 13] := by
  funext j; fin_cases j <;> simp [a1]
example : (fun j => (a2 j : ℝ)) = ![0, 1, 4, 5, 7, 12] := by
  funext j; fin_cases j <;> simp [a2]

/-- Proposition dep:cxmin:rest, parts (i), (ii) and the certified part of (iii), on an
atomless probability space. -/
theorem dep_cxmin_rest (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) :
    -- (i)
    (∀ t, ∃ S ∈ SumSet μ F, slRV μ S t = mmRV μ F t) ∧
    ((∃ S, IsCxMinRV μ F S) ↔ ∃ S ∈ SumSet μ F, ∀ t, slRV μ S t = mmRV μ F t) ∧
    -- (ii)
    (∃ S ∈ SumSet μ F, (⨆ t : ℝ, (slRV μ S t - mmRV μ F t)) = gapRV μ F) ∧
    (gapRV μ F = 0 ↔ ∃ S, IsCxMinRV μ F S) ∧
    (∀ F' : Fin n → Measure ℝ, ∀ _hp : (∀ i, IsProbabilityMeasure (F' i)),
      (∀ i, Integrable (id : ℝ → ℝ) (F' i)) →
        ENNReal.ofReal |gapRV μ F - gapRV μ F'| ≤ 2 * ∑ i, W1 (F i) (F' i)) ∧
    -- (iii), the two named failures
    (¬ ∃ S, IsCxMinRV μ (fun _ : Fin 3 => unifM (fun j => (a1 j : ℝ))) S) ∧
    (¬ ∃ S, IsCxMinRV μ (fun _ : Fin 3 => unifM (fun j => (a2 j : ℝ))) S) :=
  ⟨(dep_cxmin_rest_i_rv μ ha F hF).1, (dep_cxmin_rest_i_rv μ ha F hF).2,
    gapRV_attained μ ha F hF, gapRV_eq_zero_iff μ ha F hF,
    fun F' _ hF' => gapRV_transport μ ha F F' hF hF',
    (no_cxMinRV_laws μ ha).1, (no_cxMinRV_laws μ ha).2⟩

end CxMin

#print axioms CxMin.cxLe_iff_slr
#print axioms CxMin.dep_cxmin_rest_i
#print axioms CxMin.dep_cxmin_rest_ii
#print axioms CxMin.cxMin_closed
#print axioms CxMin.noCxMin_open
#print axioms CxMin.no_cxMin_law1
#print axioms CxMin.no_cxMin_law2
#print axioms CxMin.cxMinRV_closed
#print axioms CxMin.noCxMinRV_open
#print axioms CxMin.dep_cxmin_rest
