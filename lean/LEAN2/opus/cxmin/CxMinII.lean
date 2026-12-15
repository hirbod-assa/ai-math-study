/-
CxMinII (dep:cxmin:rest part (ii); opus/cxmin, 11 Dec 2026).

`val F π = sup_t [stop π t - mm F t]` and `gap F = inf_{π ∈ Coup F} val F π` are the
definitions of haiku/cxrest/CxRestGap.lean (G(F) of the claim, with inf/sup).

Proved here:
* `gap_attained`   : the infimum defining G(F) is attained (lower semicontinuity of the
                     supremum in the weak topology + Prokhorov compactness of the couplings,
                     both from CxAttain), so G(F) = min_S sup_t [E(S-t)_+ - m(t)].
* `gap_eq_zero_iff`: G(F) = 0 iff a cx-minimum (convex order) exists.
* `gap_transport`  : (from CxRestGap) |G(F) - G(F')| ≤ 2 Σ_i W_1(F_i, F_i').
* `cxMin_closed`   : if F^k → F in W_1 margin-wise and each F^k has a cx-minimum, F has one.
* `noCxMin_open`   : if F has no cx-minimum, there is ε > 0 such that no F' with
                     Σ_i W_1(F_i, F_i') < ε has one.
-/
import CxMinI

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace CxMin
open CxRest

variable {n : ℕ}

/-- the gap of a coupling as an extended-valued function on probability measures -/
noncomputable def Vg (F : Fin n → Measure ℝ) (ν : ProbabilityMeasure (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨆ t : ℝ, (CxAttain.sl ν t - ENNReal.ofReal (mm F t))

lemma Vg_lsc (F : Fin n → Measure ℝ) : LowerSemicontinuous (Vg F) := by
  unfold Vg
  apply lowerSemicontinuous_iSup
  intro t
  exact (ENNReal.continuous_sub_right _).comp_lowerSemicontinuous (CxAttain.sl_lsc t)
    (fun a b h => tsub_le_tsub_right h _)

lemma gap_nonneg (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) : 0 ≤ gap F := by
  apply le_csInf ⟨_, Set.mem_image_of_mem _ (coup_pi_mem F)⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact val_nonneg hF hπ

/-- (ii a) The gap functional is attained. -/
theorem gap_attained (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) : ∃ π ∈ Coup F, val F π = gap F := by
  obtain ⟨ν0, hν0, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (CxAttain.marg_nonempty (Fp F)) (CxAttain.marg_compact (Fp F))
    ((Vg_lsc F).lowerSemicontinuousOn _)
  have hπ0 := (mem_marg_iff F ν0).1 hν0
  have key : ∀ π (hπ : π ∈ Coup F) t, CxAttain.sl ⟨π, hπ.1⟩ t - ENNReal.ofReal (mm F t) =
      ENNReal.ofReal (stop π t - mm F t) := by
    intro π hπ t
    rw [sl_eq hF hπ t, ENNReal.ofReal_sub _ (mm_nonneg hF t)]
  have hle : ∀ π ∈ Coup F, val F (ν0 : Measure (Fin n → ℝ)) ≤ val F π := by
    intro π hπ
    apply ciSup_le
    intro t
    have h1 : CxAttain.sl ν0 t - ENNReal.ofReal (mm F t) ≤ Vg F ν0 :=
      le_iSup (fun t => CxAttain.sl ν0 t - ENNReal.ofReal (mm F t)) t
    have h2 : Vg F ν0 ≤ Vg F ⟨π, hπ.1⟩ :=
      isMinOn_iff.1 hmin _ ((mem_marg_iff F ⟨π, hπ.1⟩).2 hπ)
    have h3 : Vg F ⟨π, hπ.1⟩ ≤ ENNReal.ofReal (val F π) := by
      apply iSup_le
      intro s
      rw [key π hπ s]
      exact ENNReal.ofReal_le_ofReal (le_ciSup (val_bdd hF hπ) s)
    have h4 := key (ν0 : Measure (Fin n → ℝ)) hπ0 t
    have h5 : ENNReal.ofReal (stop (ν0 : Measure (Fin n → ℝ)) t - mm F t) ≤
        ENNReal.ofReal (val F π) := by
      rw [← h4]; exact h1.trans (h2.trans h3)
    exact (ENNReal.ofReal_le_ofReal_iff (val_nonneg hF hπ)).1 h5
  refine ⟨ν0, hπ0, le_antisymm ?_ ?_⟩
  · apply le_csInf ⟨_, Set.mem_image_of_mem _ hπ0⟩
    rintro _ ⟨π, hπ, rfl⟩
    exact hle π hπ
  · exact csInf_le ⟨0, by rintro _ ⟨π', hπ', rfl⟩; exact val_nonneg hF hπ'⟩
      (Set.mem_image_of_mem _ hπ0)

/-- (ii b) G(F) = 0 iff a cx-minimum exists. -/
theorem gap_eq_zero_iff (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) : gap F = 0 ↔ ∃ π, IsCxMinimum F π := by
  rw [exists_cxMin_iff F hF]
  constructor
  · intro h0
    obtain ⟨π, hπ, hv⟩ := gap_attained F hF
    refine ⟨π, hπ, fun t => le_antisymm ?_ (mm_le_stop hπ t)⟩
    have h1 : stop π t - mm F t ≤ val F π := le_ciSup (val_bdd hF hπ) t
    linarith
  · rintro ⟨π, hπ, hall⟩
    have hv : val F π = 0 := by
      unfold val
      simp only [hall, sub_self, ciSup_const]
    apply le_antisymm _ (gap_nonneg F hF)
    rw [← hv]
    exact csInf_le ⟨0, by rintro _ ⟨π', hπ', rfl⟩; exact val_nonneg hF hπ'⟩
      (Set.mem_image_of_mem _ hπ)

/-- (ii c) The transport bound (proved in CxRestGap), restated. -/
theorem gap_transport' (F F' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    [∀ i, IsProbabilityMeasure (F' i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hF' : ∀ i, Integrable (id : ℝ → ℝ) (F' i)) :
    ENNReal.ofReal |gap F - gap F'| ≤ 2 * ∑ i, W1 (F i) (F' i) :=
  gap_transport F F' hF hF'

/-- (ii d) Existence of a cx-minimum is closed under margin-wise W_1 convergence. -/
theorem cxMin_closed {F : Fin n → Measure ℝ} {Fk : ℕ → Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] [∀ k i, IsProbabilityMeasure (Fk k i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hFk : ∀ k i, Integrable (id : ℝ → ℝ) (Fk k i))
    (hlim : ∀ i, Tendsto (fun k => W1 (Fk k i) (F i)) atTop (𝓝 0))
    (hex : ∀ k, ∃ π, IsCxMinimum (Fk k) π) : ∃ π, IsCxMinimum F π := by
  rw [← gap_eq_zero_iff F hF]
  have hb : ∀ k, gap F ≤ 2 * ∑ i, (W1 (Fk k i) (F i)).toReal := by
    intro k
    have h := gap_le (Fk k) F (hFk k) hF
    have h0 : gap (Fk k) = 0 := (gap_eq_zero_iff (Fk k) (hFk k)).2 (hex k)
    rw [h0, zero_add] at h
    exact h
  have ht : Tendsto (fun k => 2 * ∑ i, (W1 (Fk k i) (F i)).toReal) atTop (𝓝 0) := by
    have h : Tendsto (fun k => ∑ i, (W1 (Fk k i) (F i)).toReal) atTop
        (𝓝 (∑ _i : Fin n, (0 : ℝ≥0∞).toReal)) :=
      tendsto_finsetSum _ fun i _ => (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim i)
    simpa using h.const_mul 2
  exact le_antisymm (ge_of_tendsto' ht hb) (gap_nonneg F hF)

/-- (ii e) Non-existence is open: a W_1-neighbourhood of F has no cx-minimum. -/
theorem noCxMin_open {F : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hno : ¬ ∃ π, IsCxMinimum F π) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F' : Fin n → Measure ℝ, ∀ hp : (∀ i, IsProbabilityMeasure (F' i)),
      (∀ i, Integrable (id : ℝ → ℝ) (F' i)) → ∑ i, W1 (F i) (F' i) < ENNReal.ofReal ε →
        ¬ ∃ π, IsCxMinimum F' π := by
  have hpos : 0 < gap F := by
    rcases (gap_nonneg F hF).eq_or_lt with h | h
    · exact absurd ((gap_eq_zero_iff F hF).1 h.symm) hno
    · exact h
  refine ⟨gap F / 2, by linarith, fun F' hp hF' hsum hex => ?_⟩
  have hfin : ∀ i, W1 (F i) (F' i) ≠ ⊤ := fun i => (W1_lt_top (hF i) (hF' i)).ne
  have h := gap_le F' F hF' hF
  have h0 : gap F' = 0 := (gap_eq_zero_iff F' hF').2 hex
  rw [h0, zero_add, Delta_comm] at h
  have hD : Delta F F' = (∑ i, W1 (F i) (F' i)).toReal := by
    rw [ENNReal.toReal_sum (fun i _ => hfin i)]; rfl
  have hlt : (∑ i, W1 (F i) (F' i)).toReal < gap F / 2 := ENNReal.toReal_lt_of_lt_ofReal hsum
  linarith

/-- Proposition dep:cxmin:rest (ii), assembled. -/
theorem dep_cxmin_rest_ii (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) :
    (∃ π ∈ Coup F, val F π = gap F) ∧ (gap F = 0 ↔ ∃ π, IsCxMinimum F π) ∧
      (∀ F' : Fin n → Measure ℝ, ∀ hp : (∀ i, IsProbabilityMeasure (F' i)),
        (∀ i, Integrable (id : ℝ → ℝ) (F' i)) →
          ENNReal.ofReal |gap F - gap F'| ≤ 2 * ∑ i, W1 (F i) (F' i)) :=
  ⟨gap_attained F hF, gap_eq_zero_iff F hF, fun F' _ hF' => gap_transport F F' hF hF'⟩

end CxMin

#print axioms CxMin.gap_attained
#print axioms CxMin.gap_eq_zero_iff
#print axioms CxMin.gap_transport'
#print axioms CxMin.cxMin_closed
#print axioms CxMin.noCxMin_open
#print axioms CxMin.dep_cxmin_rest_ii
