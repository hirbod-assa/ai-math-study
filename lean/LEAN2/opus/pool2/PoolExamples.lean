/-
# rm:pool:thm — two sanity checks on the model

1. `scen2_example` : `Scen2` is not vacuous.  For every `s`, the product of the uniform law on
   `Fin (s+1)` and Lebesgue measure on `(0,1)`, with the scenarios `S j = {first coordinate = j}`,
   is an atomless scenario space with `s+1` scenarios.

2. `not_rich_noAtoms` : the structure `RMPoolProb.Scen` of `PoolProb.lean` (which uses Mathlib's
   `NoAtoms μ`, an alias of `NullSingletonClass μ`: singletons are null; Mathlib's own source
   notes that this is weaker than atomless) does NOT imply the realisation hypothesis `Rich`.
   Counterexample: the reals with the countable–co-countable σ-algebra and the 0–1 measure
   (0 on countable sets, 1 on co-countable sets).  Singletons are null, but every event has
   probability 0 or 1, so no random variable has survival probability 1/2.  This is why the
   five-way equivalence is stated on `Scen2` (atomless in the document's sense).
-/
import PoolRich
import Mathlib.Probability.UniformOn
import Mathlib.Analysis.Real.Cardinality

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RMPoolExamples

open RMPoolReal RMPoolProb RMPoolRich

/-! ### 1. `Scen2` is satisfiable -/

instance unif01_prob : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo 0 1)) :=
  ⟨by simp⟩

/-- uniform scenario label times a uniform number -/
def exμ (s : ℕ) : Measure (Fin (s+1) × ℝ) :=
  (uniformOn (univ : Set (Fin (s+1)))).prod ((volume : Measure ℝ).restrict (Ioo 0 1))

instance (s : ℕ) : IsProbabilityMeasure (exμ s) := by unfold exμ; infer_instance

theorem scen2_example (s : ℕ) :
    Scen2 (exμ s) (fun j : Fin (s+1) => (Prod.fst ⁻¹' {j} : Set (Fin (s+1) × ℝ))) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · have hU : (exμ s).map Prod.snd = (volume : Measure ℝ).restrict (Ioo 0 1) := by
      unfold exμ
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact EqUniformLaw.atomless_of_uniform Prod.snd measurable_snd hU
  · intro j
    exact measurable_fst (measurableSet_singleton j)
  · intro a b hab
    rw [Set.disjoint_left]
    intro p h1 h2
    exact hab ((Set.mem_singleton_iff.1 h1).symm.trans (Set.mem_singleton_iff.1 h2))
  · ext p
    simp
  · intro j
    have : (Prod.fst ⁻¹' {j} : Set (Fin (s+1) × ℝ)) = ({j} : Set (Fin (s+1))) ×ˢ (univ : Set ℝ) := by
      ext p; simp
    rw [this]
    unfold exμ
    rw [Measure.prod_prod, measure_univ, mul_one, uniformOn_univ, Measure.count_singleton]
    exact ENNReal.div_ne_zero.2 ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩

/-! ### 2. `NoAtoms` does not give `Rich` -/

/-- the reals, to carry the countable–co-countable σ-algebra -/
def CC : Type := ℝ

instance : MeasurableSpace CC where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl Set.countable_empty
  measurableSet_compl s hs := by
    rcases hs with h | h
    · exact Or.inr (by rwa [compl_compl])
    · exact Or.inl h
  measurableSet_iUnion f hf := by
    by_cases h : ∀ i, (f i).Countable
    · exact Or.inl (Set.countable_iUnion h)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hc := (hf i).resolve_left hi
      exact Or.inr (hc.mono (Set.compl_subset_compl.2 (Set.subset_iUnion f i)))

lemma cc_not_countable_univ : ¬ (Set.univ : Set CC).Countable := Cardinal.not_countable_real

open Classical in
/-- 0 on countable sets, 1 on co-countable sets -/
def ccμ : Measure CC :=
  Measure.ofMeasurable (fun s _ => if s.Countable then 0 else 1)
    (by simp)
    (by
      intro f hf hd
      by_cases h : ∀ i, (f i).Countable
      · simp [h, Set.countable_iUnion h]
      · push Not at h
        obtain ⟨i0, hi0⟩ := h
        have hc : (f i0)ᶜ.Countable := (hf i0).resolve_left hi0
        have hother : ∀ i, i ≠ i0 → (f i).Countable := by
          intro i hi
          exact hc.mono (fun x hx hx0 => Set.disjoint_left.1 (hd hi) hx hx0)
        have hU : ¬ (⋃ i, f i).Countable := fun hcU => hi0 (hcU.mono (Set.subset_iUnion f i0))
        rw [if_neg hU, tsum_eq_single i0 (fun i hi => if_pos (hother i hi)), if_neg hi0])

open Classical in
lemma ccμ_apply {s : Set CC} (hs : MeasurableSet s) : ccμ s = if s.Countable then 0 else 1 :=
  Measure.ofMeasurable_apply s hs

lemma ccμ_zero_one {s : Set CC} (hs : MeasurableSet s) : ccμ s = 0 ∨ ccμ s = 1 := by
  classical
  rw [ccμ_apply hs]
  by_cases h : s.Countable
  · left; rw [if_pos h]
  · right; rw [if_neg h]

instance : IsProbabilityMeasure ccμ := ⟨by
  classical
  rw [ccμ_apply MeasurableSet.univ, if_neg cc_not_countable_univ]⟩

instance cc_nullSingleton : NullSingletonClass ccμ := ⟨fun x => by
  classical
  have hm : MeasurableSet ({x} : Set CC) := Or.inl (Set.countable_singleton x)
  rw [ccμ_apply hm, if_pos (Set.countable_singleton x)]⟩

/-- The scenario space of `PoolProb.lean` with one scenario on the 0–1 space. -/
theorem cc_scen : Scen ccμ (fun _ : Fin 1 => (univ : Set CC)) where
  prob := inferInstance
  noAtoms := cc_nullSingleton
  meas := fun _ => MeasurableSet.univ
  disj := fun a b hab => absurd (Subsingleton.elim a b) hab
  cover := Set.iUnion_const _
  pos := fun _ => by rw [measure_univ]; exact one_ne_zero

/-- **`Scen` (with Mathlib's `NoAtoms`) does not imply `Rich`.** -/
theorem not_rich_noAtoms : ¬ Rich ccμ (fun _ : Fin 1 => (univ : Set CC)) := by
  intro hR
  obtain ⟨L, hL, _, t2, _, _⟩ := hR (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) 0 0
    (1 / 4) 0 (by norm_num) (by norm_num) le_rfl (by norm_num) (Or.inr rfl)
  have h := congrFun (t2 (1 / 4) ⟨le_rfl, by norm_num⟩).1 0
  simp only [surv, cond_univ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] at h
  have hm : MeasurableSet {ω : CC | (1 / 4 : ℝ) < L 0 ω} :=
    measurableSet_lt measurable_const (hL.1 0).1
  rcases ccμ_zero_one hm with h0 | h1
  · rw [measureReal_def, h0] at h; norm_num at h
  · rw [measureReal_def, h1] at h; norm_num at h

end RMPoolExamples

#print axioms RMPoolExamples.scen2_example
#print axioms RMPoolExamples.not_rich_noAtoms
