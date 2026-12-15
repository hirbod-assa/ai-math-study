/- Exact division of a measurable event for the document's atomless measures. -/
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology

namespace EqAtomless
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def Atomless : Prop :=
  ∀ s : Set Ω, MeasurableSet s → 0 < μ.real s →
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ.real t ∧ μ.real t < μ.real s

theorem small (ha : Atomless μ) {s : Set Ω} (hs : MeasurableSet s)
    (hp : 0 < μ.real s) {ε : ℝ} (he : 0 < ε) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ.real t ∧ μ.real t ≤ ε := by
  have halve {s : Set Ω} (hs : MeasurableSet s) (hp : 0 < μ.real s) :
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ.real t ∧ μ.real t ≤ μ.real s / 2 := by
    obtain ⟨t, hsub, hm, ht, hlt⟩ := ha s hs hp
    by_cases h : μ.real t ≤ μ.real s / 2
    · exact ⟨t, hsub, hm, ht, h⟩
    · refine ⟨s \ t, sdiff_subset, hs.diff hm, ?_, ?_⟩ <;>
        rw [measureReal_sdiff (μ := μ) hsub hm] <;> linarith
  have aux (n : ℕ) : ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ.real t ∧
      μ.real t ≤ μ.real s * (1/2)^n := by
    induction n with
    | zero => exact ⟨s, Subset.rfl, hs, hp, by simp⟩
    | succ n ih =>
      obtain ⟨t, hts, htm, htp, htn⟩ := ih
      obtain ⟨v, hvt, hvm, hvp, hvn⟩ := halve htm htp
      refine ⟨v, hvt.trans hts, hvm, hvp, ?_⟩
      rw [pow_succ, ← mul_assoc]
      linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hp) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨t, hts, htm, htp, htn⟩ := aux n
  exact ⟨t, hts, htm, htp, htn.trans (by
    rw [mul_comm]; exact (lt_div_iff₀ hp).mp hn |>.le)⟩

theorem divide (ha : Atomless μ) {s : Set Ω} (hs : MeasurableSet s)
    {r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ μ.real s) :
    ∃ t ⊆ s, MeasurableSet t ∧ μ.real t = r := by
  classical
  let eligible (t : Set Ω) := {u : Set Ω | u ⊆ s ∧ MeasurableSet u ∧ μ.real u ≤ r ∧ t ⊆ u}
  let mass (t : Set Ω) := sSup (μ.real '' eligible t)
  have extend (t : Set Ω) (ht : t ∈ eligible t) :
      ∃ u ∈ eligible t, (mass t - μ.real t) / 2 ≤ μ.real u - μ.real t := by
    have hub : BddAbove (μ.real '' eligible t) := ⟨r, by rintro _ ⟨u, hu, rfl⟩; exact hu.2.2.1⟩
    have ht' : μ.real t ∈ μ.real '' eligible t := ⟨t, ht, rfl⟩
    by_cases h : mass t ≤ μ.real t
    · exact ⟨t, ht, by linarith⟩
    · have hlt : (mass t + μ.real t) / 2 < mass t := by linarith
      obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := exists_lt_of_lt_csSup ⟨_, ht'⟩ hlt
      exact ⟨u, hu, by linarith⟩
  let T : ℕ → {t : Set Ω // t ∈ eligible t} := Nat.rec
    ⟨∅, empty_subset _, MeasurableSet.empty, by simpa using hr, Subset.rfl⟩
    (fun _ t => ⟨(extend t t.property).choose, by
      obtain ⟨hs, hm, hle, _⟩ := (extend t t.property).choose_spec.1
      exact ⟨hs, hm, hle, Subset.rfl⟩⟩)
  let A (n : ℕ) := (T n).val
  have hstep (n : ℕ) : A (n+1) ∈ eligible (A n) ∧
      (mass (A n) - μ.real (A n)) / 2 ≤ μ.real (A (n+1)) - μ.real (A n) :=
    (extend (A n) (T n).property).choose_spec
  have hmono : Monotone A := monotone_nat_of_le_succ fun n => (hstep n).1.2.2.2
  let B := ⋃ n, A n
  have hBs : B ⊆ s := iUnion_subset fun n => (T n).property.1
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => (T n).property.2.1
  have hlim : Tendsto (fun n => μ.real (A n)) atTop (𝓝 (μ.real B)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ B)).tendsto.comp
      (tendsto_measure_iUnion_atTop hmono)
  have hBr : μ.real B ≤ r :=
    le_of_tendsto hlim (Eventually.of_forall fun n => (T n).property.2.2.1)
  refine ⟨B, hBs, hBm, le_antisymm hBr (le_of_not_gt fun hlt => ?_)⟩
  have hd : 0 < μ.real (s \ B) := by
    rw [measureReal_sdiff (μ := μ) hBs hBm]
    linarith
  obtain ⟨C, hCs, hCm, hCp, hCr⟩ := small μ ha (hs.diff hBm) hd (sub_pos.mpr hlt)
  have hdis : Disjoint B C := disjoint_left.2 fun ω hb hc => (hCs hc).2 hb
  have hsum : μ.real (B ∪ C) = μ.real B + μ.real C := measureReal_union hdis hCm
  have hel (n : ℕ) : B ∪ C ∈ eligible (A n) :=
    ⟨union_subset hBs (hCs.trans sdiff_subset), hBm.union hCm, by rw [hsum]; linarith,
      (subset_iUnion A n).trans subset_union_left⟩
  have hg (n : ℕ) : μ.real C / 2 ≤ μ.real (A (n+1)) - μ.real (A n) := by
    have hmass : μ.real (B ∪ C) ≤ mass (A n) :=
      le_csSup ⟨r, by rintro _ ⟨u, hu, rfl⟩; exact hu.2.2.1⟩ ⟨_, hel n, rfl⟩
    have hle : μ.real (A n) ≤ μ.real B := measureReal_mono (subset_iUnion A n)
    linarith [(hstep n).2]
  have hzero : Tendsto (fun n => μ.real (A (n+1)) - μ.real (A n)) atTop (𝓝 0) := by
    simpa using (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  have := le_of_tendsto_of_tendsto' tendsto_const_nhds hzero hg
  linarith

theorem partition (ha : Atomless μ) {n : ℕ} {s : Set Ω} (hs : MeasurableSet s)
    (p : Fin (n+1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = μ.real s) :
    ∃ C : Fin (n+1) → Set Ω, (∀ i, MeasurableSet (C i)) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧ (⋃ i, C i) = s ∧
      ∀ i, μ.real (C i) = p i := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun _ => s, fun _ => hs, ?_, ?_, ?_⟩
    · intro i j h
      exfalso
      apply h
      apply Fin.ext
      omega
    · exact iUnion_const (ι := Fin (0+1)) s
    · intro i
      fin_cases i
      simpa using hsum.symm
  | succ n ih =>
    have hbound : p 0 ≤ μ.real s := by
      rw [← hsum, Fin.sum_univ_succ]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hp i.succ)
    obtain ⟨t, hts, htm, htr⟩ := divide μ ha hs (hp 0) hbound
    have hr : ∑ i : Fin (n+1), p i.succ = μ.real (s \ t) := by
      rw [Fin.sum_univ_succ] at hsum
      rw [measureReal_sdiff (μ := μ) hts htm, htr]
      linarith
    obtain ⟨C, hCm, hCd, hCu, hCr⟩ := ih (hs.diff htm) _ (fun i => hp i.succ) hr
    have hCs (i) : C i ⊆ s \ t := hCu ▸ subset_iUnion C i
    refine ⟨Fin.cons t C, Fin.cases htm hCm, ?_, ?_, Fin.cases htr hCr⟩
    · intro i j
      refine Fin.cases ?_ (fun k => ?_) i
      · refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
        exact disjoint_left.2 fun ω ht hc => (hCs k hc).2 ht
      · refine Fin.cases (fun _ => ?_) (fun l hij => ?_) j
        · exact disjoint_left.2 fun ω hc ht => (hCs k hc).2 ht
        · exact hCd (fun e => hij (congrArg Fin.succ e))
    · have he : (⋃ i : Fin (n+1+1), Fin.cons (α := fun _ => Set Ω) t C i) = t ∪ ⋃ i, C i := by
        ext ω
        simp only [mem_iUnion, mem_union]
        constructor
        · rintro ⟨i, hi⟩
          exact Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j,h⟩) i hi
        · rintro (ht | ⟨i, hi⟩)
          · exact ⟨0, ht⟩
          · exact ⟨i.succ, hi⟩
      rw [he, hCu, union_sdiff_self, union_eq_self_of_subset_left hts]

#print axioms small
#print axioms divide
#print axioms partition
end EqAtomless
