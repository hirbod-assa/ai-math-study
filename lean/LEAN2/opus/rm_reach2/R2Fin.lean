/-
# rm:prud:reach, first sentence: finitely supported laws and finite couplings

* `fmS S w x = Σ_{i ∈ S} w_i δ_{x_i}` (a finitely supported measure, any index type).
* `IsSimpleLaw μ` : `μ` is a probability measure on ℝ carried by a finite set (the claim's
  simple laws; a simple variable has such a law).
* Bridge `sqStep_fmS`: a finite joint pmf whose two marginals are the given laws and which
  satisfies the two finite-sum inequalities gives a `RMPrudReach2.SqStep` (the ⊑-step of the
  second-sentence file, whose coupling is an arbitrary probability measure on ℝ × ℝ).
-/
import R2NoShift

namespace RMReach2

open MeasureTheory RMPrudReach2

noncomputable section

/-- the finitely supported measure `Σ_{i ∈ S} w_i δ_{x_i}` -/
def fmS {ι α : Type*} [MeasurableSpace α] (S : Finset ι) (w : ι → ℝ) (x : ι → α) : Measure α :=
  ∑ i ∈ S, ENNReal.ofReal (w i) • Measure.dirac (x i)

/-- a simple law: a probability measure on ℝ carried by a finite set -/
def IsSimpleLaw (μ : Measure ℝ) : Prop := IsProbabilityMeasure μ ∧ ∃ S : Finset ℝ, μ (↑S)ᶜ = 0

section general

variable {ι α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

theorem integral_fmS (S : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (x : ι → α)
    (f : α → ℝ) : ∫ a, f a ∂(fmS S w x) = ∑ i ∈ S, w i * f (x i) := by
  unfold fmS
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi), smul_eq_mul]

theorem fmS_univ (S : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (x : ι → α) :
    fmS S w x Set.univ = ENNReal.ofReal (∑ i ∈ S, w i) := by
  rw [ENNReal.ofReal_sum_of_nonneg hw]
  simp [fmS, Measure.coe_finset_sum]

theorem fmS_prob (S : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (x : ι → α)
    (h1 : ∑ i ∈ S, w i = 1) : IsProbabilityMeasure (fmS S w x) :=
  ⟨by rw [fmS_univ S hw x, h1, ENNReal.ofReal_one]⟩

theorem map_fmS {β : Type*} [MeasurableSpace β] (S : Finset ι) (w : ι → ℝ) (x : ι → α)
    {f : α → β} (hf : Measurable f) : (fmS S w x).map f = fmS S w (f ∘ x) := by
  ext s hs
  rw [Measure.map_apply hf hs]
  simp only [fmS, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ hs, Function.comp_apply]
  rfl

end general

theorem fmS_real_singleton {ι : Type*} (S : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (x : ι → ℝ) (y : ℝ) [IsFiniteMeasure (fmS S w x)] :
    (fmS S w x).real {y} = ∑ i ∈ S, w i * (if x i = y then 1 else 0) := by
  rw [← integral_indicator_one (measurableSet_singleton y), integral_fmS S hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Set.indicator_apply]

theorem fmS_simple {ι : Type*} (S : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (x : ι → ℝ)
    (h1 : ∑ i ∈ S, w i = 1) : IsSimpleLaw (fmS S w x) := by
  refine ⟨fmS_prob S hw x h1, S.image x, ?_⟩
  have hm : MeasurableSet ((↑(S.image x) : Set ℝ)ᶜ) := (Finset.measurableSet _).compl
  simp only [fmS, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hm]
  refine Finset.sum_eq_zero fun i hi => ?_
  have : x i ∈ (↑(S.image x) : Set ℝ) := by simp only [Finset.coe_image]; exact ⟨i, hi, rfl⟩
  rw [Set.indicator_of_notMem (show x i ∉ (↑(S.image x) : Set ℝ)ᶜ from fun h => h this), smul_zero]

open Classical in
/-- a finite measure carried by a finite set `U` is the sum of its point masses -/
theorem measure_eq_sum_of_null (μ : Measure ℝ) (U : Finset ℝ) (hU : μ (↑U)ᶜ = 0)
    {B : Set ℝ} : μ B = ∑ b ∈ U.filter (· ∈ B), μ {b} := by
  rw [← measure_inter_conull (s := B) hU, sum_measure_singleton]
  congr 1
  ext z; simp [and_comm]

/-- simple laws with the same point masses are equal -/
theorem simple_ext {μ ν : Measure ℝ} (hμ : IsSimpleLaw μ) (hν : IsSimpleLaw ν)
    (h : ∀ y, μ.real {y} = ν.real {y}) : μ = ν := by
  classical
  obtain ⟨hμp, S, hS⟩ := hμ
  obtain ⟨hνp, T, hT⟩ := hν
  have hU1 : μ (↑(S ∪ T))ᶜ = 0 := measure_mono_null (by simp [Set.compl_subset_compl]) hS
  have hU2 : ν (↑(S ∪ T))ᶜ = 0 := measure_mono_null (by simp [Set.compl_subset_compl]) hT
  ext B _
  rw [measure_eq_sum_of_null μ _ hU1, measure_eq_sum_of_null ν _ hU2]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := h b
  rw [measureReal_def, measureReal_def] at this
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp this

/-- simple laws with the same integrals of all functions are equal -/
theorem simple_ext_int {μ ν : Measure ℝ} (hμ : IsSimpleLaw μ) (hν : IsSimpleLaw ν)
    (h : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  haveI := hμ.1; haveI := hν.1
  refine simple_ext hμ hν fun y => ?_
  rw [← integral_indicator_one (measurableSet_singleton y),
    ← integral_indicator_one (measurableSet_singleton y)]
  exact h _

/-- equality of two finitely supported laws from equality of all finite sums -/
theorem fmS_eq {ι κ : Type*} {S : Finset ι} {T : Finset κ} {w : ι → ℝ} {v : κ → ℝ}
    {x : ι → ℝ} {y : κ → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (hv : ∀ i ∈ T, 0 ≤ v i)
    (hw1 : ∑ i ∈ S, w i = 1)
    (h : ∀ f : ℝ → ℝ, ∑ i ∈ S, w i * f (x i) = ∑ i ∈ T, v i * f (y i)) :
    fmS S w x = fmS T v y := by
  have hv1 : ∑ i ∈ T, v i = 1 := by
    have := h (fun _ => 1); simp only [mul_one] at this; rw [← this, hw1]
  refine simple_ext_int (fmS_simple S hw x hw1) (fmS_simple T hv y hv1) fun f => ?_
  rw [integral_fmS S hw, integral_fmS T hv]
  exact h f

/-- a simple law as a finite sum over its (positive) atoms -/
theorem simple_repr {μ : Measure ℝ} (hμ : IsSimpleLaw μ) :
    ∃ S : Finset ℝ, μ = fmS S (fun y => μ.real {y}) id ∧ (∀ y ∈ S, 0 < μ.real {y}) ∧
      ∑ y ∈ S, μ.real {y} = 1 := by
  classical
  obtain ⟨hp, S0, hS0⟩ := hμ
  set S := S0.filter (fun y => 0 < μ.real {y})
  have hnull : μ (↑S)ᶜ = 0 := by
    have hsub : (↑S : Set ℝ)ᶜ ⊆ (↑S0 : Set ℝ)ᶜ ∪ ↑(S0.filter (fun y => ¬ 0 < μ.real {y})) := by
      intro z hz
      by_cases hz0 : z ∈ S0
      · right
        simp only [S, Finset.coe_filter, Set.mem_compl_iff, Set.mem_setOf_eq, not_and] at hz
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        exact ⟨hz0, hz hz0⟩
      · left; simpa using hz0
    refine measure_mono_null hsub (measure_union_null hS0 ?_)
    rw [← sum_measure_singleton]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb' := (Finset.mem_filter.mp hb).2
    have : μ.real {b} = 0 := le_antisymm (not_lt.mp hb') measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at this
    exact this.resolve_right (measure_ne_top _ _)
  have hw : ∀ y ∈ S, 0 ≤ μ.real {y} := fun _ _ => measureReal_nonneg
  have hsum : ∑ y ∈ S, μ.real {y} = 1 := by
    have h1 : μ (↑S) = 1 := by
      rw [← Set.univ_inter (↑S : Set ℝ), measure_inter_conull hnull, measure_univ]
    rw [← sum_measure_singleton] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun b _ => measure_ne_top _ _), ENNReal.toReal_one] at h2
    rw [← h2]; rfl
  refine ⟨S, ?_, fun y hy => (Finset.mem_filter.mp hy).2, hsum⟩
  refine simple_ext ⟨hp, S, hnull⟩ (fmS_simple S hw id hsum) fun y => ?_
  haveI := fmS_prob S hw id hsum
  rw [fmS_real_singleton S hw]
  simp only [id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', ]
  split_ifs with hy
  · rfl
  · have : μ {y} = 0 := measure_mono_null (by simpa using hy) hnull
    rw [measureReal_def, this, ENNReal.toReal_zero]

/-- **bridge**: a finite joint pmf on ℝ × ℝ satisfying the two finite-sum inequalities of `⊑`
gives the ⊑-step between its marginals, in the sense of `RMPrudReach2.SqStep`. -/
theorem sqStep_fmS {ι : Type*} (C : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ C, 0 ≤ w i)
    (x : ι → ℝ × ℝ) (h1 : ∑ i ∈ C, w i = 1)
    (hmean : 0 ≤ ∑ i ∈ C, w i * ((x i).2 - (x i).1))
    (hc : ∀ c : ℝ, 0 ≤ ∑ i ∈ C, w i * (max ((x i).1 - c) 0 * ((x i).2 - (x i).1))) :
    SqStep (fmS C w (Prod.fst ∘ x)) (fmS C w (Prod.snd ∘ x)) := by
  refine ⟨fmS C w x, fmS_prob C hw x h1, map_fmS C w x measurable_fst,
    map_fmS C w x measurable_snd, ?_, fun c => ?_⟩
  · rw [integral_fmS C hw x (fun p => p.2 - p.1)]; exact hmean
  · rw [integral_fmS C hw x (fun p => max (p.1 - c) 0 * (p.2 - p.1))]; exact hc c

/-- the same, with the marginals identified by finite sums -/
theorem sqStep_of_coupling {ι κ1 κ2 : Type*} (C : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ C, 0 ≤ w i) (x : ι → ℝ × ℝ) (h1 : ∑ i ∈ C, w i = 1)
    (hmean : 0 ≤ ∑ i ∈ C, w i * ((x i).2 - (x i).1))
    (hc : ∀ c : ℝ, 0 ≤ ∑ i ∈ C, w i * (max ((x i).1 - c) 0 * ((x i).2 - (x i).1)))
    {S1 : Finset κ1} {w1 : κ1 → ℝ} {y1 : κ1 → ℝ} (hw1 : ∀ i ∈ S1, 0 ≤ w1 i)
    {S2 : Finset κ2} {w2 : κ2 → ℝ} {y2 : κ2 → ℝ} (hw2 : ∀ i ∈ S2, 0 ≤ w2 i)
    (hm1 : ∀ f : ℝ → ℝ, ∑ i ∈ C, w i * f (x i).1 = ∑ i ∈ S1, w1 i * f (y1 i))
    (hm2 : ∀ f : ℝ → ℝ, ∑ i ∈ C, w i * f (x i).2 = ∑ i ∈ S2, w2 i * f (y2 i)) :
    SqStep (fmS S1 w1 y1) (fmS S2 w2 y2) := by
  have e1 : fmS C w (Prod.fst ∘ x) = fmS S1 w1 y1 := fmS_eq hw hw1 h1 hm1
  have e2 : fmS C w (Prod.snd ∘ x) = fmS S2 w2 y2 := fmS_eq hw hw2 h1 hm2
  rw [← e1, ← e2]
  exact sqStep_fmS C hw x h1 hmean hc

end

end RMReach2
