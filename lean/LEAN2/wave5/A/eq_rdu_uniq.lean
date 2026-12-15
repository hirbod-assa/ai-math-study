/-
eq:rdu:uniq. The source's price is unique with (W0) and its stated
threshold assumptions. Without (W0) it can fail to be unique.
This file checks the latter assertion. P is the Lebesgue probability
on the unit interval (represented by a measure on the real line), Q
has the written piecewise constant density, and A is the first half
of the interval, up to P-null sets. The equilibrium utility is the
tail integral for w(p)=min(1,2p). The uniqueness implication with
(W0) is outside the present check.
-/
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
namespace EqRduUniq

noncomputable def P : Measure ℝ := volume.restrict (Ioc 0 1)
noncomputable def Q : Measure ℝ :=
  (3/2 : ℝ≥0∞) • volume.restrict (Ioc 0 (1/4)) +
  (1/2 : ℝ≥0∞) • volume.restrict (Ioc (1/4) (1/2)) +
  volume.restrict (Ioc (1/2) 1)

def A : Set ℝ := Iic (1/2)
noncomputable def jackpot (s : Set ℝ) : ℝ → ℝ := s.indicator 1
def w (p : ℝ) : ℝ := min 1 (2*p)
noncomputable def utility (Y : ℝ → ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, w (P.real {x | t < Y x})

theorem nonunique_price_example :
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Q ≪ P ∧ Q ≠ P ∧
    (∀ x, jackpot A x + jackpot Aᶜ x = 1) ∧
    ∀ s ∈ ({A, Aᶜ} : Set (Set ℝ)),
      (∫ x, jackpot s x ∂Q) = (∫ _ : ℝ, (1/2 : ℝ) ∂Q) ∧
      ∀ Y : ℝ → ℝ, Measurable Y → (∀ x, 0 ≤ Y x ∧ Y x ≤ 1) →
        (∫ x, Y x ∂Q) ≤ (∫ _ : ℝ, (1/2 : ℝ) ∂Q) →
        utility Y ≤ utility (jackpot s) := by
  have hquarter : ENNReal.ofReal (1 / 4) = 4⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hP : P univ = 1 := by norm_num [P, Real.volume_Ioc]
  have hQ : Q univ = 1 := by
    norm_num [Q, Measure.smul_apply, Real.volume_Ioc, ENNReal.div_eq_inv_mul, hquarter, hhalf]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv]
  let : IsProbabilityMeasure P := ⟨hP⟩
  let : IsProbabilityMeasure Q := ⟨hQ⟩
  have hA : MeasurableSet A := measurableSet_Iic
  have hPA : P A = 1/2 := by
    rw [P, Measure.restrict_apply hA]
    have he : A ∩ Ioc 0 1 = Ioc 0 (1/2 : ℝ) := by
      ext t
      simp only [A, mem_inter_iff, mem_Iic, mem_Ioc]
      constructor <;> intro h <;> constructor <;> try tauto
      exact ⟨h.1, h.2.trans (by norm_num)⟩
    rw [he, Real.volume_Ioc]
    norm_num [hhalf]
  have hQA : Q A = 1/2 := by
    have e₁ : A ∩ Ioc 0 (1/4 : ℝ) = Ioc 0 (1/4 : ℝ) :=
      inter_eq_right.mpr (fun _ hx => hx.2.trans (by norm_num))
    have e₂ : A ∩ Ioc (1/4) (1/2 : ℝ) = Ioc (1/4) (1/2 : ℝ) :=
      inter_eq_right.mpr (fun _ hx => hx.2)
    have e₃ : A ∩ Ioc (1/2) (1 : ℝ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun _ hx => hx.2.1.not_ge hx.1
    norm_num [Q, Measure.smul_apply, Measure.restrict_apply hA,
      e₁, e₂, e₃, Real.volume_Ioc, ENNReal.div_eq_inv_mul, hquarter, hhalf]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv]
  refine ⟨inferInstance,inferInstance,?_,?_,?_,?_⟩
  · intro s hs
    have hsub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
        volume.restrict (Ioc a b) s = 0 := by
      have hm : volume.restrict (Ioc a b) ≤ P :=
        Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl
      exact le_antisymm (hs ▸ hm s) bot_le
    simp only [Q, Measure.add_apply, Measure.smul_apply, hsub (a := 0) (b := 1/4) le_rfl (by norm_num),
      hsub (a := 1/4) (b := 1/2) (by norm_num) (by norm_num),
      hsub (a := 1/2) (b := 1) (by norm_num) le_rfl, smul_zero, add_zero]
  · intro he
    have hh := congrArg (fun μ : Measure ℝ => μ (Ioc 0 (1/4))) he
    simp only [Q, P, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioc] at hh
    have e₁ : Ioc 0 (1/4 : ℝ) ∩ Ioc (1/4) (1/2) = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
      exact fun h => h.2.1.not_ge h.1.2
    have e₂ : Ioc 0 (1/4 : ℝ) ∩ Ioc (1/2) 1 = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
      intro h
      linarith [h.1.2, h.2.1]
    have e₃ : Ioc 0 (1/4 : ℝ) ∩ Ioc 0 1 = Ioc 0 (1/4 : ℝ) :=
      inter_eq_left.mpr (Ioc_subset_Ioc le_rfl (by norm_num))
    norm_num [e₁,e₂,e₃,Real.volume_Ioc, ENNReal.div_eq_inv_mul, hquarter, hhalf] at hh
    have hr := congrArg ENNReal.toReal hh
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv] at hr
  · intro x
    by_cases hx : x ∈ A <;> simp [jackpot, hx]
  · intro s hs
    have hs' : MeasurableSet s ∧ P s = 1/2 ∧ Q s = 1/2 := by
      rcases (show s = A ∨ s = Aᶜ by simpa using hs) with rfl | rfl
      · exact ⟨hA,hPA,hQA⟩
      · refine ⟨hA.compl,?_,?_⟩
        · rw [measure_compl hA (by simp [hPA]),hPA,hP]
          norm_num
        · rw [measure_compl hA (by simp [hQA]),hQA,hQ]
          norm_num
    obtain ⟨hms,hps,hqs⟩ := hs'
    constructor
    · rw [jackpot,integral_indicator_one hms, integral_const, measureReal_def,
        measureReal_def, hqs, hQ, smul_eq_mul]
      norm_num
    · intro Y _ _ _
      let ν : Measure ℝ := volume.restrict (Ioo 0 1)
      have hν : ν univ = 1 := by norm_num [ν,Real.volume_Ioo]
      let : IsProbabilityMeasure ν := ⟨hν⟩
      have hc : (∫ _ : ℝ, (1 : ℝ) ∂ν) = 1 := by
        simp [integral_const, measureReal_def, hν]
      have hval : utility (jackpot s) = 1 := by
        change (∫ t, w (P.real {x | t < jackpot s x}) ∂ν) = 1
        rw [← hc]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have he : {x | t < jackpot s x} = s := by
          ext x
          by_cases hx : x ∈ s
          · simp [jackpot,hx,ht.2]
          · simp [jackpot,hx,not_lt.mpr ht.1.le]
        rw [he,measureReal_def,hps]
        norm_num [w]
      rw [hval]
      change (∫ t, w (P.real {x | t < Y x}) ∂ν) ≤ 1
      have hm : Measurable (fun t => w (P.real {x | t < Y x})) := by
        apply Antitone.measurable
        intro a b hab
        exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
          (measureReal_mono (fun _ hx => hab.trans_lt hx)) (by norm_num))
      have h0 (t : ℝ) : 0 ≤ w (P.real {x | t < Y x}) := le_min (by norm_num) (by positivity)
      have h1 (t : ℝ) : w (P.real {x | t < Y x}) ≤ 1 := min_le_left _ _
      rw [← hc]
      exact integral_mono (Integrable.of_bound hm.aestronglyMeasurable 1
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 t)]; exact h1 t))
        (integrable_const _) h1

#print axioms nonunique_price_example
end EqRduUniq
