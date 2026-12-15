/-
eq:eu:S4. A budget-balanced jackpot supported on maximisers is a
competitive equilibrium, even for agents with zero weight.
Here X is wealth, xi is endowment, u is utility, lambda is the weight,
V is the pointwise maximum of weighted utilities, and J is the jackpot.
q is the unnormalised price V/X. The equilibrium budget inequalities
use q directly because dividing both sides by its positive integral
leaves them equivalent. The theorem below checks individual optimality
for these budgets and budget balance. The helper checks the unnormalised budgets.
Vmax is the finite maximum of the weighted utilities, Q is the probability
measure with normalised density, and equilibrium constructs this measure
and verifies clearing, budget balance and optimality. Allocations,
maximiser conditions and endowment clearing use pointwise measurable
representatives. The ratio inequality is the chord form of (Hu). The proof
uses only the balanced budgets, so it does not require separate endowment
clearing or nonnegativity hypotheses.
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
namespace EqEuS4

noncomputable def J {Ω : Type*} (X : Ω → ℝ) (A : Set Ω) : Ω → ℝ :=
  A.indicator X

noncomputable def q {Ω : Type*} (X V : Ω → ℝ) (ω : Ω) : ℝ := V ω / X ω

theorem individual_optimality {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X V xi : Ω → ℝ) (A : Set Ω) (u : ℝ → ℝ) (l : ℝ)
    (hX : ∀ ω, 0 ≤ X ω) (hl : 0 ≤ l)
    (hV : ∀ ω, 0 < X ω → 0 < V ω)
    (hmax : ∀ ω, l * u (X ω) ≤ V ω)
    (hwin : ∀ ω ∈ A, 0 < X ω → V ω = l * u (X ω))
    (h0 : u 0 = 0)
    (hchord : ∀ x y, 0 ≤ y → y ≤ x → 0 < x → u y ≤ y * (u x / x))
    (_hj : Integrable (u ∘ J X A) μ)
    (hb : (∫ ω, q X V ω * J X A ω ∂μ) = ∫ ω, q X V ω * xi ω ∂μ) :
    ∀ Y : Ω → ℝ, (∀ ω, 0 ≤ Y ω) → (∀ ω, Y ω ≤ X ω) →
      Integrable (u ∘ Y) μ → Integrable (fun ω => q X V ω * Y ω) μ →
      (∫ ω, q X V ω * Y ω ∂μ) ≤ (∫ ω, q X V ω * xi ω ∂μ) →
      (∫ ω, u (Y ω) ∂μ) ≤ ∫ ω, u (J X A ω) ∂μ := by
  intro Y hy0 hyX hyu hycost hbudget
  have heq (ω : Ω) : q X V ω * J X A ω = l * u (J X A ω) := by
    by_cases hA : ω ∈ A
    · simp only [J, indicator_of_mem hA, q]
      by_cases hx : 0 < X ω
      · rw [div_mul_cancel₀ _ hx.ne', hwin ω hA hx]
      · simp [show X ω = 0 by linarith [hX ω], h0]
    · simp [J, indicator_of_notMem hA, h0]
  have hcost : (∫ ω, q X V ω * J X A ω ∂μ) =
      l * ∫ ω, u (J X A ω) ∂μ := by
    simp_rw [heq, integral_const_mul]
  rcases hl.eq_or_lt with rfl | hlpos
  · have hJ (ω : Ω) : J X A ω = 0 := by
      by_cases ha : ω ∈ A
      · have hx : X ω = 0 := by
          by_contra hn
          have hp : 0 < X ω := lt_of_le_of_ne (hX ω) (Ne.symm hn)
          have hz := hwin ω ha hp
          simp at hz
          linarith [hV ω hp]
        simpa [J, ha] using hx
      · simp [J, ha]
    have hn (ω : Ω) : 0 ≤ q X V ω * Y ω := by
      rcases (hX ω).eq_or_lt with hx | hx
      · simp [q, ← hx]
      · exact mul_nonneg (div_nonneg (hV ω hx).le hx.le) (hy0 ω)
    have hz : (∫ ω, q X V ω * Y ω ∂μ) = 0 := by
      apply le_antisymm _ (integral_nonneg hn)
      rw [← hb, hcost] at hbudget
      simpa using hbudget
    have hae := (integral_eq_zero_iff_of_nonneg hn hycost).mp hz
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [hae] with ω hω
    have hY : Y ω = 0 := by
      rcases (hX ω).eq_or_lt with hx | hx
      · linarith [hy0 ω, hyX ω]
      · exact (mul_eq_zero.mp hω).resolve_left (div_pos (hV ω hx) hx).ne'
    rw [hY, hJ]
  · have hpoint (ω : Ω) : l * u (Y ω) ≤ q X V ω * Y ω := by
      rcases (hX ω).eq_or_lt with hx | hx
      · have hz : Y ω = 0 := by linarith [hy0 ω, hyX ω]
        simp [hz, h0]
      · calc
          l * u (Y ω) ≤ l * (Y ω * (u (X ω) / X ω)) :=
            mul_le_mul_of_nonneg_left (hchord _ _ (hy0 ω) (hyX ω) hx) hlpos.le
          _ = (l * u (X ω) / X ω) * Y ω := by ring
          _ ≤ q X V ω * Y ω :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hmax ω) hx.le) (hy0 ω)
    apply le_of_mul_le_mul_left _ hlpos
    calc
      l * (∫ ω, u (Y ω) ∂μ) = ∫ ω, l * u (Y ω) ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, q X V ω * Y ω ∂μ := integral_mono (hyu.const_mul l) hycost hpoint
      _ ≤ ∫ ω, q X V ω * xi ω ∂μ := hbudget
      _ = l * ∫ ω, u (J X A ω) ∂μ := hb.symm.trans hcost


variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]

noncomputable def Vmax (u : ι → ℝ → ℝ) (l : ι → ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => l i * u i (X ω)

noncomputable def Q (μ : Measure Ω) (X V : Ω → ℝ) : Measure Ω :=
  μ.withDensity fun ω => ENNReal.ofReal (q X V ω / ∫ x, q X V x ∂μ)

theorem equilibrium (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (xi : ι → Ω → ℝ) (u : ι → ℝ → ℝ) (l : ι → ℝ)
    (A : ι → Set Ω) (M : ℝ) (hM : 0 < M)
    (hXm : Measurable X) (hX : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M)
    (hpos : μ {ω | 0 < X ω} ≠ 0)
    (hl : ∀ i, 0 ≤ l i) (hlsum : ∑ i, l i = 1)
    (hu0 : ∀ i, u i 0 = 0) (hupos : ∀ i x, 0 < x → 0 < u i x)
    (hchord : ∀ i x y, 0 ≤ y → y ≤ x → 0 < x → u i y ≤ y * (u i x / x))
    (hAm : ∀ i, MeasurableSet (A i)) (hpart : ∀ ω, ∃! i, ω ∈ A i)
    (hwin : ∀ i ω, ω ∈ A i → 0 < X ω → Vmax u l X ω = l i * u i (X ω))
    (hb : ∀ i, (∫ ω, (A i).indicator (Vmax u l X) ω ∂μ) =
      ∫ ω, Vmax u l X ω * (xi i ω / X ω) ∂μ) :
    let P := Q μ X (Vmax u l X)
    IsProbabilityMeasure P ∧ P ≪ μ ∧
      (∀ ω, ∑ i, J X (A i) ω = X ω) ∧
      ∀ i, Measurable (J X (A i)) ∧ (∀ ω, 0 ≤ J X (A i) ω ∧ J X (A i) ω ≤ X ω) ∧
        (∫ ω, J X (A i) ω ∂P) = (∫ ω, xi i ω ∂P) ∧
        ∀ Y : Ω → ℝ, Measurable Y → (∀ ω, 0 ≤ Y ω) → (∀ ω, Y ω ≤ X ω) →
          (∫ ω, Y ω ∂P) ≤ (∫ ω, xi i ω ∂P) →
          (∫ ω, u i (Y ω) ∂μ) ≤ ∫ ω, u i (J X (A i) ω) ∂μ := by
  classical
  let V := Vmax u l X
  have hmax (i : ι) (ω : Ω) : l i * u i (X ω) ≤ V ω :=
    Finset.le_sup' (fun j => l j * u j (X ω)) (Finset.mem_univ i)
  have hue (i : ι) (z : ℝ) (hz : 0 ≤ z) : 0 ≤ u i z := by
    rcases hz.eq_or_lt with h | h
    · simp [← h, hu0]
    · exact (hupos i z h).le
  have humono (i : ι) : MonotoneOn (u i) (Ici 0) := by
    intro a ha b hb hab
    rcases (show 0 ≤ b from hb).eq_or_lt with h | h
    · have : a = 0 := le_antisymm (hab.trans h.ge) ha
      rw [this, ← h]
    · calc
        u i a ≤ a * (u i b / b) := hchord i b a ha hab h
        _ ≤ b * (u i b / b) :=
          mul_le_mul_of_nonneg_right hab (div_nonneg (hupos i b h).le h.le)
        _ = u i b := by rw [mul_comm, div_mul_cancel₀ _ h.ne']
  have hum (i : ι) : Measurable (fun z => u i (max z 0)) := by
    apply Monotone.measurable
    intro a b hab
    exact humono i (show 0 ≤ max a 0 from le_max_right _ _) (show 0 ≤ max b 0 from le_max_right _ _) (max_le_max_right 0 hab)
  have humcomp (i : ι) {Y : Ω → ℝ} (hm : Measurable Y) (hn : ∀ ω, 0 ≤ Y ω) :
      Measurable (u i ∘ Y) := by
    simpa only [Function.comp_def, max_eq_left (hn _)] using (hum i).comp hm
  have hVm : Measurable V := by
    apply measurable_of_Iic
    intro c
    have he : V ⁻¹' Iic c = ⋂ i, {ω | l i * u i (X ω) ≤ c} := by
      ext ω
      change V ω ≤ c ↔ _
      simp [V, Vmax, Finset.sup'_le_iff]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((humcomp i hXm hX).const_mul _) measurable_const
  have hV0 (ω : Ω) (hx : X ω = 0) : V ω = 0 := by
    simp [V, Vmax, hx, hu0, Finset.sup'_const]
  have hVpos (ω : Ω) (hx : 0 < X ω) : 0 < V ω := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < l i := by
      by_contra! h
      have hh : ∑ i, l i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith
    exact (mul_pos hi (hupos i _ hx)).trans_le (hmax i ω)
  let D := Finset.univ.sup' Finset.univ_nonempty fun i => l i * (u i M / M)
  have hD (i : ι) : l i * (u i M / M) ≤ D :=
    Finset.le_sup' (fun j => l j * (u j M / M)) (Finset.mem_univ i)
  have hDn : 0 ≤ D := by
    let i := Classical.choice (inferInstance : Nonempty ι)
    exact (mul_nonneg (hl i) (div_nonneg (hupos i M hM).le hM.le)).trans (hD i)
  have hqn (ω : Ω) : 0 ≤ q X V ω := by
    rcases (hX ω).eq_or_lt with h | h
    · simp [q, ← h]
    · exact div_nonneg (hVpos ω h).le h.le
  have hqb (ω : Ω) : q X V ω ≤ D := by
    rcases (hX ω).eq_or_lt with h | h
    · simpa [q, ← h] using hDn
    · apply (div_le_iff₀ h).2
      apply Finset.sup'_le
      intro i _
      calc
        l i * u i (X ω) ≤ l i * (X ω * (u i M / M)) :=
          mul_le_mul_of_nonneg_left (hchord i M (X ω) (hX ω) (hXM ω) hM) (hl i)
        _ = (l i * (u i M / M)) * X ω := by ring
        _ ≤ D * X ω := mul_le_mul_of_nonneg_right (hD i) (hX ω)
  have hbounded {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
      (hn : ∀ ω, 0 ≤ f ω) (hb' : ∀ ω, f ω ≤ B) : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hn ω)] using hb' ω)
  have hqm : Measurable (q X V) := hVm.div hXm
  have hqi := hbounded hqm hqn hqb
  let d := ∫ ω, q X V ω ∂μ
  have hd : 0 < d := by
    apply (integral_pos_iff_support_of_nonneg hqn hqi).2
    apply pos_iff_ne_zero.mpr
    exact fun h => hpos (measure_mono_null (fun ω hw =>
      (div_pos (hVpos ω hw) hw).ne') h)
  let P := Q μ X V
  have hnorm (ω : Ω) : 0 ≤ q X V ω / d := div_nonneg (hqn ω) hd.le
  have hprob : IsProbabilityMeasure P := by
    constructor
    unfold P Q
    change (μ.withDensity fun ω => ENNReal.ofReal (q X V ω / d)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hqi.div_const d) (Eventually.of_forall hnorm),
      integral_div]
    change ENNReal.ofReal (d / d) = 1
    rw [div_self hd.ne', ENNReal.ofReal_one]
  have hPrice (Y : Ω → ℝ) :
      (∫ ω, Y ω ∂P) = (∫ ω, q X V ω * Y ω ∂μ) / d := by
    unfold P Q
    rw [integral_withDensity_eq_integral_toReal_smul ((hqm.div_const d).ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hnorm _), smul_eq_mul, div_mul_eq_mul_div, integral_div]
  have hj0 (i : ι) (ω : Ω) : 0 ≤ J X (A i) ω := by
    by_cases h : ω ∈ A i <;> simp [J, h, hX]
  have hjX (i : ι) (ω : Ω) : J X (A i) ω ≤ X ω := by
    by_cases h : ω ∈ A i <;> simp [J, h, hX]
  have hU (i : ι) {Y : Ω → ℝ} (hm : Measurable Y) (hn : ∀ ω, 0 ≤ Y ω)
      (hY : ∀ ω, Y ω ≤ X ω) : Integrable (u i ∘ Y) μ :=
    hbounded (humcomp i hm hn) (fun ω => hue i _ (hn ω))
      (fun ω => humono i (hn ω) hM.le ((hY ω).trans (hXM ω)))
  have hbq (i : ι) : (∫ ω, q X V ω * J X (A i) ω ∂μ) =
      ∫ ω, q X V ω * xi i ω ∂μ := by
    convert hb i using 1
    · apply integral_congr_ae
      filter_upwards with ω
      by_cases ha : ω ∈ A i
      · rcases (hX ω).eq_or_lt with hx | hx
        · simpa [J, q, ha, ← hx] using (hV0 ω hx.symm).symm
        · simp [J, q, ha, div_mul_cancel₀ _ hx.ne', V]
      · simp [J, ha]
    · apply integral_congr_ae
      filter_upwards with ω
      unfold q
      ring
  refine ⟨hprob, withDensity_absolutelyContinuous _ _, ?_, ?_⟩
  · intro ω
    obtain ⟨i, hi, huniq⟩ := hpart ω
    rw [Fintype.sum_eq_single i]
    · simp [J, hi]
    · intro j hj
      have hn : ω ∉ A j := fun h => hj (huniq j h)
      simp [J, hn]
  · intro i
    refine ⟨hXm.indicator (hAm i), fun ω => ⟨hj0 i ω, hjX i ω⟩,
      by rw [hPrice, hPrice, hbq i], ?_⟩
    intro Y hm hn hY hbudget
    rw [hPrice, hPrice, div_le_div_iff_of_pos_right hd] at hbudget
    apply individual_optimality μ X V (xi i) (A i) (u i) (l i) hX (hl i)
      hVpos (hmax i) (hwin i) (hu0 i) (hchord i)
      (hU i (hXm.indicator (hAm i)) (hj0 i) (hjX i)) (hbq i) Y hn hY (hU i hm hn hY)
      _ hbudget
    exact hbounded (hqm.mul hm) (fun ω => mul_nonneg (hqn ω) (hn ω))
      (fun ω => mul_le_mul (hqb ω) ((hY ω).trans (hXM ω)) (hn ω) hDn)

#print axioms individual_optimality
#print axioms equilibrium
end EqEuS4
