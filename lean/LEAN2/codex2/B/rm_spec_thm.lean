/-
# rm:spec:thm
The number of auxiliary reports needed for e-backtesting or convex level sets
equals the number of positive-level support points of the spectrum. This file
checks the e-backtest fibre obstruction for actual measures, and the
finite-dimensional lower-bound step conditional on openness of the horizontal
image (the conclusion of invariance of domain). midpoint is the law mixture.
Backtest is the document's validity and power, with measurable e-statistics
taking extended nonnegative values (the fibre lemma needs only the two
integral inequalities). A zero-report construction is checked for the mean
of a nonnegative measurable loss with positive finite expectation. The arbitrary index type Z represents the
report space, and the type S represents a chosen quantile parameter space.
The strict risk increase under mixing and quantile family are hypotheses in
the fibre and dimension steps respectively. ratioScore proves the upper-bound e-statistic abstractly assuming the
truthful minimizer and expected hinge inequalities. The strict comparison
at one ES level is checked for abstract objectives with unique minimizers.
The exact count and instantiation of these hypotheses on the concrete spectral
class are outside this check.
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RMSpec

noncomputable def midpoint {X : Type*} [MeasurableSpace X] (F G : Measure X) : Measure X :=
  (1/2 : ℝ≥0∞) • F + (1/2 : ℝ≥0∞) • G

def Backtest {X Z : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (ρ : Measure X → ℝ) (φ : Measure X → Z)
    (e : X → ℝ → Z → ℝ≥0∞) : Prop :=
  (∀ F ∈ laws, ∀ r ≥ ρ F, (∫⁻ x, e x r (φ F) ∂F) ≤ 1) ∧
  ∀ F₀ ∈ laws, ∀ F ∈ laws, ρ F₀ < ρ F → 1 < ∫⁻ x, e x (ρ F₀) (φ F₀) ∂F

theorem backtest_fibre {X Z Q : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ} {φ : Measure X → Z}
    {e : X → ℝ → Z → ℝ≥0∞} (he : Backtest laws ρ φ e)
    (q : Measure X → Q) {F G : Measure X}
    (hF : F ∈ laws) (hG : G ∈ laws) (hH : midpoint F G ∈ laws)
    (hr : ρ F = ρ G) (hz : φ F = φ G)
    (hstrict : q F ≠ q G → ρ F < ρ (midpoint F G)) :
    q F = q G := by
  by_contra hq
  have hp := he.2 F hF (midpoint F G) hH (hstrict hq)
  have h₁ := he.1 F hF (ρ F) le_rfl
  have h₂ : (∫⁻ x, e x (ρ F) (φ F) ∂G) ≤ 1 := by
    rw [hr, hz]
    exact he.1 G hG (ρ G) le_rfl
  have hbound : (∫⁻ x, e x (ρ F) (φ F) ∂(midpoint F G)) ≤ 1 := by
    simp only [midpoint, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    calc
      _ ≤ (1/2 : ℝ≥0∞) * 1 + (1/2 : ℝ≥0∞) * 1 := by gcongr
      _ = 1 := by
        rw [mul_one, ENNReal.div_add_div_same]
        rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
        exact ENNReal.div_self (a := 2) (by norm_num) (by simp)
  exact (not_lt_of_ge hbound) hp

theorem no_open_horizontal_image {S T : Type*} [TopologicalSpace T]
    (report : S → ℝ → T) (θ₀ : S) (t₀ : ℝ) (W : Set S) (hW : θ₀ ∈ W)
    (hc : ContinuousAt (report θ₀) t₀)
    (hfibre : ∀ θ t θ' t', report θ t = report θ' t' → θ = θ')
    (hvertical : Function.Injective (report θ₀)) :
    ¬ IsOpen ((fun θ => report θ t₀) '' W) := by
  intro hopen
  have hm : report θ₀ t₀ ∈ (fun θ => report θ t₀) '' W := ⟨θ₀, hW, rfl⟩
  have he : ∀ᶠ t in 𝓝 t₀, report θ₀ t ∈ (fun θ => report θ t₀) '' W :=
    hc (hopen.mem_nhds hm)
  have hnear : ∀ᶠ t in 𝓝[>] t₀, report θ₀ t ∈ (fun θ => report θ t₀) '' W :=
    he.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨θ, _, hθ⟩, ht⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hθeq := hfibre θ t₀ θ₀ t hθ
  subst θ
  exact (ne_of_lt ht) (hvertical hθ)

theorem mean_backtest_zero_reports {X : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (loss : X → ℝ≥0∞) (hloss : Measurable loss)
    (hmean : ∀ F ∈ laws, (∫⁻ x, loss x ∂F) ≠ 0 ∧ (∫⁻ x, loss x ∂F) ≠ ∞) :
    Backtest laws (fun F => (∫⁻ x, loss x ∂F).toReal)
      (fun _ => ()) (fun x r _ => (ENNReal.ofReal r)⁻¹ * loss x) := by
  let m := fun F : Measure X => ∫⁻ x, loss x ∂F
  have hm (F) (hF : F ∈ laws) : 0 < (m F).toReal :=
    ENNReal.toReal_pos (hmean F hF).1 (hmean F hF).2
  constructor
  · intro F hF r hr
    change (m F).toReal ≤ r at hr
    have hrpos := (hm F hF).trans_le hr
    have hbound : m F ≤ ENNReal.ofReal r := by
      have hfinite : m F ≠ ∞ := (hmean F hF).2
      simpa only [ENNReal.ofReal_toReal hfinite] using ENNReal.ofReal_le_ofReal hr
    dsimp only
    rw [lintegral_const_mul _ hloss]
    calc
      _ ≤ (ENNReal.ofReal r)⁻¹ * ENNReal.ofReal r := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel (by simpa using hrpos) ENNReal.ofReal_ne_top
  · intro F₀ hF₀ F hF hr
    change (m F₀).toReal < (m F).toReal at hr
    have hbound : m F₀ < m F := by
      have hh := ENNReal.ofReal_lt_ofReal_iff (hm F hF) |>.mpr hr
      rwa [ENNReal.ofReal_toReal (hmean F₀ hF₀).2, ENNReal.ofReal_toReal (hmean F hF).2] at hh
    dsimp only
    rw [lintegral_const_mul _ hloss, ENNReal.ofReal_toReal (hmean F₀ hF₀).2]
    calc
      1 = (m F₀)⁻¹ * m F₀ := (ENNReal.inv_mul_cancel (hmean F₀ hF₀).1 (hmean F₀ hF₀).2).symm
      _ < (m F₀)⁻¹ * m F := ENNReal.mul_lt_mul_right
        (by simpa using (hmean F₀ hF₀).2) (by simpa using (hmean F₀ hF₀).1) hbound

#print axioms backtest_fibre
#print axioms no_open_horizontal_image
#print axioms mean_backtest_zero_reports
end RMSpec

namespace RMSpec

/-- Ratio e-statistic with report-dependent numerator and offset. The
truthful report minimizes offset plus expected numerator. -/
noncomputable def ratioScore {X Z : Type*} (loss : Z → X → ℝ≥0∞)
    (offset : Z → ℝ) (x : X) (r : ℝ) (z : Z) : ℝ≥0∞ :=
  if offset z < r then (ENNReal.ofReal (r-offset z))⁻¹ * loss z x else ∞

theorem ratio_backtest {X Z : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (ρ : Measure X → ℝ) (φ : Measure X → Z)
    (loss : Z → X → ℝ≥0∞) (offset : Z → ℝ)
    (hmeas : ∀ z, Measurable (loss z))
    (htruth : ∀ F ∈ laws, offset (φ F) < ρ F ∧
      (∫⁻ x, loss (φ F) x ∂F) = ENNReal.ofReal (ρ F-offset (φ F)))
    (hbound : ∀ F ∈ laws, ∀ z, ENNReal.ofReal (ρ F-offset z) ≤ ∫⁻ x, loss z x ∂F) :
    Backtest laws ρ φ (ratioScore loss offset) := by
  constructor
  · intro F hF r hr
    obtain ⟨hp, ht⟩ := htruth F hF
    have hrp := hp.trans_le hr
    simp only [ratioScore, if_pos hrp]
    rw [lintegral_const_mul _ (hmeas _), ht]
    calc
      _ ≤ (ENNReal.ofReal (r-offset (φ F)))⁻¹ * ENNReal.ofReal (r-offset (φ F)) :=
        by gcongr
      _ = 1 := ENNReal.inv_mul_cancel (by simpa using sub_pos.mpr hrp) ENNReal.ofReal_ne_top
  · intro F₀ hF₀ F hF hr
    have hp := (htruth F₀ hF₀).1
    let d := ENNReal.ofReal (ρ F₀-offset (φ F₀))
    have hd0 : d ≠ 0 := by simpa [d] using sub_pos.mpr hp
    have hdt : d ≠ ∞ := ENNReal.ofReal_ne_top
    have hlt : d < ∫⁻ x, loss (φ F₀) x ∂F :=
      ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (hp.trans hr))).mpr
        (sub_lt_sub_right hr _)).trans_le (hbound F hF _)
    simp only [ratioScore, if_pos hp]
    rw [lintegral_const_mul _ (hmeas _)]
    change 1 < d⁻¹ * _
    rw [← ENNReal.inv_mul_cancel hd0 hdt]
    exact ENNReal.mul_lt_mul_right (by simpa using hdt) (by simpa using hd0) hlt

/-- The strict midpoint inequality at one ES level follows from unequal
unique minimizers of the two expected hinge objectives. -/
theorem strict_midpoint_of_unique_minimizers {Z : Type*}
    (f g : Z → ℝ) (a b c : Z) (hab : a ≠ b)
    (hf : ∀ z, a ≠ z → f a < f z)
    (hg : ∀ z, b ≠ z → g b < g z) :
    (f a + g b)/2 < (f c + g c)/2 := by
  have hnF : f a ≤ f c := by
    by_cases h : a = c
    · exact le_of_eq (congrArg f h)
    · exact (hf c h).le
  have hnG : g b ≤ g c := by
    by_cases h : b = c
    · exact le_of_eq (congrArg g h)
    · exact (hg c h).le
  by_cases h : a = c
  · have hh : b ≠ c := fun he => hab (h.trans he.symm)
    linarith [hg c hh]
  · linarith [hf c h]

end RMSpec

#print axioms RMSpec.ratio_backtest
#print axioms RMSpec.strict_midpoint_of_unique_minimizers
