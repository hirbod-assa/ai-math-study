import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Bounded measurable functions on a probability space, and differentiation of
`s ↦ ∫ G (Z + s A - r s) * B` under the integral sign. -/

open MeasureTheory Filter Set Metric
open scoped Topology

set_option linter.unusedSectionVars false

namespace RmSubmod2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `h` is a.e.-strongly measurable and a.e. bounded. -/
def Bdd (μ : Measure Ω) (h : Ω → ℝ) : Prop :=
  AEStronglyMeasurable h μ ∧ ∃ C, 0 ≤ C ∧ ∀ᵐ ω ∂μ, |h ω| ≤ C

lemma Bdd.integrable {h : Ω → ℝ} (hh : Bdd μ h) : Integrable h μ := by
  obtain ⟨hm, C, -, hC⟩ := hh
  exact Integrable.of_bound hm C (by filter_upwards [hC] with ω h; simpa [Real.norm_eq_abs] using h)

lemma Bdd.const (c : ℝ) : Bdd μ (fun _ => c) :=
  ⟨aestronglyMeasurable_const, |c|, abs_nonneg _, Eventually.of_forall fun _ => le_rfl⟩

lemma Bdd.add {f g : Ω → ℝ} (hf : Bdd μ f) (hg : Bdd μ g) : Bdd μ (fun ω => f ω + g ω) := by
  obtain ⟨hfm, C, hC0, hC⟩ := hf
  obtain ⟨hgm, D, hD0, hD⟩ := hg
  refine ⟨hfm.add hgm, C + D, by positivity, ?_⟩
  filter_upwards [hC, hD] with ω h1 h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma Bdd.neg {f : Ω → ℝ} (hf : Bdd μ f) : Bdd μ (fun ω => -f ω) := by
  obtain ⟨hfm, C, hC0, hC⟩ := hf
  exact ⟨hfm.neg, C, hC0, by filter_upwards [hC] with ω h; rwa [abs_neg]⟩

lemma Bdd.sub {f g : Ω → ℝ} (hf : Bdd μ f) (hg : Bdd μ g) : Bdd μ (fun ω => f ω - g ω) := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

lemma Bdd.mul {f g : Ω → ℝ} (hf : Bdd μ f) (hg : Bdd μ g) : Bdd μ (fun ω => f ω * g ω) := by
  obtain ⟨hfm, C, hC0, hC⟩ := hf
  obtain ⟨hgm, D, hD0, hD⟩ := hg
  refine ⟨hfm.mul hgm, C * D, by positivity, ?_⟩
  filter_upwards [hC, hD] with ω h1 h2
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hC0

lemma bound_on_Icc {G : ℝ → ℝ} (hG : Continuous G) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, |x| ≤ M → |G x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hG.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have := hC x (abs_le.mp hx)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

lemma Bdd.comp {G : ℝ → ℝ} (hG : Continuous G) {f : Ω → ℝ} (hf : Bdd μ f) :
    Bdd μ (fun ω => G (f ω)) := by
  obtain ⟨hfm, C, hC0, hC⟩ := hf
  obtain ⟨D, hD0, hD⟩ := bound_on_Icc hG C
  exact ⟨hG.comp_aestronglyMeasurable hfm, D, hD0, by filter_upwards [hC] with ω h; exact hD _ h⟩

/-- the line `Z + s A` -/
def line (Z A : Ω → ℝ) (s : ℝ) : Ω → ℝ := fun ω => Z ω + s * A ω

lemma Bdd.line {Z A : Ω → ℝ} (hZ : Bdd μ Z) (hA : Bdd μ A) (s : ℝ) : Bdd μ (line Z A s) :=
  hZ.add ((Bdd.const s).mul hA)

lemma line_line (V P Q : Ω → ℝ) (s t : ℝ) :
    line (line V Q t) P s = line (line V P s) Q t := by
  funext ω; simp only [line]; ring

lemma line_zero (Z A : Ω → ℝ) : line Z A 0 = Z := by
  funext ω; simp [line]

/-- Differentiation under the integral sign along a line, with a moving shift `r`. -/
theorem hasDerivAt_integral_line {G G' : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (G' x) x)
    (hG' : Continuous G') {r r' : ℝ → ℝ} (hr : ∀ s, HasDerivAt r (r' s) s) {K : ℝ}
    (hK : ∀ s, |r' s| ≤ K) {Z A B : Ω → ℝ} (hZ : Bdd μ Z) (hA : Bdd μ A) (hB : Bdd μ B)
    (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ ω, G (line Z A s ω - r s) * B ω ∂μ)
      (∫ ω, G' (line Z A s₀ ω - r s₀) * (A ω - r' s₀) * B ω ∂μ) s₀ := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
  have hrc : Continuous r := continuous_iff_continuousAt.2 fun x => (hr x).continuousAt
  have hBddF : ∀ s, Bdd μ (fun ω => G (line Z A s ω - r s) * B ω) := fun s =>
    (Bdd.comp hGc ((hZ.line hA s).sub (Bdd.const (r s)))).mul hB
  have hBddF' : ∀ s, Bdd μ (fun ω => G' (line Z A s ω - r s) * (A ω - r' s) * B ω) := fun s =>
    ((Bdd.comp hG' ((hZ.line hA s).sub (Bdd.const (r s)))).mul (hA.sub (Bdd.const _))).mul hB
  obtain ⟨-, cZ, hcZ0, hcZ⟩ := hZ
  obtain ⟨-, cA, hcA0, hcA⟩ := hA
  obtain ⟨-, cB, hcB0, hcB⟩ := hB
  obtain ⟨Rr, hRr⟩ := (isCompact_closedBall s₀ 1).exists_bound_of_continuousOn hrc.continuousOn
  set M := cZ + (|s₀| + 1) * cA + |Rr| with hM
  obtain ⟨CG, hCG0, hCG⟩ := bound_on_Icc hG' M
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => CG * (cA + K) * cB)
    (F := fun s ω => G (line Z A s ω - r s) * B ω)
    (F' := fun s ω => G' (line Z A s ω - r s) * (A ω - r' s) * B ω)
    (ball_mem_nhds s₀ one_pos) (Eventually.of_forall fun s => (hBddF s).1)
    (hBddF s₀).integrable (hBddF' s₀).1 ?_ (integrable_const _) ?_).2
  · filter_upwards [hcZ, hcA, hcB] with ω h1 h2 h3
    intro s hs
    have hs' : |s| ≤ |s₀| + 1 := by
      have : dist s s₀ < 1 := hs
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub s s₀
      linarith
    have hrs : |r s| ≤ |Rr| := by
      have := hRr s (ball_subset_closedBall hs)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    have harg : |line Z A s ω - r s| ≤ M := by
      simp only [line]
      calc |Z ω + s * A ω - r s| ≤ |Z ω| + |s| * |A ω| + |r s| := by
            have := abs_sub (Z ω + s * A ω) (r s)
            have := abs_add_le (Z ω) (s * A ω)
            rw [abs_mul] at this
            linarith
        _ ≤ M := by
            rw [hM]
            have : |s| * |A ω| ≤ (|s₀| + 1) * cA :=
              mul_le_mul hs' h2 (abs_nonneg _) (by positivity)
            linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h4 : |A ω - r' s| ≤ cA + K := (abs_sub _ _).trans (add_le_add h2 (hK s))
    exact mul_le_mul (mul_le_mul (hCG _ harg) h4 (abs_nonneg _) hCG0) h3 (abs_nonneg _)
      (by positivity)
  · refine Eventually.of_forall fun ω s _ => ?_
    have h1 : HasDerivAt (fun s => line Z A s ω - r s) (A ω - r' s) s := by
      have h0 : HasDerivAt (fun s => Z ω + s * A ω) (A ω) s := by
        simpa using ((hasDerivAt_id s).mul_const (A ω)).const_add (Z ω)
      exact h0.sub (hr s)
    exact ((hG _).comp s h1).mul_const (B ω)

end RmSubmod2

#print axioms RmSubmod2.hasDerivAt_integral_line
