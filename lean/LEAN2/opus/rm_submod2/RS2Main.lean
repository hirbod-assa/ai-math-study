import RS2Phi

/-! `rm:submod:thm`, bundled: for `f₁ = ρ + 10⁻⁵ κ₁(S)`, `f₂ = ρ + 10⁻⁵ κ₂(S)` (definitions of
`RS2Example`, i.e. `RmSubmodEx.fk`), on `L^∞ = Lp ℝ ∞ μ` over an atomless probability space:
`f₁, f₂` are law-invariant, cash-additive, monotone, convex, submodular; neither dominates the
other; `max(f₁, f₂)` is submodular (and also a law-invariant, convex risk measure);
and the converse necessary condition holds for any two risk measures. -/

open MeasureTheory Set
open scoped ENNReal

namespace RmSubmod2

open RmSubmodEx

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma fk_eq (κ : ℝ → ℝ) :
    fk (μ := μ) κ = fun X : Lp ℝ ∞ μ => fF μ sigma κ (1 / 100000) ⇑X := rfl

/-- Lemma rmP:submod:prop for the concrete example: monotone, convex, submodular. -/
theorem fk_props {κ κ1 κ2 : ℝ → ℝ}
    (H : Hyp sigma sigma1 sigma2 κ κ1 κ2 (1 / 100000) (2 * aφ) 24 (5 * aφ) 150
      (Real.exp (3 / 2))) :
    Monotone (fk (μ := μ) κ) ∧ ConvexOn ℝ univ (fk (μ := μ) κ) ∧
      RmSubmod.Submodular (fk (μ := μ) κ) := by
  rw [fk_eq]
  exact ⟨H.monotone, H.convexOn, H.submodular⟩

theorem rm_submod_full (hat : RmSubmodEx.Atomless μ) :
    -- f₁
    (LawInvariant (fk (μ := μ) kappa1) ∧ CashAdditive (fk (μ := μ) kappa1) ∧
      Monotone (fk (μ := μ) kappa1) ∧ ConvexOn ℝ univ (fk (μ := μ) kappa1) ∧
      RmSubmod.Submodular (fk (μ := μ) kappa1)) ∧
    -- f₂
    (LawInvariant (fk (μ := μ) kappa2) ∧ CashAdditive (fk (μ := μ) kappa2) ∧
      Monotone (fk (μ := μ) kappa2) ∧ ConvexOn ℝ univ (fk (μ := μ) kappa2) ∧
      RmSubmod.Submodular (fk (μ := μ) kappa2)) ∧
    -- neither dominates
    ¬ Dominates (fk (μ := μ) kappa1) (fk kappa2) ∧ ¬ Dominates (fk (μ := μ) kappa2) (fk kappa1) ∧
    -- the maximum
    (RmSubmod.Submodular (fun X : Lp ℝ ∞ μ => max (fk kappa1 X) (fk kappa2 X)) ∧
      Monotone (fun X : Lp ℝ ∞ μ => max (fk kappa1 X) (fk kappa2 X)) ∧
      ConvexOn ℝ univ (fun X : Lp ℝ ∞ μ => max (fk kappa1 X) (fk kappa2 X)) ∧
      CashAdditive (fun X : Lp ℝ ∞ μ => max (fk kappa1 X) (fk kappa2 X)) ∧
      LawInvariant (fun X : Lp ℝ ∞ μ => max (fk kappa1 X) (fk kappa2 X))) ∧
    -- the converse (for any two risk measures)
    (∀ {f₁ f₂ : Lp ℝ ∞ μ → ℝ}, RmSubmod.IsRiskMeasure f₁ → RmSubmod.IsRiskMeasure f₂ →
      RmSubmod.Submodular (fun X => max (f₁ X) (f₂ X)) → ∀ {Z : Lp ℝ ∞ μ}, f₁ Z = f₂ Z →
      ∀ {q₁ q₂ : Lp ℝ 1 μ}, RmSubmod.HasGateauxGradient f₁ Z q₁ →
        RmSubmod.HasGateauxGradient f₂ Z q₂ → q₁ = q₂) := by
  obtain ⟨hL1, hL2, hC1, hC2, hnd1, hnd2, hmax⟩ := rm_submod_example_structural (μ := μ) hat
  obtain ⟨m1, c1, s1⟩ := fk_props (μ := μ) hyp1
  obtain ⟨m2, c2, s2⟩ := fk_props (μ := μ) hyp2
  obtain ⟨m12, c12, s12⟩ := fk_props (μ := μ) hyp12
  have hg : (fun X : Lp ℝ ∞ μ => max (fk kappa1 X) (fk kappa2 X)) =
      fk (fun s => kappa1 s + kappa2 s) := funext hmax
  rw [hg]
  exact ⟨⟨hL1, hC1, m1, c1, s1⟩, ⟨hL2, hC2, m2, c2, s2⟩, hnd1, hnd2,
    ⟨s12, m12, c12, fk_cashAdditive _, fk_lawInvariant _⟩,
    fun h₁ h₂ hM _ hZ _ _ hq₁ hq₂ => RmSubmod.rm_submod_converse hat h₁ h₂ hM hZ hq₁ hq₂⟩

end RmSubmod2

#print axioms RmSubmod2.rm_submod_full
#print axioms RmSubmod2.fk_props
#print axioms RmSubmod2.Hyp.monotone
#print axioms RmSubmod2.Hyp.convexOn
#print axioms RmSubmod2.Hyp.submodular
