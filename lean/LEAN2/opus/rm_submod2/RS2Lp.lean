import RS2Sign
import RS2Converse
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.Convex.Deriv

/-! Lemma rmP:submod:prop on `L^∞`: under the derivative bounds, `f = ρ + ε κ(S)` is monotone,
convex and submodular on `Lp ℝ ∞ μ`. The proof works directly on `L^∞` along lines
(one-dimensional derivatives under the integral sign), not through finite partitions. -/

open MeasureTheory Filter Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace RmSubmod2

/-- Hypotheses of Lemma rmP:submod:prop (with `E = e^R`). -/
structure Hyp (σ σ1 σ2 κ κ1 κ2 : ℝ → ℝ) (ε s₁ s₂ k₁ k₂ E : ℝ) : Prop where
  hσ : ∀ y, HasDerivAt σ (σ1 y) y
  hσ1 : ∀ y, HasDerivAt σ1 (σ2 y) y
  hσ2c : Continuous σ2
  hκ : ∀ s, HasDerivAt κ (κ1 s) s
  hκ1 : ∀ s, HasDerivAt κ1 (κ2 s) s
  hs1E : ∀ y, |σ1 y| ≤ s₁ * E * Real.exp y
  hs1 : ∀ y, |σ1 y| ≤ s₁
  hs2E : ∀ y, |σ2 y| ≤ s₂ * E * Real.exp y
  hs2 : ∀ y, |σ2 y| ≤ s₂
  hk1 : ∀ s, |κ1 s| ≤ k₁
  hk2 : ∀ s, |κ2 s| ≤ k₂
  hE : 0 ≤ E
  hε : 0 ≤ ε
  hC1 : ε * (k₁ * s₁ * (E + 1)) ≤ 1
  hC2 : ε * (k₂ * s₁ ^ 2 * (E + 1) ^ 2 + k₁ * (2 * s₂ * E + s₁ + s₂)) ≤ 1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma bdd_Lp (X : Lp ℝ ∞ μ) : Bdd μ (⇑X) := by
  have hfin : eLpNormEssSup X μ ≠ ∞ := by
    have := (Lp.memLp X).eLpNorm_lt_top
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable X)] at this
    exact lt_top_iff_ne_top.mp this
  refine ⟨Lp.aestronglyMeasurable X, (eLpNormEssSup X μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑X) (μ := μ)] with ω h
  rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal hfin, ofReal_norm]
  exact h

lemma rhoF_congr_ae {g₁ g₂ : Ω → ℝ} (h : g₁ =ᵐ[μ] g₂) : rhoF μ g₁ = rhoF μ g₂ := by
  unfold rhoF; congr 1
  exact integral_congr_ae (by filter_upwards [h] with ω hω; rw [hω])

lemma fF_congr_ae (σ κ : ℝ → ℝ) (ε : ℝ) {g₁ g₂ : Ω → ℝ} (h : g₁ =ᵐ[μ] g₂) :
    fF μ σ κ ε g₁ = fF μ σ κ ε g₂ := by
  unfold fF scoreF
  rw [rhoF_congr_ae h]
  congr 3
  exact integral_congr_ae (by filter_upwards [h] with ω hω; rw [hω])

lemma monotone_of_hasDerivAt {φ φ' : ℝ → ℝ} (h : ∀ t, HasDerivAt φ (φ' t) t)
    (h0 : ∀ t, 0 ≤ φ' t) : Monotone φ :=
  monotone_of_deriv_nonneg (fun t => (h t).differentiableAt) fun t => by
    rw [(h t).deriv]; exact h0 t

lemma antitone_of_hasDerivAt {φ φ' : ℝ → ℝ} (h : ∀ t, HasDerivAt φ (φ' t) t)
    (h0 : ∀ t, φ' t ≤ 0) : Antitone φ :=
  antitone_of_deriv_nonpos (fun t => (h t).differentiableAt) fun t => by
    rw [(h t).deriv]; exact h0 t

variable {σ σ1 σ2 κ κ1 κ2 : ℝ → ℝ} {ε s₁ s₂ k₁ k₂ E : ℝ}

lemma Hyp.hσ1c (H : Hyp σ σ1 σ2 κ κ1 κ2 ε s₁ s₂ k₁ k₂ E) : Continuous σ1 :=
  continuous_iff_continuousAt.2 fun x => (H.hσ1 x).continuousAt

theorem Hyp.monotone (H : Hyp σ σ1 σ2 κ κ1 κ2 ε s₁ s₂ k₁ k₂ E) :
    Monotone (fun X : Lp ℝ ∞ μ => fF μ σ κ ε ⇑X) := by
  intro X Y hXY
  have hle : ∀ᵐ ω ∂μ, X ω ≤ Y ω := (Lp.coeFn_le X Y).mpr hXY
  have hB : Bdd μ (fun ω => Y ω - X ω) := (bdd_Lp Y).sub (bdd_Lp X)
  have hm := monotone_of_hasDerivAt
    (fun t => hasDerivAt_fF ε H.hσ H.hσ1 H.hκ (bdd_Lp X) hB t)
    (fun t => Dd_nonneg H.hσ1c H.hs1E H.hs1 H.hk1 H.hε H.hC1 ((bdd_Lp X).line hB t) hB
      (by filter_upwards [hle] with ω h; linarith))
  have h01 := hm (zero_le_one : (0 : ℝ) ≤ 1)
  simp only [line_zero] at h01
  have e : line (⇑X) (fun ω => Y ω - X ω) 1 = ⇑Y := by funext ω; simp [line]
  rwa [e] at h01

theorem Hyp.convexOn (H : Hyp σ σ1 σ2 κ κ1 κ2 ε s₁ s₂ k₁ k₂ E) :
    ConvexOn ℝ univ (fun X : Lp ℝ ∞ μ => fF μ σ κ ε ⇑X) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab => ?_⟩
  have hX := bdd_Lp X
  have hB : Bdd μ (fun ω => Y ω - X ω) := (bdd_Lp Y).sub hX
  set φ := fun t => fF μ σ κ ε (line (⇑X) (fun ω => Y ω - X ω) t) with hφ
  have hd := fun t => hasDerivAt_fF ε H.hσ H.hσ1 H.hκ hX hB t
  have hderiv : deriv φ = fun t => Dd μ σ σ1 κ κ1 ε (line (⇑X) (fun ω => Y ω - X ω) t)
      (fun ω => Y ω - X ω) := funext fun t => (hd t).deriv
  have hconv : ConvexOn ℝ univ φ := by
    refine Monotone.convexOn_univ_of_deriv (fun t => (hd t).differentiableAt) ?_
    rw [hderiv]
    exact monotone_of_hasDerivAt
      (fun s => hasDerivAt_Dd ε H.hσ H.hσ1 H.hσ2c H.hκ1 hX hB hB s)
      (fun s => Mm_diag_nonneg H.hσ1c H.hσ2c H.hs1E H.hs1 H.hs2E H.hs2 H.hk1 H.hk2 H.hE H.hε
        H.hC2 (hX.line hB s) hB)
  have h := hconv.2 (mem_univ 0) (mem_univ 1) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  have e0 : φ 0 = fF μ σ κ ε ⇑X := by simp only [hφ, line_zero]
  have e1 : φ 1 = fF μ σ κ ε ⇑Y := by
    simp only [hφ]; congr 1; funext ω; simp [line]
  have eb : φ b = fF μ σ κ ε ⇑(a • X + b • Y) := by
    simp only [hφ]
    refine fF_congr_ae σ κ ε ?_
    filter_upwards [Lp.coeFn_add (a • X) (b • Y), Lp.coeFn_smul a X, Lp.coeFn_smul b Y]
      with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [line]
    have : a = 1 - b := by linarith
    rw [this]; ring
  rw [e0, e1, eb] at h
  simpa [smul_eq_mul] using h

lemma Bdd.congr_fun {f g : Ω → ℝ} (hf : Bdd μ f) (h : ∀ ω, f ω = g ω) : Bdd μ g := by
  have : f = g := funext h
  rwa [← this]

lemma vpq (x y : ℝ) :
    (x + y - |x - y|) / 2 + 1 * (y - (x + y - |x - y|) / 2) +
        1 * (x - (x + y - |x - y|) / 2) = max x y ∧
      (x + y - |x - y|) / 2 = min x y ∧ 0 ≤ x - (x + y - |x - y|) / 2 ∧
      0 ≤ y - (x + y - |x - y|) / 2 ∧
      (x - (x + y - |x - y|) / 2) * (y - (x + y - |x - y|) / 2) = 0 := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith : x - y ≤ 0), max_eq_right h, min_eq_left h]
    exact ⟨by ring, by ring, by linarith, by linarith, by ring⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y), max_eq_left h, min_eq_right h]
    exact ⟨by ring, by ring, by linarith, by linarith, by ring⟩

theorem Hyp.submodular (H : Hyp σ σ1 σ2 κ κ1 κ2 ε s₁ s₂ k₁ k₂ E) :
    RmSubmod.Submodular (fun X : Lp ℝ ∞ μ => fF μ σ κ ε ⇑X) := by
  intro X Y
  simp only
  have hX := bdd_Lp X
  have hY := bdd_Lp Y
  set V : Ω → ℝ := fun ω => (X ω + Y ω - |X ω - Y ω|) / 2 with hV
  set P : Ω → ℝ := fun ω => X ω - V ω with hP
  set Q : Ω → ℝ := fun ω => Y ω - V ω with hQ
  have hVb : Bdd μ V :=
    Bdd.congr_fun (((hX.add hY).sub (Bdd.comp continuous_abs (hX.sub hY))).mul
      (Bdd.const (1 / 2))) fun ω => by simp only [hV]; ring
  have hPb : Bdd μ P := hX.sub hVb
  have hQb : Bdd μ Q := hY.sub hVb
  have hP0 : ∀ᵐ ω ∂μ, 0 ≤ P ω := Eventually.of_forall fun ω => (vpq (X ω) (Y ω)).2.2.1
  have hQ0 : ∀ᵐ ω ∂μ, 0 ≤ Q ω := Eventually.of_forall fun ω => (vpq (X ω) (Y ω)).2.2.2.1
  have hPQ : ∀ᵐ ω ∂μ, P ω * Q ω = 0 :=
    Eventually.of_forall fun ω => (vpq (X ω) (Y ω)).2.2.2.2
  set Φ : ℝ → ℝ → ℝ := fun s t => fF μ σ κ ε (line (line V Q t) P s) with hΦ
  have hanti : ∀ t, Dd μ σ σ1 κ κ1 ε (line (line V Q t) P 1) Q ≤
      Dd μ σ σ1 κ κ1 ε (line (line V Q t) P 0) Q := fun t =>
    antitone_of_hasDerivAt (fun s => hasDerivAt_Dd ε H.hσ H.hσ1 H.hσ2c H.hκ1
        (hVb.line hQb t) hPb hQb s)
      (fun s => Mm_disjoint_nonpos H.hσ1c H.hσ2c H.hs1E H.hs1 H.hs2E H.hs2 H.hk1 H.hk2 H.hE
        H.hε H.hC2 ((hVb.line hQb t).line hPb s) hPb hQb hP0 hQ0 hPQ) zero_le_one
  have hDt : ∀ s t, HasDerivAt (fun t => Φ s t) (Dd μ σ σ1 κ κ1 ε (line (line V Q t) P s) Q) t := by
    intro s t
    have h := hasDerivAt_fF ε H.hσ H.hσ1 H.hκ (hVb.line hPb s) hQb t
    have e1 : (fun t => fF μ σ κ ε (line (line V P s) Q t)) = fun t => Φ s t :=
      funext fun t => by simp only [hΦ]; rw [line_line V P Q s t]
    have e2 : Dd μ σ σ1 κ κ1 ε (line (line V P s) Q t) Q =
        Dd μ σ σ1 κ κ1 ε (line (line V Q t) P s) Q := by rw [line_line V P Q s t]
    rw [e1, e2] at h; exact h
  have hh := antitone_of_hasDerivAt (fun t => (hDt 1 t).sub (hDt 0 t))
    (fun t => sub_nonpos.mpr (hanti t)) (zero_le_one : (0 : ℝ) ≤ 1)
  have E11 : Φ 1 1 = fF μ σ κ ε ⇑(X ⊔ Y) := by
    refine fF_congr_ae σ κ ε ?_
    filter_upwards [Lp.coeFn_sup X Y] with ω h
    rw [h, Pi.sup_apply]
    simp only [line, hP, hQ, hV]
    rw [(vpq (X ω) (Y ω)).1]
  have E00 : Φ 0 0 = fF μ σ κ ε ⇑(X ⊓ Y) := by
    refine fF_congr_ae σ κ ε ?_
    filter_upwards [Lp.coeFn_inf X Y] with ω h
    rw [h, Pi.inf_apply]
    simp only [line, hV, zero_mul, add_zero]
    rw [(vpq (X ω) (Y ω)).2.1]
  have E10 : Φ 1 0 = fF μ σ κ ε ⇑X := by
    simp only [hΦ]; congr 1; funext ω; simp only [line, hP]; ring
  have E01 : Φ 0 1 = fF μ σ κ ε ⇑Y := by
    simp only [hΦ]; congr 1; funext ω; simp only [line, hQ]; ring
  rw [← E11, ← E00, ← E10, ← E01]
  simp only [Pi.sub_apply] at hh
  linarith

end RmSubmod2

#print axioms RmSubmod2.Hyp.monotone
#print axioms RmSubmod2.Hyp.convexOn
#print axioms RmSubmod2.Hyp.submodular
