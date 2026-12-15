import RS2Bdd
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The functionals `ρ`, `S`, `f = ρ + ε κ(S)` on bounded functions, their derivative `D`
along a line and the mixed second derivative `M`. -/

open MeasureTheory Filter Set
open scoped Topology

set_option linter.unusedSectionVars false

namespace RmSubmod2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable (μ) in
/-- `ρ(g) = log E e^g` -/
noncomputable def rhoF (g : Ω → ℝ) : ℝ := Real.log (∫ ω, Real.exp (g ω) ∂μ)

variable (μ) in
/-- `E[G(g - ρ(g)) B]` -/
noncomputable def EG (G : ℝ → ℝ) (g B : Ω → ℝ) : ℝ := ∫ ω, G (g ω - rhoF μ g) * B ω ∂μ

variable (μ) in
/-- `S(g) = E σ(g - ρ(g))` -/
noncomputable def scoreF (σ : ℝ → ℝ) (g : Ω → ℝ) : ℝ := ∫ ω, σ (g ω - rhoF μ g) ∂μ

variable (μ) in
/-- `f(g) = ρ(g) + ε κ(S(g))` -/
noncomputable def fF (σ κ : ℝ → ℝ) (ε : ℝ) (g : Ω → ℝ) : ℝ :=
  rhoF μ g + ε * κ (scoreF μ σ g)

variable (μ) in
/-- first derivative of `f` at `g` in direction `B` -/
noncomputable def Dd (σ σ1 κ κ1 : ℝ → ℝ) (ε : ℝ) (g B : Ω → ℝ) : ℝ :=
  EG μ Real.exp g B + ε * κ1 (scoreF μ σ g) *
    (EG μ σ1 g B - EG μ σ1 g (fun _ => 1) * EG μ Real.exp g B)

variable (μ) in
/-- mixed second derivative of `f` at `g` in directions `A`, `B` -/
noncomputable def Mm (σ σ1 σ2 κ κ1 κ2 : ℝ → ℝ) (ε : ℝ) (g A B : Ω → ℝ) : ℝ :=
  EG μ Real.exp g (fun ω => (A ω - EG μ Real.exp g A) * B ω) +
    ε * (κ2 (scoreF μ σ g) * EG μ σ1 g (fun ω => (A ω - EG μ Real.exp g A) * 1) *
        (EG μ σ1 g B - EG μ σ1 g (fun _ => 1) * EG μ Real.exp g B) +
      κ1 (scoreF μ σ g) * (EG μ σ2 g (fun ω => (A ω - EG μ Real.exp g A) * B ω) -
        (EG μ σ2 g (fun ω => (A ω - EG μ Real.exp g A) * 1) * EG μ Real.exp g B +
          EG μ σ1 g (fun _ => 1) * EG μ Real.exp g (fun ω => (A ω - EG μ Real.exp g A) * B ω))))

/-! Elementary facts at a point. -/

lemma integral_exp_pos' {g : Ω → ℝ} (hg : Bdd μ g) : 0 < ∫ ω, Real.exp (g ω) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => (Real.exp_pos _).le)
    (Bdd.comp Real.continuous_exp hg).integrable]
  have : Function.support (fun ω => Real.exp (g ω)) = univ := by
    ext ω; simp [(Real.exp_pos _).ne']
  rw [this, measure_univ]; exact one_pos

lemma EG_exp_eq {g : Ω → ℝ} (hg : Bdd μ g) (B : Ω → ℝ) :
    EG μ Real.exp g B = (∫ ω, Real.exp (g ω) * B ω ∂μ) / ∫ ω, Real.exp (g ω) ∂μ := by
  unfold EG rhoF
  rw [← integral_div]
  congr 1; funext ω
  rw [Real.exp_sub, Real.exp_log (integral_exp_pos' hg)]; ring

lemma EG_exp_one {g : Ω → ℝ} (hg : Bdd μ g) : EG μ Real.exp g (fun _ => 1) = 1 := by
  rw [EG_exp_eq hg]; simp only [mul_one]
  exact div_self (integral_exp_pos' hg).ne'

lemma Bdd.EGint {G : ℝ → ℝ} (hG : Continuous G) {g B : Ω → ℝ} (hg : Bdd μ g) (hB : Bdd μ B) :
    Bdd μ (fun ω => G (g ω - rhoF μ g) * B ω) :=
  (Bdd.comp hG (hg.sub (Bdd.const _))).mul hB

lemma EG_congr (G : ℝ → ℝ) (g : Ω → ℝ) {B₁ B₂ : Ω → ℝ} (h : ∀ ω, B₁ ω = B₂ ω) :
    EG μ G g B₁ = EG μ G g B₂ := by
  unfold EG; congr 1; funext ω; rw [h]

lemma EG_congr_ae (G : ℝ → ℝ) (g : Ω → ℝ) {B₁ B₂ : Ω → ℝ} (h : B₁ =ᵐ[μ] B₂) :
    EG μ G g B₁ = EG μ G g B₂ := by
  unfold EG; refine integral_congr_ae ?_
  filter_upwards [h] with ω hω; rw [hω]

/-- linearity of `B ↦ EG G g B` -/
lemma EG_lin {G : ℝ → ℝ} (hG : Continuous G) {g B₁ B₂ : Ω → ℝ} (hg : Bdd μ g)
    (h₁ : Bdd μ B₁) (h₂ : Bdd μ B₂) (c : ℝ) :
    EG μ G g (fun ω => B₁ ω - c * B₂ ω) = EG μ G g B₁ - c * EG μ G g B₂ := by
  unfold EG
  rw [← integral_const_mul, ← integral_sub (Bdd.EGint hG hg h₁).integrable
    ((Bdd.const c).mul (Bdd.EGint hG hg h₂)).integrable]
  congr 1; funext ω; ring

lemma abs_EG_le {G : ℝ → ℝ} (hG : Continuous G) {g B : Ω → ℝ} (hg : Bdd μ g) (hB : Bdd μ B)
    {h : Ω → ℝ} (hh : Bdd μ h)
    (hle : ∀ᵐ ω ∂μ, |G (g ω - rhoF μ g) * B ω| ≤ h ω) : |EG μ G g B| ≤ ∫ ω, h ω ∂μ := by
  unfold EG
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hh.integrable (by simpa [Real.norm_eq_abs] using hle)

lemma abs_EG_exp_le {g A : Ω → ℝ} (hg : Bdd μ g) {c : ℝ} (hA : Bdd μ A)
    (hc : ∀ᵐ ω ∂μ, |A ω| ≤ c) : |EG μ Real.exp g A| ≤ c := by
  have h := abs_EG_le Real.continuous_exp hg hA
    ((Bdd.const c).mul (Bdd.EGint Real.continuous_exp hg (Bdd.const 1)))
    (h := fun ω => c * (Real.exp (g ω - rhoF μ g) * 1)) ?_
  · rw [integral_const_mul] at h
    have h1 : ∫ ω, Real.exp (g ω - rhoF μ g) * 1 ∂μ = 1 := EG_exp_one hg
    rwa [h1, mul_one] at h
  · filter_upwards [hc] with ω hω
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right hω (Real.exp_pos _).le

/-! Derivatives along a line. -/

section deriv

variable {Z A B : Ω → ℝ}

lemma hasDerivAt_intExp (hZ : Bdd μ Z) (hA : Bdd μ A) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ ω, Real.exp (line Z A s ω) ∂μ)
      (∫ ω, Real.exp (line Z A s₀ ω) * A ω ∂μ) s₀ := by
  have := hasDerivAt_integral_line (G := Real.exp) (G' := Real.exp) Real.hasDerivAt_exp
    Real.continuous_exp (r := fun _ => 0) (r' := fun _ => 0)
    (fun s => hasDerivAt_const s 0) (K := 0) (fun s => by simp) hZ hA (Bdd.const 1) s₀
  simpa only [sub_zero, mul_one] using this

lemma hasDerivAt_rhoF (hZ : Bdd μ Z) (hA : Bdd μ A) (s₀ : ℝ) :
    HasDerivAt (fun s => rhoF μ (line Z A s)) (EG μ Real.exp (line Z A s₀) A) s₀ := by
  have hpos := integral_exp_pos' (hZ.line hA s₀)
  refine ((hasDerivAt_intExp hZ hA s₀).log hpos.ne').congr_deriv ?_
  rw [EG_exp_eq (hZ.line hA s₀)]

lemma abs_EG_exp_line_le (hZ : Bdd μ Z) (hA : Bdd μ A) :
    ∃ K, ∀ s, |EG μ Real.exp (line Z A s) A| ≤ K := by
  rcases hA with ⟨hAm, c, hc0, hc⟩
  exact ⟨c, fun s => abs_EG_exp_le (hZ.line ⟨hAm, c, hc0, hc⟩ s) ⟨hAm, c, hc0, hc⟩ hc⟩

/-- derivative of `s ↦ E[G(Z + sA - ρ(Z + sA)) B]` -/
theorem hasDerivAt_EG {G G' : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : Continuous G')
    (hZ : Bdd μ Z) (hA : Bdd μ A) (hB : Bdd μ B) (s₀ : ℝ) :
    HasDerivAt (fun s => EG μ G (line Z A s) B)
      (EG μ G' (line Z A s₀) (fun ω => (A ω - EG μ Real.exp (line Z A s₀) A) * B ω)) s₀ := by
  obtain ⟨K, hK⟩ := abs_EG_exp_line_le hZ hA
  have := hasDerivAt_integral_line hG hG' (r := fun s => rhoF μ (line Z A s))
    (r' := fun s => EG μ Real.exp (line Z A s) A) (hasDerivAt_rhoF hZ hA) hK hZ hA hB s₀
  refine this.congr_deriv ?_
  unfold EG; congr 1; funext ω; ring

lemma scoreF_eq (σ : ℝ → ℝ) (g : Ω → ℝ) : scoreF μ σ g = EG μ σ g (fun _ => 1) := by
  unfold scoreF EG; simp only [mul_one]

variable {σ σ1 σ2 κ κ1 κ2 : ℝ → ℝ} (ε : ℝ)

theorem hasDerivAt_fF (hσ : ∀ y, HasDerivAt σ (σ1 y) y) (hσ1 : ∀ y, HasDerivAt σ1 (σ2 y) y)
    (hκ : ∀ s, HasDerivAt κ (κ1 s) s) (hZ : Bdd μ Z) (hB : Bdd μ B) (t₀ : ℝ) :
    HasDerivAt (fun t => fF μ σ κ ε (line Z B t)) (Dd μ σ σ1 κ κ1 ε (line Z B t₀) B) t₀ := by
  have hσ1c : Continuous σ1 := continuous_iff_continuousAt.2 fun x => (hσ1 x).continuousAt
  have hS := hasDerivAt_EG (B := fun _ => 1) hσ hσ1c hZ hB (Bdd.const 1) t₀
  simp only [← scoreF_eq] at hS
  have hk : HasDerivAt (fun t => κ (scoreF μ σ (line Z B t)))
      (κ1 (scoreF μ σ (line Z B t₀)) *
        EG μ σ1 (line Z B t₀) (fun ω => (B ω - EG μ Real.exp (line Z B t₀) B) * 1)) t₀ :=
    (hκ _).comp t₀ hS
  refine ((hasDerivAt_rhoF hZ hB t₀).add (hk.const_mul ε)).congr_deriv ?_
  have hg := hZ.line hB t₀
  have hlin : EG μ σ1 (line Z B t₀) (fun ω => (B ω - EG μ Real.exp (line Z B t₀) B) * 1) =
      EG μ σ1 (line Z B t₀) B -
        EG μ Real.exp (line Z B t₀) B * EG μ σ1 (line Z B t₀) (fun _ => 1) := by
    rw [← EG_lin hσ1c hg hB (Bdd.const 1)]
    exact EG_congr _ _ fun ω => by ring
  rw [hlin]; unfold Dd; ring

theorem hasDerivAt_Dd (hσ : ∀ y, HasDerivAt σ (σ1 y) y) (hσ1 : ∀ y, HasDerivAt σ1 (σ2 y) y)
    (hσ2 : Continuous σ2) (hκ1 : ∀ s, HasDerivAt κ1 (κ2 s) s)
    (hZ : Bdd μ Z) (hA : Bdd μ A) (hB : Bdd μ B) (s₀ : ℝ) :
    HasDerivAt (fun s => Dd μ σ σ1 κ κ1 ε (line Z A s) B)
      (Mm μ σ σ1 σ2 κ κ1 κ2 ε (line Z A s₀) A B) s₀ := by
  have hσ1c : Continuous σ1 := continuous_iff_continuousAt.2 fun x => (hσ1 x).continuousAt
  have hE := hasDerivAt_EG Real.hasDerivAt_exp Real.continuous_exp hZ hA hB s₀
  have hS := hasDerivAt_EG (B := fun _ => 1) hσ hσ1c hZ hA (Bdd.const 1) s₀
  simp only [← scoreF_eq] at hS
  have hk : HasDerivAt (fun s => κ1 (scoreF μ σ (line Z A s)))
      (κ2 (scoreF μ σ (line Z A s₀)) *
        EG μ σ1 (line Z A s₀) (fun ω => (A ω - EG μ Real.exp (line Z A s₀) A) * 1)) s₀ :=
    (hκ1 _).comp s₀ hS
  have hσB := hasDerivAt_EG hσ1 hσ2 hZ hA hB s₀
  have hμ := hasDerivAt_EG (B := fun _ => 1) hσ1 hσ2 hZ hA (Bdd.const 1) s₀
  refine (hE.add ((hk.const_mul ε).mul (hσB.sub (hμ.mul hE)))).congr_deriv ?_
  unfold Mm; simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; ring

end deriv

end RmSubmod2

#print axioms RmSubmod2.hasDerivAt_fF
#print axioms RmSubmod2.hasDerivAt_Dd
