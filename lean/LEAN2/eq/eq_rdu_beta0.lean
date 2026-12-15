/-
eq:rdu:beta0 (Example "β > 0 is needed").

Claim: w piecewise linear through (0,0),(1/4,1/4),(1/2,3/10),(3/4,1/2),(1,1) (cavex, wb = id, β = 0,
γ = 1/4), n = 4, ξ = (1/2,1/4,1/8,1/8): the formula of the criterion gives t_γ = 1/3, p*_γ = 3/8 and w
is not linear on [0,3/8], yet the constant allocation is an equilibrium at P.

Setting as in eq_rdu_w3.lean (X ≡ 1, choice set {0 ≤ Z ≤ 1}, equilibrium at the price Q = P).
Lean (EqBase; arbitrary probability space):
* `w_weight`, `w_cavex` (p0 = 1/2), `env` (the concave envelope is the identity), `beta_zero`
  (β = 0, least element of `betaSet id`), `gamma_quarter` (γ = 1/4, greatest element of `gammaSet`);
* `criterion_formula` : t_γ = (1/2 - 1/4)/(1 - 1/4) = 1/3, p*_γ = max(1/4,1/8,1/8)/(1 - 1/3) = 3/8, and
  w is not linear on [0,3/8];
* `constant_equilibrium` : the constant allocation Y_i ≡ b_i is an equilibrium at the price P, for ANY
  endowments ξ_i with means (1/2,1/4,1/8,1/8) (in particular the constants of the claim).
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqRduBeta0

noncomputable def w (s : ℝ) : ℝ :=
  if s ≤ 1/4 then s else if s ≤ 1/2 then 1/4 + 1/5 * (s - 1/4)
  else if s ≤ 3/4 then 3/10 + 4/5 * (s - 1/2) else 1/2 + 2 * (s - 3/4)

lemma w_weight : IsWeight w where
  mono := by
    intro a _ b _ hab
    unfold w
    split_ifs <;> linarith
  zero := by norm_num [w]
  one := by norm_num [w]

lemma w_le_id {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : w s ≤ s := by
  unfold w; split_ifs <;> linarith

lemma w_cavex : IsCavex w := by
  refine ⟨?_, 1/2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hc : Continuous (fun s : ℝ => min s
        (max (max (1/5 + 1/5 * s) (-1/10 + 4/5 * s)) (-1 + 2 * s))) := by fun_prop
    refine hc.continuousOn.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    unfold w; simp only [min_def, max_def]; split_ifs <;> linarith
  · have hconc : ConcaveOn ℝ (Icc 0 (1/2)) ((fun s : ℝ => 0 + 1 * s) ⊓ fun s => 1/5 + 1/5 * s) :=
      (concaveOn_affine _ (convex_Icc _ _) _ _).inf (concaveOn_affine _ (convex_Icc _ _) _ _)
    refine hconc.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    simp only [Pi.inf_apply, w, min_def]
    split_ifs <;> linarith
  · have hconv : ConvexOn ℝ (Icc (1/2) 1) ((fun s : ℝ => -1/10 + 4/5 * s) ⊔ fun s => -1 + 2 * s) :=
      (convexOn_affine _ (convex_Icc _ _) _ _).sup (convexOn_affine _ (convex_Icc _ _) _ _)
    refine hconv.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    simp only [Pi.sup_apply, w, max_def]
    split_ifs <;> linarith

theorem env : IsConcEnv w id := by
  refine ⟨?_, fun s hs => w_le_id hs.1 hs.2, ?_⟩
  · exact (concaveOn_affine (Icc (0:ℝ) 1) (convex_Icc _ _) 0 1).congr (fun s _ => by simp)
  · intro h hh hw s ⟨h0, h1⟩
    rcases eq_or_lt_of_le h1 with e | hlt
    · subst e; have := hw 1 ⟨by norm_num, le_rfl⟩; norm_num [w] at this; simpa using this
    have ch := concave_chord hh (x := 0) (y := 1) (s := s) le_rfl (by norm_num) le_rfl h0 h1
    have a1 := hw 0 ⟨le_rfl, by norm_num⟩
    have a2 := hw 1 ⟨by norm_num, le_rfl⟩
    norm_num [w] at a1 a2
    simp only [id]
    nlinarith [mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 1 - s by linarith),
      mul_le_mul_of_nonneg_left a2 h0]

theorem beta_zero : IsLeast (betaSet id) 0 :=
  ⟨⟨⟨le_rfl, by norm_num⟩, 0, 1, fun s _ => by simp⟩, fun p hp => hp.1.1⟩

theorem gamma_quarter : IsGreatest (gammaSet w id) (1/4) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, fun s hs => by unfold w; rw [if_pos hs.2]; rfl⟩, ?_⟩
  rintro p ⟨⟨hp0, hp1⟩, hp⟩
  by_contra hlt; push_neg at hlt
  have := hp ((1/4 + p)/2) ⟨by linarith, by linarith⟩
  simp only [id] at this
  unfold w at this
  split_ifs at this <;> linarith

theorem criterion_formula :
    ((1/2 : ℝ) - 1/4) / (1 - 1/4) = 1/3 ∧ max (max (1/4 : ℝ) (1/8)) (1/8) / (1 - 1/3) = 3/8 ∧
    ¬ ∃ κ : ℝ, ∀ s ∈ Icc (0:ℝ) (3/8), w s = κ * s := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨κ, hκ⟩
  have h1 := hκ (1/4) ⟨by norm_num, by norm_num⟩
  have h2 := hκ (3/8) ⟨by norm_num, le_rfl⟩
  norm_num [w] at h1 h2
  linarith

/-! The constant allocation is an equilibrium at the price `P`. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- competitive equilibrium at the price `Q = P` (as in eq_rdu_w3.lean) -/
def IsEqAtP {n : ℕ} (μ : Measure Ω) (w : ℝ → ℝ) (ξ : Fin n → Ω → ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  IsAlloc (fun _ => (1:ℝ)) Y ∧ ∀ i, ∫ ω, Y i ω ∂μ ≤ ∫ ω, ξ i ω ∂μ ∧
    ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂μ ≤ ∫ ω, ξ i ω ∂μ → rho μ w Z ≤ rho μ w (Y i)

noncomputable def b : Fin 4 → ℝ := ![1/2, 1/4, 1/8, 1/8]

theorem constant_equilibrium (ξ : Fin 4 → Ω → ℝ) (hξ : ∀ i, ∫ ω, ξ i ω ∂μ = b i) :
    IsEqAtP μ w ξ (fun i _ => b i) := by
  refine ⟨⟨fun i => measurable_const, fun i ω => ?_, fun ω => ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · fin_cases i <;> simp [b] <;> norm_num
  · simp [b, Fin.sum_univ_four]; norm_num
  · rw [hξ]; simp
  · intro Z hZm hZ0 hZ1 hb
    rw [hξ] at hb
    have hbi : 0 ≤ b i := by fin_cases i <;> simp [b] <;> norm_num
    rw [rho_const w_weight hbi]
    have := rho_le_affine (μ := μ) w_weight (a := 0) (b := 1)
      (fun s hs => by linarith [w_le_id hs.1 hs.2]) hZm hZ0 hZ1
    linarith

end EqRduBeta0

#print axioms EqRduBeta0.w_cavex
#print axioms EqRduBeta0.env
#print axioms EqRduBeta0.beta_zero
#print axioms EqRduBeta0.gamma_quarter
#print axioms EqRduBeta0.criterion_formula
#print axioms EqRduBeta0.constant_equilibrium
