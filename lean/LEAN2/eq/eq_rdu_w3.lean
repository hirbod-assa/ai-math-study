/-
eq:rdu:w3 (Example "the contact region matters: a cavex H-RDU weighting function with an equilibrium
beyond xβ").

Claim: w piecewise linear through (0,0),(2/5,7/10),(3/5,4/5),(4/5,17/20),(1,1) (cavex, strictly
increasing; β = 2/5, γ = 3/5, H-RDU for n = 2), n = 2, ξ = (4/5,1/5) constants. Then Q = P,
Y_1 = 1/2 + 1/2·1_E, Y_2 = 1/2·1_{E^c} with P(E) = 3/5 is an equilibrium although E ξ_1 = 4/5 > β and
w is not linear on [0,3/5]: a criterion with β in place of γ is false. The general criterion with γ
predicts existence (p*_γ = 2/5 = β and w is linear on [0,2/5]).

Setting (claims file, Section rdu): X ≡ 1, distortion agents ρ = ρ_w, choice set {0 ≤ Y ≤ 1}; a
competitive equilibrium at the price Q = P is an allocation with E Y_i ≤ E ξ_i such that each Y_i
maximises ρ over measurable 0 ≤ Z ≤ 1 with E Z ≤ E ξ_i.

Lean (EqBase; arbitrary probability space, E measurable with P(E) = 3/5):
* `IsEqAtP μ w ξ Y` : the definition above (price Q = P, density 1);
* `w_weight`, `w_strictMono`, `w_cavex`, `env`, `beta_val`, `gamma_val` : weighting function,
  strictly increasing on [0,1], cavex (p0 = 3/5), envelope wb = min(7/4 s, 1/2 + 1/2 s), β = 2/5
  (least element of `betaSet`), γ = 3/5 (greatest element of `gammaSet`), hence γ ≥ 1/2 (H-RDU, n=2);
* `equilibrium` : (Y_1,Y_2) with the price P is an equilibrium for ξ = (4/5,1/5) (optimality over
  ALL admissible Z, by ρ_w(Z) ≤ 1/2 + 1/2 E Z and ρ_w(Z) ≤ 7/4 E Z);
* `beta_criterion_fails` : E ξ_1 = 4/5 > β, t = 2/3, p* = 3/5 and w is not linear on [0,3/5];
* `gamma_criterion` : t_γ = 1/2, p*_γ = 2/5 = β, and w is linear on [0,2/5].
Nothing is assumed beyond the event E.
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqRduW3

noncomputable def w (s : ℝ) : ℝ :=
  if s ≤ 2/5 then 7/4 * s else if s ≤ 3/5 then 7/10 + 1/2 * (s - 2/5)
  else if s ≤ 4/5 then 4/5 + 1/4 * (s - 3/5) else 17/20 + 3/4 * (s - 4/5)

lemma w_weight : IsWeight w where
  mono := by
    intro a _ b _ hab
    unfold w
    split_ifs <;> linarith
  zero := by norm_num [w]
  one := by norm_num [w]

lemma w_strictMono : StrictMonoOn w (Icc 0 1) := by
  intro a _ b _ hab
  unfold w
  split_ifs <;> linarith

lemma w_cavex : IsCavex w := by
  refine ⟨?_, 3/5, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hc : Continuous (fun s : ℝ => min (min (7/4 * s) (1/2 + 1/2 * s))
        (max (13/20 + 1/4 * s) (1/4 + 3/4 * s))) := by fun_prop
    refine hc.continuousOn.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    unfold w; simp only [min_def, max_def]; split_ifs <;> linarith
  · have hconc : ConcaveOn ℝ (Icc 0 (3/5)) ((fun s : ℝ => 0 + 7/4 * s) ⊓ fun s => 1/2 + 1/2 * s) :=
      (concaveOn_affine _ (convex_Icc _ _) _ _).inf (concaveOn_affine _ (convex_Icc _ _) _ _)
    refine hconc.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    simp only [Pi.inf_apply, w, min_def]
    split_ifs <;> linarith
  · have hconv : ConvexOn ℝ (Icc (3/5) 1) ((fun s : ℝ => 13/20 + 1/4 * s) ⊔ fun s => 1/4 + 3/4 * s) :=
      (convexOn_affine _ (convex_Icc _ _) _ _).sup (convexOn_affine _ (convex_Icc _ _) _ _)
    refine hconv.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    simp only [Pi.sup_apply, w, max_def]
    split_ifs <;> linarith

noncomputable def wb (s : ℝ) : ℝ := min (7/4 * s) (1/2 + 1/2 * s)

lemma wb_eq_w {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 3/5) : wb s = w s := by
  unfold wb w; simp only [min_def]; split_ifs <;> linarith

lemma w_lt_wb {s : ℝ} (h0 : 3/5 < s) (h1 : s < 1) : w s < wb s := by
  unfold wb w; simp only [min_def]; split_ifs <;> linarith

theorem env : IsConcEnv w wb := by
  refine ⟨?_, ?_, ?_⟩
  · have := (concaveOn_affine (Icc (0:ℝ) 1) (convex_Icc _ _) 0 (7/4)).inf
      (concaveOn_affine _ (convex_Icc _ _) (1/2) (1/2))
    exact this.congr (fun s _ => by simp [wb])
  · intro s ⟨h0, h1⟩
    unfold wb w; simp only [min_def]; split_ifs <;> linarith
  · intro h hh hw s ⟨h0, h1⟩
    by_cases hs : s ≤ 2/5
    · rw [wb_eq_w h0 (by linarith)]; exact hw s ⟨h0, h1⟩
    · push_neg at hs
      have ch := concave_chord hh (x := 2/5) (y := 1) (s := s) (by norm_num) (by norm_num) le_rfl
        hs.le h1
      have a1 := hw (2/5) ⟨by norm_num, by norm_num⟩
      have a2 := hw 1 ⟨by norm_num, le_rfl⟩
      norm_num [w] at a1 a2
      have e : wb s = 1/2 + 1/2 * s := by unfold wb; simp only [min_def]; split_ifs <;> linarith
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 1 - s by linarith),
        mul_le_mul_of_nonneg_left a2 (show (0:ℝ) ≤ s - 2/5 by linarith)]

theorem beta_val : IsLeast (betaSet wb) (2/5) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, 1/2, 1/2, fun s hs => ?_⟩, ?_⟩
  · unfold wb; simp only [min_def]; split_ifs <;> linarith [hs.1]
  · rintro p ⟨⟨hp0, hp1⟩, a, b, hab⟩
    by_contra hlt; push_neg at hlt
    have e1 := hab p ⟨le_rfl, hp1⟩
    have e2 := hab (2/5) ⟨hlt.le, by norm_num⟩
    have e3 := hab 1 ⟨hp1, le_rfl⟩
    have w1 : wb p = 7/4 * p := by unfold wb; simp only [min_def]; split_ifs <;> linarith
    have w2 : wb (2/5) = 7/10 := by norm_num [wb]
    have w3 : wb 1 = 1 := by norm_num [wb]
    rw [w1] at e1; rw [w2] at e2; rw [w3] at e3
    have : b = 1/2 := by linarith
    subst this
    nlinarith

theorem gamma_val : IsGreatest (gammaSet w wb) (3/5) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, fun s hs => (wb_eq_w hs.1 hs.2).symm⟩, ?_⟩
  rintro p ⟨⟨hp0, hp1⟩, hp⟩
  by_contra hlt; push_neg at hlt
  have := hp ((3/5 + p)/2) ⟨by linarith, by linarith⟩
  have := w_lt_wb (s := (3/5 + p)/2) (by linarith) (by linarith)
  linarith

/-! Equilibrium at the price `P`. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- competitive equilibrium at the price `Q = P` (density 1), total wealth 1, choice set
`{0 ≤ Z ≤ 1}`, endowments `ξ` -/
def IsEqAtP {n : ℕ} (μ : Measure Ω) (w : ℝ → ℝ) (ξ : Fin n → Ω → ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  IsAlloc (fun _ => (1:ℝ)) Y ∧ ∀ i, ∫ ω, Y i ω ∂μ ≤ ∫ ω, ξ i ω ∂μ ∧
    ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂μ ≤ ∫ ω, ξ i ω ∂μ → rho μ w Z ≤ rho μ w (Y i)

noncomputable def Y (E : Set Ω) : Fin 2 → Ω → ℝ :=
  ![fun ω => 1/2 + E.indicator (fun _ => 1/2) ω, Eᶜ.indicator (fun _ => 1/2)]

noncomputable def ξ : Fin 2 → Ω → ℝ := ![fun _ => 4/5, fun _ => 1/5]

theorem equilibrium {E : Set Ω} (hE : MeasurableSet E) (hPE : μ.real E = 3/5) :
    IsEqAtP μ w ξ (Y E) := by
  have hc : μ.real Eᶜ = 2/5 := by rw [probReal_compl_eq_one_sub hE, hPE]; norm_num
  have hY : IsAlloc (fun _ => (1:ℝ)) (Y E) := by
    refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
    · fin_cases i
      · exact measurable_const.add (measurable_const.indicator hE)
      · exact measurable_const.indicator hE.compl
    · fin_cases i <;> by_cases h : ω ∈ E <;> simp [Y, h] <;> norm_num
    · by_cases h : ω ∈ E <;> simp [Y, Fin.sum_univ_two, h] <;> norm_num
  have u1 : rho μ w (Y E 0) = 9/10 := by
    show rho μ w (fun ω => 1/2 + E.indicator (fun _ => 1/2) ω) = 9/10
    rw [rho_two_level (E1 := univ) (E2 := E) (d1 := 1/2) (d2 := 1/2) w_weight (by norm_num)
      (by norm_num) (fun ω h => by norm_num [h]) (fun ω _ h => by simp [h])
      (fun ω h => absurd (mem_univ ω) h) (subset_univ _)]
    rw [probReal_univ, hPE, w_weight.one]; norm_num [w]
  have u2 : rho μ w (Y E 1) = 7/20 := by
    show rho μ w (Eᶜ.indicator (fun _ => 1/2)) = 7/20
    rw [rho_ind w_weight _ (by norm_num), hc]; norm_num [w]
  have m1 : ∫ ω, Y E 0 ω ∂μ = 4/5 := by
    show ∫ ω, (1/2 + E.indicator (fun _ => (1/2:ℝ)) ω) ∂μ = 4/5
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hE),
      integral_indicator hE]
    simp [hPE]; norm_num
  have m2 : ∫ ω, Y E 1 ω ∂μ = 1/5 := by
    show ∫ ω, Eᶜ.indicator (fun _ => (1/2:ℝ)) ω ∂μ = 1/5
    rw [integral_indicator hE.compl]; simp [hc]; norm_num
  have x0 : ∫ ω, (ξ : Fin 2 → Ω → ℝ) 0 ω ∂μ = 4/5 := by simp [ξ]
  have x1 : ∫ ω, (ξ : Fin 2 → Ω → ℝ) 1 ω ∂μ = 1/5 := by simp [ξ]
  refine ⟨hY, fun i => ?_⟩
  fin_cases i
  · refine ⟨by simp [ξ, m1], fun Z hZm hZ0 hZ1 hb => ?_⟩
    change ∫ ω, Z ω ∂μ ≤ ∫ ω, (ξ : Fin 2 → Ω → ℝ) 0 ω ∂μ at hb
    rw [x0] at hb
    have := rho_le_affine (μ := μ) w_weight (a := 1/2) (b := 1/2)
      (fun s ⟨h0, h1⟩ => by unfold w; split_ifs <;> linarith) hZm hZ0 hZ1
    simp only [Fin.zero_eta]; rw [u1]; linarith
  · refine ⟨by simp [ξ, m2], fun Z hZm hZ0 hZ1 hb => ?_⟩
    change ∫ ω, Z ω ∂μ ≤ ∫ ω, (ξ : Fin 2 → Ω → ℝ) 1 ω ∂μ at hb
    rw [x1] at hb
    have := rho_le_affine (μ := μ) w_weight (a := 0) (b := 7/4)
      (fun s ⟨h0, h1⟩ => by unfold w; split_ifs <;> linarith) hZm hZ0 hZ1
    simp only [Fin.mk_one]; rw [u2]; linarith

/-- with `β` in place of `γ`: `t = 2/3`, `p* = 3/5`, and `w` is not linear on `[0,3/5]` -/
theorem beta_criterion_fails :
    (2/5 : ℝ) < 4/5 ∧ ((4/5 : ℝ) - 2/5) / (1 - 2/5) = 2/3 ∧ (1/5 : ℝ) / (1 - 2/3) = 3/5 ∧
    ¬ ∃ κ : ℝ, ∀ s ∈ Icc (0:ℝ) (3/5), w s = κ * s := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨κ, hκ⟩
  have h1 := hκ (2/5) ⟨by norm_num, by norm_num⟩
  have h2 := hκ (3/5) ⟨by norm_num, le_rfl⟩
  norm_num [w] at h1 h2
  linarith

/-- with `γ`: `t_γ = 1/2`, `p*_γ = 2/5 = β`, and `w` is linear on `[0,2/5]` -/
theorem gamma_criterion :
    ((4/5 : ℝ) - 3/5) / (1 - 3/5) = 1/2 ∧ (1/5 : ℝ) / (1 - 1/2) = 2/5 ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ s ∈ Icc (0:ℝ) (2/5), w s = κ * s :=
  ⟨by norm_num, by norm_num, 7/4, by norm_num, fun s hs => by simp [w, hs.2]⟩

end EqRduW3

#print axioms EqRduW3.w_strictMono
#print axioms EqRduW3.w_cavex
#print axioms EqRduW3.env
#print axioms EqRduW3.beta_val
#print axioms EqRduW3.gamma_val
#print axioms EqRduW3.equilibrium
#print axioms EqRduW3.beta_criterion_fails
#print axioms EqRduW3.gamma_criterion
