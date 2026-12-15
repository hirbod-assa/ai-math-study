import RS2Line

/-! Sign estimates: `D ≥ 0` for non-negative directions, `M(H,H) ≥ 0`, and `M(P,Q) ≤ 0` for
non-negative `P, Q` with disjoint supports. These use the key estimate
`|σ'(y)| ≤ s₁ e^R e^y`, `|σ''(y)| ≤ s₂ e^R e^y` (here `E = e^R`). -/

open MeasureTheory Filter Set

set_option linter.unusedSectionVars false

namespace RmSubmod2

/-! Real-number lemmas. -/

lemma real_D {b K X k₁ c ε : ℝ} (hb : 0 ≤ b) (hK : |K| ≤ k₁) (hX : |X| ≤ c * b) (hε : 0 ≤ ε)
    (h : ε * (k₁ * c) ≤ 1) : 0 ≤ b + ε * K * X := by
  have hk : 0 ≤ k₁ := (abs_nonneg _).trans hK
  have h1 : |K * X| ≤ k₁ * (c * b) := by
    rw [abs_mul]; exact mul_le_mul hK hX (abs_nonneg _) hk
  have h2 : -(k₁ * (c * b)) ≤ K * X := (abs_le.mp h1).1
  have h3 : ε * (k₁ * c) * b ≤ b := mul_le_of_le_one_left hb h
  have h4 := mul_le_mul_of_nonneg_left h2 hε
  nlinarith

lemma real_diag {v m T0 T1 T2 T3 T4 Q a μ₁ K₁ K₂ k₁ k₂ s₁ s₂ E ε : ℝ} (hv : 0 ≤ v)
    (hm0 : 0 ≤ m) (hm2 : m ^ 2 ≤ v) (hT1 : |T1| ≤ s₁ * E * m) (hQ : |Q| ≤ s₂ * E * v)
    (hμ : |μ₁| ≤ s₁) (hK1 : |K₁| ≤ k₁) (hK2 : |K₂| ≤ k₂) (hE : 0 ≤ E) (hs1 : 0 ≤ s₁)
    (hs2 : 0 ≤ s₂) (hε : 0 ≤ ε)
    (hC : ε * (k₂ * s₁ ^ 2 * (E + 1) ^ 2 + k₁ * (2 * s₂ * E + s₁ + s₂)) ≤ 1)
    (hT0 : T0 = v) (hT2 : T2 = T1) (hT3 : T3 = Q + T4 * a) :
    0 ≤ T0 + ε * (K₂ * T1 * T2 + K₁ * (T3 - (T4 * a + μ₁ * T0))) := by
  rw [hT0, hT2, hT3]
  have hk1 : 0 ≤ k₁ := (abs_nonneg _).trans hK1
  have hk2 : 0 ≤ k₂ := (abs_nonneg _).trans hK2
  have hsq : T1 * T1 ≤ s₁ ^ 2 * E ^ 2 * v := by
    have : T1 * T1 = |T1| ^ 2 := by rw [sq_abs]; ring
    rw [this]
    calc |T1| ^ 2 ≤ (s₁ * E * m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hT1 2
      _ = s₁ ^ 2 * E ^ 2 * m ^ 2 := by ring
      _ ≤ s₁ ^ 2 * E ^ 2 * v := by gcongr
  have hT1sq : 0 ≤ T1 * T1 := mul_self_nonneg _
  have hA : -(k₂ * (s₁ ^ 2 * (E + 1) ^ 2 * v)) ≤ K₂ * T1 * T1 := by
    have h1 : |K₂ * (T1 * T1)| ≤ k₂ * (s₁ ^ 2 * (E + 1) ^ 2 * v) := by
      rw [abs_mul, abs_of_nonneg hT1sq]
      refine mul_le_mul hK2 (hsq.trans ?_) hT1sq hk2
      have : E ^ 2 ≤ (E + 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg s₁) hv)
      nlinarith
    have h2 := (abs_le.mp h1).1; linarith [mul_assoc K₂ T1 T1]
  have hB : -(k₁ * ((2 * s₂ * E + s₁ + s₂) * v)) ≤ K₁ * (Q + T4 * a - (T4 * a + μ₁ * v)) := by
    have e : Q + T4 * a - (T4 * a + μ₁ * v) = Q - μ₁ * v := by ring
    rw [e]
    have h0 : |Q - μ₁ * v| ≤ (2 * s₂ * E + s₁ + s₂) * v := by
      have : |μ₁ * v| ≤ s₁ * v := by rw [abs_mul, abs_of_nonneg hv]; exact mul_le_mul_of_nonneg_right hμ hv
      have := abs_sub Q (μ₁ * v)
      nlinarith [mul_nonneg (mul_nonneg hs2 hE) hv, mul_nonneg hs2 hv]
    have h1 : |K₁ * (Q - μ₁ * v)| ≤ k₁ * ((2 * s₂ * E + s₁ + s₂) * v) := by
      rw [abs_mul]; exact mul_le_mul hK1 h0 (abs_nonneg _) hk1
    exact (abs_le.mp h1).1
  have hsum : -((k₂ * s₁ ^ 2 * (E + 1) ^ 2 + k₁ * (2 * s₂ * E + s₁ + s₂)) * v) ≤
      K₂ * T1 * T1 + K₁ * (Q + T4 * a - (T4 * a + μ₁ * v)) := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left hsum hε
  have h6 : ε * (k₂ * s₁ ^ 2 * (E + 1) ^ 2 + k₁ * (2 * s₂ * E + s₁ + s₂)) * v ≤ v :=
    mul_le_of_le_one_left hv hC
  nlinarith

lemma real_sub {a b x₁ y₁ x₂ y₂ μ₁ μ₂ T0 T1 T2 T3 T4 K₁ K₂ k₁ k₂ s₁ s₂ E ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx1 : |x₁| ≤ s₁ * E * a) (hy1 : |y₁| ≤ s₁ * E * b)
    (hx2 : |x₂| ≤ s₂ * E * a) (hy2 : |y₂| ≤ s₂ * E * b) (hμ1 : |μ₁| ≤ s₁) (hμ2 : |μ₂| ≤ s₂)
    (hK1 : |K₁| ≤ k₁) (hK2 : |K₂| ≤ k₂) (hE : 0 ≤ E) (hs1 : 0 ≤ s₁) (hs2 : 0 ≤ s₂)
    (hε : 0 ≤ ε) (hC : ε * (k₂ * s₁ ^ 2 * (E + 1) ^ 2 + k₁ * (2 * s₂ * E + s₁ + s₂)) ≤ 1)
    (hT0 : T0 = -(a * b)) (hT1 : T1 = x₁ - a * μ₁) (hT2 : T2 = y₁ - μ₁ * b)
    (hT3 : T3 = -(a * y₂)) (hT4 : T4 = x₂ - a * μ₂) :
    T0 + ε * (K₂ * T1 * T2 + K₁ * (T3 - (T4 * b + μ₁ * T0))) ≤ 0 := by
  subst hT0 hT1 hT2 hT3 hT4
  have hk1 : 0 ≤ k₁ := (abs_nonneg _).trans hK1
  have hk2 : 0 ≤ k₂ := (abs_nonneg _).trans hK2
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have h1 : |x₁ - a * μ₁| ≤ s₁ * (E + 1) * a := by
    have : |a * μ₁| ≤ a * s₁ := by rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hμ1 ha
    have := abs_sub x₁ (a * μ₁); nlinarith
  have h2 : |y₁ - μ₁ * b| ≤ s₁ * (E + 1) * b := by
    have : |μ₁ * b| ≤ s₁ * b := by rw [abs_mul, abs_of_nonneg hb]; exact mul_le_mul_of_nonneg_right hμ1 hb
    have := abs_sub y₁ (μ₁ * b); nlinarith
  have h12 : |(x₁ - a * μ₁) * (y₁ - μ₁ * b)| ≤ s₁ ^ 2 * (E + 1) ^ 2 * (a * b) := by
    rw [abs_mul]
    calc |x₁ - a * μ₁| * |y₁ - μ₁ * b| ≤ (s₁ * (E + 1) * a) * (s₁ * (E + 1) * b) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = s₁ ^ 2 * (E + 1) ^ 2 * (a * b) := by ring
  have h3 : |-(a * y₂) - ((x₂ - a * μ₂) * b + μ₁ * -(a * b))| ≤
      (2 * s₂ * E + s₁ + s₂) * (a * b) := by
    have e : -(a * y₂) - ((x₂ - a * μ₂) * b + μ₁ * -(a * b)) =
        -(a * y₂) - x₂ * b + μ₂ * (a * b) + μ₁ * (a * b) := by ring
    rw [e]
    have t1 : |a * y₂| ≤ s₂ * E * (a * b) := by
      rw [abs_mul, abs_of_nonneg ha]
      calc a * |y₂| ≤ a * (s₂ * E * b) := mul_le_mul_of_nonneg_left hy2 ha
        _ = s₂ * E * (a * b) := by ring
    have t2 : |x₂ * b| ≤ s₂ * E * (a * b) := by
      rw [abs_mul, abs_of_nonneg hb]
      calc |x₂| * b ≤ (s₂ * E * a) * b := mul_le_mul_of_nonneg_right hx2 hb
        _ = s₂ * E * (a * b) := by ring
    have t3 : |μ₂ * (a * b)| ≤ s₂ * (a * b) := by
      rw [abs_mul, abs_of_nonneg hab]; exact mul_le_mul_of_nonneg_right hμ2 hab
    have t4 : |μ₁ * (a * b)| ≤ s₁ * (a * b) := by
      rw [abs_mul, abs_of_nonneg hab]; exact mul_le_mul_of_nonneg_right hμ1 hab
    rw [abs_le] at t1 t2 t3 t4 ⊢
    constructor <;> nlinarith
  have hB : K₁ * (-(a * y₂) - ((x₂ - a * μ₂) * b + μ₁ * -(a * b))) ≤
      k₁ * ((2 * s₂ * E + s₁ + s₂) * (a * b)) := by
    have : |K₁ * (-(a * y₂) - ((x₂ - a * μ₂) * b + μ₁ * -(a * b)))| ≤
        k₁ * ((2 * s₂ * E + s₁ + s₂) * (a * b)) := by
      rw [abs_mul]; exact mul_le_mul hK1 h3 (abs_nonneg _) hk1
    exact (abs_le.mp this).2
  have hA' : K₂ * (x₁ - a * μ₁) * (y₁ - μ₁ * b) ≤ k₂ * (s₁ ^ 2 * (E + 1) ^ 2 * (a * b)) := by
    have : |K₂ * ((x₁ - a * μ₁) * (y₁ - μ₁ * b))| ≤ k₂ * (s₁ ^ 2 * (E + 1) ^ 2 * (a * b)) := by
      rw [abs_mul]; exact mul_le_mul hK2 h12 (abs_nonneg _) hk2
    have h2 := (abs_le.mp this).2
    linarith [mul_assoc K₂ (x₁ - a * μ₁) (y₁ - μ₁ * b)]
  have hsum : K₂ * (x₁ - a * μ₁) * (y₁ - μ₁ * b) +
      K₁ * (-(a * y₂) - ((x₂ - a * μ₂) * b + μ₁ * -(a * b))) ≤
      (k₂ * s₁ ^ 2 * (E + 1) ^ 2 + k₁ * (2 * s₂ * E + s₁ + s₂)) * (a * b) := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left hsum hε
  have h6 : ε * (k₂ * s₁ ^ 2 * (E + 1) ^ 2 + k₁ * (2 * s₂ * E + s₁ + s₂)) * (a * b) ≤ a * b :=
    mul_le_of_le_one_left hab hC
  nlinarith

/-! Integral estimates. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma abs_EG_le_exp {G : ℝ → ℝ} (hG : Continuous G) {c : ℝ} (hc : ∀ y, |G y| ≤ c * Real.exp y)
    {g B : Ω → ℝ} (hg : Bdd μ g) (hB : Bdd μ B) :
    |EG μ G g B| ≤ c * EG μ Real.exp g (fun ω => |B ω|) := by
  have hB' : Bdd μ (fun ω => |B ω|) := Bdd.comp continuous_abs hB
  have h := abs_EG_le hG hg hB ((Bdd.const c).mul (Bdd.EGint Real.continuous_exp hg hB'))
    (h := fun ω => c * (Real.exp (g ω - rhoF μ g) * |B ω|)) ?_
  · rwa [integral_const_mul] at h
  · refine Eventually.of_forall fun ω => ?_
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)

lemma abs_EG_le_const {G : ℝ → ℝ} (hG : Continuous G) {c : ℝ} (hc : ∀ y, |G y| ≤ c)
    {g : Ω → ℝ} (hg : Bdd μ g) : |EG μ G g (fun _ => 1)| ≤ c := by
  have h := abs_EG_le hG hg (Bdd.const 1) (Bdd.const c) (h := fun _ => c)
    (Eventually.of_forall fun ω => by rw [mul_one]; exact hc _)
  simpa using h

lemma EG_nonneg_of_ae {g B : Ω → ℝ} (hB : ∀ᵐ ω ∂μ, 0 ≤ B ω) : 0 ≤ EG μ Real.exp g B := by
  unfold EG
  refine integral_nonneg_of_ae ?_
  filter_upwards [hB] with ω h
  exact mul_nonneg (Real.exp_pos _).le h

lemma EG_abs_of_nonneg (G : ℝ → ℝ) (g : Ω → ℝ) {B : Ω → ℝ} (hB : ∀ᵐ ω ∂μ, 0 ≤ B ω) :
    EG μ G g (fun ω => |B ω|) = EG μ G g B :=
  EG_congr_ae G g (by filter_upwards [hB] with ω h; exact abs_of_nonneg h)

lemma EG_zero (G : ℝ → ℝ) (g : Ω → ℝ) : EG μ G g (fun _ => 0) = 0 := by
  simp [EG]

/-! The sign lemmas. -/

variable {σ σ1 σ2 κ κ1 κ2 : ℝ → ℝ} {ε s₁ s₂ k₁ k₂ E : ℝ}

theorem Dd_nonneg (hσ1c : Continuous σ1) (hs1E : ∀ y, |σ1 y| ≤ s₁ * E * Real.exp y)
    (hs1 : ∀ y, |σ1 y| ≤ s₁) (hk1 : ∀ s, |κ1 s| ≤ k₁) (hε : 0 ≤ ε)
    (hC1 : ε * (k₁ * s₁ * (E + 1)) ≤ 1) {g B : Ω → ℝ} (hg : Bdd μ g) (hB : Bdd μ B)
    (hB0 : ∀ᵐ ω ∂μ, 0 ≤ B ω) : 0 ≤ Dd μ σ σ1 κ κ1 ε g B := by
  unfold Dd
  have hb := EG_nonneg_of_ae (g := g) hB0
  have h1 := abs_EG_le_exp hσ1c hs1E hg hB
  rw [EG_abs_of_nonneg _ _ hB0] at h1
  have h2 := abs_EG_le_const hσ1c hs1 hg
  refine real_D hb (hk1 _) (c := s₁ * (E + 1)) ?_ hε (by linarith)
  have : |EG μ σ1 g (fun _ => 1) * EG μ Real.exp g B| ≤ s₁ * EG μ Real.exp g B := by
    rw [abs_mul, abs_of_nonneg hb]; exact mul_le_mul_of_nonneg_right h2 hb
  have := abs_sub (EG μ σ1 g B) (EG μ σ1 g (fun _ => 1) * EG μ Real.exp g B)
  nlinarith

theorem Mm_diag_nonneg (hσ1c : Continuous σ1) (hσ2c : Continuous σ2)
    (hs1E : ∀ y, |σ1 y| ≤ s₁ * E * Real.exp y) (hs1 : ∀ y, |σ1 y| ≤ s₁)
    (hs2E : ∀ y, |σ2 y| ≤ s₂ * E * Real.exp y) (hs2 : ∀ y, |σ2 y| ≤ s₂)
    (hk1 : ∀ s, |κ1 s| ≤ k₁) (hk2 : ∀ s, |κ2 s| ≤ k₂) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hC2 : ε * (k₂ * s₁ ^ 2 * (E + 1) ^ 2 + k₁ * (2 * s₂ * E + s₁ + s₂)) ≤ 1)
    {g H : Ω → ℝ} (hg : Bdd μ g) (hH : Bdd μ H) : 0 ≤ Mm μ σ σ1 σ2 κ κ1 κ2 ε g H H := by
  have hs1' : 0 ≤ s₁ := (abs_nonneg _).trans (hs1 0)
  have hs2' : 0 ≤ s₂ := (abs_nonneg _).trans (hs2 0)
  set a := EG μ Real.exp g H with ha
  set u : Ω → ℝ := fun ω => H ω - a with hu
  have hU : Bdd μ u := hH.sub (Bdd.const a)
  have hUU : Bdd μ (fun ω => u ω * u ω) := hU.mul hU
  have hAU : Bdd μ (fun ω => |u ω|) := Bdd.comp continuous_abs hU
  set v := EG μ Real.exp g (fun ω => u ω * u ω) with hv
  set m := EG μ Real.exp g (fun ω => |u ω|) with hm
  have hEu : EG μ Real.exp g u = 0 := by
    have : EG μ Real.exp g u = EG μ Real.exp g H - a * EG μ Real.exp g (fun _ => 1) :=
      EG_lin Real.continuous_exp hg hH (Bdd.const 1) a ▸ EG_congr _ _ fun ω => by simp [hu]
    rw [this, EG_exp_one hg]; ring
  have hv0 : 0 ≤ v := EG_nonneg_of_ae (Eventually.of_forall fun ω => mul_self_nonneg _)
  have hm0 : 0 ≤ m := EG_nonneg_of_ae (Eventually.of_forall fun ω => abs_nonneg _)
  have hm2 : m ^ 2 ≤ v := by
    have h0 : 0 ≤ EG μ Real.exp g (fun ω => (|u ω| - m) ^ 2) :=
      EG_nonneg_of_ae (Eventually.of_forall fun ω => sq_nonneg _)
    have e1 : EG μ Real.exp g (fun ω => (|u ω| - m) ^ 2) =
        EG μ Real.exp g (fun ω => (u ω * u ω - (2 * m) * |u ω|) - (-(m ^ 2)) * 1) :=
      EG_congr _ _ fun ω => by
        have : |u ω| ^ 2 = u ω * u ω := by rw [sq_abs]; ring
        nlinarith [this]
    rw [e1, EG_lin Real.continuous_exp hg (hUU.sub ((Bdd.const _).mul hAU)) (Bdd.const 1),
      EG_lin Real.continuous_exp hg hUU hAU, EG_exp_one hg] at h0
    nlinarith
  -- the raw terms of `Mm`
  have hT0 : EG μ Real.exp g (fun ω => (H ω - a) * H ω) = v := by
    have : EG μ Real.exp g (fun ω => (H ω - a) * H ω) =
        EG μ Real.exp g (fun ω => u ω * u ω - (-a) * u ω) :=
      EG_congr _ _ fun ω => by simp only [hu]; ring
    rw [this, EG_lin Real.continuous_exp hg hUU hU, hEu]; ring
  have hT1 : EG μ σ1 g (fun ω => (H ω - a) * 1) = EG μ σ1 g u :=
    EG_congr _ _ fun ω => by simp [hu]
  have hT2 : EG μ σ1 g H - EG μ σ1 g (fun _ => 1) * a = EG μ σ1 g u := by
    rw [mul_comm (EG μ σ1 g fun _ => 1) a, ← EG_lin hσ1c hg hH (Bdd.const 1)]
    exact EG_congr _ _ fun ω => by simp [hu]
  have hT3 : EG μ σ2 g (fun ω => (H ω - a) * H ω) =
      EG μ σ2 g (fun ω => u ω * u ω) + EG μ σ2 g (fun ω => (H ω - a) * 1) * a := by
    have e : EG μ σ2 g (fun ω => (H ω - a) * H ω) =
        EG μ σ2 g (fun ω => u ω * u ω - (-a) * u ω) :=
      EG_congr _ _ fun ω => by simp only [hu]; ring
    have e2 : EG μ σ2 g (fun ω => (H ω - a) * 1) = EG μ σ2 g u :=
      EG_congr _ _ fun ω => by simp [hu]
    rw [e, EG_lin hσ2c hg hUU hU, e2]; ring
  have hQ : |EG μ σ2 g (fun ω => u ω * u ω)| ≤ s₂ * E * v := by
    have := abs_EG_le_exp hσ2c hs2E hg hUU
    rwa [EG_abs_of_nonneg _ _ (Eventually.of_forall fun ω => mul_self_nonneg _)] at this
  have hT1b : |EG μ σ1 g u| ≤ s₁ * E * m := abs_EG_le_exp hσ1c hs1E hg hU
  unfold Mm
  rw [← ha]
  exact real_diag hv0 hm0 hm2 (hT1 ▸ hT1b) hQ (abs_EG_le_const hσ1c hs1 hg) (hk1 _) (hk2 _)
    hE hs1' hs2' hε hC2 hT0 (by rw [hT1, ← hT2]) hT3

theorem Mm_disjoint_nonpos (hσ1c : Continuous σ1) (hσ2c : Continuous σ2)
    (hs1E : ∀ y, |σ1 y| ≤ s₁ * E * Real.exp y) (hs1 : ∀ y, |σ1 y| ≤ s₁)
    (hs2E : ∀ y, |σ2 y| ≤ s₂ * E * Real.exp y) (hs2 : ∀ y, |σ2 y| ≤ s₂)
    (hk1 : ∀ s, |κ1 s| ≤ k₁) (hk2 : ∀ s, |κ2 s| ≤ k₂) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hC2 : ε * (k₂ * s₁ ^ 2 * (E + 1) ^ 2 + k₁ * (2 * s₂ * E + s₁ + s₂)) ≤ 1)
    {g P Q : Ω → ℝ} (hg : Bdd μ g) (hP : Bdd μ P) (hQ : Bdd μ Q)
    (hP0 : ∀ᵐ ω ∂μ, 0 ≤ P ω) (hQ0 : ∀ᵐ ω ∂μ, 0 ≤ Q ω) (hPQ : ∀ᵐ ω ∂μ, P ω * Q ω = 0) :
    Mm μ σ σ1 σ2 κ κ1 κ2 ε g P Q ≤ 0 := by
  have hs1' : 0 ≤ s₁ := (abs_nonneg _).trans (hs1 0)
  have hs2' : 0 ≤ s₂ := (abs_nonneg _).trans (hs2 0)
  set a := EG μ Real.exp g P with ha
  set b := EG μ Real.exp g Q with hb
  have ha0 : 0 ≤ a := EG_nonneg_of_ae hP0
  have hb0 : 0 ≤ b := EG_nonneg_of_ae hQ0
  have hPQ' : ∀ G : ℝ → ℝ, Continuous G →
      EG μ G g (fun ω => (P ω - a) * Q ω) = -(a * EG μ G g Q) := by
    intro G hG
    have e : EG μ G g (fun ω => (P ω - a) * Q ω) = EG μ G g (fun ω => P ω * Q ω - a * Q ω) :=
      EG_congr _ _ fun ω => by ring
    rw [e, EG_lin hG hg (hP.mul hQ) hQ,
      EG_congr_ae G g (B₂ := fun _ => 0) hPQ, EG_zero]; ring
  have hP1 : ∀ G : ℝ → ℝ, Continuous G →
      EG μ G g (fun ω => (P ω - a) * 1) = EG μ G g P - a * EG μ G g (fun _ => 1) := by
    intro G hG
    rw [← EG_lin hG hg hP (Bdd.const 1)]
    exact EG_congr _ _ fun ω => by ring
  have hx1 := abs_EG_le_exp hσ1c hs1E hg hP
  have hy1 := abs_EG_le_exp hσ1c hs1E hg hQ
  have hx2 := abs_EG_le_exp hσ2c hs2E hg hP
  have hy2 := abs_EG_le_exp hσ2c hs2E hg hQ
  rw [EG_abs_of_nonneg _ _ hP0] at hx1 hx2
  rw [EG_abs_of_nonneg _ _ hQ0] at hy1 hy2
  unfold Mm
  rw [← ha]
  exact real_sub ha0 hb0 hx1 hy1 hx2 hy2 (abs_EG_le_const hσ1c hs1 hg)
    (abs_EG_le_const hσ2c hs2 hg) (hk1 _) (hk2 _) hE hs1' hs2' hε hC2
    (by rw [hPQ' _ Real.continuous_exp, ← hb]) (hP1 _ hσ1c) (by ring) (hPQ' _ hσ2c) (hP1 _ hσ2c)

end RmSubmod2

#print axioms RmSubmod2.Dd_nonneg
#print axioms RmSubmod2.Mm_diag_nonneg
#print axioms RmSubmod2.Mm_disjoint_nonpos
