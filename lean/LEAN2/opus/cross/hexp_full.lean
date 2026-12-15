/-
OPUS WORKER (dep:cross:thm). Proof of the expansion bound `hexp` (lemma depP:cross:L2).
Definitions fI, Ifun, Rfun, Ecorr and lemmas int_main, U_ge, Ifun_eq, Rfun_decomp are copied
verbatim from haiku/cross/hexp_proof.lean.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Set Real

noncomputable def fI (γ a u : ℝ) : ℝ := γ * u ^ (-(γ + 1)) * (1 - a * u) ^ (-γ)

noncomputable def Ifun (γ a s : ℝ) : ℝ := ∫ v in s..((1 - (1 - a) * s) / a), fI γ a v

noncomputable def Rfun (γ a s : ℝ) : ℝ :=
  a ^ γ * (1 - (1 - a) * s) ^ (-γ) + (1 - a) ^ γ * (s ^ γ * Ifun γ a s)

noncomputable def Ecorr (γ a s : ℝ) : ℝ :=
  ∫ v in s..((1 - (1 - a) * s) / a), γ * v ^ (-(γ + 1)) * ((1 - a * v) ^ (-γ) - 1)

lemma int_main (γ s U : ℝ) (hs : 0 < s) (hsU : s ≤ U) :
    ∫ v in s..U, γ * v ^ (-(γ + 1)) = s ^ (-γ) - U ^ (-γ) := by
  have hderiv : ∀ x ∈ Set.uIcc s U,
      HasDerivAt (fun y : ℝ => -(y ^ (-γ))) (γ * x ^ (-(γ + 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le hsU] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hs hx.1).ne'
    have h := (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hx0)).neg
    convert h using 1
    rw [show -γ - 1 = -(γ + 1) by ring]
    ring
  have hcont : ContinuousOn (fun v : ℝ => γ * v ^ (-(γ + 1))) (Set.uIcc s U) := by
    intro x hx
    rw [Set.uIcc_of_le hsU] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hs hx.1).ne'
    exact (((Real.hasDerivAt_rpow_const (p := -(γ + 1)) (Or.inl hx0)).continuousAt).const_mul γ).continuousWithinAt
  have hint : IntervalIntegrable (fun v : ℝ => γ * v ^ (-(γ + 1))) MeasureTheory.volume s U :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma U_ge (a s : ℝ) (ha : 0 < a) (hs1 : s ≤ 1) :
    s ≤ (1 - (1 - a) * s) / a := by
  rw [le_div_iff₀ ha]
  nlinarith

lemma Ifun_eq (γ a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    Ifun γ a s = (s ^ (-γ) - ((1 - (1 - a) * s) / a) ^ (-γ)) + Ecorr γ a s := by
  have hsU : s ≤ (1 - (1 - a) * s) / a := U_ge a s ha hs1
  have hUa : a * ((1 - (1 - a) * s) / a) = 1 - (1 - a) * s := by
    field_simp
  -- on [s, U]: 0 < v and 0 < 1 - a v
  have hpos : ∀ x ∈ Set.uIcc s ((1 - (1 - a) * s) / a), 0 < x ∧ 0 < 1 - a * x := by
    intro x hx
    rw [Set.uIcc_of_le hsU] at hx
    refine ⟨lt_of_lt_of_le hs hx.1, ?_⟩
    have h1 : a * x ≤ a * ((1 - (1 - a) * s) / a) := mul_le_mul_of_nonneg_left hx.2 ha.le
    have h2 : 0 < (1 - a) * s := mul_pos (by linarith) hs
    nlinarith
  have hc1 : ContinuousOn (fun v : ℝ => γ * v ^ (-(γ + 1))) (Set.uIcc s ((1 - (1 - a) * s) / a)) := by
    intro x hx
    have hx0 : x ≠ 0 := (hpos x hx).1.ne'
    exact (((Real.hasDerivAt_rpow_const (p := -(γ + 1)) (Or.inl hx0)).continuousAt).const_mul γ).continuousWithinAt
  have hc2 : ContinuousOn (fun v : ℝ => (1 - a * v) ^ (-γ)) (Set.uIcc s ((1 - (1 - a) * s) / a)) := by
    intro x hx
    have hne : (1 - a * x) ≠ 0 := (hpos x hx).2.ne'
    exact (ContinuousAt.rpow_const (f := fun v : ℝ => 1 - a * v) (by fun_prop) (Or.inl hne)).continuousWithinAt
  have hi1 : IntervalIntegrable (fun v : ℝ => γ * v ^ (-(γ + 1))) MeasureTheory.volume s ((1 - (1 - a) * s) / a) :=
    hc1.intervalIntegrable
  have hi2 : IntervalIntegrable (fun v : ℝ => γ * v ^ (-(γ + 1)) * ((1 - a * v) ^ (-γ) - 1))
      MeasureTheory.volume s ((1 - (1 - a) * s) / a) := by
    exact ContinuousOn.intervalIntegrable (hc1.mul (hc2.sub continuousOn_const))
  have hsplit : ∀ v : ℝ, fI γ a v
      = γ * v ^ (-(γ + 1)) + γ * v ^ (-(γ + 1)) * ((1 - a * v) ^ (-γ) - 1) := by
    intro v
    unfold fI
    ring
  unfold Ifun Ecorr
  have hcongr : (∫ v in s..((1 - (1 - a) * s) / a), fI γ a v)
      = ∫ v in s..((1 - (1 - a) * s) / a),
          (γ * v ^ (-(γ + 1)) + γ * v ^ (-(γ + 1)) * ((1 - a * v) ^ (-γ) - 1)) :=
    intervalIntegral.integral_congr (fun v _ => hsplit v)
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, int_main γ s _ hs hsU]

lemma Rfun_decomp (γ a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    Rfun γ a s - 1 + (1 - a ^ γ - (1 - a) ^ γ)
      = a ^ γ * ((1 - (1 - a) * s) ^ (-γ) - 1)
        - (1 - a) ^ γ * (s ^ γ * ((1 - (1 - a) * s) / a) ^ (-γ))
        + (1 - a) ^ γ * (s ^ γ * Ecorr γ a s) := by
  unfold Rfun
  rw [Ifun_eq γ a s ha ha1 hs hs1]
  have hAB : s ^ γ * s ^ (-γ) = 1 := by
    rw [Real.rpow_neg hs.le]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hs γ).ne'
  linear_combination (1 - a) ^ γ * hAB


namespace HexpCross

/-! ## Elementary bounds -/

lemma pow_bounds (x p : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hp0 : 0 ≤ p) (hp3 : p ≤ 3) :
    1 ≤ (1 - x) ^ (-p) ∧ (1 - x) ^ (-p) ≤ 8 ∧ (1 - x) ^ (-p) - 1 ≤ 24 * x := by
  have h0 : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ 1 := by linarith
  have hlo : 1 ≤ (1 - x) ^ (-p) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by linarith)
  have hmono : (1 - x) ^ (-p) ≤ (1 - x) ^ (-(3:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)
  have h3 : (1 - x) ^ (-(3:ℝ)) = ((1 - x) ^ 3)⁻¹ := by
    rw [Real.rpow_neg h0.le]
    norm_cast
  rw [h3] at hmono
  have hc8 : 1 / 8 ≤ (1 - x) ^ 3 := by
    have : 1 / 2 ≤ 1 - x := by linarith
    calc (1:ℝ) / 8 = (1 / 2) ^ 3 := by norm_num
      _ ≤ (1 - x) ^ 3 := by gcongr
  have hc1 : 1 - (1 - x) ^ 3 ≤ 3 * x := by
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0:ℝ) ≤ 3 - x)]
  have hcpos : 0 < (1 - x) ^ 3 := by linarith
  have hinv8 : ((1 - x) ^ 3)⁻¹ ≤ 8 := by
    rw [inv_eq_one_div, div_le_iff₀ hcpos]; linarith
  have hinv24 : ((1 - x) ^ 3)⁻¹ ≤ 1 + 24 * x := by
    rw [inv_eq_one_div, div_le_iff₀ hcpos]
    nlinarith [mul_le_mul_of_nonneg_left hc8 hx0]
  refine ⟨hlo, ?_, ?_⟩
  · linarith
  · linarith

lemma rho_bounds (x g : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hg1 : 1 ≤ g) (hg2 : g ≤ 2) :
    0 ≤ (1 - x) ^ (-g) - 1 - g * x ∧ (1 - x) ^ (-g) - 1 - g * x ≤ 8 * x ^ 2 := by
  have h0 : 0 < 1 - x := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (1 - x)⁻¹ - 1 := ⟨_, rfl⟩
  have h1y : (1 - x)⁻¹ = 1 + y := by rw [hy]; ring
  have hyx : y * (1 - x) = x := by
    rw [hy, sub_mul, inv_mul_cancel₀ h0.ne']; ring
  have hxy : y = x + x * y := by linear_combination hyx
  have hy0 : 0 ≤ y := by nlinarith
  have hy2 : y ≤ 2 * x := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) / 2 ≤ 1 - x) hy0]
  have hrw : (1 - x) ^ (-g) = (1 + y) ^ g := by
    rw [← h1y, Real.inv_rpow h0.le, Real.rpow_neg h0.le]
  have hlow : 1 + g * y ≤ (1 + y) ^ g := one_add_mul_self_le_rpow_one_add (by linarith) hg1
  have hup : (1 + y) ^ g ≤ (1 + y) * (1 + (g - 1) * y) := by
    have : (1 + y) ^ g = (1 + y) ^ (1:ℝ) * (1 + y) ^ (g - 1) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    rw [this, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)) (by linarith)
  rw [hrw]
  have hxy2 : x * y ≤ 2 * x ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hy2 hx0]
  have hyy : y * y ≤ 4 * x ^ 2 := by nlinarith [mul_le_mul hy2 hy2 hy0 (by linarith)]
  have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ g) hxy0]
  · nlinarith [mul_le_mul_of_nonneg_left hxy2 (by linarith : (0:ℝ) ≤ g),
      mul_le_mul_of_nonneg_left hyy (by linarith : (0:ℝ) ≤ g - 1),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - g) (sq_nonneg x),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - g) (mul_self_nonneg y)]

lemma abs_one_sub_exp_le (x : ℝ) : |1 - exp x| ≤ |x| * exp |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 : 1 ≤ exp x := Real.one_le_exp hx
    have h2 : 1 - x ≤ exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h3 : exp (-x) * exp x = 1 := by rw [← Real.exp_add]; simp
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hx]
    nlinarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos x).le]
  · have h1 : exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    rw [abs_of_nonneg (by linarith), abs_of_nonpos hx]
    have h2 := Real.add_one_le_exp x
    have h3 : 1 ≤ exp (-x) := Real.one_le_exp (by linarith)
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ -x) (by linarith : (0:ℝ) ≤ exp (-x) - 1)]

/-- The constant `L k = |log k| exp |log k|`. -/
noncomputable def Lc (k : ℝ) : ℝ := |log k| * exp |log k|

lemma one_sub_rpow_div_le (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(1 - k ^ ε) / ε| ≤ Lc k := by
  unfold Lc
  rw [Real.rpow_def_of_pos hk, abs_div, abs_of_pos hε, div_le_iff₀ hε]
  have h := abs_one_sub_exp_le (log k * ε)
  have h1 : |log k * ε| = |log k| * ε := by rw [abs_mul, abs_of_pos hε]
  have h2 : |log k * ε| ≤ |log k| := by
    rw [h1]; nlinarith [abs_nonneg (log k)]
  have h3 : exp |log k * ε| ≤ exp |log k| := Real.exp_le_exp.mpr h2
  calc |1 - exp (log k * ε)| ≤ |log k * ε| * exp |log k * ε| := h
    _ ≤ (|log k| * ε) * exp |log k| := by
        rw [← h1]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = |log k| * exp |log k| * ε := by ring

lemma Lc_nonneg (k : ℝ) : 0 ≤ Lc k := by unfold Lc; positivity

lemma abs_prod_le (c s z K L : ℝ) (hc0 : 0 ≤ c) (hcK : c ≤ K) (hs : 0 ≤ s) (hz : |z| ≤ L) :
    |c * s * z| ≤ K * s * L := by
  rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hs]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hcK hs) hz (abs_nonneg _)
    (mul_nonneg (hc0.trans hcK) hs)

/-- `x ^ p ≤ 1 + x` for `x ≥ 0`, `0 ≤ p ≤ 1`. -/
lemma rpow_le_one_add (x p : ℝ) (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : x ^ p ≤ 1 + x := by
  have h := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hp0 hp1
  rw [show 1 + (x - 1) = x by ring] at h
  rcases le_total 1 x with h1 | h1
  · nlinarith [mul_le_mul_of_nonneg_right hp1 (by linarith : (0:ℝ) ≤ x - 1)]
  · nlinarith [mul_nonneg hp0 (by linarith : (0:ℝ) ≤ 1 - x)]

/-! ## The integrand of `Ecorr` -/

lemma F_intervalIntegrable (g a s x y : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (_hs1 : s ≤ 1)
    (hx : s ≤ x) (hxy : x ≤ y) (hy : y ≤ (1 - (1 - a) * s) / a) :
    IntervalIntegrable (fun v : ℝ => g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1))
      volume x y := by
  apply ContinuousOn.intervalIntegrable
  intro v hv
  rw [Set.uIcc_of_le hxy] at hv
  have hv0 : 0 < v := by linarith [hv.1]
  have haU : a * ((1 - (1 - a) * s) / a) = 1 - (1 - a) * s := by field_simp
  have hav : a * v ≤ 1 - (1 - a) * s := by
    rw [← haU]; exact mul_le_mul_of_nonneg_left (hv.2.trans hy) ha.le
  have hbs : 0 < (1 - a) * s := mul_pos (by linarith) hs
  have hne : (1 - a * v) ≠ 0 := by
    have : 0 < 1 - a * v := by linarith
    exact this.ne'
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hv0.ne'))).mul
    ((ContinuousAt.rpow_const (f := fun v : ℝ => 1 - a * v) (by fun_prop) (Or.inl hne)).sub
      continuousAt_const)

/-! ## Inner part `K1` on `[s, 1/(2a)]` -/

lemma K1_bound (g a s : ℝ) (hg1 : 1 < g) (hg2 : g ≤ 3 / 2) (ha : 0 < a) (ha1 : a < 1)
    (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    |(∫ v in s..(1 / (2 * a)), g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1))
      - g ^ 2 * a * (((1 / (2 * a)) ^ (-g + 1) - s ^ (-g + 1)) / (-g + 1))| ≤ 36 := by
  obtain ⟨u0, hu0⟩ : ∃ u0 : ℝ, u0 = 1 / (2 * a) := ⟨_, rfl⟩
  rw [← hu0]
  have hu0pos : 0 < u0 := by rw [hu0]; positivity
  have hau : a * u0 = 1 / 2 := by rw [hu0]; field_simp
  have hsu : s ≤ u0 := by nlinarith
  have hUu : u0 ≤ (1 - (1 - a) * s) / a := by
    rw [le_div_iff₀ ha]; nlinarith
  have hF := F_intervalIntegrable g a s s u0 ha ha1 hs (by linarith) le_rfl hsu hUu
  have h0notin : (0:ℝ) ∉ Set.uIcc s u0 := by
    intro h; rw [Set.uIcc_of_le hsu] at h; linarith [h.1]
  have hM : IntervalIntegrable (fun v : ℝ => v ^ (-g)) volume s u0 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0notin)
  have hMint : ∫ v in s..u0, v ^ (-g) = (u0 ^ (-g + 1) - s ^ (-g + 1)) / (-g + 1) :=
    integral_rpow (Or.inr ⟨by linarith, h0notin⟩)
  have hBint : IntervalIntegrable (fun v : ℝ => 8 * g * a ^ 2 * v ^ (1 - g)) volume s u0 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hBval : ∫ v in s..u0, 8 * g * a ^ 2 * v ^ (1 - g)
      = 8 * g * a ^ 2 * ((u0 ^ (1 - g + 1) - s ^ (1 - g + 1)) / (1 - g + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have hdiff : (∫ v in s..u0, g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1))
      - g ^ 2 * a * ((u0 ^ (-g + 1) - s ^ (-g + 1)) / (-g + 1))
      = ∫ v in s..u0, (g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1) - g ^ 2 * a * v ^ (-g)) := by
    rw [intervalIntegral.integral_sub hF (hM.const_mul _), intervalIntegral.integral_const_mul,
      hMint]
  rw [hdiff]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hsu
    (f := fun v : ℝ => g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1) - g ^ 2 * a * v ^ (-g))
    (Filter.Eventually.of_forall (fun v hv => by
      have hv0 : 0 < v := lt_trans hs hv.1
      have hav0 : 0 ≤ a * v := by positivity
      have hav1 : a * v ≤ 1 / 2 := by
        rw [← hau]; exact mul_le_mul_of_nonneg_left hv.2 ha.le
      have hP0 : 0 < v ^ (-(g + 1)) := Real.rpow_pos_of_pos hv0 _
      have hP : v ^ (-g) = v ^ (-(g + 1)) * v := by
        rw [← Real.rpow_add_one hv0.ne']; congr 1; ring
      have hP2 : v ^ (1 - g) = v ^ (-(g + 1)) * v * v := by
        rw [← Real.rpow_add_one hv0.ne', ← Real.rpow_add_one hv0.ne']; congr 1; ring
      obtain ⟨hr0, hr1⟩ := rho_bounds (a * v) g hav0 hav1 hg1.le (by linarith)
      show ‖g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1) - g ^ 2 * a * v ^ (-g)‖
        ≤ 8 * g * a ^ 2 * v ^ (1 - g)
      rw [Real.norm_eq_abs, hP, hP2]
      have he : g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1) - g ^ 2 * a * (v ^ (-(g + 1)) * v)
          = (g * v ^ (-(g + 1))) * ((1 - a * v) ^ (-g) - 1 - g * (a * v)) := by ring
      rw [he, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hr0]
      calc g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1 - g * (a * v))
          ≤ g * v ^ (-(g + 1)) * (8 * (a * v) ^ 2) :=
            mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = 8 * g * a ^ 2 * (v ^ (-(g + 1)) * v * v) := by ring))
    hBint
  rw [Real.norm_eq_abs, hBval] at hnorm
  refine hnorm.trans ?_
  -- bound the explicit integral
  have hp0 : 0 < 1 - g + 1 := by linarith
  have hp1 : 1 - g + 1 ≤ 1 := by linarith
  have hup : u0 ^ (1 - g + 1) ≤ 1 + u0 := rpow_le_one_add u0 _ hu0pos.le hp0.le hp1
  have hsp : 0 ≤ s ^ (1 - g + 1) := (Real.rpow_pos_of_pos hs _).le
  have hq : (u0 ^ (1 - g + 1) - s ^ (1 - g + 1)) / (1 - g + 1) ≤ 2 * (1 + u0) := by
    rw [div_le_iff₀ hp0]; nlinarith
  have ha2u : a ^ 2 * u0 = a / 2 := by rw [sq, mul_assoc, hau]; ring
  have hg0 : 0 ≤ 8 * g * a ^ 2 := by positivity
  calc 8 * g * a ^ 2 * ((u0 ^ (1 - g + 1) - s ^ (1 - g + 1)) / (1 - g + 1))
      ≤ 8 * g * a ^ 2 * (2 * (1 + u0)) := mul_le_mul_of_nonneg_left hq hg0
    _ = 16 * g * (a ^ 2 + a / 2) := by rw [← ha2u]; ring
    _ ≤ 36 := by nlinarith

/-! ## Endpoint part `K2` on `[1/(2a), U]`, by the exact substitution `w = 1 - a v` -/

lemma K2_bound (g a s : ℝ) (hg1 : 1 < g) (hg2 : g ≤ 3 / 2) (ha : 0 < a) (ha1 : a < 1)
    (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    |(∫ v in (1 / (2 * a))..((1 - (1 - a) * s) / a),
        g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1))
      - g * a ^ g * (((1 / 2) ^ (-g + 1) - ((1 - a) * s) ^ (-g + 1)) / (-g + 1))| ≤ 78 := by
  obtain ⟨u0, hu0⟩ : ∃ u0 : ℝ, u0 = 1 / (2 * a) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (1 - (1 - a) * s) / a := ⟨_, rfl⟩
  rw [← hu0, ← hU]
  have hu0pos : 0 < u0 := by rw [hu0]; positivity
  have hau : a * u0 = 1 / 2 := by rw [hu0]; field_simp
  have haU : a * U = 1 - (1 - a) * s := by rw [hU]; field_simp
  have hbs0 : 0 < (1 - a) * s := mul_pos (by linarith) hs
  have hbs1 : (1 - a) * s ≤ 1 / 2 := by nlinarith
  have hu0U : u0 ≤ U := by
    rw [hU, le_div_iff₀ ha]; nlinarith
  set G : ℝ → ℝ := fun w => g * a ^ (g + 1) * (1 - w) ^ (-(g + 1)) * (w ^ (-g) - 1) with hG
  have hcongr : (∫ v in u0..U, g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1))
      = ∫ v in u0..U, G (1 - a * v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hu0U] at hv
    have hv0 : 0 < v := lt_of_lt_of_le hu0pos hv.1
    simp only [hG]
    rw [show 1 - (1 - a * v) = a * v by ring, Real.mul_rpow ha.le hv0.le,
      Real.rpow_neg ha.le (g + 1)]
    have : a ^ (g + 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    field_simp
  have hsub : (∫ v in u0..U, G (1 - a * v)) = a⁻¹ * ∫ w in ((1 - a) * s)..(1 / 2), G w := by
    rw [intervalIntegral.integral_comp_sub_mul (f := G) ha.ne' 1, haU, hau, smul_eq_mul,
      show (1:ℝ) - (1 - (1 - a) * s) = (1 - a) * s by ring,
      show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [hcongr, hsub]
  have hle : (1 - a) * s ≤ 1 / 2 := hbs1
  have h0notin : (0:ℝ) ∉ Set.uIcc ((1 - a) * s) (1 / 2) := by
    intro h; rw [Set.uIcc_of_le hle] at h; linarith [h.1]
  have hGi : IntervalIntegrable G volume ((1 - a) * s) (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    intro w hw
    rw [Set.uIcc_of_le hle] at hw
    have hw0 : 0 < w := by linarith [hw.1]
    have hw1 : (1 - w) ≠ 0 := by
      have : 0 < 1 - w := by linarith [hw.2]
      exact this.ne'
    apply ContinuousAt.continuousWithinAt
    simp only [hG]
    exact (continuousAt_const.mul
      (ContinuousAt.rpow_const (f := fun w : ℝ => 1 - w) (by fun_prop) (Or.inl hw1))).mul
      ((continuousAt_id.rpow_const (Or.inl hw0.ne')).sub continuousAt_const)
  have hM : IntervalIntegrable (fun w : ℝ => w ^ (-g)) volume ((1 - a) * s) (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0notin)
  have hMint : ∫ w in ((1 - a) * s)..(1 / 2), w ^ (-g)
      = ((1 / 2) ^ (-g + 1) - ((1 - a) * s) ^ (-g + 1)) / (-g + 1) :=
    integral_rpow (Or.inr ⟨by linarith, h0notin⟩)
  have hBint : IntervalIntegrable
      (fun w : ℝ => g * a ^ (g + 1) * (24 * w ^ (1 - g) + 8)) volume ((1 - a) * s) (1 / 2) :=
    (((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 24).add
      intervalIntegrable_const).const_mul _
  have hBval : ∫ w in ((1 - a) * s)..(1 / 2), g * a ^ (g + 1) * (24 * w ^ (1 - g) + 8)
      = g * a ^ (g + 1) * (24 * (((1 / 2) ^ (1 - g + 1) - ((1 - a) * s) ^ (1 - g + 1))
          / (1 - g + 1)) + 8 * (1 / 2 - (1 - a) * s)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 24))
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hag : a ^ (g + 1) = a ^ g * a := Real.rpow_add_one ha.ne' g
  have hdiff : (∫ w in ((1 - a) * s)..(1 / 2), G w)
      - g * a ^ (g + 1) * (((1 / 2) ^ (-g + 1) - ((1 - a) * s) ^ (-g + 1)) / (-g + 1))
      = ∫ w in ((1 - a) * s)..(1 / 2), (G w - g * a ^ (g + 1) * w ^ (-g)) := by
    rw [intervalIntegral.integral_sub hGi (hM.const_mul _), intervalIntegral.integral_const_mul,
      hMint]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hle
    (f := fun w : ℝ => G w - g * a ^ (g + 1) * w ^ (-g))
    (Filter.Eventually.of_forall (fun w hw => by
      have hw0 : 0 < w := lt_trans hbs0 hw.1
      have hw1 : w ≤ 1 / 2 := hw.2
      obtain ⟨hQ1, hQ8, hQ24⟩ := pow_bounds w (g + 1) hw0.le hw1 (by linarith) (by linarith)
      have hW0 : 0 < w ^ (-g) := Real.rpow_pos_of_pos hw0 _
      have hW : w ^ (1 - g) = w ^ (-g) * w := by
        rw [← Real.rpow_add_one hw0.ne']; congr 1; ring
      have hA0 : 0 < g * a ^ (g + 1) := mul_pos (by linarith) (Real.rpow_pos_of_pos ha _)
      show ‖G w - g * a ^ (g + 1) * w ^ (-g)‖ ≤ g * a ^ (g + 1) * (24 * w ^ (1 - g) + 8)
      rw [Real.norm_eq_abs, hW]
      have he : G w - g * a ^ (g + 1) * w ^ (-g)
          = (g * a ^ (g + 1)) * (((1 - w) ^ (-(g + 1)) - 1) * w ^ (-g) - (1 - w) ^ (-(g + 1))) := by
        simp only [hG]; ring
      rw [he, abs_mul, abs_of_pos hA0]
      apply mul_le_mul_of_nonneg_left _ hA0.le
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (1 - w) ^ (-(g + 1)) - 1) hW0.le]
      · nlinarith [mul_le_mul_of_nonneg_right hQ24 hW0.le]))
    hBint
  rw [Real.norm_eq_abs, hBval, ← hdiff] at hnorm
  -- assemble
  have hagle : a ^ g ≤ 1 := Real.rpow_le_one ha.le ha1.le (by linarith)
  have hag0 : 0 < a ^ g := Real.rpow_pos_of_pos ha _
  have hp0 : 0 < 1 - g + 1 := by linarith
  have hhalf : (1 / 2 : ℝ) ^ (1 - g + 1) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) hp0.le
  have hbsp : 0 ≤ ((1 - a) * s) ^ (1 - g + 1) := (Real.rpow_pos_of_pos hbs0 _).le
  have hq : ((1 / 2) ^ (1 - g + 1) - ((1 - a) * s) ^ (1 - g + 1)) / (1 - g + 1) ≤ 2 := by
    rw [div_le_iff₀ hp0]; nlinarith
  have hbound : 24 * (((1 / 2) ^ (1 - g + 1) - ((1 - a) * s) ^ (1 - g + 1)) / (1 - g + 1))
      + 8 * (1 / 2 - (1 - a) * s) ≤ 52 := by nlinarith
  set X := ∫ w in ((1 - a) * s)..(1 / 2), G w with hX
  set M := ((1 / 2) ^ (-g + 1) - ((1 - a) * s) ^ (-g + 1)) / (-g + 1) with hMdef
  have hkey : a⁻¹ * X - g * a ^ g * M = a⁻¹ * (X - g * a ^ (g + 1) * M) := by
    rw [hag]; field_simp
  rw [hkey, abs_mul, abs_of_pos (inv_pos.mpr ha)]
  have hA0 : 0 < g * a ^ (g + 1) := mul_pos (by linarith) (Real.rpow_pos_of_pos ha _)
  calc a⁻¹ * |X - g * a ^ (g + 1) * M|
      ≤ a⁻¹ * (g * a ^ (g + 1) * 52) := by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr ha).le
        exact hnorm.trans (mul_le_mul_of_nonneg_left hbound hA0.le)
    _ = 52 * g * a ^ g := by rw [hag]; field_simp
    _ ≤ 78 := by nlinarith

end HexpCross

namespace HexpCross

lemma alg (g a b s ε σ β τ A T1 T2 E1 E2 ag sg bg : ℝ) (hε : ε ≠ 0) (hσ : σ ≠ 0) (hβ : β ≠ 0)
    (hsg : sg = s * σ) (hbg : bg = b * β) :
    T1 - T2 + bg * (sg * ((g ^ 2 * a * ((A - σ⁻¹) / (-ε)) + E1)
        + (g * ag * ((τ - (β * σ)⁻¹) / (-ε)) + E2)))
      - (g ^ 2 * a * bg + g * ag * b) * (s * (1 - σ) / ε)
    = (T1 - T2 + bg * (sg * (E1 + E2))) + g ^ 2 * a * bg * σ * s * ((1 - A) / ε)
      + g * ag * b * σ * s * ((1 - τ * β) / ε) := by
  subst hsg hbg
  field_simp
  ring

/-- The explicit constant of the expansion bound, for a fixed `a ∈ (0,1)`:
`C(a) = 140 + 3 (L(2a) + L(2(1-a)))` with `L(k) = |log k| exp |log k|`. -/
noncomputable def hexpC (a : ℝ) : ℝ := 140 + 3 * (Lc (2 * a) + Lc (2 * (1 - a)))

set_option maxHeartbeats 1000000 in
theorem hexp_bound_aux (a g ε s : ℝ) (hgε : g = 1 + ε) (ha : 0 < a) (ha1 : a < 1)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    |Rfun g a s - 1 + (1 - a ^ g - (1 - a) ^ g)
      - (g ^ 2 * a * (1 - a) ^ g + g * a ^ g * (1 - a)) * (s * (1 - s ^ ε) / ε)|
      ≤ hexpC a * s := by
  have hg1 : 1 < g := by linarith
  have hg2 : g ≤ 3 / 2 := by linarith
  have hb : 0 < 1 - a := by linarith
  have hgm : -g + 1 = -ε := by rw [hgε]; ring
  obtain ⟨u0, hu0⟩ : ∃ u0 : ℝ, u0 = 1 / (2 * a) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (1 - (1 - a) * s) / a := ⟨_, rfl⟩
  have hu0pos : 0 < u0 := by rw [hu0]; positivity
  have hau : a * u0 = 1 / 2 := by rw [hu0]; field_simp
  have haU : a * U = 1 - (1 - a) * s := by rw [hU]; field_simp
  have hbs : (1 - a) * s ≤ s := mul_le_of_le_one_left hs.le (by linarith)
  have hsu : s ≤ u0 := by
    have := mul_le_of_le_one_left hu0pos.le ha1.le
    linarith
  have hu0U : u0 ≤ U := by
    rw [hU, le_div_iff₀ ha, mul_comm]; linarith
  have hUpos : 0 < U := lt_of_lt_of_le hu0pos hu0U
  -- split Ecorr
  have hsplit : Ecorr g a s
      = (∫ v in s..u0, g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1))
        + (∫ v in u0..U, g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1)) := by
    unfold Ecorr
    rw [← hU]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (F_intervalIntegrable g a s s u0 ha ha1 hs (by linarith) le_rfl hsu (hU ▸ hu0U))
      (F_intervalIntegrable g a s u0 U ha ha1 hs (by linarith) hsu hu0U hU.le)).symm
  have hK1 := K1_bound g a s hg1 hg2 ha ha1 hs hs2
  have hK2 := K2_bound g a s hg1 hg2 ha ha1 hs hs2
  rw [← hu0] at hK1 hK2
  rw [← hU] at hK2
  set I1 := ∫ v in s..u0, g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1) with hI1def
  set I2 := ∫ v in u0..U, g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1) with hI2def
  -- the power abbreviations
  set σ := s ^ ε with hσ
  set β := (1 - a) ^ ε with hβ
  set τ := (2:ℝ) ^ ε with hτ
  set A := (2 * a) ^ ε with hA
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hs _
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hb _
  have hσ1 : σ ≤ 1 := Real.rpow_le_one hs.le (by linarith) hε.le
  have hsg : s ^ g = s * σ := by rw [hgε, Real.rpow_add hs, Real.rpow_one]
  have hbg : (1 - a) ^ g = (1 - a) * β := by rw [hgε, Real.rpow_add hb, Real.rpow_one]
  have hM1 : ((u0 ^ (-g + 1) - s ^ (-g + 1)) / (-g + 1)) = (A - σ⁻¹) / (-ε) := by
    rw [hgm, hu0, Real.rpow_neg (by positivity), Real.div_rpow zero_le_one (by positivity),
      Real.one_rpow, one_div, inv_inv, Real.rpow_neg hs.le]
  have hM2 : (((1 / 2) ^ (-g + 1) - ((1 - a) * s) ^ (-g + 1)) / (-g + 1))
      = (τ - (β * σ)⁻¹) / (-ε) := by
    rw [hgm, Real.rpow_neg (by norm_num), Real.div_rpow zero_le_one (by norm_num),
      Real.one_rpow, one_div, inv_inv, Real.rpow_neg (by positivity),
      Real.mul_rpow hb.le hs.le]
  rw [hM1] at hK1
  rw [hM2] at hK2
  obtain ⟨E1, hE1⟩ : ∃ E : ℝ, E = I1 - g ^ 2 * a * ((A - σ⁻¹) / (-ε)) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E : ℝ, E = I2 - g * a ^ g * ((τ - (β * σ)⁻¹) / (-ε)) := ⟨_, rfl⟩
  rw [← hE1] at hK1
  rw [← hE2] at hK2
  have hI1 : I1 = g ^ 2 * a * ((A - σ⁻¹) / (-ε)) + E1 := by rw [hE1]; ring
  have hI2 : I2 = g * a ^ g * ((τ - (β * σ)⁻¹) / (-ε)) + E2 := by rw [hE2]; ring
  have hEq : Rfun g a s - 1 + (1 - a ^ g - (1 - a) ^ g)
      - (g ^ 2 * a * (1 - a) ^ g + g * a ^ g * (1 - a)) * (s * (1 - σ) / ε)
      = (a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1) - (1 - a) ^ g * (s ^ g * U ^ (-g))
          + (1 - a) ^ g * (s ^ g * (E1 + E2)))
        + g ^ 2 * a * (1 - a) ^ g * σ * s * ((1 - A) / ε)
        + g * a ^ g * (1 - a) * σ * s * ((1 - τ * β) / ε) := by
    rw [Rfun_decomp g a s ha ha1 hs (by linarith), ← hU, hsplit, hI1, hI2]
    exact alg g a (1 - a) s ε σ β τ A _ _ E1 E2 (a ^ g) (s ^ g) ((1 - a) ^ g) hε.ne'
      hσ0.ne' hβ0.ne' hsg hbg
  rw [hEq]
  -- bounds on the pieces
  have hag0 : 0 < a ^ g := Real.rpow_pos_of_pos ha _
  have hagle : a ^ g ≤ 1 := Real.rpow_le_one ha.le ha1.le (by linarith)
  have hbg0 : 0 < (1 - a) ^ g := Real.rpow_pos_of_pos hb _
  have hbgle : (1 - a) ^ g ≤ 1 := Real.rpow_le_one hb.le (by linarith) (by linarith)
  have hsg0 : 0 < s ^ g := Real.rpow_pos_of_pos hs _
  have hsgle : s ^ g ≤ s := by
    have := Real.rpow_le_rpow_of_exponent_ge hs (by linarith : s ≤ 1) hg1.le
    rwa [Real.rpow_one] at this
  have hT1 : |a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1)| ≤ 24 * s := by
    obtain ⟨h1, -, h3⟩ := pow_bounds ((1 - a) * s) g (by positivity) (by linarith)
      (by linarith) (by linarith)
    rw [abs_of_nonneg (mul_nonneg hag0.le (by linarith))]
    calc a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1) ≤ 1 * (24 * ((1 - a) * s)) :=
          mul_le_mul hagle (by linarith) (by linarith) zero_le_one
      _ ≤ 24 * s := by linarith
  have hT2 : |(1 - a) ^ g * (s ^ g * U ^ (-g))| ≤ 2 * s := by
    have hq0 : 0 < (1 - a) * s / U := by positivity
    have hU2 : 1 / 2 ≤ U := by
      have := mul_le_of_le_one_left hUpos.le ha1.le
      linarith
    have hq2 : (1 - a) * s / U ≤ 2 * s := by
      rw [div_le_iff₀ hUpos]
      have := mul_le_mul_of_nonneg_left hU2 (by linarith : (0:ℝ) ≤ 2 * s)
      linarith
    have hq1 : (1 - a) * s / U ≤ 1 := by linarith
    have heq : (1 - a) ^ g * (s ^ g * U ^ (-g)) = ((1 - a) * s / U) ^ g := by
      rw [Real.div_rpow (by positivity) hUpos.le, Real.mul_rpow hb.le hs.le,
        Real.rpow_neg hUpos.le]
      ring
    rw [heq, abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
    have := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hg1.le
    rw [Real.rpow_one] at this
    linarith
  have hT3 : |(1 - a) ^ g * (s ^ g * (E1 + E2))| ≤ 114 * s := by
    have hE : |E1 + E2| ≤ 114 := by
      have := abs_add_le E1 E2
      linarith
    rw [abs_mul, abs_mul, abs_of_pos hbg0, abs_of_pos hsg0]
    calc (1 - a) ^ g * (s ^ g * |E1 + E2|) ≤ 1 * (s * 114) :=
          mul_le_mul hbgle (mul_le_mul hsgle hE (abs_nonneg _) hs.le)
            (by positivity) zero_le_one
      _ = 114 * s := by ring
  have hR1 : |g ^ 2 * a * (1 - a) ^ g * σ * s * ((1 - A) / ε)| ≤ 9 / 4 * s * Lc (2 * a) := by
    apply abs_prod_le _ _ _ _ _ (by positivity) _ hs.le
      (one_sub_rpow_div_le (2 * a) ε (by positivity) hε (by linarith))
    have hg9 : g ^ 2 ≤ 9 / 4 := by
      have := pow_le_pow_left₀ (by linarith) hg2 2
      norm_num at this ⊢; linarith
    calc g ^ 2 * a * (1 - a) ^ g * σ ≤ 9 / 4 * 1 * 1 * 1 := by
          gcongr
      _ = 9 / 4 := by ring
  have hR2 : |g * a ^ g * (1 - a) * σ * s * ((1 - τ * β) / ε)|
      ≤ 3 / 2 * s * Lc (2 * (1 - a)) := by
    have hτβ : τ * β = (2 * (1 - a)) ^ ε := by
      rw [hτ, hβ, Real.mul_rpow (by norm_num) hb.le]
    rw [hτβ]
    apply abs_prod_le _ _ _ _ _ (by positivity) _ hs.le
      (one_sub_rpow_div_le (2 * (1 - a)) ε (by positivity) hε (by linarith))
    calc g * a ^ g * (1 - a) * σ ≤ 3 / 2 * 1 * 1 * 1 := by
          gcongr; linarith
      _ = 3 / 2 := by ring
  have hL1 := Lc_nonneg (2 * a)
  have hL2 := Lc_nonneg (2 * (1 - a))
  have htri := abs_add_le (a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1)
      - (1 - a) ^ g * (s ^ g * U ^ (-g)) + (1 - a) ^ g * (s ^ g * (E1 + E2))
      + g ^ 2 * a * (1 - a) ^ g * σ * s * ((1 - A) / ε))
    (g * a ^ g * (1 - a) * σ * s * ((1 - τ * β) / ε))
  have htri2 := abs_add_le (a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1)
      - (1 - a) ^ g * (s ^ g * U ^ (-g)) + (1 - a) ^ g * (s ^ g * (E1 + E2)))
    (g ^ 2 * a * (1 - a) ^ g * σ * s * ((1 - A) / ε))
  have htri3 := abs_add_le (a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1)
      - (1 - a) ^ g * (s ^ g * U ^ (-g))) ((1 - a) ^ g * (s ^ g * (E1 + E2)))
  have htri4 := abs_sub (a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1))
      ((1 - a) ^ g * (s ^ g * U ^ (-g)))
  unfold hexpC
  rw [show (140 + 3 * (Lc (2 * a) + Lc (2 * (1 - a)))) * s
      = 140 * s + 3 * (s * Lc (2 * a)) + 3 * (s * Lc (2 * (1 - a))) by ring]
  have e1 : 9 / 4 * s * Lc (2 * a) = 9 / 4 * (s * Lc (2 * a)) := by ring
  have e2 : 3 / 2 * s * Lc (2 * (1 - a)) = 3 / 2 * (s * Lc (2 * (1 - a))) := by ring
  rw [e1] at hR1
  rw [e2] at hR2
  linarith [mul_nonneg hs.le hL1, mul_nonneg hs.le hL2]

/-- **The expansion bound `hexp` (lemma depP:cross:L2)**, proved for every fixed `a ∈ (0,1)`,
with the explicit constant `C = hexpC a`, uniformly in `0 < ε ≤ 1/2`, `0 < s ≤ 1/2`. -/
theorem hexp_bound (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∀ ε s : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < s → s ≤ 1 / 2 →
      |Rfun (1 + ε) a s - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
        - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (s * (1 - s ^ ε) / ε)| ≤ hexpC a * s :=
  fun ε s hε hε2 hs hs2 => hexp_bound_aux a (1 + ε) ε s rfl ha ha1 hε hε2 hs hs2

/-- `hexp` in exactly the form taken by `dep_cross_asym_given` / `dep_cross_rate_false`. -/
theorem hexp (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, ∀ ε s : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < s → s ≤ 1 / 2 →
      |Rfun (1 + ε) a s - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
        - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (s * (1 - s ^ ε) / ε)| ≤ C * s :=
  ⟨hexpC a, hexp_bound a ha ha1⟩

end HexpCross

#print axioms HexpCross.K1_bound
#print axioms HexpCross.K2_bound
#print axioms HexpCross.hexp_bound
#print axioms HexpCross.hexp
