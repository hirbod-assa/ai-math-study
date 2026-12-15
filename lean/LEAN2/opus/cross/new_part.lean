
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
