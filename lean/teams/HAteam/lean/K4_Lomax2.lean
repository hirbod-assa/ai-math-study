/-
K4. Proposition `decr:prop-closed` (Closed forms), paper/sec_decr.tex lines 338-370, and the closed form
of Theorem `capital:thm:pareto2` (c),(d) (sec_capital.tex lines 260-276).

Definitions used (sec_decr.tex, Subsection "The functions H, D, R, J", lines 61-70): for n >= 2 and
c in (0, 1/n],
   H(c) = (n-1) Q((n-1)c) + Q(1-c),   I(c) = int_{(n-1)c}^{1-c} Q(v) dv,   J(c) = I(c) - (1/n - c) H(c).
The proof of decr:prop-closed says: "it suffices to exhibit c in (0,1/n) with J(c) = 0 ... then
W_n = H(c)" (this reduction is Theorem decr:thm-exact, NOT formalised here).

(a) Lomax law with beta = 2: Q(v) = (1-v)^(-1/2) - 1 (sec_decr.tex line 336), mu = 1. The note:
    "Take c = 1/(n(n-1)), which lies in (0,1/n) for n >= 3. Then m = (n-1)c = 1/n,
     x = Q(1-c) = sqrt(n(n-1)) - 1, t = Q(1/n) = sqrt(n/(n-1)) - 1, H(c) = 2 sqrt(n(n-1)) - n,
     n mu - H(c) = 2n - 2 sqrt(n(n-1)) ... with int_0^m Q = 2(1 - sqrt(1-m)) - m ...
     Finally 2n - 2 sqrt(n(n-1)) = 2/(1 + sqrt(1-1/n)) decreases to 1."
    Lean: `Q` is written 1/sqrt(1-v) - 1; `Q_eq_rpow` proves it equals (1-v)^(-1/2) - 1 for v < 1,
    and `Q_isLeast` proves it is the quantile inf{x >= 0 : G(x) >= v} of G(x) = 1 - (1+x)^(-2)
    for v in [0,1). `lomax2_closed` proves, for n : ℕ, n >= 3, with c = 1/(n(n-1)):
    0 < c < 1/n, (n-1)c = 1/n, t and x as stated, H(c) = 2 sqrt(n(n-1)) - n, J(c) = 0 computed
    from the DEFINITION of J (the integral is evaluated by the fundamental theorem of calculus),
    n*1 - H(c) = 2n - 2 sqrt(n(n-1)) = 2/(1 + sqrt(1-1/n)).
    `integral_Q_zero` : int_0^m Q = 2(1 - sqrt(1-m)) - m for 0 <= m < 1.
    `closed_form_antitone`, `closed_form_tendsto` : x ↦ 2/(1+sqrt(1-1/x)) is antitone on [1, ∞)
    and tends to 1 (the note's "decreases to 1", here for real x >= 1).

(b) G = 0.3 delta_0 + 0.7 Lomax(2): "Q(v) = 0 for v <= 0.3 and Q(v) = sqrt(0.7/(1-v)) - 1 for v > 0.3.
    Take c = 1/(0.7 n^2); then nc = 1/(0.7n) < 1, and m = (n-1)/(0.7 n^2) <= 0.3 for n >= 4 ...
    So t = Q(m) = 0, x = Q(1-c) = 0.7n - 1 > 0, H(c) = x. Then n mu - H(c) = 1 ... so J(c) = 0,
    W_n = 0.7n - 1 and D_n = 1."  Lean: `Qb` (0.3, 0.7 written 3/10, 7/10), `atom_closed`:
    for n : ℕ, n >= 4, with c = 1/((7/10) n^2): 0 < c < 1/n, (n-1)c <= 3/10, Qb((n-1)c) = 0,
    Qb(1-c) = (7/10)n - 1 > 0, Jb(c) = 0 from the definition, and (7/10)n - Hb(c) = 1.
    (The note writes "n c = 1/(0.7n) < 1"; what J's domain (0,1/n) needs is c < 1/n, which is the
    same inequality and is what we prove.)

Not formalised: the improper integrals (mu = 1, Psi), Theorem decr:thm-exact, and the reduction of
capital:thm:pareto2 to Lomax(2,s) (scaling).
-/
import Mathlib

open Real Set Filter Topology intervalIntegral

namespace HAteam.K4

/-! ### (a) Lomax law with index 2 -/

/-- Quantile of Lomax(2): Q(v) = (1-v)^(-1/2) - 1, written with `sqrt`. -/
noncomputable def Q (v : ℝ) : ℝ := 1 / √(1 - v) - 1

noncomputable def H (n c : ℝ) : ℝ := (n - 1) * Q ((n - 1) * c) + Q (1 - c)
noncomputable def I (n c : ℝ) : ℝ := ∫ v in ((n - 1) * c)..(1 - c), Q v
noncomputable def J (n c : ℝ) : ℝ := I n c - (1 / n - c) * H n c

theorem Q_eq_rpow (v : ℝ) (hv : v < 1) : Q v = (1 - v) ^ (-(1 / 2 : ℝ)) - 1 := by
  have h : 0 ≤ 1 - v := by linarith
  rw [Q, Real.rpow_neg h, Real.sqrt_eq_rpow, one_div]

/-- Q(v) is the quantile inf{x >= 0 : G(x) >= v} of G(x) = 1 - (1+x)^(-2), for v in [0,1). -/
theorem Q_isLeast (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    IsLeast {x : ℝ | 0 ≤ x ∧ v ≤ 1 - ((1 + x) ^ 2)⁻¹} (Q v) := by
  have hpos : 0 < 1 - v := by linarith
  set s := √(1 - v) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s ^ 2 = 1 - v := Real.sq_sqrt hpos.le
  have hs1 : s ≤ 1 := by
    rw [hs, Real.sqrt_le_one]; linarith
  have hQ : 1 + Q v = 1 / s := by rw [Q]; ring
  constructor
  · refine ⟨?_, ?_⟩
    · rw [Q, ← hs, sub_nonneg, le_div_iff₀ hs0]; linarith
    · rw [hQ, div_pow, one_pow, inv_div, div_one, hs2]; linarith
  · rintro x ⟨hx0, hx⟩
    have h1x : 0 < 1 + x := by linarith
    have : ((1 + x) ^ 2)⁻¹ ≤ s ^ 2 := by rw [hs2]; linarith
    have hsq : 1 ≤ (s * (1 + x)) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)] at this
      nlinarith [this]
    have hge : 1 ≤ s * (1 + x) := by
      by_contra hlt
      push Not at hlt
      have : (s * (1 + x)) ^ 2 < 1 := by
        have h0 : 0 ≤ s * (1 + x) := by positivity
        nlinarith
      linarith
    have : Q v + 1 ≤ 1 + x := by
      rw [add_comm, hQ, div_le_iff₀ hs0]; linarith
    linarith

/-- Antiderivative of Q on (-∞, 1). -/
theorem hasDerivAt_F (x : ℝ) (hx : x < 1) :
    HasDerivAt (fun v => -2 * √(1 - v) - v) (Q x) x := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hne : (1 - x) ≠ 0 := by linarith
  have h2 := (h1.sqrt hne).const_mul (-2)
  have h3 := h2.sub (hasDerivAt_id x)
  have hs : 0 < √(1 - x) := Real.sqrt_pos.mpr (by linarith)
  have key : -2 * (-1 / (2 * √(1 - x))) - 1 = Q x := by unfold Q; field_simp
  rw [← key]; exact h3

theorem continuousOn_Q (p q : ℝ) (hp : p < 1) (hq : q < 1) : ContinuousOn Q (uIcc p q) := by
  intro v hv
  have hv1 : v < 1 := by
    rcases hv with ⟨_, h⟩
    exact lt_of_le_of_lt h (max_lt hp hq)
  apply ContinuousAt.continuousWithinAt
  have hs : √(1 - v) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hc : ContinuousAt (fun v : ℝ => √(1 - v)) v :=
    (continuous_const.sub continuous_id).sqrt.continuousAt
  exact ((continuousAt_const (y := (1 : ℝ))).div hc hs).sub continuousAt_const

theorem integral_Q (p q : ℝ) (hp : p < 1) (hq : q < 1) :
    ∫ v in p..q, Q v = (-2 * √(1 - q) - q) - (-2 * √(1 - p) - p) := by
  apply integral_eq_sub_of_hasDerivAt
  · intro x hx
    apply hasDerivAt_F
    rcases hx with ⟨_, h⟩
    exact lt_of_le_of_lt h (max_lt hp hq)
  · exact (continuousOn_Q p q hp hq).intervalIntegrable

/-- `decr:prop-closed` (a), proof: int_0^m Q = 2(1 - sqrt(1-m)) - m. -/
theorem integral_Q_zero (m : ℝ) (hm : m < 1) :
    ∫ v in (0 : ℝ)..m, Q v = 2 * (1 - √(1 - m)) - m := by
  rw [integral_Q 0 m (by norm_num) hm]; simp; ring

/-- Pure algebra behind J(c) = 0 (a = sqrt n, b = sqrt(n-1)). -/
theorem J_algebra (n a b : ℝ) (ha0 : 0 < a) (hb0 : 0 < b) (ha : a ^ 2 = n) (hb : b ^ 2 = n - 1) :
    (-2 / (a * b) - (1 - 1 / (n * (n - 1))) - (-2 * (b / a) - (n - 1) * (1 / (n * (n - 1)))))
      - (1 / n - 1 / (n * (n - 1))) * ((n - 1) * (a / b - 1) + (a * b - 1)) = 0 := by
  subst ha
  have hb' : b ^ 2 = a ^ 2 - 1 := hb
  have hn1 : a ^ 2 - 1 ≠ 0 := by rw [← hb']; positivity
  field_simp
  linear_combination a ^ 3 * hb'

/-- `decr:prop-closed` (a): the Lomax(2) closed form, n >= 3, c = 1/(n(n-1)). -/
theorem lomax2_closed (n : ℕ) (hn : 3 ≤ n) :
    0 < 1 / ((n : ℝ) * (n - 1)) ∧ 1 / ((n : ℝ) * (n - 1)) < 1 / n ∧
    ((n : ℝ) - 1) * (1 / ((n : ℝ) * (n - 1))) = 1 / n ∧
    Q (((n : ℝ) - 1) * (1 / ((n : ℝ) * (n - 1)))) = √((n : ℝ) / (n - 1)) - 1 ∧
    Q (1 - 1 / ((n : ℝ) * (n - 1))) = √((n : ℝ) * (n - 1)) - 1 ∧
    H (n : ℝ) (1 / ((n : ℝ) * (n - 1))) = 2 * √((n : ℝ) * (n - 1)) - n ∧
    J (n : ℝ) (1 / ((n : ℝ) * (n - 1))) = 0 ∧
    (n : ℝ) * 1 - H (n : ℝ) (1 / ((n : ℝ) * (n - 1))) = 2 * n - 2 * √((n : ℝ) * (n - 1)) ∧
    2 * (n : ℝ) - 2 * √((n : ℝ) * (n - 1)) = 2 / (1 + √(1 - 1 / (n : ℝ))) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := (n : ℝ) with hN
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  set a := √N with ha_def
  set b := √(N - 1) with hb_def
  have ha0 : 0 < a := Real.sqrt_pos.mpr hN0
  have hb0 : 0 < b := Real.sqrt_pos.mpr hN1
  have ha : a ^ 2 = N := Real.sq_sqrt hN0.le
  have hb : b ^ 2 = N - 1 := Real.sq_sqrt hN1.le
  set c := 1 / (N * (N - 1)) with hc
  have hm : (N - 1) * c = 1 / N := by rw [hc]; field_simp
  -- square roots that occur
  have hsq_m : √(1 - (N - 1) * c) = b / a := by
    rw [hm, show 1 - 1 / N = (b / a) ^ 2 by rw [div_pow, ha, hb]; field_simp]
    exact Real.sqrt_sq (by positivity)
  have hsq_c : √(1 - (1 - c)) = 1 / (a * b) := by
    rw [show 1 - (1 - c) = (1 / (a * b)) ^ 2 by
      rw [div_pow, mul_pow, ha, hb, hc]; ring]
    exact Real.sqrt_sq (by positivity)
  have hab : √(N * (N - 1)) = a * b := Real.sqrt_mul hN0.le _
  have hdiv : √(N / (N - 1)) = a / b := Real.sqrt_div hN0.le _
  have hQm : Q ((N - 1) * c) = a / b - 1 := by
    rw [Q, hsq_m]; field_simp
  have hQc : Q (1 - c) = a * b - 1 := by
    rw [Q, hsq_c]; field_simp
  have hH : H N c = 2 * (a * b) - N := by
    rw [H, hQm, hQc]
    have : (N - 1) * (a / b) = a * b := by rw [← hb]; field_simp
    linear_combination this
  have hc_lt_one : c < 1 := by
    rw [hc, div_lt_one (by positivity)]; nlinarith
  have hm_lt_one : (N - 1) * c < 1 := by
    rw [hm, div_lt_one hN0]; linarith
  refine ⟨by positivity, ?_, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc]; apply one_div_lt_one_div_of_lt hN0; nlinarith
  · rw [hQm, hdiv]
  · rw [hQc, hab]
  · rw [hH, hab]
  · have hJ := J_algebra N a b ha0 hb0 ha hb
    rw [← hc] at hJ
    have hc0 : 0 < c := by rw [hc]; exact div_pos one_pos (mul_pos hN0 hN1)
    rw [J, I, integral_Q _ _ hm_lt_one (by linarith), hsq_m, hsq_c, H, hQm, hQc]
    linear_combination hJ
  · rw [hH, hab]; ring
  · rw [hab]
    have hsq1 : √(1 - 1 / N) = b / a := by rw [← hm]; exact hsq_m
    have hden : 1 + b / a = (a + b) / a := by field_simp
    rw [hsq1, hden, div_div_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination (-2 * b) * ha + (-2 * a) * hb

/-- The closed form 2/(1+sqrt(1-1/x)) is antitone on [1, ∞). -/
theorem closed_form_antitone :
    AntitoneOn (fun x : ℝ => 2 / (1 + √(1 - 1 / x))) (Ici 1) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  have hx0 : 0 < x := by linarith
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx0 hxy
  have : √(1 - 1 / x) ≤ √(1 - 1 / y) := Real.sqrt_le_sqrt (by linarith)
  linarith

/-- The closed form tends to 1. -/
theorem closed_form_tendsto :
    Tendsto (fun x : ℝ => 2 / (1 + √(1 - 1 / x))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sqrt
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).add h2
  have h4 := (tendsto_const_nhds (x := (2 : ℝ))).div h3 (by norm_num)
  convert h4 using 2
  norm_num

/-! ### (b) 0.3 δ_0 + 0.7 Lomax(2) -/

/-- Quantile of 0.3 δ_0 + 0.7 Lomax(2), as given in the note. -/
noncomputable def Qb (v : ℝ) : ℝ := if v ≤ 3 / 10 then 0 else √((7 / 10) / (1 - v)) - 1

noncomputable def Hb (n c : ℝ) : ℝ := (n - 1) * Qb ((n - 1) * c) + Qb (1 - c)
noncomputable def Ib (n c : ℝ) : ℝ := ∫ v in ((n - 1) * c)..(1 - c), Qb v
noncomputable def Jb (n c : ℝ) : ℝ := Ib n c - (1 / n - c) * Hb n c

/-- g = sqrt(0.7)/sqrt(1-v) - 1 agrees with Qb on [0.3, 1). -/
noncomputable def g (v : ℝ) : ℝ := √(7 / 10) / √(1 - v) - 1

theorem hasDerivAt_Fb (x : ℝ) (hx : x < 1) :
    HasDerivAt (fun v => -2 * √(7 / 10) * √(1 - v) - v) (g x) x := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hne : (1 - x) ≠ 0 := by linarith
  have h2 := (h1.sqrt hne).const_mul (-2 * √(7 / 10))
  have h3 := h2.sub (hasDerivAt_id x)
  have hs : 0 < √(1 - x) := Real.sqrt_pos.mpr (by linarith)
  have key : -2 * √(7 / 10) * (-1 / (2 * √(1 - x))) - 1 = g x := by unfold g; field_simp
  rw [← key]; exact h3

theorem continuousOn_g (p q : ℝ) (hp : p < 1) (hq : q < 1) : ContinuousOn g (uIcc p q) := by
  intro v hv
  have hv1 : v < 1 := by
    rcases hv with ⟨_, h⟩
    exact lt_of_le_of_lt h (max_lt hp hq)
  apply ContinuousAt.continuousWithinAt
  have hs : √(1 - v) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hc : ContinuousAt (fun v : ℝ => √(1 - v)) v :=
    (continuous_const.sub continuous_id).sqrt.continuousAt
  exact ((continuousAt_const (y := (√(7 / 10) : ℝ))).div hc hs).sub continuousAt_const

theorem Qb_eq_g (v : ℝ) (hv : 3 / 10 ≤ v) (hv1 : v < 1) : Qb v = g v := by
  unfold Qb g
  split_ifs with h
  · have : v = 3 / 10 := le_antisymm h hv
    subst this
    norm_num
  · rw [Real.sqrt_div (by norm_num)]

/-- `decr:prop-closed` (b), n >= 4, c = 1/(0.7 n^2). -/
theorem atom_closed (n : ℕ) (hn : 4 ≤ n) :
    0 < 1 / ((7 / 10) * (n : ℝ) ^ 2) ∧ 1 / ((7 / 10) * (n : ℝ) ^ 2) < 1 / n ∧
    ((n : ℝ) - 1) * (1 / ((7 / 10) * (n : ℝ) ^ 2)) ≤ 3 / 10 ∧
    Qb (((n : ℝ) - 1) * (1 / ((7 / 10) * (n : ℝ) ^ 2))) = 0 ∧
    Qb (1 - 1 / ((7 / 10) * (n : ℝ) ^ 2)) = (7 / 10) * n - 1 ∧
    0 < (7 / 10) * (n : ℝ) - 1 ∧
    Jb (n : ℝ) (1 / ((7 / 10) * (n : ℝ) ^ 2)) = 0 ∧
    (7 / 10) * (n : ℝ) - Hb (n : ℝ) (1 / ((7 / 10) * (n : ℝ) ^ 2)) = 1 := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := (n : ℝ) with hN
  have hN0 : 0 < N := by linarith
  set c := 1 / ((7 / 10) * N ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have hcN : c < 1 / N := by
    rw [hc]; apply one_div_lt_one_div_of_lt hN0; nlinarith
  have hm : (N - 1) * c ≤ 3 / 10 := by
    rw [hc, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  have hc_small : c ≤ 1 / 10 := by
    rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hQm : Qb ((N - 1) * c) = 0 := by unfold Qb; rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
  have hQc : Qb (1 - c) = (7 / 10) * N - 1 := by
    unfold Qb
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by linarith)), sub_sub_cancel,
      show (7 / 10 : ℝ) / c = ((7 / 10) * N) ^ 2 by rw [hc]; field_simp]
    rw [Real.sqrt_sq (by positivity)]
  have hH : Hb N c = (7 / 10) * N - 1 := by rw [Hb, hQm, hQc]; ring
  -- the integral
  have hm_lt : (N - 1) * c < 1 := by linarith
  have hsplit : ∫ v in ((N - 1) * c)..(1 - c), Qb v
      = (∫ v in ((N - 1) * c)..(3 / 10), Qb v) + ∫ v in (3 / 10 : ℝ)..(1 - c), Qb v := by
    symm
    apply integral_add_adjacent_intervals
    · apply ContinuousOn.intervalIntegrable
      apply (continuousOn_const (c := (0 : ℝ))).congr
      intro v hv
      rw [uIcc_of_le hm] at hv
      unfold Qb; rw [ite_eq_left_of_eq_true _ _ (eq_true hv.2)]
    · apply ContinuousOn.intervalIntegrable
      apply (continuousOn_g (3 / 10) (1 - c) (by norm_num) (by linarith)).congr
      intro v hv
      rw [uIcc_of_le (by linarith)] at hv
      exact Qb_eq_g v hv.1 (by linarith [hv.2])
  have hfirst : ∫ v in ((N - 1) * c)..(3 / 10), Qb v = 0 := by
    rw [← intervalIntegral.integral_zero (a := (N - 1) * c) (b := 3 / 10) (μ := MeasureTheory.volume)]
    apply integral_congr
    intro v hv
    rw [uIcc_of_le hm] at hv
    unfold Qb; rw [ite_eq_left_of_eq_true _ _ (eq_true hv.2)]
  have hsecond : ∫ v in (3 / 10 : ℝ)..(1 - c), Qb v
      = (-2 * √(7 / 10) * √(1 - (1 - c)) - (1 - c)) - (-2 * √(7 / 10) * √(1 - 3 / 10) - 3 / 10) := by
    rw [integral_congr (g := g) (fun v hv => by
      rw [uIcc_of_le (by linarith)] at hv
      exact Qb_eq_g v hv.1 (by linarith [hv.2]))]
    apply integral_eq_sub_of_hasDerivAt (f := fun v => -2 * √(7 / 10) * √(1 - v) - v)
    · intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      exact hasDerivAt_Fb x (by linarith [hx.2])
    · exact (continuousOn_g _ _ (by norm_num) (by linarith)).intervalIntegrable
  have hs1 : √(7 / 10) * √(1 - (1 - c)) = 1 / N := by
    rw [sub_sub_cancel, ← Real.sqrt_mul (by norm_num),
      show (7 / 10 : ℝ) * c = (1 / N) ^ 2 by rw [hc]; field_simp]
    exact Real.sqrt_sq (by positivity)
  have hs2 : √(7 / 10 : ℝ) * √(1 - 3 / 10) = 7 / 10 := by
    rw [show (1 : ℝ) - 3 / 10 = 7 / 10 by norm_num]
    exact Real.mul_self_sqrt (by norm_num)
  refine ⟨hc0, hcN, hm, hQm, hQc, by linarith, ?_, ?_⟩
  · rw [Jb, Ib, hsplit, hfirst, hsecond, hH]
    have e1 : -2 * √(7 / 10) * √(1 - (1 - c)) = -2 * (1 / N) := by rw [mul_assoc, hs1]
    have e2 : -2 * √(7 / 10) * √(1 - 3 / 10 : ℝ) = -2 * (7 / 10) := by rw [mul_assoc, hs2]
    rw [e1, e2, hc]
    field_simp
    ring
  · rw [hH]; ring

end HAteam.K4
