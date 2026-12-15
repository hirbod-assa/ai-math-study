/-
ins:thm:T, the numerical line (claims/ins.tex, Theorem ins:thm:T, last sentence; proofs/ins.tex,
"The data of Example ins:ex:AB").  Self-contained (imports Mathlib only).

Objects (all as in the claim text, nothing assumed):
* `Tδ δ z = z^δ / (z^δ + (1-z)^δ)^(1/δ)` (rpow), `T = Tδ (1/2)`;
* `Finv z = -10 log(1 - (1 - e^{-1}) z)` (Example ins:ex:AB), `m = deriv Finv`;
* `AT z = -(deriv (deriv T) z) / deriv T z`  (A_T = -T''/T');
* the tangent equation `deriv T a * (1 - a) = 1 - T a`.

Method.  Substitution `t = √z/√(1-z)` (`tz`), `z = t²/(1+t²)`.  Then
  T = t√(1+t²)/(1+t)²,  T' = (1-t+2t²)(1+t²)√(1+t²)/(2t(1+t)³)  (`hasDerivAt_T`, proved),
  T'' computed by the chain rule (`deriv2_T`), and A_T(z) = (1+t²)N5(t)/Den(t) (rational, `AT_eq`);
  p(z) = 1 - T - (1-z)T' has the sign of Q(t) = 8t⁷+44t⁶+68t⁵+39t⁴+30t³-6t²+2t-1 (`pz_sign`),
  and Q is strictly increasing on [0,∞) (`Q_strictMono`).  So the tangent point is unique in
  (0,1) (with p < 0 before, p > 0 after), and lies at t ∈ [tL,tU] (sign change of Q at two
  16-digit rationals, `norm_num`).  A_T, m and α_a are bounded by monotone rational enclosures;
  e is enclosed by Mathlib's `Real.exp_one_near_20`.

Result (`ins_thm_T_numerics`): 0.06724323 ≤ a < 0.06724324, 11.2447829 ≤ A_T(a) < 11.2447830,
6.6018214970 ≤ m(a) < 6.6018214971, 1.7032849090 ≤ α_a < 1.7032849091.
NOTE: the requested bound 6.6018215 ≤ m(a) is FALSE (m(a) = 6.601821497079…; the claim's
"m(a) = 6.6018215…" is a rounded value).  `m_a_lt` proves m(a) < 6.6018215.
-/
import Mathlib
open Real Set Filter Topology

namespace InsNum

noncomputable def Tδ (δ z : ℝ) : ℝ := z ^ δ / (z ^ δ + (1 - z) ^ δ) ^ (1 / δ)
noncomputable def T : ℝ → ℝ := Tδ (1 / 2)
noncomputable def tz (z : ℝ) : ℝ := √z / √(1 - z)
noncomputable def g (t : ℝ) : ℝ := t * √(1 + t ^ 2) / (1 + t) ^ 2
noncomputable def k (t : ℝ) : ℝ := (1 + t ^ 2) ^ 2 / (2 * t)
noncomputable def g1 (t : ℝ) : ℝ := (1 - t + 2 * t ^ 2) / ((1 + t) ^ 3 * √(1 + t ^ 2))

lemma T_sqrt {z : ℝ} : T z = √z / (√z + √(1 - z)) ^ 2 := by
  unfold T Tδ
  rw [show (1:ℝ) / (1 / 2) = 2 by norm_num, Real.rpow_two, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

lemma sc_facts {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    0 < √z ∧ 0 < √(1 - z) ∧ √z ^ 2 = z ∧ √(1 - z) ^ 2 = 1 - z := by
  refine ⟨Real.sqrt_pos.2 hz.1, Real.sqrt_pos.2 (by linarith [hz.2]), Real.sq_sqrt hz.1.le,
    Real.sq_sqrt (by linarith [hz.2])⟩

lemma r_tz {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : √(1 + tz z ^ 2) = 1 / √(1 - z) := by
  obtain ⟨hs, hc, hs2, hc2⟩ := sc_facts hz
  have : 1 + tz z ^ 2 = (1 / √(1 - z)) ^ 2 := by
    unfold tz
    field_simp
    linarith
  rw [this, Real.sqrt_sq (by positivity)]

lemma T_eq {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : T z = g (tz z) := by
  obtain ⟨hs, hc, hs2, hc2⟩ := sc_facts hz
  rw [T_sqrt, g, r_tz hz]
  unfold tz
  field_simp
  ring

lemma hasDerivAt_tz {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt tz (k (tz z)) z := by
  obtain ⟨hs, hc, hs2, hc2⟩ := sc_facts hz
  have h1 : HasDerivAt (fun x => √x) (1 / (2 * √z)) z := Real.hasDerivAt_sqrt hz.1.ne'
  have h2 : HasDerivAt (fun x => √(1 - x)) ((-1) / (2 * √(1 - z))) z :=
    ((hasDerivAt_id z).const_sub 1).sqrt (by simp; linarith [hz.2])
  have h3 := h1.div h2 hc.ne'
  have e : k (tz z) = (1 / (2 * √z) * √(1 - z) - √z * ((-1) / (2 * √(1 - z)))) / √(1 - z) ^ 2 := by
    unfold k tz
    field_simp
    rw [hs2, hc2]; ring
  rw [e]
  exact h3


lemma r_pos (t : ℝ) : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
lemma r_sq (t : ℝ) : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

lemma hasDerivAt_r (t : ℝ) : HasDerivAt (fun t => √(1 + t ^ 2)) (2 * t / (2 * √(1 + t ^ 2))) t := by
  have := ((hasDerivAt_pow 2 t).const_add 1).sqrt (by positivity)
  convert this using 1
  simp

lemma hasDerivAt_sq1 (t : ℝ) : HasDerivAt (fun t => (1 + t) ^ 2) (2 * (1 + t)) t := by
  convert ((hasDerivAt_id' t).const_add 1).pow 2 using 1
  push_cast; ring

lemma hasDerivAt_g {t : ℝ} (ht : 0 < t) : HasDerivAt g (g1 t) t := by
  have hr := r_pos t
  have hr2 := r_sq t
  have h1 : HasDerivAt (fun t => t * √(1 + t ^ 2)) (1 * √(1 + t ^ 2) + t * (2 * t / (2 * √(1 + t ^ 2)))) t :=
    (hasDerivAt_id' t).mul (hasDerivAt_r t)
  have h3 := h1.div (hasDerivAt_sq1 t) (by positivity)
  have e : g1 t = ((1 * √(1 + t ^ 2) + t * (2 * t / (2 * √(1 + t ^ 2)))) * (1 + t) ^ 2
      - t * √(1 + t ^ 2) * (2 * (1 + t))) / ((1 + t) ^ 2) ^ 2 := by
    unfold g1
    field_simp
    rw [hr2]; ring
  rw [e]
  exact h3

noncomputable def h (t : ℝ) : ℝ := (1 - t + 2 * t ^ 2) * (1 + t ^ 2) * √(1 + t ^ 2) / (2 * t * (1 + t) ^ 3)
noncomputable def Lr (t : ℝ) : ℝ := (4 * t - 1) / (1 - t + 2 * t ^ 2) + 3 * t / (1 + t ^ 2) - 1 / t - 3 / (1 + t)

lemma q2_pos (t : ℝ) : 0 < 1 - t + 2 * t ^ 2 := by nlinarith [sq_nonneg (t - 1/4)]

lemma g1k {t : ℝ} (ht : 0 < t) : g1 t * k t = h t := by
  have hr := r_pos t
  have hr2 := r_sq t
  unfold g1 k h
  field_simp
  rw [hr2]

lemma hasDerivAt_h {t : ℝ} (ht : 0 < t) : HasDerivAt h (h t * Lr t) t := by
  have hr := r_pos t
  have hr2 := r_sq t
  have hq := q2_pos t
  have hP : HasDerivAt (fun t => (1 - t + 2 * t ^ 2) * (1 + t ^ 2)) ((-1 + 4 * t) * (1 + t ^ 2) + (1 - t + 2 * t ^ 2) * (2 * t)) t := by
    have := (((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_pow 2 t).const_mul 2)).mul ((hasDerivAt_pow 2 t).const_add 1)
    convert this using 1; simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; push_cast; ring
  have hD : HasDerivAt (fun t => 2 * t * (1 + t) ^ 3) (2 * (1 + t) ^ 3 + 2 * t * (3 * (1 + t) ^ 2)) t := by
    have := ((hasDerivAt_id' t).const_mul 2).mul (((hasDerivAt_id' t).const_add 1).pow 3)
    convert this using 1; simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; push_cast; ring
  have h3 := (hP.mul (hasDerivAt_r t)).div hD (by positivity)
  have h4 : HasDerivAt h _ t := h3
  convert h4 using 1
  simp only [Pi.mul_apply]
  unfold h Lr
  have hq' := hq.ne'
  have hq'' : 1 - t + t ^ 2 * 2 ≠ 0 := by nlinarith [sq_nonneg (t - 1/4)]
  field_simp
  rw [hr2]; ring

lemma tz_pos {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : 0 < tz z := by
  obtain ⟨hs, hc, -, -⟩ := sc_facts hz
  exact div_pos hs hc

lemma h_pos {t : ℝ} (ht : 0 < t) : 0 < h t := by
  have := r_pos t; have := q2_pos t
  unfold h; positivity

/-- `T'` in the variable `t = √(z/(1-z))` -/
noncomputable def Tp (z : ℝ) : ℝ := h (tz z)

lemma hasDerivAt_T {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt T (Tp z) z := by
  have hc := (hasDerivAt_g (tz_pos hz)).comp z (hasDerivAt_tz hz)
  rw [g1k (tz_pos hz)] at hc
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
  exact T_eq hx

lemma deriv_T_eq : EqOn (deriv T) Tp (Ioo 0 1) := fun _ hz => (hasDerivAt_T hz).deriv

lemma deriv2_T {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    deriv (deriv T) z = h (tz z) * Lr (tz z) * k (tz z) := by
  have hc := (hasDerivAt_h (tz_pos hz)).comp z (hasDerivAt_tz hz)
  have he : deriv T =ᶠ[𝓝 z] (h ∘ tz) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    exact deriv_T_eq hx
  rw [he.deriv_eq, hc.deriv]

/-- `A_T = -T''/T'` -/
noncomputable def AT (z : ℝ) : ℝ := -(deriv (deriv T) z) / deriv T z

noncomputable def N5 (t : ℝ) : ℝ := 1 + 4 * t - 7 * t ^ 2 + 8 * t ^ 3 - 8 * t ^ 4 - 2 * t ^ 5
noncomputable def Den (t : ℝ) : ℝ := 4 * t ^ 5 + 2 * t ^ 4 + 2 * t ^ 2
noncomputable def ATr (t : ℝ) : ℝ := (1 + t ^ 2) * N5 t / Den t

lemma AT_eq {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : AT z = ATr (tz z) := by
  have ht := tz_pos hz
  have hh := h_pos ht
  unfold AT
  rw [deriv2_T hz, deriv_T_eq hz]
  unfold Tp
  set t := tz z
  have hq := (q2_pos t).ne'
  have hq'' : 1 - t + t ^ 2 * 2 ≠ 0 := by nlinarith [sq_nonneg (t - 1/4)]
  have e : -(h t * Lr t * k t) / h t = -(Lr t * k t) := by field_simp
  rw [e]
  unfold Lr k ATr N5 Den
  field_simp
  ring

/-- the tangent-point function `p(z) = 1 - T(z) - (1 - z) T'(z)` -/
noncomputable def pz (z : ℝ) : ℝ := 1 - T z - (1 - z) * deriv T z

noncomputable def Bq (t : ℝ) : ℝ := 2 * t ^ 3 + 4 * t ^ 2 - t + 1
noncomputable def Q (t : ℝ) : ℝ :=
  8 * t ^ 7 + 44 * t ^ 6 + 68 * t ^ 5 + 39 * t ^ 4 + 30 * t ^ 3 - 6 * t ^ 2 + 2 * t - 1

lemma one_sub_eq {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : 1 - z = 1 / (1 + tz z ^ 2) := by
  obtain ⟨hs, hc, hs2, hc2⟩ := sc_facts hz
  unfold tz
  field_simp
  rw [hs2, hc2]; ring

lemma Bq_pos {t : ℝ} (ht : 0 < t) : 0 < Bq t := by
  unfold Bq; nlinarith [sq_nonneg (t - 1/8), pow_pos ht 3]

lemma pz_eq {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    pz z = (2 * tz z * (1 + tz z) ^ 3 - √(1 + tz z ^ 2) * Bq (tz z)) / (2 * tz z * (1 + tz z) ^ 3) := by
  have ht := tz_pos hz
  unfold pz
  rw [deriv_T_eq hz, T_eq hz, one_sub_eq hz]
  unfold Tp g h Bq
  set t := tz z
  field_simp
  ring

lemma Q_factor (t : ℝ) : Q t = (2 * t * (1 + t) ^ 3 - √(1 + t ^ 2) * Bq t) * (2 * t * (1 + t) ^ 3 + √(1 + t ^ 2) * Bq t) := by
  have hr2 := r_sq t
  have : (2 * t * (1 + t) ^ 3 - √(1 + t ^ 2) * Bq t) * (2 * t * (1 + t) ^ 3 + √(1 + t ^ 2) * Bq t)
      = 4 * t ^ 2 * (1 + t) ^ 6 - √(1 + t ^ 2) ^ 2 * Bq t ^ 2 := by ring
  rw [this, hr2]; unfold Q Bq; ring

lemma sign_aux {N D Y : ℝ} (hD : 0 < D) (hY : 0 < Y) :
    (N / D = 0 ↔ N * Y = 0) ∧ (N / D < 0 ↔ N * Y < 0) ∧ (0 < N / D ↔ 0 < N * Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_zero_iff, mul_eq_zero]; simp [hD.ne', hY.ne']
  · constructor
    · intro hh
      have : N < 0 := by
        by_contra hc; push Not at hc; exact absurd hh (not_lt.2 (div_nonneg hc hD.le))
      exact mul_neg_of_neg_of_pos this hY
    · intro hh
      have : N < 0 := by
        by_contra hc; push Not at hc; exact absurd hh (not_lt.2 (mul_nonneg hc hY.le))
      exact div_neg_of_neg_of_pos this hD
  · constructor
    · intro hh
      have : 0 < N := by
        by_contra hc; push Not at hc; exact absurd hh (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hc hD.le))
      exact mul_pos this hY
    · intro hh
      have : 0 < N := by
        by_contra hc; push Not at hc; exact absurd hh (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hc hY.le))
      exact div_pos this hD

lemma pz_sign {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    (pz z = 0 ↔ Q (tz z) = 0) ∧ (pz z < 0 ↔ Q (tz z) < 0) ∧ (0 < pz z ↔ 0 < Q (tz z)) := by
  have ht := tz_pos hz
  have hX : 0 < 2 * tz z * (1 + tz z) ^ 3 := by positivity
  have hY : 0 < 2 * tz z * (1 + tz z) ^ 3 + √(1 + tz z ^ 2) * Bq (tz z) := by
    have := r_pos (tz z); have := Bq_pos ht; positivity
  rw [pz_eq hz, Q_factor]
  exact sign_aux hX hY

lemma Q_strictMono : StrictMonoOn Q (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  have key : Q y - Q x = (y - x) * (8*x^6 + 8*x^5*y + 44*x^5 + 8*x^4*y^2 + 44*x^4*y + 68*x^4
      + 8*x^3*y^3 + 44*x^3*y^2 + 68*x^3*y + 39*x^3 + 8*x^2*y^4 + 44*x^2*y^3 + 68*x^2*y^2 + 39*x^2*y
      + 8*x*y^5 + 44*x*y^4 + 68*x*y^3 + 39*x*y^2 + 8*y^6 + 44*y^5 + 68*y^4 + 39*y^3
      + (30*x^2 + 30*x*y + 30*y^2 - 6*x - 6*y + 2)) := by unfold Q; ring
  have h1 : 0 ≤ 8*x^6 + 8*x^5*y + 44*x^5 + 8*x^4*y^2 + 44*x^4*y + 68*x^4
      + 8*x^3*y^3 + 44*x^3*y^2 + 68*x^3*y + 39*x^3 + 8*x^2*y^4 + 44*x^2*y^3 + 68*x^2*y^2 + 39*x^2*y
      + 8*x*y^5 + 44*x*y^4 + 68*x*y^3 + 39*x*y^2 + 8*y^6 + 44*y^5 + 68*y^4 + 39*y^3 := by positivity
  have h2 : 0 < 30*x^2 + 30*x*y + 30*y^2 - 6*x - 6*y + 2 := by
    nlinarith [sq_nonneg (x + y - 2/15), sq_nonneg (x - y), mul_nonneg hx hy]
  have : 0 < Q y - Q x := by rw [key]; exact mul_pos (by linarith) (by linarith)
  linarith

lemma Q_cont : Continuous Q := by unfold Q; fun_prop

/-- `z = t²/(1+t²)` for `t = tz z` -/
lemma z_of_tz {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : z = tz z ^ 2 / (1 + tz z ^ 2) := by
  obtain ⟨hs, hc, hs2, hc2⟩ := sc_facts hz
  unfold tz
  field_simp
  rw [hs2, hc2]; ring

lemma tz_of {t : ℝ} (ht : 0 < t) : tz (t ^ 2 / (1 + t ^ 2)) = t := by
  have hz : t ^ 2 / (1 + t ^ 2) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  have h1 := z_of_tz hz
  have h2 := tz_pos hz
  set u := tz (t ^ 2 / (1 + t ^ 2))
  have : u ^ 2 = t ^ 2 := by
    field_simp at h1
    nlinarith [h1]
  exact (pow_left_inj₀ h2.le ht.le two_ne_zero).1 this

lemma f_mono {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) : t ^ 2 / (1 + t ^ 2) < u ^ 2 / (1 + u ^ 2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (show 0 < u - t by linarith) (show 0 < u + t by linarith)]

/-- quantile function of the loss of Example ins:ex:AB -/
noncomputable def Finv (z : ℝ) : ℝ := -10 * Real.log (1 - (1 - Real.exp (-1)) * z)

/-- `m = (F⁻¹)'` -/
noncomputable def m (z : ℝ) : ℝ := deriv Finv z

lemma kk_bounds : (1 - 1 / ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20) ≤ 1 - Real.exp (-1)) ∧
    (1 - Real.exp (-1) ≤ 1 - 1 / ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20)) := by
  have h := Real.exp_one_near_20
  rw [abs_le] at h
  have hpos : (0:ℝ) < (363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20 := by norm_num
  rw [Real.exp_neg]
  constructor
  · have : (Real.exp 1)⁻¹ ≤ 1 / ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20) := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hpos (by linarith [h.1])
    linarith
  · have : 1 / ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20) ≤ (Real.exp 1)⁻¹ := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [h.2])
    linarith

lemma m_eq {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    m z = 10 * (1 - Real.exp (-1)) / (1 - (1 - Real.exp (-1)) * z) := by
  set κ := 1 - Real.exp (-1) with hκ
  have hκ0 : 0 < κ := by
    have := (kk_bounds).1; rw [← hκ] at this; exact lt_of_lt_of_le (by norm_num) this
  have hκ1 : κ < 1 := by rw [hκ]; linarith [Real.exp_pos (-1)]
  have hpos : 0 < 1 - κ * z := by nlinarith [hz.1, hz.2]
  have hd : HasDerivAt (fun x => 1 - κ * x) (-κ) z := by
    simpa using ((hasDerivAt_id z).const_mul κ).const_sub 1
  have := (hd.log hpos.ne').const_mul (-10)
  unfold m Finv
  rw [← hκ, this.deriv]
  field_simp

lemma f_le {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) : t ^ 2 / (1 + t ^ 2) ≤ u ^ 2 / (1 + u ^ 2) := by
  rcases htu.lt_or_eq with h | h
  · exact (f_mono ht h).le
  · rw [h]

noncomputable def Ap (t : ℝ) : ℝ := 1 + 4 * t + 8 * t ^ 3
noncomputable def Bp (t : ℝ) : ℝ := 7 * t ^ 2 + 8 * t ^ 4 + 2 * t ^ 5

/-- rational enclosure of the root of `Q` -/
noncomputable abbrev tL : ℝ := 1342487029137631 / 5000000000000000
noncomputable abbrev tU : ℝ := 2684974058275263 / 10000000000000000

lemma ATr_bounds {t : ℝ} (h1 : tL ≤ t) (h2 : t ≤ tU) :
    (11.24478292818552757034 : ℝ) ≤ ATr t ∧ ATr t ≤ 11.24478292818554429257 := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) h1
  have hN : N5 t = Ap t - Bp t := by unfold N5 Ap Bp; ring
  have hA1 : Ap tL ≤ Ap t := by unfold Ap; gcongr
  have hA2 : Ap t ≤ Ap tU := by unfold Ap; gcongr
  have hB1 : Bp tL ≤ Bp t := by unfold Bp; gcongr
  have hB2 : Bp t ≤ Bp tU := by unfold Bp; gcongr
  have hD1 : Den tL ≤ Den t := by unfold Den; gcongr
  have hD2 : Den t ≤ Den tU := by unfold Den; gcongr
  have hs1 : 1 + tL ^ 2 ≤ 1 + t ^ 2 := by gcongr
  have hs2 : 1 + t ^ 2 ≤ 1 + tU ^ 2 := by gcongr
  have hNlo : (0:ℝ) < Ap tL - Bp tU := by norm_num [Ap, Bp]
  have hDpos : 0 < Den t := by unfold Den; positivity
  have hDLpos : 0 < Den tL := by norm_num [Den]
  have hlo : (1 + tL ^ 2) * (Ap tL - Bp tU) ≤ (1 + t ^ 2) * N5 t := by
    rw [hN]; exact mul_le_mul hs1 (by linarith) hNlo.le (by positivity)
  have hhi : (1 + t ^ 2) * N5 t ≤ (1 + tU ^ 2) * (Ap tU - Bp tL) := by
    rw [hN]; exact mul_le_mul hs2 (by linarith) (by linarith) (by positivity)
  have hnum0 : 0 ≤ (1 + t ^ 2) * N5 t := le_trans (by positivity) hlo
  unfold ATr
  constructor
  · calc (11.24478292818552757034 : ℝ) ≤ (1 + tL ^ 2) * (Ap tL - Bp tU) / Den tU := by
          norm_num [Ap, Bp, Den]
      _ ≤ (1 + t ^ 2) * N5 t / Den t := div_le_div₀ hnum0 hlo hDpos hD2
  · calc (1 + t ^ 2) * N5 t / Den t ≤ (1 + tU ^ 2) * (Ap tU - Bp tL) / Den tL :=
          div_le_div₀ (le_trans hnum0 hhi) hhi hDLpos hD1
      _ ≤ 11.24478292818554429257 := by norm_num [Ap, Bp, Den]

lemma m_bounds {a κ : ℝ} (ha1 : tL ^ 2 / (1 + tL ^ 2) ≤ a) (ha2 : a ≤ tU ^ 2 / (1 + tU ^ 2))
    (hk1 : 1 - 1 / ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20) ≤ κ)
    (hk2 : κ ≤ 1 - 1 / ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20)) :
    (6.60182149707909254699 : ℝ) ≤ 10 * κ / (1 - κ * a) ∧
      10 * κ / (1 - κ * a) ≤ 6.60182149707909275065 := by
  have hkL : (0:ℝ) ≤ 1 - 1 / ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20) := by norm_num
  have haL : (0:ℝ) ≤ tL ^ 2 / (1 + tL ^ 2) := by positivity
  have hκ0 : 0 ≤ κ := le_trans hkL hk1
  have ha0 : 0 ≤ a := le_trans haL ha1
  have hm1 : (1 - 1 / ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20)) * (tL ^ 2 / (1 + tL ^ 2))
      ≤ κ * a := mul_le_mul hk1 ha1 haL hκ0
  have hm2 : κ * a ≤ (1 - 1 / ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20)) * (tU ^ 2 / (1 + tU ^ 2)) :=
    mul_le_mul hk2 ha2 ha0 (by norm_num)
  have hU : (0:ℝ) < 1 - (1 - 1 / ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20)) * (tU ^ 2 / (1 + tU ^ 2)) := by
    norm_num
  have hpos : 0 < 1 - κ * a := by linarith
  constructor
  · calc (6.60182149707909254699 : ℝ)
        ≤ 10 * (1 - 1 / ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20))
          / (1 - (1 - 1 / ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20)) * (tL ^ 2 / (1 + tL ^ 2))) := by
          norm_num
      _ ≤ 10 * κ / (1 - κ * a) := div_le_div₀ (by positivity) (by linarith) hpos (by linarith)
  · calc 10 * κ / (1 - κ * a)
        ≤ 10 * (1 - 1 / ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20))
          / (1 - (1 - 1 / ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20)) * (tU ^ 2 / (1 + tU ^ 2))) :=
          div_le_div₀ (by norm_num) (by linarith) hU (by linarith)
      _ ≤ 6.60182149707909275065 := by norm_num

/-- **ins:thm:T, numerical line** (`T = T_{1/2}`, loss of Example ins:ex:AB).  The tangent
point `a` (the unique `a ∈ (0,1)` with `T'(a)(1-a) = 1 - T(a)`; `p < 0` on `(0,a)`, `p > 0` on
`(a,1)`) and the values `A_T(a) = -T''(a)/T'(a)`, `m(a) = (F⁻¹)'(a)`, `α_a = A_T(a)/m(a)`. -/
theorem ins_thm_T_numerics :
    ∃ a : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ deriv T a * (1 - a) = 1 - T a ∧
      (∀ z ∈ Ioo (0:ℝ) 1, deriv T z * (1 - z) = 1 - T z → z = a) ∧
      (∀ z ∈ Ioo 0 a, 1 - T z < deriv T z * (1 - z)) ∧
      (∀ z ∈ Ioo a 1, deriv T z * (1 - z) < 1 - T z) ∧
      (0.06724323 : ℝ) ≤ a ∧ a < 0.06724324 ∧
      (11.2447829 : ℝ) ≤ AT a ∧ AT a < 11.2447830 ∧
      (6.6018214970 : ℝ) ≤ m a ∧ m a < 6.6018214971 ∧
      (1.7032849090 : ℝ) ≤ AT a / m a ∧ AT a / m a < 1.7032849091 := by
  have hQL : Q tL < 0 := by norm_num [Q]
  have hQU : 0 < Q tU := by norm_num [Q]
  obtain ⟨ta, hta, hQa⟩ := intermediate_value_Icc (show tL ≤ tU by norm_num) Q_cont.continuousOn
    (show (0:ℝ) ∈ Icc (Q tL) (Q tU) from ⟨hQL.le, hQU.le⟩)
  have hta0 : 0 < ta := lt_of_lt_of_le (by norm_num) hta.1
  set a := ta ^ 2 / (1 + ta ^ 2) with hadef
  have ha : a ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, by rw [hadef, div_lt_one (by positivity)]; linarith⟩
  have htza : tz a = ta := tz_of hta0
  have hpa : pz a = 0 := (pz_sign ha).1.2 (by rw [htza]; exact hQa)
  -- uniqueness / sign pattern via `t = tz z`
  have key : ∀ z ∈ Ioo (0:ℝ) 1, (z < a ↔ tz z < ta) ∧ (a < z ↔ ta < tz z) := by
    intro z hz
    have hz' := z_of_tz hz
    have ht := tz_pos hz
    constructor
    · constructor
      · intro h; by_contra hc; push Not at hc
        have := f_le hta0.le hc; rw [← hz'] at this; linarith
      · intro h; have := f_mono ht.le h; rw [← hz'] at this; exact this
    · constructor
      · intro h; by_contra hc; push Not at hc
        have := f_le ht.le hc; rw [← hz'] at this; linarith
      · intro h; have := f_mono hta0.le h; rw [← hz'] at this; exact this
  have hTp : ∀ z ∈ Ioo (0:ℝ) 1, (deriv T z * (1 - z) = 1 - T z ↔ pz z = 0) := by
    intro z hz; unfold pz; constructor <;> intro h <;> linarith
  -- numerics
  have hATa : AT a = ATr ta := by rw [AT_eq ha, htza]
  obtain ⟨hAT1, hAT2⟩ := ATr_bounds hta.1 hta.2
  have ha1 : tL ^ 2 / (1 + tL ^ 2) ≤ a := f_le (by norm_num) hta.1
  have ha2 : a ≤ tU ^ 2 / (1 + tU ^ 2) := f_le hta0.le hta.2
  have hma : m a = 10 * (1 - Real.exp (-1)) / (1 - (1 - Real.exp (-1)) * a) := m_eq ha
  obtain ⟨hm1, hm2⟩ := m_bounds ha1 ha2 kk_bounds.1 kk_bounds.2
  rw [← hma] at hm1 hm2
  have hmpos : 0 < m a := lt_of_lt_of_le (by norm_num) hm1
  have hATpos : 0 ≤ AT a := by rw [hATa]; exact le_trans (by norm_num) hAT1
  refine ⟨a, ha, (hTp a ha).2 hpa, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz hzeq
    have hQz : Q (tz z) = 0 := (pz_sign hz).1.1 ((hTp z hz).1 hzeq)
    have : tz z = ta := Q_strictMono.injOn (mem_Ici.2 (tz_pos hz).le) (mem_Ici.2 hta0.le)
      (by rw [hQz, hQa])
    rw [z_of_tz hz, this]
  · intro z hz
    have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1, lt_trans hz.2 ha.2⟩
    have hlt := ((key z hzI).1).1 hz.2
    have : Q (tz z) < 0 := by
      rw [← hQa]; exact Q_strictMono (mem_Ici.2 (tz_pos hzI).le) (mem_Ici.2 hta0.le) hlt
    have := (pz_sign hzI).2.1.2 this
    unfold pz at this; linarith
  · intro z hz
    have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨lt_trans ha.1 hz.1, hz.2⟩
    have hlt := ((key z hzI).2).1 hz.1
    have : 0 < Q (tz z) := by
      rw [← hQa]; exact Q_strictMono (mem_Ici.2 hta0.le) (mem_Ici.2 (tz_pos hzI).le) hlt
    have := (pz_sign hzI).2.2.2 this
    unfold pz at this; linarith
  · exact le_trans (by norm_num) ha1
  · exact lt_of_le_of_lt ha2 (by norm_num)
  · rw [hATa]; exact le_trans (by norm_num) hAT1
  · rw [hATa]; exact lt_of_le_of_lt hAT2 (by norm_num)
  · exact le_trans (by norm_num) hm1
  · exact lt_of_le_of_lt hm2 (by norm_num)
  · calc (1.7032849090 : ℝ) ≤ 11.24478292818552757034 / 6.60182149707909275065 := by norm_num
      _ ≤ AT a / m a := div_le_div₀ hATpos (by rw [hATa]; exact hAT1) hmpos hm2
  · calc AT a / m a ≤ 11.24478292818554429257 / 6.60182149707909254699 :=
          div_le_div₀ (by norm_num) (by rw [hATa]; exact hAT2) (by norm_num) hm1
      _ < 1.7032849091 := by norm_num

/-- the lower bound `6.6018215 ≤ m(a)` asked for is false: `m(a) = 6.60182149707909…` -/
theorem m_a_lt : ∃ a : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ deriv T a * (1 - a) = 1 - T a ∧ m a < 6.6018215 := by
  obtain ⟨a, ha, he, -, -, -, -, -, -, -, -, hm, -, -⟩ := ins_thm_T_numerics
  exact ⟨a, ha, he, lt_trans hm (by norm_num)⟩

end InsNum

#print axioms InsNum.ins_thm_T_numerics
#print axioms InsNum.m_a_lt