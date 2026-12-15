/-
eq:rdu:tk, full analytic shape of w_g(p) = p^g/(p^g+(1-p)^g)^(1/g), g = 71/100 (haiku/tk worker, 11 Dec 2026).
Imports EqBase, EqTK (wTK, strict monotonicity, rational enclosures, n7_fails); the bracket lemmas of
eq_rdu_tk_brackets.lean (G_PL, G_PU, psi_BL, psi_BU) are re-proved here verbatim.
Route (no box covering):
* w' = w L1, w'' = w (L1^2 + L2) proved as HasDerivAt; `L_identity` (Lean-checked):
  L1^2 + L2 = a^2 Gpoly(p, r)/(p^2 q^2 S^2), r = ((1-p)/p)^g, so sign w'' = sign Phi, Phi p = Gpoly p (r p).
* Phi' = Tpoly(p,r)/(p(1-p)); polynomial certificate `cert`: Tpoly + (7/100 + 193/100 p) Gpoly > 0 on
  [0,1] x (0,oo) (Bernstein form), so every zero of Phi is an up-crossing (`Phi_zero_deriv_pos`);
  `cross_left/right` + brackets G_PL, G_PU + IVT: unique p_i in (P_L, P_U), w'' < 0 before, > 0 after.
* psi = 1 - w - (1-p) w' has psi' = -(1-p) w''; increasing on (0,p_i]; no zero on [p_i,1) (MVT + w'
  strictly increasing there); brackets psi_BL, psi_BU + IVT give the unique zero beta.
* envelope wb = w on [0,beta], tangent line through (1,1) after; IsConcEnv, uniqueness of the envelope,
  w < wb on (beta,1), gamma = beta (IsGreatest gammaSet), beta = inf{p : wb affine on [p,1]}; (iv) both
  directions for any envelope; (iii) copied from eq_rdu_tk.lean.  Main theorem: `eq_rdu_tk_all`.
-/
import EqBase
import EqTK
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Set Filter Topology EqBase EqTK

namespace EqRduTkShape

/-! ## first and second logarithmic derivatives -/

noncomputable def S (p : ℝ) : ℝ := p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ)
noncomputable def N (p : ℝ) : ℝ := p ^ ((71/100 : ℝ) - 1) - (1 - p) ^ ((71/100 : ℝ) - 1)
noncomputable def L1 (p : ℝ) : ℝ := 71/100 * p⁻¹ - N p / S p
noncomputable def L2 (p : ℝ) : ℝ :=
  71/100 * (-(p ^ 2)⁻¹) -
    ((((71/100 : ℝ) - 1) * p ^ ((71/100 : ℝ) - 1 - 1) + ((71/100 : ℝ) - 1) * (1 - p) ^ ((71/100 : ℝ) - 1 - 1)) * S p
      - N p * (71/100 * N p)) / S p ^ 2

/-- `w'` -/
noncomputable def w1 (p : ℝ) : ℝ := wTK p * L1 p
/-- `w''` -/
noncomputable def w2 (p : ℝ) : ℝ := wTK p * (L1 p ^ 2 + L2 p)

lemma S_pos' {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < S p := EqTK.S_pos hp0 hp1

lemma N_hasDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt N (((71/100 : ℝ) - 1) * p ^ ((71/100 : ℝ) - 1 - 1) +
      ((71/100 : ℝ) - 1) * (1 - p) ^ ((71/100 : ℝ) - 1 - 1)) p := by
  have hq : (1 - p) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun x : ℝ => x ^ ((71/100 : ℝ) - 1))
      (((71/100 : ℝ) - 1) * p ^ ((71/100 : ℝ) - 1 - 1)) p :=
    Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
  have h3 : HasDerivAt (fun x : ℝ => (1 - x) ^ ((71/100 : ℝ) - 1))
      (-1 * ((71/100 : ℝ) - 1) * (1 - p) ^ ((71/100 : ℝ) - 1 - 1)) p := by
    have := ((hasDerivAt_id p).const_sub 1).rpow_const (p := ((71/100 : ℝ) - 1)) (Or.inl hq)
    simpa using this
  have := h2.sub h3
  unfold N
  convert this using 1
  ring

lemma S_hasDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : HasDerivAt S (71/100 * N p) p := by
  have hq : (1 - p) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun x : ℝ => x ^ (71/100 : ℝ)) (71/100 * p ^ ((71/100 : ℝ) - 1)) p :=
    Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
  have h3 : HasDerivAt (fun x : ℝ => (1 - x) ^ (71/100 : ℝ))
      (-1 * (71/100) * (1 - p) ^ ((71/100 : ℝ) - 1)) p := by
    have := ((hasDerivAt_id p).const_sub 1).rpow_const (p := (71/100 : ℝ)) (Or.inl hq)
    simpa using this
  have := h2.add h3
  unfold S N
  convert this using 1
  ring

lemma L1_hasDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : HasDerivAt L1 (L2 p) p := by
  have h1 := (hasDerivAt_inv hp0.ne').const_mul (71/100 : ℝ)
  have h2 := (N_hasDeriv hp0 hp1).div (S_hasDeriv hp0 hp1) (S_pos' hp0 hp1).ne'
  exact h1.sub h2

lemma wTK_hasDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : HasDerivAt wTK (w1 p) p := by
  have h := (EqTK.G_hasDeriv hp0 hp1).exp
  have hev : wTK =ᶠ[𝓝 p] fun x => Real.exp (EqTK.G x) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    exact EqTK.wTK_eq_exp hx.1 hx.2
  have h' := h.congr_of_eventuallyEq hev
  unfold w1
  convert h' using 1
  rw [EqTK.wTK_eq_exp hp0 hp1]
  unfold L1 N S
  ring

lemma w1_hasDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : HasDerivAt w1 (w2 p) p := by
  have h := (wTK_hasDeriv hp0 hp1).mul (L1_hasDeriv hp0 hp1)
  have e : w1 = wTK * L1 := rfl
  rw [e]
  convert h using 1
  simp only [w2, w1]
  ring

/-! ## the polynomial `Gpoly` (sign of `w''`) -/

/-- same definition as `EqRduTkBrackets.Gpoly` -/
noncomputable def Gpoly (p r : ℝ) : ℝ :=
  2 * p^2 * r^2 + 29/100 * p^2 * r + 71/50 * p * (1-p) * r^2 - 2 * p * (1-p) * r
    - 2059/10000 * (1-p)^2 * r^2 - 7709/5000 * (1-p)^2 * r + 3741/10000 * (1-p)^2

/-- same definition as `EqRduTkBrackets.rTK` -/
noncomputable def rTK (p : ℝ) : ℝ := ((1 - p) / p) ^ (71/100 : ℝ)

lemma rTK_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    rTK p = (1 - p) ^ (71/100 : ℝ) / p ^ (71/100 : ℝ) := by
  unfold rTK; exact Real.div_rpow (by linarith) hp0.le _

lemma rTK_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < rTK p :=
  Real.rpow_pos_of_pos (div_pos (by linarith) hp0) _

/-- the symbolic identity `w'' = w a^2 G / (p^2 q^2 S^2)` (Lean-checked here) -/
theorem L_identity {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    L1 p ^ 2 + L2 p = (p ^ (71/100 : ℝ)) ^ 2 * Gpoly p (rTK p) / (p ^ 2 * (1 - p) ^ 2 * S p ^ 2) := by
  have hq : 0 < 1 - p := by linarith
  have hA : 0 < p ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hB : 0 < (1 - p) ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hq _
  have e1 : p ^ ((71/100 : ℝ) - 1) = p ^ (71/100 : ℝ) / p := Real.rpow_sub_one hp0.ne' _
  have e2 : (1 - p) ^ ((71/100 : ℝ) - 1) = (1 - p) ^ (71/100 : ℝ) / (1 - p) :=
    Real.rpow_sub_one hq.ne' _
  have e3 : p ^ ((71/100 : ℝ) - 1 - 1) = p ^ (71/100 : ℝ) / p / p := by
    rw [Real.rpow_sub_one hp0.ne', e1]
  have e4 : (1 - p) ^ ((71/100 : ℝ) - 1 - 1) = (1 - p) ^ (71/100 : ℝ) / (1 - p) / (1 - p) := by
    rw [Real.rpow_sub_one hq.ne', e2]
  unfold L1 L2 N
  rw [rTK_eq hp0 hp1, e1, e2, e3, e4]
  unfold S Gpoly
  set A := p ^ (71/100 : ℝ)
  set B := (1 - p) ^ (71/100 : ℝ)
  have hAB : 0 < A + B := by linarith
  field_simp
  ring

theorem w2_sign {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (w2 p < 0 ↔ Gpoly p (rTK p) < 0) ∧ (0 < w2 p ↔ 0 < Gpoly p (rTK p)) := by
  have hq : 0 < 1 - p := by linarith
  have hA : 0 < p ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hw : 0 < wTK p := EqTK.wTK_pos hp0 hp1
  have hS := S_pos' hp0 hp1
  have hD : 0 < (p ^ (71/100 : ℝ)) ^ 2 / (p ^ 2 * (1 - p) ^ 2 * S p ^ 2) := by positivity
  have e : w2 p = wTK p * ((p ^ (71/100 : ℝ)) ^ 2 / (p ^ 2 * (1 - p) ^ 2 * S p ^ 2)) *
      Gpoly p (rTK p) := by
    unfold w2; rw [L_identity hp0 hp1]; ring
  have hc : 0 < wTK p * ((p ^ (71/100 : ℝ)) ^ 2 / (p ^ 2 * (1 - p) ^ 2 * S p ^ 2)) := mul_pos hw hD
  rw [e]
  constructor
  · constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  · constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; positivity

/-! ## derivative of `Phi p = Gpoly p (rTK p)` and transversality at its zeros -/

lemma rTK_hasDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt rTK (-(71/100) * rTK p / (p * (1 - p))) p := by
  have hq : 0 < 1 - p := by linarith
  have hu : 0 < (1 - p) / p := div_pos hq hp0
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) / x) ((-1 * p - (1 - p) * 1) / p ^ 2) p := by
    have := ((hasDerivAt_id' p).const_sub 1).div (hasDerivAt_id' p) hp0.ne'
    convert this using 1
  have h2 := h1.rpow_const (p := (71/100 : ℝ)) (Or.inl hu.ne')
  unfold rTK
  convert h2 using 1
  rw [Real.rpow_sub_one hu.ne']
  field_simp
  ring

lemma quad_hasDeriv (a b c x : ℝ) : HasDerivAt (fun x : ℝ => a + b * x + c * (x * x)) (b + 2 * c * x) x := by
  have h := (((hasDerivAt_id' x).const_mul b).const_add a).add
    (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul c)
  convert h using 1
  ring

noncomputable def Phi (p : ℝ) : ℝ := Gpoly p (rTK p)

/-- `T = p q ∂_p Gpoly - g r ∂_r Gpoly` -/
noncomputable def Tpoly (p r : ℝ) : ℝ :=
  -3741/5000 * p^3 * r^2 - 3741/2500 * p^3 * r - 3741/5000 * p^3 - 807411/500000 * p^2 * r^2
    - 59211/500000 * p^2 * r + 3741/2500 * p^2 - 192339/250000 * p * r^2 + 78561/250000 * p * r
    - 3741/5000 * p + 146189/500000 * r^2 + 547339/500000 * r

lemma Phi_hasDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt Phi (Tpoly p (rTK p) / (p * (1 - p))) p := by
  have hq : 0 < 1 - p := by linarith
  have hr := rTK_hasDeriv hp0 hp1
  have h2 := quad_hasDeriv (-2059/10000) (18318/10000) (3741/10000) p
  have h1 := quad_hasDeriv (-15418/10000) (10836/10000) (7482/10000) p
  have h0 := quad_hasDeriv (3741/10000) (-7482/10000) (3741/10000) p
  have h := ((h2.mul (hr.mul hr)).add (h1.mul hr)).add h0
  have e : Phi = fun x => ((-2059/10000 + 18318/10000 * x + 3741/10000 * (x * x)) * (rTK x * rTK x) +
      (-15418/10000 + 10836/10000 * x + 7482/10000 * (x * x)) * rTK x) +
      (3741/10000 + -7482/10000 * x + 3741/10000 * (x * x)) := by
    funext x; unfold Phi Gpoly; ring
  rw [e]
  convert h using 1
  simp only [Pi.mul_apply]
  unfold Tpoly
  field_simp
  ring

lemma E1_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < -(26187*p^3 - 1012650*p^2 + 1292789*p - 493376)/500000 := by
  have hq : 0 ≤ 1 - p := by linarith
  have e : -(26187*p^3 - 1012650*p^2 + 1292789*p - 493376)/500000 =
      15418/15625 * (1-p)^4 + 136143/400000 * 4 * p * (1-p)^3 + 31513/1000000 * 6 * p^2 * (1-p)^2
      + 377/8000 * 4 * p^3 * (1-p) + 3741/10000 * p^4 := by ring
  rw [e]
  have h4 : 0 ≤ p * (1-p)^3 := by positivity
  have h3 : 0 ≤ p^2 * (1-p)^2 := by positivity
  have h2 : 0 ≤ p^3 * (1-p) := by positivity
  rcases eq_or_lt_of_le hp0 with h | h
  · subst h; norm_num
  · have : 0 < p^4 := by positivity
    have : 0 ≤ (1-p)^4 := by positivity
    nlinarith

lemma E2_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < -(26187*p^3 - 1946739*p^2 + 1038517*p - 277965)/1000000 := by
  have hq : 0 ≤ 1 - p := by linarith
  have e : -(26187*p^3 - 1946739*p^2 + 1038517*p - 277965)/1000000 =
      55593/200000 * (1-p)^4 + 73343/4000000 * 4 * p * (1-p)^3 + 83163/1000000 * 6 * p^2 * (1-p)^2
      + 4659/10000 * 4 * p^3 * (1-p) + 29/25 * p^4 := by ring
  rw [e]
  have h4 : 0 ≤ p * (1-p)^3 := by positivity
  have h3 : 0 ≤ p^2 * (1-p)^2 := by positivity
  have h2 : 0 ≤ p^3 * (1-p) := by positivity
  rcases eq_or_lt_of_le hp0 with h | h
  · subst h; norm_num
  · have : 0 < p^4 := by positivity
    have : 0 ≤ (1-p)^4 := by positivity
    nlinarith

/-- polynomial certificate: `T + (7/100 + 193/100 p) Gpoly > 0` for `p ∈ [0,1]`, `r > 0` -/
theorem cert {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 < r) :
    0 < Tpoly p r + (7/100 + 193/100 * p) * Gpoly p r := by
  have e : Tpoly p r + (7/100 + 193/100 * p) * Gpoly p r =
      26187/1000000 * (1-p)^3 + (-(26187*p^3 - 1012650*p^2 + 1292789*p - 493376)/500000) * r
      + (-(26187*p^3 - 1946739*p^2 + 1038517*p - 277965)/1000000) * r^2 := by
    unfold Tpoly Gpoly; ring
  rw [e]
  have h1 := E1_pos hp0 hp1
  have h2 := E2_pos hp0 hp1
  have h0 : 0 ≤ 26187/1000000 * (1-p)^3 := by have : 0 ≤ 1 - p := by linarith
                                              positivity
  have : 0 < (-(26187*p^3 - 1012650*p^2 + 1292789*p - 493376)/500000) * r := mul_pos h1 hr
  have : 0 < (-(26187*p^3 - 1946739*p^2 + 1038517*p - 277965)/1000000) * r^2 := by positivity
  linarith

/-- transversality: at every zero of `Phi` in `(0,1)` the derivative is positive -/
theorem Phi_zero_deriv_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hz : Phi p = 0) :
    0 < Tpoly p (rTK p) / (p * (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  have c := cert hp0.le hp1.le (rTK_pos hp0 hp1)
  unfold Phi at hz
  rw [hz, mul_zero, add_zero] at c
  positivity

/-! ## a function whose zeros are all up-crossings has at most one, and changes sign there -/

lemma local_sign {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt f d x) (hpos : 0 < d) (h0 : f x = 0) :
    ∃ δ > 0, (∀ t, x < t → t < x + δ → 0 < f t) ∧ (∀ t, x - δ < t → t < x → f t < 0) := by
  have hev : ∀ᶠ t in 𝓝[≠] x, 0 < slope f x t := hd.tendsto_slope.eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, h⟩ := hev
  refine ⟨δ, hδ, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
  · have hs := h (show dist t x < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      (show t ∈ ({x}ᶜ : Set ℝ) from ne_of_gt h1)
    rw [slope_def_field, h0, sub_zero] at hs
    rcases div_pos_iff.1 hs with ⟨a, _⟩ | ⟨_, b⟩
    · exact a
    · linarith
  · have hs := h (show dist t x < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      (show t ∈ ({x}ᶜ : Set ℝ) from ne_of_lt h2)
    rw [slope_def_field, h0, sub_zero] at hs
    rcases div_pos_iff.1 hs with ⟨_, b⟩ | ⟨a, _⟩
    · linarith
    · exact a

theorem cross_right {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hz : ∀ x ∈ Ioo a b, f x = 0 → 0 < f' x)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo a b) (h0 : f x0 = 0) : ∀ y ∈ Ioo x0 b, 0 < f y := by
  intro y hy
  by_contra hneg
  push Not at hneg
  obtain ⟨δ, hδ, hR, -⟩ := local_sign (hd x0 hx0) (hz x0 hx0 h0) h0
  set x1 := min (x0 + δ/2) ((x0 + y)/2) with hx1
  have hx1a : x0 < x1 := lt_min (by linarith) (by linarith [hy.1])
  have hx1b : x1 < y := lt_of_le_of_lt (min_le_right _ _) (by linarith [hy.1])
  have hfx1 : 0 < f x1 := hR x1 hx1a (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hcont : ContinuousOn f (Icc x1 y) := fun t ht =>
    (hd t ⟨by linarith [ht.1, hx0.1], by linarith [ht.2, hy.2]⟩).continuousAt.continuousWithinAt
  set K := Icc x1 y ∩ f ⁻¹' (Iic 0) with hK
  have hKc : IsClosed K := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hKne : K.Nonempty := ⟨y, ⟨hx1b.le, le_rfl⟩, hneg⟩
  have hKb : BddBelow K := ⟨x1, fun t ht => ht.1.1⟩
  set z := sInf K
  have hzK : z ∈ K := hKc.csInf_mem hKne hKb
  have hzle : ∀ t ∈ K, z ≤ t := fun t ht => csInf_le hKb ht
  have hfz : f z ≤ 0 := hzK.2
  have hx1z : x1 < z := by
    rcases eq_or_lt_of_le hzK.1.1 with h | h
    · exfalso; rw [← h] at hfz; linarith
    · exact h
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx1z.le
    (hcont.mono (Icc_subset_Icc_right hzK.1.2)) ⟨hfz, hfx1.le⟩
  have hcK : c ∈ K := ⟨⟨hc.1, hc.2.trans hzK.1.2⟩, show f c ≤ 0 by rw [hfc]⟩
  have hcz : c = z := le_antisymm hc.2 (hzle c hcK)
  have hzab : z ∈ Ioo a b := ⟨by linarith [hx0.1], by linarith [hzK.1.2, hy.2]⟩
  have hfz0 : f z = 0 := hcz ▸ hfc
  obtain ⟨δ', hδ', -, hL⟩ := local_sign (hd z hzab) (hz z hzab hfz0) hfz0
  set t := max (z - δ'/2) ((x1 + z)/2) with ht
  have ht1 : t < z := max_lt (by linarith) (by linarith)
  have ht2 : x1 ≤ t := le_trans (by linarith) (le_max_right _ _)
  have hft : f t < 0 := hL t (lt_of_lt_of_le (by linarith) (le_max_left _ _)) ht1
  have : z ≤ t := hzle t ⟨⟨ht2, by linarith [hzK.1.2]⟩, hft.le⟩
  linarith

theorem cross_left {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hz : ∀ x ∈ Ioo a b, f x = 0 → 0 < f' x)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo a b) (h0 : f x0 = 0) : ∀ y ∈ Ioo a x0, f y < 0 := by
  intro y hy
  have hd' : ∀ x ∈ Ioo (-b) (-a), HasDerivAt (fun x => -f (-x)) (f' (-x)) x := by
    intro x hx
    have h1 := (hd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x (hasDerivAt_neg x)
    have h2 := h1.neg
    convert h2 using 1
    · funext z; simp [Function.comp]
    · ring
  have hz' : ∀ x ∈ Ioo (-b) (-a), (fun x => -f (-x)) x = 0 → 0 < f' (-x) := by
    intro x hx h
    exact hz (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by simpa using h)
  have := cross_right hd' hz' (x0 := -x0) ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
    (by simp [h0]) (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simp only [neg_neg] at this
  linarith

/-! ## bracket facts (verbatim from eq_rdu_tk_brackets.lean, EqTK enclosure lemmas) -/

noncomputable def Kf (p r : ℝ) : ℝ := 1 + ((71/100 - 1) * (1-p) + r * (71/100 * (1-p) + p)) / (p * (1 + r))
noncomputable def psi (p : ℝ) : ℝ := 1 - wTK p * Kf p (rTK p)

theorem Kf_mono (p r s : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s) : Kf p r ≤ Kf p s := by
  unfold Kf
  have h1 : 0 < p * (1 + r) := by positivity
  have h2 : 0 < p * (1 + s) := by nlinarith
  rw [add_le_add_iff_left, div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg hp.le (sub_nonneg.2 hrs)]

theorem r_PL : (114598737341735609101/100000000000000000000 : ℝ) ≤ rTK (90433109/200000000 : ℝ) ∧ rTK (90433109/200000000 : ℝ) ≤ (7162421083858475569/6250000000000000000 : ℝ) := by
  unfold rTK
  exact A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem G_PL : Gpoly (90433109/200000000 : ℝ) (rTK (90433109/200000000 : ℝ)) < 0 := by
  obtain ⟨h1, h2⟩ := r_PL
  generalize rTK (90433109/200000000 : ℝ) = r at h1 h2
  unfold Gpoly
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (r - (114598737341735609101/100000000000000000000 : ℝ))]

theorem r_PU : (114598737013268890689/100000000000000000000 : ℝ) ≤ rTK (226082773/500000000 : ℝ) ∧ rTK (226082773/500000000 : ℝ) ≤ (28649684253317222673/25000000000000000000 : ℝ) := by
  unfold rTK
  exact A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem G_PU : 0 < Gpoly (226082773/500000000 : ℝ) (rTK (226082773/500000000 : ℝ)) := by
  obtain ⟨h1, h2⟩ := r_PU
  generalize rTK (226082773/500000000 : ℝ) = r at h1 h2
  unfold Gpoly
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (r - (114598737013268890689/100000000000000000000 : ℝ))]

theorem BL_A : (11961614369806233947/50000000000000000000 : ℝ) ≤ (13338233/100000000 : ℝ) ^ (71/100 : ℝ) ∧ (13338233/100000000 : ℝ) ^ (71/100 : ℝ) ≤ (23923228739612467897/100000000000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem BL_B : (1411489264483105359/1562500000000000000 : ℝ) ≤ (1 - (13338233/100000000 : ℝ)) ^ (71/100 : ℝ) ∧ (1 - (13338233/100000000 : ℝ)) ^ (71/100 : ℝ) ≤ (90335312926918742979/100000000000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem BL_up : wTK (13338233/100000000 : ℝ) ≤ (23923228739612467897/100000000000000000000 : ℝ) / (30162918183372973543/25000000000000000000 : ℝ) :=
  wTK_upper (13338233/100000000 : ℝ) _ _ _ _ (by norm_num) BL_A.1 BL_A.2 BL_B.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
theorem BL_lo : (11961614369806233947/50000000000000000000 : ℝ) / (15081459091686486773/12500000000000000000 : ℝ) ≤ wTK (13338233/100000000 : ℝ) :=
  wTK_lower (13338233/100000000 : ℝ) _ _ _ _ (by norm_num) BL_A.1 BL_A.2 BL_B.2 (by norm_num) (by norm_num) (by norm_num)

theorem r_BL : (377605021087057848623/100000000000000000000 : ℝ) ≤ rTK (13338233/100000000 : ℝ) ∧ rTK (13338233/100000000 : ℝ) ≤ (188802510543528924313/50000000000000000000 : ℝ) := by
  unfold rTK
  exact A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem psi_BL : psi (13338233/100000000 : ℝ) < 0 := by
  unfold psi
  have hw := BL_lo
  have hK := Kf_mono (13338233/100000000 : ℝ) _ _ (by norm_num) (by norm_num) (by norm_num) r_BL.1
  have hKv : Kf (13338233/100000000 : ℝ) (377605021087057848623/100000000000000000000 : ℝ) = (3212778159584663447377487107511/637040705322909086941230315900 : ℝ) := by unfold Kf; norm_num
  rw [hKv] at hK
  have hw0 : (0:ℝ) < (11961614369806233947/50000000000000000000 : ℝ) / (15081459091686486773/12500000000000000000 : ℝ) := by norm_num
  have m : ((11961614369806233947/50000000000000000000 : ℝ) / (15081459091686486773/12500000000000000000 : ℝ)) * (3212778159584663447377487107511/637040705322909086941230315900 : ℝ) > 1 := by norm_num
  nlinarith [mul_le_mul hw hK (by norm_num) (le_trans hw0.le hw)]

theorem BU_A : (1495201804184804057/6250000000000000000 : ℝ) ≤ (133382331/1000000000 : ℝ) ^ (71/100 : ℝ) ∧ (133382331/1000000000 : ℝ) ^ (71/100 : ℝ) ≤ (4784645773391372983/20000000000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem BU_B : (90335312852909090959/100000000000000000000 : ℝ) ≤ (1 - (133382331/1000000000 : ℝ)) ^ (71/100 : ℝ) ∧ (1 - (133382331/1000000000 : ℝ)) ^ (71/100 : ℝ) ≤ (45167656426454545481/50000000000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem BU_up : wTK (133382331/1000000000 : ℝ) ≤ (4784645773391372983/20000000000000000000 : ℝ) / (24130334562562884377/20000000000000000000 : ℝ) :=
  wTK_upper (133382331/1000000000 : ℝ) _ _ _ _ (by norm_num) BU_A.1 BU_A.2 BU_B.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
theorem BU_lo : (1495201804184804057/6250000000000000000 : ℝ) / (120651672812814421897/100000000000000000000 : ℝ) ≤ wTK (133382331/1000000000 : ℝ) :=
  wTK_lower (133382331/1000000000 : ℝ) _ _ _ _ (by norm_num) BU_A.1 BU_A.2 BU_B.2 (by norm_num) (by norm_num) (by norm_num)

theorem r_BU : (377605018767686611927/100000000000000000000 : ℝ) ≤ rTK (133382331/1000000000 : ℝ) ∧ rTK (133382331/1000000000 : ℝ) ≤ (37760501876768661193/10000000000000000000 : ℝ) := by
  unfold rTK
  exact A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem psi_BU : 0 < psi (133382331/1000000000 : ℝ) := by
  unfold psi
  have hw := BU_up
  have hK := Kf_mono (133382331/1000000000 : ℝ) _ _ (by norm_num) (by norm_num) (le_trans (by norm_num) r_BU.1) r_BU.2
  have hKv : Kf (133382331/1000000000 : ℝ) (37760501876768661193/10000000000000000000 : ℝ) = (356975349476383100780292659323/70782300778369764196350898700 : ℝ) := by unfold Kf; norm_num
  rw [hKv] at hK
  have hw0 : 0 ≤ wTK (133382331/1000000000 : ℝ) := le_trans (by norm_num) BU_lo
  have hK1 := Kf_mono (133382331/1000000000 : ℝ) _ _ (by norm_num) (by norm_num) (by norm_num) r_BU.1
  have hKv1 : Kf (133382331/1000000000 : ℝ) (377605018767686611927/100000000000000000000 : ℝ) = (10709260484291493023320573458991/2123469023351092925877188727900 : ℝ) := by unfold Kf; norm_num
  rw [hKv1] at hK1
  have hK0 : 0 ≤ Kf (133382331/1000000000 : ℝ) (rTK (133382331/1000000000 : ℝ)) := le_trans (by norm_num) hK1
  have m : ((4784645773391372983/20000000000000000000 : ℝ) / (24130334562562884377/20000000000000000000 : ℝ)) * (356975349476383100780292659323/70782300778369764196350898700 : ℝ) < 1 := by norm_num
  nlinarith [mul_le_mul hw hK hK0 (by norm_num : (0:ℝ) ≤ (4784645773391372983/20000000000000000000 : ℝ) / (24130334562562884377/20000000000000000000 : ℝ))]


/-! ## (i): the inflection point -/

lemma Phi_cont {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ContinuousOn Phi (Icc a b) := fun x hx =>
  (Phi_hasDeriv (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt

theorem pI_exists : ∃ pi : ℝ, pi ∈ Ioo (90433109/200000000 : ℝ) (226082773/500000000) ∧ Phi pi = 0 ∧
    (∀ x ∈ Ioo 0 pi, Phi x < 0) ∧ (∀ x ∈ Ioo pi 1, 0 < Phi x) := by
  have hL : Phi (90433109/200000000) < 0 := G_PL
  have hU : 0 < Phi (226082773/500000000) := G_PU
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (show (90433109/200000000 : ℝ) ≤ 226082773/500000000 by norm_num)
    (Phi_cont (by norm_num) (by norm_num)) ⟨hL.le, hU.le⟩
  have hc1 : c ≠ 90433109/200000000 := by rintro rfl; linarith
  have hc2 : c ≠ 226082773/500000000 := by rintro rfl; linarith
  have hcI : c ∈ Ioo (90433109/200000000 : ℝ) (226082773/500000000) :=
    ⟨lt_of_le_of_ne hc.1 (Ne.symm hc1), lt_of_le_of_ne hc.2 hc2⟩
  have hc01 : c ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hcI.1], by linarith [hcI.2]⟩
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt Phi (Tpoly x (rTK x) / (x * (1 - x))) x :=
    fun x hx => Phi_hasDeriv hx.1 hx.2
  have hz : ∀ x ∈ Ioo (0:ℝ) 1, Phi x = 0 → 0 < Tpoly x (rTK x) / (x * (1 - x)) :=
    fun x hx h => Phi_zero_deriv_pos hx.1 hx.2 h
  exact ⟨c, hcI, hfc, cross_left hd hz hc01 hfc, cross_right hd hz hc01 hfc⟩

/-- the inflection point `p_i` -/
noncomputable def pI : ℝ := Classical.choose pI_exists

lemma pI_spec : pI ∈ Ioo (90433109/200000000 : ℝ) (226082773/500000000) ∧ Phi pI = 0 ∧
    (∀ x ∈ Ioo 0 pI, Phi x < 0) ∧ (∀ x ∈ Ioo pI 1, 0 < Phi x) := Classical.choose_spec pI_exists

lemma pI_pos : 0 < pI := by linarith [pI_spec.1.1]
lemma pI_lt_one : pI < 1 := by linarith [pI_spec.1.2]

theorem w2_neg {x : ℝ} (hx0 : 0 < x) (hx : x < pI) : w2 x < 0 :=
  (w2_sign hx0 (by linarith [pI_lt_one])).1.2 (pI_spec.2.2.1 x ⟨hx0, hx⟩)

theorem w2_pos {x : ℝ} (hx : pI < x) (hx1 : x < 1) : 0 < w2 x :=
  (w2_sign (by linarith [pI_pos]) hx1).2.2 (pI_spec.2.2.2 x ⟨hx, hx1⟩)

theorem w2_zero_iff {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : w2 x = 0 ↔ x = pI := by
  constructor
  · intro h
    rcases lt_trichotomy x pI with hl | he | hg
    · linarith [w2_neg hx0 hl]
    · exact he
    · linarith [w2_pos hg hx1]
  · rintro rfl
    have e : w2 pI = wTK pI * ((pI ^ (71/100 : ℝ)) ^ 2 / (pI ^ 2 * (1 - pI) ^ 2 * S pI ^ 2)) * Phi pI := by
      unfold w2 Phi; rw [L_identity pI_pos pI_lt_one]; ring
    rw [e, pI_spec.2.1, mul_zero]

lemma wTK_cont : ContinuousOn wTK (Icc 0 1) := by
  unfold wTK
  apply ContinuousOn.div
  · exact (Real.continuous_rpow_const (by norm_num)).continuousOn
  · apply Continuous.continuousOn
    exact ((Real.continuous_rpow_const (by norm_num)).add
      ((Real.continuous_rpow_const (by norm_num)).comp (continuous_const.sub continuous_id))).rpow_const
      (fun x => Or.inr (by norm_num))
  · intro x hx
    have hS : 0 < x ^ (71/100 : ℝ) + (1 - x) ^ (71/100 : ℝ) := by
      rcases eq_or_lt_of_le hx.1 with h | h
      · subst h; simp
      · have := Real.rpow_pos_of_pos h (71/100 : ℝ)
        have := Real.rpow_nonneg (show (0:ℝ) ≤ 1 - x by linarith [hx.2]) (71/100 : ℝ)
        linarith
    exact (Real.rpow_pos_of_pos hS _).ne'

lemma w1_cont {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ContinuousOn w1 (Icc a b) := fun x hx =>
  (w1_hasDeriv (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt

lemma deriv_wTK {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : deriv wTK x = w1 x := (wTK_hasDeriv hx0 hx1).deriv

/-- `w'` is strictly decreasing on `(0,p_i)` -/
theorem w1_anti : StrictAntiOn w1 (Ioo 0 pI) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 pI)
  · intro x hx; exact (w1_hasDeriv hx.1 (by linarith [hx.2, pI_lt_one])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(w1_hasDeriv hx.1 (by linarith [hx.2, pI_lt_one])).deriv]
    exact w2_neg hx.1 hx.2

/-- `w'` is strictly increasing on `[p_i,1)` -/
theorem w1_mono : StrictMonoOn w1 (Ico pI 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico pI 1)
  · intro x hx; exact (w1_hasDeriv (by linarith [hx.1, pI_pos]) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(w1_hasDeriv (by linarith [hx.1, pI_pos]) hx.2).deriv]
    exact w2_pos hx.1 hx.2

theorem concave_part : StrictConcaveOn ℝ (Icc 0 pI) wTK := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 pI)
    (wTK_cont.mono (Icc_subset_Icc_right pI_lt_one.le))
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [deriv_wTK hx.1 (by linarith [hx.2, pI_lt_one]), deriv_wTK hy.1 (by linarith [hy.2, pI_lt_one])]
  exact w1_anti hx hy hxy

theorem convex_part : StrictConvexOn ℝ (Icc pI 1) wTK := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc pI 1)
    (wTK_cont.mono (Icc_subset_Icc_left pI_pos.le))
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [deriv_wTK (by linarith [hx.1, pI_pos]) hx.2, deriv_wTK (by linarith [hy.1, pI_pos]) hy.2]
  exact w1_mono ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy

lemma not_both {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h1 : StrictConvexOn ℝ (Icc a b) f)
    (h2 : StrictConcaveOn ℝ (Icc a b) f) : False := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have c1 := h1.2 ha hb hab.ne (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have c2 := h2.2 ha hb hab.ne (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at c1 c2
  linarith

/-- uniqueness of the inflection point -/
theorem pI_unique {p0 : ℝ} (hp0 : p0 ∈ Icc (0:ℝ) 1) (hc : StrictConcaveOn ℝ (Icc 0 p0) wTK)
    (hv : StrictConvexOn ℝ (Icc p0 1) wTK) : p0 = pI := by
  rcases lt_trichotomy p0 pI with h | h | h
  · exact (not_both h (hv.subset (Icc_subset_Icc_right pI_lt_one.le) (convex_Icc _ _))
      (concave_part.subset (Icc_subset_Icc_left hp0.1) (convex_Icc _ _))).elim
  · exact h
  · exact (not_both h (convex_part.subset (Icc_subset_Icc_right hp0.2) (convex_Icc _ _))
      (hc.subset (Icc_subset_Icc_left pI_pos.le) (convex_Icc _ _))).elim

/-- **(i)** -/
theorem part_i :
    StrictMonoOn wTK (Icc 0 1) ∧
    pI ∈ Ioo (452165545/1000000000 : ℝ) (452165546/1000000000) ∧
    StrictConcaveOn ℝ (Icc 0 pI) wTK ∧ StrictConvexOn ℝ (Icc pI 1) wTK ∧
    (∀ p0 ∈ Icc (0:ℝ) 1, StrictConcaveOn ℝ (Icc 0 p0) wTK → StrictConvexOn ℝ (Icc p0 1) wTK → p0 = pI) ∧
    (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt wTK (w1 x) x ∧ HasDerivAt w1 (w2 x) x) ∧
    (∀ x ∈ Ioo (0:ℝ) pI, w2 x < 0) ∧ (∀ x ∈ Ioo pI 1, 0 < w2 x) := by
  refine ⟨EqTK.wTK_strictMono, ?_, concave_part, convex_part, fun p0 hp0 hc hv => pI_unique hp0 hc hv,
    fun x hx => ⟨wTK_hasDeriv hx.1 hx.2, w1_hasDeriv hx.1 hx.2⟩,
    fun x hx => w2_neg hx.1 hx.2, fun x hx => w2_pos hx.1 hx.2⟩
  have h := pI_spec.1
  constructor <;> [linarith [h.1]; linarith [h.2]]

/-! ## (ii): `beta`, the tangent from `(1,1)`, and the concave envelope -/

/-- `psi = 1 - w - (1-p) w'` -/
noncomputable def psiD (p : ℝ) : ℝ := 1 - wTK p - (1 - p) * w1 p

lemma psiD_hasDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : HasDerivAt psiD (-(1 - p) * w2 p) p := by
  have h := ((hasDerivAt_const p (1:ℝ)).sub (wTK_hasDeriv hp0 hp1)).sub
    (((hasDerivAt_id' p).const_sub 1).mul (w1_hasDeriv hp0 hp1))
  unfold psiD
  convert h using 1
  ring

lemma Kf_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : Kf p (rTK p) = 1 + (1 - p) * L1 p := by
  have hq : 0 < 1 - p := by linarith
  have hA : 0 < p ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hB : 0 < (1 - p) ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hq _
  have e1 : p ^ ((71/100 : ℝ) - 1) = p ^ (71/100 : ℝ) / p := Real.rpow_sub_one hp0.ne' _
  have e2 : (1 - p) ^ ((71/100 : ℝ) - 1) = (1 - p) ^ (71/100 : ℝ) / (1 - p) :=
    Real.rpow_sub_one hq.ne' _
  unfold Kf L1 N S
  rw [rTK_eq hp0 hp1, e1, e2]
  set A := p ^ (71/100 : ℝ)
  set B := (1 - p) ^ (71/100 : ℝ)
  have hAB : 0 < A + B := by linarith
  field_simp
  ring

lemma psiD_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : psiD p = psi p := by
  unfold psiD psi w1; rw [Kf_eq hp0 hp1]; ring

lemma psiD_cont {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ContinuousOn psiD (Icc a b) := fun x hx =>
  (psiD_hasDeriv (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt

lemma pI_gt : (133382331/1000000000 : ℝ) < pI := by linarith [pI_spec.1.1]

/-- `psi` is strictly increasing on `(0, p_i]` -/
theorem psiD_mono : StrictMonoOn psiD (Ioc 0 pI) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 pI)
  · intro x hx; exact (psiD_hasDeriv hx.1 (by linarith [hx.2, pI_lt_one])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(psiD_hasDeriv hx.1 (by linarith [hx.2, pI_lt_one])).deriv]
    have := w2_neg hx.1 hx.2
    have : 0 < 1 - x := by linarith [hx.2, pI_lt_one]
    nlinarith

/-- no zero of `psi` on `[p_i, 1)`: tangent line of a strictly convex function -/
theorem psiD_ne_zero {t : ℝ} (ht : pI ≤ t) (ht1 : t < 1) : psiD t ≠ 0 := by
  intro h
  have ht0 : 0 < t := lt_of_lt_of_le pI_pos ht
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope wTK w1 ht1
    (wTK_cont.mono (Icc_subset_Icc_left ht0.le)) (fun x hx => wTK_hasDeriv (by linarith [hx.1]) hx.2)
  have hlt : w1 t < w1 c := w1_mono ⟨ht, ht1⟩ ⟨by linarith [hc.1], hc.2⟩ hc.1
  rw [EqTK.wTK_one] at hcd
  have hq : 0 < 1 - t := by linarith
  rw [eq_div_iff hq.ne'] at hcd
  unfold psiD at h
  nlinarith

theorem beta_exists : ∃ b : ℝ, b ∈ Ioo (133382330/1000000000 : ℝ) (133382331/1000000000) ∧ psiD b = 0 := by
  have hL : psiD (13338233/100000000) < 0 := by rw [psiD_eq (by norm_num) (by norm_num)]; exact psi_BL
  have hU : 0 < psiD (133382331/1000000000) := by rw [psiD_eq (by norm_num) (by norm_num)]; exact psi_BU
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (show (13338233/100000000 : ℝ) ≤ 133382331/1000000000 by norm_num)
    (psiD_cont (by norm_num) (by norm_num)) ⟨hL.le, hU.le⟩
  have hc1 : c ≠ 13338233/100000000 := by rintro rfl; linarith
  have hc2 : c ≠ 133382331/1000000000 := by rintro rfl; linarith
  refine ⟨c, ⟨?_, lt_of_le_of_ne hc.2 hc2⟩, hfc⟩
  have := lt_of_le_of_ne hc.1 (Ne.symm hc1)
  linarith

noncomputable def beta : ℝ := Classical.choose beta_exists

lemma beta_spec : beta ∈ Ioo (133382330/1000000000 : ℝ) (133382331/1000000000) ∧ psiD beta = 0 :=
  Classical.choose_spec beta_exists

lemma beta_pos : 0 < beta := by linarith [beta_spec.1.1]
lemma beta_lt_pI : beta < pI := by linarith [beta_spec.1.2, pI_gt]
lemma beta_lt_one : beta < 1 := by linarith [beta_lt_pI, pI_lt_one]

/-- `beta` is the unique zero of `psi` in `(0,1)` -/
theorem beta_unique {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : psiD p = 0 ↔ p = beta := by
  constructor
  · intro h
    rcases le_or_gt pI p with hp | hp
    · exact absurd h (psiD_ne_zero hp hp1)
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hg
      · have := psiD_mono ⟨hp0, hp.le⟩ ⟨beta_pos, beta_lt_pI.le⟩ hl
        rw [h, beta_spec.2] at this; exact lt_irrefl _ this
      · have := psiD_mono ⟨beta_pos, beta_lt_pI.le⟩ ⟨hp0, hp.le⟩ hg
        rw [h, beta_spec.2] at this; exact lt_irrefl _ this
  · rintro rfl; exact beta_spec.2

/-- the tangent line at `beta` -/
noncomputable def ell (t : ℝ) : ℝ := wTK beta + w1 beta * (t - beta)

lemma ell_one : ell 1 = 1 := by
  have := beta_spec.2; unfold psiD at this; unfold ell; linarith

/-- tangent above on `[0, beta)` -/
lemma K1 {x : ℝ} (hx0 : 0 ≤ x) (hx : x < beta) : wTK x < ell x := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope wTK w1 hx
    (wTK_cont.mono (Icc_subset_Icc hx0 beta_lt_one.le))
    (fun y hy => wTK_hasDeriv (by linarith [hy.1]) (by linarith [hy.2, beta_lt_one]))
  have hlt : w1 beta < w1 c := w1_anti ⟨by linarith [hc.1], by linarith [hc.2, beta_lt_pI]⟩
    ⟨beta_pos, beta_lt_pI⟩ hc.2
  have hq : 0 < beta - x := by linarith
  rw [eq_div_iff hq.ne'] at hcd
  unfold ell
  nlinarith

/-- tangent above on `(beta, p_i]` -/
lemma K2 {x : ℝ} (hx : beta < x) (hx1 : x ≤ pI) : wTK x < ell x := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope wTK w1 hx
    (wTK_cont.mono (Icc_subset_Icc beta_pos.le (by linarith [pI_lt_one])))
    (fun y hy => wTK_hasDeriv (by linarith [hy.1, beta_pos]) (by linarith [hy.2, pI_lt_one]))
  have hlt : w1 c < w1 beta := w1_anti ⟨beta_pos, beta_lt_pI⟩
    ⟨by linarith [hc.1, beta_pos], by linarith [hc.2]⟩ hc.1
  have hq : 0 < x - beta := by linarith
  rw [eq_div_iff hq.ne'] at hcd
  unfold ell
  nlinarith

/-- tangent above on `[p_i, 1)`, via convexity and `ell 1 = w 1` -/
lemma K3 {x : ℝ} (hx : pI ≤ x) (hx1 : x < 1) : wTK x < ell x := by
  rcases eq_or_lt_of_le hx with h | h
  · subst h; exact K2 beta_lt_pI le_rfl
  · have hpi := K2 beta_lt_pI le_rfl
    set θ := (1 - x) / (1 - pI) with hθ
    have h1p : 0 < 1 - pI := by linarith [pI_lt_one]
    have hθ0 : 0 < θ := div_pos (by linarith) h1p
    have hθ1 : θ < 1 := by rw [div_lt_one h1p]; linarith
    have hcv := convex_part.convexOn.2 (show pI ∈ Icc pI 1 from ⟨le_rfl, pI_lt_one.le⟩)
      (show (1:ℝ) ∈ Icc pI 1 from ⟨pI_lt_one.le, le_rfl⟩) hθ0.le (by linarith : (0:ℝ) ≤ 1 - θ)
      (by ring)
    simp only [smul_eq_mul] at hcv
    have hx_eq : θ * pI + (1 - θ) * 1 = x := by rw [hθ]; field_simp; ring
    rw [hx_eq, EqTK.wTK_one] at hcv
    have hell : ell x = θ * ell pI + (1 - θ) * ell 1 := by
      unfold ell; rw [← hx_eq]; ring
    rw [ell_one] at hell
    have : θ * wTK pI < θ * ell pI := mul_lt_mul_of_pos_left hpi hθ0
    linarith

theorem w_lt_ell {x : ℝ} (hx : beta < x) (hx1 : x < 1) : wTK x < ell x := by
  rcases le_or_gt x pI with h | h
  · exact K2 hx h
  · exact K3 h.le hx1

theorem w_le_ell {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : wTK x ≤ ell x := by
  rcases lt_trichotomy x beta with h | h | h
  · exact (K1 hx0 h).le
  · subst h; unfold ell; simp
  · rcases eq_or_lt_of_le hx1 with h1 | h1
    · subst h1; rw [EqTK.wTK_one, ell_one]
    · exact (w_lt_ell h h1).le

/-- the concave envelope: `w` on `[0, beta]`, the tangent line from `(beta, w beta)` to `(1,1)` after -/
noncomputable def wb (t : ℝ) : ℝ := if t ≤ beta then wTK t else ell t

lemma wb_concave : ConcaveOn ℝ (Icc 0 1) wb := by
  have hcc : ConcaveOn ℝ (Icc 0 pI) wTK := concave_part.concaveOn
  apply concaveOn_of_slope_anti_adjacent (convex_Icc 0 1)
  intro x y z hx hz hxy hyz
  by_cases hzb : z ≤ beta
  · have hyb : y ≤ beta := by linarith
    have hxb : x ≤ beta := by linarith
    simp only [wb, if_pos hzb, if_pos hyb, if_pos hxb]
    exact hcc.slope_anti_adjacent ⟨hx.1, by linarith [beta_lt_pI]⟩ ⟨by linarith [hx.1], by linarith [beta_lt_pI]⟩
      hxy hyz
  · push Not at hzb
    by_cases hyb : y ≤ beta
    · have hxb : x ≤ beta := by linarith
      simp only [wb, if_neg (not_le.2 hzb), if_pos hyb, if_pos hxb]
      have hzy : 0 < z - y := by linarith
      have hyx : 0 < y - x := by linarith
      rcases eq_or_lt_of_le hyb with hyb' | hyb'
      · -- y = beta
        subst hyb'
        have hK := K1 hx.1 hxy
        have e : (ell z - wTK beta) / (z - beta) = w1 beta := by
          unfold ell; field_simp; ring
        rw [e, le_div_iff₀ hyx]
        unfold ell at hK; nlinarith
      · -- y < beta: compare with the slope on [y, beta]
        have hs := hcc.slope_anti_adjacent ⟨hx.1, by linarith [beta_lt_pI]⟩ ⟨beta_pos.le, beta_lt_pI.le⟩
          hxy hyb'
        have hD := K1 (by linarith [hx.1]) hyb'
        have hby : 0 < beta - y := by linarith
        have h2 : (ell z - wTK y) / (z - y) ≤ (wTK beta - wTK y) / (beta - y) := by
          rw [div_le_div_iff₀ hzy hby]
          have e1 : ell z - wTK y = w1 beta * (z - y) + (ell y - wTK y) := by unfold ell; ring
          have e2 : wTK beta - wTK y = w1 beta * (beta - y) + (ell y - wTK y) := by unfold ell; ring
          rw [e1, e2]
          nlinarith
        linarith
    · push Not at hyb
      simp only [wb, if_neg (not_le.2 hzb), if_neg (not_le.2 hyb)]
      have hzy : 0 < z - y := by linarith
      have hyx : 0 < y - x := by linarith
      have e : (ell z - ell y) / (z - y) = w1 beta := by unfold ell; field_simp; ring
      rw [e]
      by_cases hxb : x ≤ beta
      · rw [if_pos hxb, le_div_iff₀ hyx]
        have hK : wTK x ≤ ell x := w_le_ell hx.1 (by linarith [beta_lt_one])
        unfold ell at hK ⊢; nlinarith
      · rw [if_neg hxb]
        have e' : (ell y - ell x) / (y - x) = w1 beta := by unfold ell; field_simp; ring
        rw [e']

lemma w_le_wb {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : wTK s ≤ wb s := by
  unfold wb; split_ifs
  · exact le_rfl
  · exact w_le_ell hs.1 hs.2

lemma wb_min (h : ℝ → ℝ) (hc : ConcaveOn ℝ (Icc 0 1) h) (hw : ∀ s ∈ Icc (0:ℝ) 1, wTK s ≤ h s) :
    ∀ s ∈ Icc (0:ℝ) 1, wb s ≤ h s := by
  intro s hs
  unfold wb; split_ifs with hsb
  · exact hw s hs
  · push Not at hsb
    set θ := (1 - s) / (1 - beta) with hθ
    have h1b : 0 < 1 - beta := by linarith [beta_lt_one]
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hs.2]) h1b.le
    have hθ1 : θ ≤ 1 := by rw [div_le_one h1b]; linarith
    have hx_eq : θ * beta + (1 - θ) * 1 = s := by rw [hθ]; field_simp; ring
    have hcv := hc.2 (show beta ∈ Icc (0:ℝ) 1 from ⟨beta_pos.le, beta_lt_one.le⟩)
      (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨by norm_num, le_rfl⟩) hθ0 (by linarith : (0:ℝ) ≤ 1 - θ) (by ring)
    simp only [smul_eq_mul] at hcv
    rw [hx_eq] at hcv
    have h1 := hw 1 ⟨by norm_num, le_rfl⟩
    have h2 := hw beta ⟨beta_pos.le, beta_lt_one.le⟩
    rw [EqTK.wTK_one] at h1
    have hell : ell s = θ * ell beta + (1 - θ) * ell 1 := by unfold ell; rw [← hx_eq]; ring
    rw [ell_one] at hell
    have hb : ell beta = wTK beta := by unfold ell; ring
    rw [hb] at hell
    have := mul_le_mul_of_nonneg_left h2 hθ0
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - θ)
    linarith

theorem wb_isConcEnv : IsConcEnv wTK wb :=
  ⟨wb_concave, fun s hs => w_le_wb hs, wb_min⟩

/-- the concave envelope is unique on `[0,1]` -/
theorem env_unique {wb' : ℝ → ℝ} (h : IsConcEnv wTK wb') : ∀ s ∈ Icc (0:ℝ) 1, wb' s = wb s := by
  intro s hs
  exact le_antisymm (h.2.2 wb wb_concave (fun t ht => w_le_wb ht) s hs)
    (wb_min wb' h.1 h.2.1 s hs)

lemma wb_eq_w {s : ℝ} (hs : s ≤ beta) : wb s = wTK s := by unfold wb; rw [if_pos hs]
lemma wb_eq_ell {s : ℝ} (hs : beta ≤ s) : wb s = ell s := by
  unfold wb; split_ifs with h
  · have : s = beta := le_antisymm h hs
    subst this; unfold ell; ring
  · rfl

theorem gamma_eq_beta : IsGreatest (gammaSet wTK wb) beta := by
  refine ⟨⟨⟨beta_pos.le, beta_lt_one.le⟩, fun s hs => (wb_eq_w hs.2).symm⟩, ?_⟩
  rintro p ⟨hp, hall⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = (beta + p) / 2 := ⟨_, rfl⟩
  have hs1 : beta < s := by rw [hsd]; linarith
  have hs2 : s < 1 := by rw [hsd]; linarith [hp.2, beta_lt_one]
  have := hall s ⟨by linarith [beta_pos], by rw [hsd]; linarith⟩
  rw [wb_eq_ell hs1.le] at this
  linarith [w_lt_ell hs1 hs2]

theorem beta_eq_inf_affine : IsLeast (betaSet wb) beta := by
  refine ⟨⟨⟨beta_pos.le, beta_lt_one.le⟩, wTK beta - w1 beta * beta, w1 beta, fun s hs => ?_⟩, ?_⟩
  · rw [wb_eq_ell hs.1]; unfold ell; ring
  · rintro p ⟨hp, a, b, hab⟩
    by_contra hlt
    push Not at hlt
    have hpb : p ∈ Icc (0:ℝ) pI := ⟨hp.1, by linarith [beta_lt_pI]⟩
    have hbb : beta ∈ Icc (0:ℝ) pI := ⟨beta_pos.le, beta_lt_pI.le⟩
    have c := concave_part.2 hpb hbb hlt.ne (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num)
      (by norm_num)
    simp only [smul_eq_mul] at c
    have e1 := hab p ⟨le_rfl, hp.2⟩
    have e2 := hab beta ⟨hlt.le, beta_lt_one.le⟩
    have e3 := hab (1/2 * p + 1/2 * beta) ⟨by linarith, by linarith [beta_lt_one]⟩
    rw [wb_eq_w hlt.le] at e1
    rw [wb_eq_w le_rfl] at e2
    rw [wb_eq_w (by linarith)] at e3
    rw [e1, e2, e3] at c
    linarith

/-- **(ii)** -/
theorem part_ii :
    beta ∈ Ioo (133382330/1000000000 : ℝ) (133382331/1000000000) ∧
    (∀ p ∈ Ioo (0:ℝ) 1, 1 - wTK p - (1 - p) * deriv wTK p = 0 ↔ p = beta) ∧
    IsConcEnv wTK wb ∧
    (∀ wb' : ℝ → ℝ, IsConcEnv wTK wb' → ∀ s ∈ Icc (0:ℝ) 1, wb' s = wb s) ∧
    (∀ s ∈ Icc (0:ℝ) beta, wb s = wTK s) ∧
    (∀ s ∈ Icc beta 1, wb s = wTK beta + deriv wTK beta * (s - beta)) ∧
    wTK beta + deriv wTK beta * (1 - beta) = 1 ∧
    (∀ s ∈ Ioo beta 1, wTK s < wb s) ∧
    IsGreatest (gammaSet wTK wb) beta ∧ IsLeast (betaSet wb) beta := by
  refine ⟨beta_spec.1, fun p hp => ?_, wb_isConcEnv, fun wb' h => env_unique h,
    fun s hs => wb_eq_w hs.2, fun s hs => ?_, ?_, fun s hs => ?_, gamma_eq_beta, beta_eq_inf_affine⟩
  · rw [deriv_wTK hp.1 hp.2]; exact beta_unique hp.1 hp.2
  · rw [wb_eq_ell hs.1, deriv_wTK beta_pos beta_lt_one]; rfl
  · rw [deriv_wTK beta_pos beta_lt_one]; have := ell_one; unfold ell at this; exact this
  · rw [wb_eq_ell hs.1.le]; exact w_lt_ell hs.1 hs.2

/-- **(iv)**: for any concave envelope `wb'` of `w_g`, `w_g = wb'` on `[0,1/n]` iff `n ≥ 8` -/
theorem part_iv {wb' : ℝ → ℝ} (henv : IsConcEnv wTK wb') (n : ℕ) (hn : 1 ≤ n) :
    (∀ s ∈ Icc (0:ℝ) (1 / (n:ℝ)), wTK s = wb' s) ↔ 8 ≤ n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro h
    by_contra h8
    push Not at h8
    have hn7 : (n:ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.mp h8
    have h17 : (1:ℝ)/7 ≤ 1 / n := one_div_le_one_div_of_le (by linarith) hn7
    have h1 := h (1/7) ⟨by norm_num, h17⟩
    have h2 := EqTK.n7_fails wb' henv.1 henv.2.1
    linarith
  · intro h8 s hs
    have hn8 : (8:ℝ) ≤ n := by exact_mod_cast h8
    have hs8 : s ≤ 1/8 := le_trans hs.2 (one_div_le_one_div_of_le (by norm_num) hn8)
    have hsb : s ≤ beta := by linarith [beta_spec.1.1]
    rw [env_unique henv s ⟨hs.1, by linarith [beta_lt_one]⟩, wb_eq_w hsb]

/-! ## (iii) -/

lemma rpow_100 {x : ℝ} (hx : 0 ≤ x) : (x ^ (100:ℕ)) ^ (71/100 : ℝ) = x ^ (71:ℕ) := by
  rw [← Real.rpow_natCast x 100, ← Real.rpow_mul hx, ← Real.rpow_natCast x 71]
  norm_num

/-- **(iii)** (copied from eq_rdu_tk.lean) -/
theorem part_iii (ε κ : ℝ) (hε : 0 < ε) : ¬ ∀ s ∈ Icc (0:ℝ) ε, wTK s = κ * s := by
  intro h
  set x := min (min ε 1 / 2) (1 / (3 * |κ| + 3)) with hxdef
  have hk : 0 < 3 * |κ| + 3 := by positivity
  have hx0 : 0 < x := lt_min (by positivity) (by positivity)
  have hx1 : x ≤ 1/2 := (min_le_left _ _).trans (by linarith [min_le_right ε 1])
  have hxe : x ≤ ε := (min_le_left _ _).trans (by linarith [min_le_left ε 1])
  have hxk : x ≤ 1 / (3 * |κ| + 3) := min_le_right _ _
  have hp1 : x ^ 100 ≤ x := pow_le_of_le_one hx0.le (by linarith) (by norm_num)
  have hpos : 0 < x ^ 100 := by positivity
  have heq := h (x ^ 100) ⟨hpos.le, hp1.trans hxe⟩
  -- lower bound w_g(x^100) ≥ x^71 / 3
  have hA : (x ^ (100:ℕ)) ^ (71/100 : ℝ) = x ^ 71 := rpow_100 hx0.le
  have hq : 0 ≤ 1 - x ^ 100 := by linarith
  have hB1 : (1 - x ^ 100) ^ (71/100 : ℝ) ≤ 1 := Real.rpow_le_one hq (by linarith) (by norm_num)
  have hB0 : 0 ≤ (1 - x ^ 100) ^ (71/100 : ℝ) := Real.rpow_nonneg hq _
  have hx71 : x ^ 71 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
  set S := x ^ 71 + (1 - x ^ 100) ^ (71/100 : ℝ)
  have hS0 : 0 < S := by have : 0 < x ^ 71 := by positivity
                         linarith
  have hS2 : S ≤ 2 := by linarith
  have hS3 : S ^ (100/71 : ℝ) ≤ 3 := by
    rw [ginv_eq]
    apply rpow_le _ _ 100 71 (by norm_num) hS0.le (by norm_num)
    calc S ^ 100 ≤ 2 ^ 100 := pow_le_pow_left₀ hS0.le hS2 100
      _ ≤ 3 ^ 71 := by norm_num
  have hSpos : 0 < S ^ (100/71 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have hw : x ^ 71 / 3 ≤ wTK (x ^ 100) := by
    unfold wTK; rw [hA]
    exact div_le_div_of_nonneg_left (by positivity) hSpos hS3
  -- κ x^100 < x^71 / 3
  have hx29 : x ^ 29 ≤ x := pow_le_of_le_one hx0.le (by linarith) (by norm_num)
  have hkx : 3 * |κ| * x < 1 := by
    rw [le_div_iff₀ hk] at hxk; nlinarith [abs_nonneg κ]
  have hkx29 : 3 * |κ| * x ^ 29 < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hx29 (by positivity)) hkx
  have hlt : κ * x ^ 100 < x ^ 71 / 3 := by
    have e : x ^ 100 = x ^ 71 * x ^ 29 := by rw [← pow_add]
    have h71 : 0 < x ^ 71 := by positivity
    calc κ * x ^ 100 ≤ |κ| * x ^ 100 := mul_le_mul_of_nonneg_right (le_abs_self κ) hpos.le
      _ = x ^ 71 * (|κ| * x ^ 29) := by rw [e]; ring
      _ < x ^ 71 * (1/3) := mul_lt_mul_of_pos_left (by linarith) h71
      _ = x ^ 71 / 3 := by ring
  linarith


/-- **eq:rdu:tk**, all four parts (with `pI`, `beta`, `wb` the objects constructed above) -/
theorem eq_rdu_tk_all :
    (StrictMonoOn wTK (Icc 0 1) ∧ pI ∈ Ioo (452165545/1000000000 : ℝ) (452165546/1000000000) ∧
      StrictConcaveOn ℝ (Icc 0 pI) wTK ∧ StrictConvexOn ℝ (Icc pI 1) wTK ∧
      ∀ p0 ∈ Icc (0:ℝ) 1, StrictConcaveOn ℝ (Icc 0 p0) wTK → StrictConvexOn ℝ (Icc p0 1) wTK → p0 = pI) ∧
    (beta ∈ Ioo (133382330/1000000000 : ℝ) (133382331/1000000000) ∧
      (∀ p ∈ Ioo (0:ℝ) 1, 1 - wTK p - (1 - p) * deriv wTK p = 0 ↔ p = beta) ∧
      IsConcEnv wTK wb ∧ (∀ s ∈ Icc (0:ℝ) beta, wb s = wTK s) ∧
      (∀ s ∈ Icc beta 1, wb s = wTK beta + deriv wTK beta * (s - beta)) ∧
      wTK beta + deriv wTK beta * (1 - beta) = 1 ∧ (∀ s ∈ Ioo beta 1, wTK s < wb s) ∧
      IsGreatest (gammaSet wTK wb) beta) ∧
    (∀ ε κ : ℝ, 0 < ε → ¬ ∀ s ∈ Icc (0:ℝ) ε, wTK s = κ * s) ∧
    (∀ wb' : ℝ → ℝ, IsConcEnv wTK wb' → ∀ n : ℕ, 1 ≤ n →
      ((∀ s ∈ Icc (0:ℝ) (1 / (n:ℝ)), wTK s = wb' s) ↔ 8 ≤ n)) := by
  obtain ⟨i1, i2, i3, i4, i5, -, -, -⟩ := part_i
  obtain ⟨j1, j2, j3, -, j5, j6, j7, j8, j9, -⟩ := part_ii
  exact ⟨⟨i1, i2, i3, i4, i5⟩, ⟨j1, j2, j3, j5, j6, j7, j8, j9⟩, fun ε κ h => part_iii ε κ h,
    fun wb' h n hn => part_iv h n hn⟩

end EqRduTkShape

#print axioms EqRduTkShape.L_identity
#print axioms EqRduTkShape.cert
#print axioms EqRduTkShape.part_i
#print axioms EqRduTkShape.part_ii
#print axioms EqRduTkShape.part_iii
#print axioms EqRduTkShape.part_iv
#print axioms EqRduTkShape.eq_rdu_tk_all

