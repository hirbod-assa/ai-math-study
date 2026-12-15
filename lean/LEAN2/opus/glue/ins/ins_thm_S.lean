/-
ins:thm:S (structure of the optimum without (R)), claims/ins.tex l.96-109; proof proofs/ins.tex
"The structure theorem" (Steps 1-6).  This file: Steps 1-5 (the shape) plus optimality and
uniqueness; Step 6 (band count) is in ins_thm_S6.lean.  Verdict CONDITIONAL: the "known facts"
of the document (proofs/ins.tex l.58-60: an optimum G* exists and there is a multiplier
lambda* >= 0 with int G* = Delta and the sign rule (SR)) are the hypothesis `KKT`.

(a) Claim (words).  Standing assumptions, u in C^2 with u'' < 0, (eq4).  The optimum G* exists,
is unique and has multiplier lambda* > 0.  There are 0 <= s0 <= z2 <= a <= z1 < 1 with: G* = 0 on
[0,s0]; G* constant on [z1,1]; G*' = m a.e. on (z2,z1); on (s0,z2) no full-cover piece, G*' = m
a.e. outside Z = {N = 0}, and on Z the slope is G*' = A_T/A_u(W_Delta - G*), i.e.
I*'(x) = 1 - A_T/(A_u m); coinsurance (G*' < m) only where A_u m > A_T.  Deductibles/threefold
contracts are the cases without coinsurance.

(b) Lean objects.  `InsB.Setup` (from ins_thm_T.lean, copied unchanged from codex2/C): T, its
derivative Tp (continuous, > 0 on (0,1), strictly decreasing on (0,b), strictly increasing on
(b,1)), T(1) = 1; u with derivative u' (> 0, strictly decreasing, continuous on (0,inf)); m >= 0
integrable on [0,1] with M = int_0^1 m; w = W_Delta with M < w (consequence of (eq4):
W_Delta - M > W - M >= 0).  `Adm S H` = AC on [0,1], H(0) = 0, 0 <= H' <= m a.e. (the feasible
set without the budget); `Uf` = U; `phi`, `Nf` = phi, N of the document.
`Std S` adds: T'' (`Tpp`) as the derivative of Tp on (0,1) (T twice differentiable);
T'(1-) = +inf (`Tp_top`); u'' (`u2`) as derivative of u' with u'' < 0; the tangent point a in
(0,b) with T'(a)(1-a) = 1 - T(a).  `KKT S` = the known facts: an admissible G with
int G = Delta > 0, lambda >= 0 and (SR) a.e. on (0,1].
A_T z = -Tpp z / Tp z, A_u y = -u2 y / u' y.

(c) Differences.  Existence of (G*, lambda*) with (SR) is a hypothesis (the document cites it as
known).  The point z2 is taken = a (allowed: the statement is existential; on (s0,a) the
description "no full cover, G' = m off Z, slope formula on Z" holds, and N > 0 on [a,z1) is
proved).  T'(0+) > 1 is not used (only needed for the existence of a, which is a hypothesis
`Std.a`, as in Proposition B).  The reduction contract -> G (problem (eqP)) is not formalised.
"Deductible or threefold" is the G-form G' = m 1_{(s0,z1)} a.e. (as in propB_shape).
The proof of Step 4 is simplified: for z in [a,z1), N(z) >= u'(W_Delta-k)(1-z)(q(z1)-q(z)) > 0
(only G <= k and the monotonicity of q are used), so Lemma lem:z and Step 3 are not needed there.
T is used only through the hypotheses listed; Lemma lem:a (signs of p, monotonicity of q) is
proved here from a in (0,b), p(a) = 0 (`p_neg`, `p_pos`, `q_strictMono`).

ALSO IN THIS FILE.
* ins:cor:W, first sentence (`cor_W`): under the hypotheses of Theorem S (with u'' continuous,
  u in C^2) and (W) a.e. on (0,a), with F^{-1}(z) = int_0^z m, the optimum has the
  deductible/threefold G-form.  (The second sentence, DARA => (W), is codex2/C/ins_cor_W.lean.)
* ins:thm:T (i) (`T_i`): u'(y) = alpha e^{-alpha y}, m > 0 on (0,a], A_T/m nonincreasing on
  (0,a], alpha <= alpha_a = A_T(a)/m(a) => deductible/threefold G-form, for every budget Delta
  for which the known facts (KKT) hold, i.e. every premium.  Continuity of m is not needed.
Both are CONDITIONAL on the same known facts (existence of the optimum and multiplier).
-/
import ins_thm_T

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsS
open InsB

/-! ## generic one-variable lemmas -/

lemma ae_ne' (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]

/-- if `f ≤ f x` just right of `x` then `f'(x) ≤ 0` -/
lemma deriv_nonpos_of_right {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : ∀ᶠ y in 𝓝[>] x, f y ≤ f x) : f' ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (by simp)).1 hf.hasDerivWithinAt
  refine le_of_tendsto ht ?_
  filter_upwards [h, self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field]
  simp only [mem_Ioi] at hyx
  exact div_nonpos_iff.mpr (Or.inr ⟨by linarith, by linarith⟩)

/-- a function constant on a set `Z` accumulating at `x` from the right has derivative `0` at `x` -/
lemma deriv_zero_of_flat {f : ℝ → ℝ} {f' x : ℝ} {Z : Set ℝ} (hf : HasDerivAt f f' x)
    (hZ : ∀ y ∈ Z, f y = f x) (hne : (𝓝[Z ∩ Ioi x] x).NeBot) : f' = 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Z ∩ Ioi x) (by simp)).1 hf.hasDerivWithinAt
  have h0 : Tendsto (slope f x) (𝓝[Z ∩ Ioi x] x) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, hZ y hy.1]; simp
  exact tendsto_nhds_unique ht h0

/-- last zero before a negative value -/
lemma cross_down {N : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hN : ContinuousOn N (Icc x y))
    (hx : 0 ≤ N x) (hy : N y < 0) :
    ∃ s ∈ Ico x y, N s = 0 ∧ ∀ t ∈ Ioc s y, N t < 0 := by
  set K := Icc x y ∩ N ⁻¹' Ici 0 with hK
  have hKc : IsClosed K := hN.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hKne : K.Nonempty := ⟨x, ⟨le_rfl, hxy⟩, hx⟩
  have hKb : BddAbove K := ⟨y, fun t ht => ht.1.2⟩
  have hsK : sSup K ∈ K := hKc.csSup_mem hKne hKb
  set s := sSup K with hs
  have hsK1 : s ∈ Icc x y := hsK.1
  have hsK2 : 0 ≤ N s := hsK.2
  have hneg : ∀ t ∈ Ioc s y, N t < 0 := by
    intro t ht
    by_contra h
    push Not at h
    have : t ≤ s := le_csSup hKb ⟨⟨by linarith [hsK1.1, ht.1], ht.2⟩, h⟩
    linarith [ht.1]
  have hsy : s < y := by
    rcases hsK1.2.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h] at hsK2; linarith
  refine ⟨s, ⟨hsK1.1, hsy⟩, le_antisymm ?_ hsK2, hneg⟩
  have hmem : Ioc s y ∈ 𝓝[>] s := Ioc_mem_nhdsGT hsy
  have hc : ContinuousWithinAt N (Ioi s) s :=
    (hN s hsK1).mono_of_mem_nhdsWithin
      (mem_of_superset hmem (fun t ht => ⟨by linarith [hsK1.1, ht.1], ht.2⟩))
  exact le_of_tendsto hc (by filter_upwards [hmem] with t ht; exact (hneg t ht).le)

/-- first zero after a negative value -/
lemma cross_up {N : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hN : ContinuousOn N (Icc x y))
    (hx : N x < 0) (hy : 0 ≤ N y) :
    ∃ s ∈ Ioc x y, N s = 0 ∧ ∀ t ∈ Ico x s, N t < 0 := by
  set K := Icc x y ∩ N ⁻¹' Ici 0 with hK
  have hKc : IsClosed K := hN.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hKne : K.Nonempty := ⟨y, ⟨hxy, le_rfl⟩, hy⟩
  have hKb : BddBelow K := ⟨x, fun t ht => ht.1.1⟩
  have hsK : sInf K ∈ K := hKc.csInf_mem hKne hKb
  set s := sInf K with hs
  have hsK1 : s ∈ Icc x y := hsK.1
  have hsK2 : 0 ≤ N s := hsK.2
  have hneg : ∀ t ∈ Ico x s, N t < 0 := by
    intro t ht
    by_contra h
    push Not at h
    have : s ≤ t := csInf_le hKb ⟨⟨ht.1, by linarith [hsK1.2, ht.2]⟩, h⟩
    linarith [ht.2]
  have hxs : x < s := by
    rcases hsK1.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hsK2; linarith
  refine ⟨s, ⟨hxs, hsK1.2⟩, le_antisymm ?_ hsK2, hneg⟩
  have hmem : Ico x s ∈ 𝓝[<] s := Ico_mem_nhdsLT hxs
  have hc : ContinuousWithinAt N (Iio s) s :=
    (hN s hsK1).mono_of_mem_nhdsWithin
      (mem_of_superset hmem (fun t ht => ⟨ht.1, by linarith [hsK1.2, ht.2]⟩))
  exact le_of_tendsto hc (by filter_upwards [hmem] with t ht; exact (hneg t ht).le)

/-! ## extra standing assumptions and the known facts -/

/-- standing assumptions beyond `Setup` used by Theorem S -/
structure Std (S : Setup) where
  Tpp : ℝ → ℝ
  hTpp : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt S.Tp (Tpp z) z
  Tp_top : Tendsto S.Tp (𝓝[<] 1) atTop
  u2 : ℝ → ℝ
  hu2 : ∀ y, 0 < y → HasDerivAt S.u' (u2 y) y
  u2_neg : ∀ y, 0 < y → u2 y < 0
  a : ℝ
  ha0 : 0 < a
  hab : a < S.b
  ha : S.Tp a * (1 - a) = 1 - S.T a

/-- the known facts (existence of an optimum with a multiplier satisfying the sign rule) -/
structure KKT (S : Setup) where
  G : ℝ → ℝ
  lam : ℝ
  Δ : ℝ
  adm : Adm S G
  lam_nn : 0 ≤ lam
  Δ_pos : 0 < Δ
  budget : ∫ z in (0:ℝ)..1, G z = Δ
  SR : ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 →
    (Nf S G lam z < 0 → deriv G z = 0) ∧ (0 < Nf S G lam z → deriv G z = S.m z)

variable {S : Setup}

/-! ## the weighting function -/

lemma Tp_b_le_left {x : ℝ} (hx : x ∈ Ioo (0:ℝ) S.b) : S.Tp S.b ≤ S.Tp x := by
  have hb : S.b ∈ Ioo (0:ℝ) 1 := ⟨S.hb0, S.hb1⟩
  have hc : ContinuousAt S.Tp S.b := S.Tp_cont.continuousAt (isOpen_Ioo.mem_nhds hb)
  have ht : Tendsto S.Tp (𝓝[<] S.b) (𝓝 (S.Tp S.b)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hx.2] with t ht
  exact (S.Tp_anti hx ⟨hx.1.trans ht.1, ht.2⟩ ht.1).le

lemma Tp_b_le_right {x : ℝ} (hx : x ∈ Ioo S.b 1) : S.Tp S.b ≤ S.Tp x := by
  have hb : S.b ∈ Ioo (0:ℝ) 1 := ⟨S.hb0, S.hb1⟩
  have hc : ContinuousAt S.Tp S.b := S.Tp_cont.continuousAt (isOpen_Ioo.mem_nhds hb)
  have ht : Tendsto S.Tp (𝓝[>] S.b) (𝓝 (S.Tp S.b)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hx.1] with t ht
  exact (S.Tp_mono ⟨ht.1, ht.2.trans hx.2⟩ hx ht.2).le

lemma Tp_anti' : StrictAntiOn S.Tp (Ioc 0 S.b) := by
  intro x hx y hy hxy
  rcases hy.2.lt_or_eq with h | h
  · exact S.Tp_anti ⟨hx.1, hxy.trans h⟩ ⟨hx.1.trans hxy, h⟩ hxy
  · rw [h]
    have hxb : x < S.b := h ▸ hxy
    have hm : (x + S.b)/2 ∈ Ioo (0:ℝ) S.b := ⟨by linarith [hx.1], by linarith⟩
    exact lt_of_le_of_lt (Tp_b_le_left hm) (S.Tp_anti ⟨hx.1, hxb⟩ hm (by linarith))

lemma Tp_mono' : StrictMonoOn S.Tp (Ico S.b 1) := by
  intro x hx y hy hxy
  rcases hx.1.lt_or_eq with h | h
  · exact S.Tp_mono ⟨h, hx.2⟩ ⟨h.trans hxy, hy.2⟩ hxy
  · rw [← h]
    have hby : S.b < y := h ▸ hxy
    have hm : (S.b + y)/2 ∈ Ioo S.b 1 := ⟨by linarith, by linarith [hy.2]⟩
    exact lt_of_le_of_lt (Tp_b_le_right hm) (S.Tp_mono hm ⟨hby, hy.2⟩ (by linarith))

/-- `p(z) = 1 - T(z) - (1-z) T'(z)` -/
noncomputable def pf (S : Setup) (z : ℝ) : ℝ := 1 - S.T z - (1 - z) * S.Tp z
/-- `q(z) = (1 - T(z))/(1 - z)` -/
noncomputable def qf (S : Setup) (z : ℝ) : ℝ := (1 - S.T z) / (1 - z)

lemma p_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ S.b) : pf S x < pf S y := by
  have hy1 : y < 1 := lt_of_le_of_lt hy S.hb1
  have hI : Icc x y ⊆ Ioo (0:ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope S.T S.Tp hxy
    (S.T_cont.mono (fun t ht => ⟨(hI ht).1.le, (hI ht).2.le⟩))
    (fun t ht => S.T_der t (hI (Ioo_subset_Icc_self ht)))
  have h1 : S.Tp c < S.Tp x :=
    Tp_anti' ⟨hx, by linarith [hxy]⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ hc.1
  have h2 : S.Tp y < S.Tp x := Tp_anti' ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy
  have e : S.T y - S.T x = S.Tp c * (y - x) := by
    rw [hcd, div_mul_cancel₀ _ (sub_ne_zero.2 hxy.ne')]
  have m1 := mul_pos (sub_pos.2 hxy) (sub_pos.2 h1)
  have m2 := mul_pos (sub_pos.2 hy1) (sub_pos.2 h2)
  unfold pf
  nlinarith

lemma p_pos_right {z : ℝ} (hz : S.b ≤ z) (hz1 : z < 1) : 0 < pf S z := by
  have hz0 : 0 < z := lt_of_lt_of_le S.hb0 hz
  have hTi : IntervalIntegrable S.Tp volume z 1 :=
    (Tp_int S).mono_set (by rw [uIcc_of_le hz1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hz0.le le_rfl)
  have hi : IntervalIntegrable (fun t => S.Tp t - S.Tp z) volume z 1 := hTi.sub intervalIntegrable_const
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hi
    (fun t ht => sub_pos.2 (Tp_mono' ⟨hz, hz1⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1)) hz1
  rw [intervalIntegral.integral_sub hTi intervalIntegrable_const, int_Tp S hz0 hz1.le,
    intervalIntegral.integral_const] at hpos
  simp only [smul_eq_mul] at hpos
  unfold pf; linarith

section tangent
variable (R : Std S)

lemma p_a : pf S R.a = 0 := by unfold pf; linarith [R.ha]

lemma p_neg {z : ℝ} (hz0 : 0 < z) (hz : z < R.a) : pf S z < 0 := by
  have := p_lt hz0 hz R.hab.le; rw [p_a R] at this; exact this

lemma p_pos {z : ℝ} (hz : R.a < z) (hz1 : z < 1) : 0 < pf S z := by
  rcases le_or_gt z S.b with h | h
  · have := p_lt R.ha0 hz h; rwa [p_a R] at this
  · exact p_pos_right h.le hz1

lemma q_strictMono : StrictMonoOn (qf S) (Ico R.a 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico R.a 1)
  · intro z hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1, R.ha0], hz.2⟩
    have hne : (1:ℝ) - z ≠ 0 := by linarith [hz.2]
    exact ((continuousAt_const.sub (S.T_der z hz').continuousAt).div
      (continuousAt_const.sub continuousAt_id) hne).continuousWithinAt
  · intro z hz
    rw [interior_Ico] at hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1, R.ha0], hz.2⟩
    have hne : (1:ℝ) - z ≠ 0 := by linarith [hz.2]
    have hd0 := ((hasDerivAt_const z (1:ℝ)).sub (S.T_der z hz')).div
      ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id' z)) hne
    have hd : HasDerivAt (qf S) (pf S z / (1 - z)^2) z := by
      have e : pf S z / (1 - z)^2 = ((0 - S.Tp z) * (1 - z) - (1 - S.T z) * (0 - 1)) / (1 - z)^2 := by
        unfold pf; ring
      rw [e]; exact hd0
    rw [hd.deriv]
    exact div_pos (p_pos R hz.1 hz.2) (by positivity)

lemma q_mul {z : ℝ} (hz : z < 1) : (1 - z) * qf S z = 1 - S.T z := by
  unfold qf; field_simp [show (1:ℝ) - z ≠ 0 by linarith]

end tangent

/-! ## the multiplier function -/

section KKTsec
variable (K : KKT S)

lemma G_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    K.G y - K.G x = ∫ t in x..y, deriv K.G t := by
  have hac : AbsolutelyContinuousOnInterval K.G x y :=
    K.adm.1.mono (by rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  exact hac.integral_deriv_eq_sub.symm

lemma G_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : K.G x ≤ K.G y := by
  have e := G_sub K hx hxy hy
  have h0 : 0 ≤ ∫ t in x..y, deriv K.G t := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hxy ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [K.adm.2.2, ae_ne_zero] with t ht h0 htI
    exact (ht ⟨lt_of_le_of_ne (hx.trans htI.1) (Ne.symm h0), htI.2.trans hy⟩).1
  linarith

lemma G_const {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (h0 : ∀ᵐ t, t ∈ Ioo x y → deriv K.G t = 0) : K.G y = K.G x := by
  have e := G_sub K hx hxy hy
  have : ∫ t in x..y, deriv K.G t = ∫ t in x..y, (0:ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h0, ae_ne' y] with t ht hty htm
    rw [uIoc_of_le hxy] at htm
    exact ht ⟨htm.1, lt_of_le_of_ne htm.2 hty⟩
  simp only [intervalIntegral.integral_zero] at this
  linarith

lemma G_nonneg {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ K.G z := (K.adm.bounds S hz).1

lemma wealth_pos {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : 0 < S.w - K.G z := K.adm.wealth S hz

include K in
lemma w_pos : 0 < S.w := by
  have := wealth_pos K (z := 0) ⟨le_rfl, zero_le_one⟩
  have h0 := G_nonneg K (z := 0) ⟨le_rfl, zero_le_one⟩
  linarith

lemma phi_cont : ContinuousOn (phi S K.G K.lam) (Ioo 0 1) := by
  show ContinuousOn (fun z => K.lam - S.u' (S.w - K.G z) * S.Tp z) (Ioo 0 1)
  exact continuousOn_const.sub (((K.adm.cont_u' S).mono Ioo_subset_Icc_self).mul S.Tp_cont)

lemma phi_ii {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (phi S K.G K.lam) volume x y :=
  (phi_int S K.adm K.lam).mono_set (by
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc hx hy)

lemma N_hasDeriv {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (Nf S K.G K.lam) (-phi S K.G K.lam z) z := by
  have hi := phi_ii K (x := z) (y := 1) ⟨hz.1.le, hz.2.le⟩ ⟨zero_le_one, le_rfl⟩
  have hc := phi_cont K
  exact intervalIntegral.integral_hasDerivAt_left hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo z hz) (hc.continuousAt (isOpen_Ioo.mem_nhds hz))

lemma N_cont : ContinuousOn (Nf S K.G K.lam) (Icc 0 1) := by
  have := (Nf_ac S K.adm K.lam).continuousOn
  rwa [uIcc_of_le zero_le_one] at this

lemma N_one : Nf S K.G K.lam 1 = 0 := by simp [Nf]

lemma N_sub {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Nf S K.G K.lam x - Nf S K.G K.lam y = ∫ t in x..y, phi S K.G K.lam t := by
  unfold Nf
  rw [← intervalIntegral.integral_add_adjacent_intervals (phi_ii K hx hy)
    (phi_ii K hy ⟨zero_le_one, le_rfl⟩)]
  ring

/-- `u'(w - G t) ≤ u'(w - c)` when `G t ≤ c` -/
lemma u'_le {t c : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hc : 0 < S.w - c) (hle : K.G t ≤ c) :
    S.u' (S.w - K.G t) ≤ S.u' (S.w - c) :=
  S.u'_anti.antitoneOn (show S.w - c ∈ Ioi 0 from hc) (show S.w - K.G t ∈ Ioi 0 from wealth_pos K ht)
    (by linarith)

lemma G_flat_of_N_neg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hN : ∀ t ∈ Ioo x y, Nf S K.G K.lam t < 0) : K.G y = K.G x := by
  refine G_const K hx hxy hy ?_
  filter_upwards [K.SR] with t ht htI
  exact (ht ⟨lt_of_le_of_lt hx htI.1, (htI.2.trans_le hy).le⟩).1 (hN t htI)

lemma all_neg_false (hN : ∀ t ∈ Ioo (0:ℝ) 1, Nf S K.G K.lam t < 0) : False := by
  have hz0 : ∀ z ∈ Icc (0:ℝ) 1, K.G z = 0 := by
    intro z hz
    rw [G_flat_of_N_neg K le_rfl hz.1 hz.2 (fun t ht => hN t ⟨ht.1, ht.2.trans_le hz.2⟩), K.adm.2.1]
  have : ∫ z in (0:ℝ)..1, K.G z = ∫ z in (0:ℝ)..1, (0:ℝ) :=
    intervalIntegral.integral_congr (fun z hz => by rw [uIcc_of_le zero_le_one] at hz; exact hz0 z hz)
  rw [K.budget, intervalIntegral.integral_zero] at this
  linarith [K.Δ_pos]

/-- `N(x) < 0` when `phi < 0` on `(x,1)` -/
lemma N_neg_of {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (h : ∀ t ∈ Ioo x 1, phi S K.G K.lam t < 0) :
    Nf S K.G K.lam x < 0 := by
  have hi := (phi_ii K (x := x) (y := 1) ⟨hx.1, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩).neg
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun t ht => by simp [h t ht]) hx.2
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at this
  unfold Nf; linarith

section std
variable (R : Std S)

include R in
/-- Step 1 (first half): `N < 0` near `1`. -/
lemma N_neg_near_one : ∃ δ ∈ Ioo (0:ℝ) 1, ∀ z ∈ Ico δ 1, Nf S K.G K.lam z < 0 := by
  have hw := w_pos K
  have hu'w : 0 < S.u' S.w := S.u'_pos _ hw
  have hev := R.Tp_top.eventually_gt_atTop (K.lam / S.u' S.w)
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (1/2:ℝ) < 1 by norm_num)).1 hev
  refine ⟨max l (1/2), ⟨by positivity, max_lt hl (by norm_num)⟩, fun z hz => ?_⟩
  refine N_neg_of K ⟨le_trans (by positivity) hz.1, hz.2⟩ (fun t ht => ?_)
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1, hz.1, le_max_right l (1/2)], ht.2.le⟩
  have h1 : K.lam / S.u' S.w < S.Tp t :=
    hsub ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt hz.1 ht.1), ht.2⟩
  have h2 : S.u' S.w ≤ S.u' (S.w - K.G t) :=
    S.u'_anti.antitoneOn (show S.w - K.G t ∈ Ioi 0 from wealth_pos K htI) (show S.w ∈ Ioi 0 from hw)
      (by linarith [G_nonneg K htI])
  have hTp : 0 < S.Tp t := S.Tp_pos t ⟨by linarith [ht.1, hz.1, le_max_right l (1/2)], ht.2⟩
  have h3 : K.lam < S.Tp t * S.u' S.w := by rwa [div_lt_iff₀ hu'w] at h1
  have h4 := mul_le_mul_of_nonneg_right h2 hTp.le
  show K.lam - S.u' (S.w - K.G t) * S.Tp t < 0
  nlinarith

include R in
/-- Step 1: the flat top `[z1,1]`. -/
lemma step1 : ∃ z1 ∈ Ioo (0:ℝ) 1, Nf S K.G K.lam z1 = 0 ∧
    (∀ t ∈ Ioo z1 1, Nf S K.G K.lam t < 0) ∧ (∀ t ∈ Icc z1 1, K.G t = K.G z1) := by
  obtain ⟨δ, hδ, hneg⟩ := N_neg_near_one K R
  have hx : ∃ x ∈ Icc (0:ℝ) δ, 0 ≤ Nf S K.G K.lam x := by
    by_contra h
    push Not at h
    exact all_neg_false K (fun t ht => if htd : t ≤ δ then h t ⟨ht.1.le, htd⟩
      else hneg t ⟨(not_le.1 htd).le, ht.2⟩)
  obtain ⟨x, hxI, hxN⟩ := hx
  obtain ⟨s, hs, hs0, hsneg⟩ := cross_down hxI.2
    ((N_cont K).mono (Icc_subset_Icc hxI.1 hδ.2.le)) hxN (hneg δ ⟨le_rfl, hδ.2⟩)
  have hneg' : ∀ t ∈ Ioo s 1, Nf S K.G K.lam t < 0 := fun t ht =>
    if htd : t ≤ δ then hsneg t ⟨ht.1, htd⟩ else hneg t ⟨(not_le.1 htd).le, ht.2⟩
  have hs1 : s < 1 := by linarith [hs.2, hδ.2]
  have hspos : 0 < s := by
    rcases (hxI.1.trans hs.1).lt_or_eq with h | h
    · exact h
    · exfalso; exact all_neg_false K (fun t ht => hneg' t ⟨by rw [← h]; exact ht.1, ht.2⟩)
  refine ⟨s, ⟨hspos, hs1⟩, hs0, hneg', fun t ht => ?_⟩
  exact G_flat_of_N_neg K hspos.le ht.1 ht.2 (fun r hr => hneg' r ⟨hr.1, hr.2.trans_le ht.2⟩)

/-- the multiplier is positive -/
lemma lam_pos : 0 < K.lam := by
  rcases K.lam_nn.lt_or_eq with h | h
  · exact h
  exfalso
  apply all_neg_false K
  intro z hz
  refine N_neg_of K ⟨hz.1.le, hz.2⟩ (fun t ht => ?_)
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1, ht.1], ht.2.le⟩
  have h1 := S.u'_pos _ (wealth_pos K htI)
  have h2 := S.Tp_pos t ⟨by linarith [hz.1, ht.1], ht.2⟩
  show K.lam - S.u' (S.w - K.G t) * S.Tp t < 0
  rw [← h]; nlinarith [mul_pos h1 h2]

lemma N_top_eq {z1 : ℝ} (hz1 : z1 ∈ Ioo (0:ℝ) 1) (hflat : ∀ t ∈ Icc z1 1, K.G t = K.G z1) :
    Nf S K.G K.lam z1 = K.lam * (1 - z1) - S.u' (S.w - K.G z1) * (1 - S.T z1) := by
  have hTi : IntervalIntegrable S.Tp volume z1 1 :=
    (Tp_int S).mono_set (by
      rw [uIcc_of_le hz1.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hz1.1.le le_rfl)
  unfold Nf
  rw [intervalIntegral.integral_congr (g := fun t => K.lam - S.u' (S.w - K.G z1) * S.Tp t)
    (fun t ht => by
      rw [uIcc_of_le hz1.2.le] at ht
      show K.lam - S.u' (S.w - K.G t) * S.Tp t = _
      rw [hflat t ht])]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hTi.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, int_Tp S hz1.1 hz1.2.le]
  simp only [smul_eq_mul]
  ring

/-- Step 2: `z1 ≥ a`. -/
lemma step2 {z1 : ℝ} (hz1 : z1 ∈ Ioo (0:ℝ) 1) (hN0 : Nf S K.G K.lam z1 = 0)
    (hneg : ∀ t ∈ Ioo z1 1, Nf S K.G K.lam t < 0) (hflat : ∀ t ∈ Icc z1 1, K.G t = K.G z1) :
    R.a ≤ z1 := by
  have hd := N_hasDeriv K hz1
  have hφ : 0 ≤ phi S K.G K.lam z1 := by
    have := deriv_nonpos_of_right hd (by
      filter_upwards [Ioo_mem_nhdsGT hz1.2] with y hy; rw [hN0]; exact (hneg y hy).le)
    linarith
  have he := N_top_eq K hz1 hflat
  rw [hN0] at he
  have hU := S.u'_pos _ (wealth_pos K ⟨hz1.1.le, hz1.2.le⟩)
  have e : (1 - z1) * phi S K.G K.lam z1 = S.u' (S.w - K.G z1) * pf S z1 := by
    unfold phi pf; linear_combination (-1:ℝ) * he
  have h0 : 0 ≤ (1 - z1) * phi S K.G K.lam z1 := mul_nonneg (by linarith [hz1.2]) hφ
  rw [e] at h0
  have hp : 0 ≤ pf S z1 := (mul_nonneg_iff_of_pos_left hU).1 h0
  by_contra h
  push Not at h
  linarith [p_neg R hz1.1 h]

/-- Step 4 (simplified): `N > 0` on `[a, z1)`. -/
lemma N_pos_mid {z1 : ℝ} (hz1 : z1 ∈ Ioo (0:ℝ) 1) (hN0 : Nf S K.G K.lam z1 = 0)
    (hflat : ∀ t ∈ Icc z1 1, K.G t = K.G z1) {z : ℝ} (hz : z ∈ Ico R.a z1) :
    0 < Nf S K.G K.lam z := by
  set U := S.u' (S.w - K.G z1) with hUdef
  have hz0 : 0 < z := lt_of_lt_of_le R.ha0 hz.1
  have hzI : z ∈ Icc (0:ℝ) 1 := ⟨hz0.le, by linarith [hz.2, hz1.2]⟩
  have hz1I : z1 ∈ Icc (0:ℝ) 1 := ⟨hz1.1.le, hz1.2.le⟩
  have hU : 0 < U := S.u'_pos _ (wealth_pos K hz1I)
  have he := N_top_eq K hz1 hflat
  rw [hN0] at he
  have hsub := N_sub K hzI hz1I
  rw [hN0, sub_zero] at hsub
  have hI : Icc z z1 ⊆ Ioo (0:ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hz1.2]⟩
  have hTi : IntervalIntegrable S.Tp volume z z1 :=
    (S.Tp_cont.mono hI).intervalIntegrable_of_Icc hz.2.le
  have hFTC : ∫ t in z..z1, S.Tp t = S.T z1 - S.T z :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by rw [uIcc_of_le hz.2.le] at ht; exact S.T_der t (hI ht)) hTi
  have hlow : ∫ t in z..z1, (K.lam - U * S.Tp t) ≤ ∫ t in z..z1, phi S K.G K.lam t := by
    refine intervalIntegral.integral_mono_on hz.2.le
      (intervalIntegrable_const.sub (hTi.const_mul _)) (phi_ii K hzI hz1I) ?_
    intro t ht
    have htI : t ∈ Icc (0:ℝ) 1 := ⟨(hI ht).1.le, (hI ht).2.le⟩
    have h1 := u'_le K htI (wealth_pos K hz1I) (G_mono K htI.1 ht.2 hz1I.2)
    have h2 := (S.Tp_pos t (hI ht)).le
    show K.lam - U * S.Tp t ≤ K.lam - S.u' (S.w - K.G t) * S.Tp t
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hTi.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hFTC, smul_eq_mul] at hlow
  have hq := q_strictMono R ⟨hz.1, by linarith [hz.2, hz1.2]⟩ ⟨le_trans hz.1 hz.2.le, hz1.2⟩ hz.2
  have e1 := q_mul (S := S) hz1.2
  have e2 := q_mul (S := S) (show z < 1 by linarith [hz.2, hz1.2])
  have h1z : (0:ℝ) < 1 - z1 := by linarith [hz1.2]
  have hlamq : K.lam = U * qf S z1 := by
    apply mul_right_cancel₀ h1z.ne'
    linear_combination (-1:ℝ) * he - U * e1
  have hkey : K.lam * (z1 - z) - U * (S.T z1 - S.T z) = U * ((1 - z) * (qf S z1 - qf S z)) := by
    linear_combination (z1 - z) * hlamq - U * e1 + U * e2
  have hpos : 0 < U * ((1 - z) * (qf S z1 - qf S z)) :=
    mul_pos hU (mul_pos (by linarith [hz.2, hz1.2]) (sub_pos.2 hq))
  linarith

lemma N_a_nonneg {z1 : ℝ} (hz1 : z1 ∈ Ioo (0:ℝ) 1) (hN0 : Nf S K.G K.lam z1 = 0)
    (hflat : ∀ t ∈ Icc z1 1, K.G t = K.G z1) (ha1 : R.a ≤ z1) : 0 ≤ Nf S K.G K.lam R.a := by
  rcases ha1.lt_or_eq with h | h
  · exact (N_pos_mid K R hz1 hN0 hflat ⟨le_rfl, h⟩).le
  · rw [h, hN0]

/-- Step 3: no interior full-cover piece where `T` is concave. -/
lemma no_full_cover {s1 s2 : ℝ} (hs1 : 0 < s1) (h12 : s1 < s2) (hs2 : s2 ≤ S.b)
    (hN1 : Nf S K.G K.lam s1 = 0) (hN2 : Nf S K.G K.lam s2 = 0)
    (hneg : ∀ t ∈ Ioo s1 s2, Nf S K.G K.lam t < 0) : False := by
  have hb1 := S.hb1
  have hs1I : s1 ∈ Ioo (0:ℝ) 1 := ⟨hs1, by linarith⟩
  have hflat : ∀ t ∈ Icc s1 s2, K.G t = K.G s1 := fun t ht =>
    G_flat_of_N_neg K hs1.le ht.1 (by linarith [ht.2]) (fun r hr => hneg r ⟨hr.1, hr.2.trans_le ht.2⟩)
  have hφ : 0 ≤ phi S K.G K.lam s1 := by
    have := deriv_nonpos_of_right (N_hasDeriv K hs1I) (by
      filter_upwards [Ioo_mem_nhdsGT h12] with y hy; rw [hN1]; exact (hneg y hy).le)
    linarith
  have hU := S.u'_pos _ (wealth_pos K ⟨hs1.le, hs1I.2.le⟩)
  have hpos : ∀ t ∈ Ioo s1 s2, 0 < phi S K.G K.lam t := by
    intro t ht
    have hT : S.Tp t < S.Tp s1 :=
      Tp_anti' ⟨hs1, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1
    have hG : K.G t = K.G s1 := hflat t ⟨ht.1.le, ht.2.le⟩
    have e : phi S K.G K.lam t - phi S K.G K.lam s1 = S.u' (S.w - K.G s1) * (S.Tp s1 - S.Tp t) := by
      unfold phi; rw [hG]; ring
    nlinarith [mul_pos hU (sub_pos.2 hT)]
  have hI := intervalIntegral.intervalIntegral_pos_of_pos_on
    (phi_ii K ⟨hs1.le, hs1I.2.le⟩ ⟨by linarith, by linarith⟩) hpos h12
  rw [← N_sub K ⟨hs1.le, hs1I.2.le⟩ ⟨by linarith, by linarith⟩, hN1, hN2] at hI
  simp at hI

/-- Step 5: at most one full-cover piece below `a`, and it starts at `0`. -/
lemma step5 (hNa : 0 ≤ Nf S K.G K.lam R.a) :
    ∃ s0 ∈ Icc (0:ℝ) R.a, (∀ t ∈ Ioo 0 s0, Nf S K.G K.lam t < 0) ∧
      (∀ t ∈ Icc s0 R.a, 0 ≤ Nf S K.G K.lam t) := by
  have ha1 : R.a < 1 := R.hab.trans S.hb1
  set K0 := {s ∈ Icc (0:ℝ) R.a | ∀ t ∈ Icc s R.a, 0 ≤ Nf S K.G K.lam t} with hK0
  have haK : R.a ∈ K0 :=
    ⟨⟨R.ha0.le, le_rfl⟩, fun t ht => by rw [le_antisymm ht.2 ht.1]; exact hNa⟩
  have hbdd : BddBelow K0 := ⟨0, fun s hs => hs.1.1⟩
  set s0 := sInf K0 with hs0def
  have hs0a : s0 ≤ R.a := csInf_le hbdd haK
  have hs00 : 0 ≤ s0 := le_csInf ⟨_, haK⟩ (fun s hs => hs.1.1)
  have hright : ∀ t ∈ Ioc s0 R.a, 0 ≤ Nf S K.G K.lam t := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨_, haK⟩ ht.1
    exact hs.2 t ⟨hst.le, ht.2⟩
  have hnn : ∀ t ∈ Icc s0 R.a, 0 ≤ Nf S K.G K.lam t := by
    intro t ht
    rcases ht.1.lt_or_eq with h | h
    · exact hright t ⟨h, ht.2⟩
    · rw [← h]
      rcases hs0a.lt_or_eq with h' | h'
      · have hc : ContinuousWithinAt (Nf S K.G K.lam) (Ioi s0) s0 :=
          ((N_cont K) s0 ⟨hs00, by linarith⟩).mono_of_mem_nhdsWithin
            (mem_of_superset (Ioo_mem_nhdsGT (show s0 < 1 by linarith))
              (fun r hr => ⟨by linarith [hr.1], hr.2.le⟩))
        exact ge_of_tendsto hc (by filter_upwards [Ioc_mem_nhdsGT h'] with r hr; exact hright r hr)
      · rw [h']; exact hNa
  refine ⟨s0, ⟨hs00, hs0a⟩, fun t ht => ?_, hnn⟩
  by_contra hcon
  push Not at hcon
  have htK : t ∉ K0 := fun h => by linarith [csInf_le hbdd h, ht.2]
  have hex : ∃ t' ∈ Icc t R.a, Nf S K.G K.lam t' < 0 := by
    by_contra h
    push Not at h
    exact htK ⟨⟨ht.1.le, by linarith [ht.2]⟩, h⟩
  obtain ⟨t', ht'I, ht'N⟩ := hex
  have ht's0 : t' < s0 := by
    by_contra h
    push Not at h
    linarith [hnn t' ⟨h, ht'I.2⟩]
  have htt' : t < t' := lt_of_le_of_ne ht'I.1 (fun h => by rw [h] at hcon; linarith)
  have hcI : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → ContinuousOn (Nf S K.G K.lam) (Icc x y) :=
    fun x y hx hy => (N_cont K).mono (Icc_subset_Icc hx hy)
  obtain ⟨s1, hs1, hN1, hneg1⟩ :=
    cross_down htt'.le (hcI t t' ht.1.le (by linarith)) hcon ht'N
  obtain ⟨s2, hs2, hN2, hneg2⟩ :=
    cross_up ht's0.le (hcI t' s0 (by linarith [ht.1]) (by linarith)) ht'N (hnn s0 ⟨le_rfl, hs0a⟩)
  refine no_full_cover K (s1 := s1) (s2 := s2) (by linarith [ht.1, hs1.1])
    (by linarith [hs1.2, hs2.1]) (by linarith [hs2.2, R.hab]) hN1 hN2 (fun r hr => ?_)
  rcases le_or_gt r t' with h | h
  · exact hneg1 r ⟨hr.1, h⟩
  · exact hneg2 r ⟨h.le, hr.2⟩

/-- Step 5 (slope on `Z`): a.e. on `{N = 0}`, `G' · A_u(w - G) = A_T`. -/
lemma slope_on_Z : ∀ᵐ z, z ∈ Ioo (0:ℝ) 1 → Nf S K.G K.lam z = 0 →
    deriv K.G z * (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) = -R.Tpp z / S.Tp z := by
  set Z := {z ∈ Ioo (0:ℝ) 1 | Nf S K.G K.lam z = 0} with hZ
  set E1 := {x ∈ Z | 𝓝[Z ∩ Ioi x] x = ⊥} with hE1d
  have hE1 : E1.Countable := countable_setOfPred_isolated_right_within
  set Z' := Z \ E1 with hZ'
  set E2 := {x ∈ Z' | 𝓝[Z' ∩ Ioi x] x = ⊥} with hE2d
  have hE2 : E2.Countable := countable_setOfPred_isolated_right_within
  have hphi : ∀ x ∈ Z', phi S K.G K.lam x = 0 := by
    intro x hx
    have hd := N_hasDeriv K hx.1.1
    have := deriv_zero_of_flat hd (Z := Z) (fun y hy => by rw [hy.2, hx.1.2])
      (Filter.neBot_iff.2 (fun h => hx.2 ⟨hx.1, h⟩))
    linarith
  have hdiff := K.adm.1.ae_differentiableAt
  filter_upwards [hE1.ae_notMem volume, hE2.ae_notMem volume, hdiff] with x hx1 hx2 hx3 hxI hxN
  have hxZ : x ∈ Z := ⟨hxI, hxN⟩
  have hxZ' : x ∈ Z' := ⟨hxZ, hx1⟩
  have hGd : HasDerivAt K.G (deriv K.G x) x :=
    (hx3 (by rw [uIcc_of_le zero_le_one]; exact ⟨hxI.1.le, hxI.2.le⟩)).hasDerivAt
  have hwx := wealth_pos K ⟨hxI.1.le, hxI.2.le⟩
  have hψ : HasDerivAt (fun z => S.u' (S.w - K.G z) * S.Tp z)
      (R.u2 (S.w - K.G x) * (0 - deriv K.G x) * S.Tp x + S.u' (S.w - K.G x) * R.Tpp x) x :=
    (((R.hu2 _ hwx).comp x ((hasDerivAt_const x S.w).sub hGd)).mul (R.hTpp x hxI))
  have hval : ∀ y ∈ Z', S.u' (S.w - K.G y) * S.Tp y = S.u' (S.w - K.G x) * S.Tp x := by
    intro y hy
    have h1 := hphi y hy
    have h2 := hphi x hxZ'
    unfold phi at h1 h2
    linarith
  have h0 := deriv_zero_of_flat hψ (Z := Z') hval (Filter.neBot_iff.2 (fun h => hx2 ⟨hxZ', h⟩))
  have hu := S.u'_pos _ hwx
  have hT := S.Tp_pos x hxI
  rw [mul_div_assoc', div_eq_div_iff hu.ne' hT.ne']
  linear_combination h0

/-- coinsurance (`G' < m`) on `Z` only where `A_u m > A_T` -/
lemma coins_only_where : ∀ᵐ z, z ∈ Ioo (0:ℝ) 1 → Nf S K.G K.lam z = 0 → deriv K.G z < S.m z →
    -R.Tpp z / S.Tp z < (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) * S.m z := by
  filter_upwards [slope_on_Z K R] with z h hz hN hlt
  rw [← h hz hN]
  have hw := wealth_pos K ⟨hz.1.le, hz.2.le⟩
  have hAu : 0 < -R.u2 (S.w - K.G z) / S.u' (S.w - K.G z) :=
    div_pos (by linarith [R.u2_neg _ hw]) (S.u'_pos _ hw)
  nlinarith

end std

/-! ## sufficiency of the sign rule (general form), optimality and uniqueness -/

theorem K_suff {H : ℝ → ℝ} (hH : Adm S H) (hI : K.Δ ≤ ∫ z in (0:ℝ)..1, H z) :
    Uf S H + ∫ z in (0:ℝ)..1, Efun S K.G H z * S.Tp z ≤ Uf S K.G := by
  have hG := K.adm
  have hlam := K.lam_nn
  have hI' : ∫ z in (0:ℝ)..1, K.G z ≤ ∫ z in (0:ℝ)..1, H z := by rw [K.budget]; exact hI
  have hGi : IntervalIntegrable K.G volume 0 1 := ii_Icc (hG.contOn S)
  have hHi : IntervalIntegrable H volume 0 1 := ii_Icc (hH.contOn S)
  have hint : ∫ z in (0:ℝ)..1, Nf S K.G K.lam z * (deriv H z - deriv K.G z) ≤ 0 := by
    have h0 : 0 ≤ ∫ z in (0:ℝ)..1, -(Nf S K.G K.lam z * (deriv H z - deriv K.G z)) := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
      filter_upwards [ae_restrict_Icc (z := 1)
        (P := fun x => 0 ≤ -(Nf S K.G K.lam x * (deriv H x - deriv K.G x)))
        (by
          filter_upwards [hH.2.2, K.SR] with x h1 h2 hx
          obtain ⟨hH0, hHm⟩ := h1 hx
          rcases lt_trichotomy (Nf S K.G K.lam x) 0 with hn | hn | hn
          · rw [(h2 hx).1 hn]; nlinarith
          · rw [hn]; simp
          · rw [(h2 hx).2 hn]; nlinarith) le_rfl] with x hx
      exact hx
    rw [intervalIntegral.integral_neg] at h0
    linarith
  have hphi : ∫ z in (0:ℝ)..1, phi S K.G K.lam z * (H z - K.G z) ≤ 0 := by
    rw [ibp S hG hH K.lam]; exact hint
  have hA : ∫ z in (0:ℝ)..1, (S.u' (S.w - K.G z) * S.Tp z) * (K.G z - H z) ≤ 0 := by
    have hpi : IntervalIntegrable (fun z => phi S K.G K.lam z * (H z - K.G z)) volume 0 1 :=
      (phi_int S hG K.lam).mul_continuousOn (by
        rw [uIcc_of_le zero_le_one]; exact (hH.contOn S).sub (hG.contOn S))
    have hli : IntervalIntegrable (fun z => K.lam * (K.G z - H z)) volume 0 1 :=
      (hGi.sub hHi).const_mul K.lam
    have e : ∀ z, (S.u' (S.w - K.G z) * S.Tp z) * (K.G z - H z)
        = K.lam * (K.G z - H z) + phi S K.G K.lam z * (H z - K.G z) := by
      intro z; unfold phi; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add hli hpi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hGi hHi]
    nlinarith [mul_nonneg hlam (sub_nonneg.mpr hI')]
  have hEi : IntervalIntegrable (fun z => Efun S K.G H z * S.Tp z) volume 0 1 :=
    ii_mul_Tp S (Efun_cont S hG hH)
  have hUH := Uf_int S hH
  have hUG := Uf_int S hG
  have hpsi : IntervalIntegrable (fun z => (S.u' (S.w - K.G z) * S.Tp z) * (K.G z - H z)) volume 0 1 := by
    have : IntervalIntegrable (fun z => (S.u' (S.w - K.G z) * (K.G z - H z)) * S.Tp z) volume 0 1 :=
      ii_mul_Tp S ((hG.cont_u' S).mul ((hG.contOn S).sub (hH.contOn S)))
    have e : (fun z => (S.u' (S.w - K.G z) * S.Tp z) * (K.G z - H z))
        = fun z => (S.u' (S.w - K.G z) * (K.G z - H z)) * S.Tp z := by funext z; ring
    rw [e]; exact this
  have eq : ∀ z, S.u (S.w - H z) * S.Tp z + Efun S K.G H z * S.Tp z
      = S.u (S.w - K.G z) * S.Tp z + (S.u' (S.w - K.G z) * S.Tp z) * (K.G z - H z) := by
    intro z; unfold Efun; ring
  calc Uf S H + ∫ z in (0:ℝ)..1, Efun S K.G H z * S.Tp z
      = ∫ z in (0:ℝ)..1, (S.u (S.w - H z) * S.Tp z + Efun S K.G H z * S.Tp z) :=
        (intervalIntegral.integral_add hUH hEi).symm
    _ = ∫ z in (0:ℝ)..1, (S.u (S.w - K.G z) * S.Tp z + (S.u' (S.w - K.G z) * S.Tp z) * (K.G z - H z)) := by
        refine intervalIntegral.integral_congr (fun z _ => eq z)
    _ = Uf S K.G + ∫ z in (0:ℝ)..1, (S.u' (S.w - K.G z) * S.Tp z) * (K.G z - H z) :=
        intervalIntegral.integral_add hUG hpsi
    _ ≤ Uf S K.G := by linarith

lemma Efun_int_nonneg {H : ℝ → ℝ} (hH : Adm S H) :
    0 ≤ ∫ z in (0:ℝ)..1, Efun S K.G H z * S.Tp z := by
  refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_ne_zero, ae_ne_one] with x h0 h1 hx
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
  exact mul_nonneg (Efun_nonneg S K.adm hH hx) (S.Tp_pos x hx').le

theorem K_optimal {H : ℝ → ℝ} (hH : Adm S H) (hI : K.Δ ≤ ∫ z in (0:ℝ)..1, H z) :
    Uf S H ≤ Uf S K.G := by
  linarith [K_suff K hH hI, Efun_int_nonneg K hH]

theorem K_unique {H : ℝ → ℝ} (hH : Adm S H) (hI : K.Δ ≤ ∫ z in (0:ℝ)..1, H z)
    (hU : Uf S K.G ≤ Uf S H) : ∀ z ∈ Icc (0:ℝ) 1, H z = K.G z := by
  have hs := K_suff K hH hI
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)), 0 ≤ Efun S K.G H x * S.Tp x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ne_one] with x h1 hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩
    exact mul_nonneg (Efun_nonneg S K.adm hH ⟨hx.1.le, hx.2⟩) (S.Tp_pos x hx').le
  have hint : IntervalIntegrable (fun z => Efun S K.G H z * S.Tp z) volume 0 1 :=
    ii_mul_Tp S (Efun_cont S K.adm hH)
  have h0 := Efun_int_nonneg K hH
  have hz : ∫ z in (0:ℝ)..1, Efun S K.G H z * S.Tp z = 0 := by linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one hnn hint] at hz
  have hae : (fun z => H z - K.G z) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] fun _ => (0:ℝ) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hz.mono (fun x hx => hx) |> fun h => (ae_restrict_iff' measurableSet_Ioc).1 h,
      ae_ne_one] with x hx h1 hxI
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hxI.1, lt_of_le_of_ne hxI.2 h1⟩
    have hE : Efun S K.G H x = 0 := by
      have := hx hxI
      simp only [Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_right (S.Tp_pos x hx').ne'
    by_contra hne
    have := Efun_pos S K.adm hH ⟨hxI.1.le, hxI.2⟩ (fun h => hne (by simp [h]))
    linarith
  intro z hz'
  have := Measure.eqOn_Icc_of_ae_eq volume (zero_ne_one (α := ℝ)) hae
    ((hH.contOn S).sub (K.adm.contOn S)) continuousOn_const hz'
  simp only at this
  linarith

/-! ## Theorem S -/

section main
variable (R : Std S)

/-- **ins:thm:S** (Steps 1-5): optimality, uniqueness, `λ > 0` and the shape of the optimum. -/
theorem thm_S :
    0 < K.lam ∧
    (∀ H, Adm S H → K.Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S K.G) ∧
    (∀ H, Adm S H → K.Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S K.G ≤ Uf S H →
      ∀ z ∈ Icc (0:ℝ) 1, H z = K.G z) ∧
    ∃ s0 z2 z1 : ℝ, 0 ≤ s0 ∧ s0 ≤ z2 ∧ z2 ≤ R.a ∧ R.a ≤ z1 ∧ z1 < 1 ∧
      (∀ z ∈ Icc 0 s0, K.G z = 0) ∧
      (∀ z ∈ Icc z1 1, K.G z = K.G z1) ∧
      (∀ᵐ z, z ∈ Ioo z2 z1 → deriv K.G z = S.m z) ∧
      (∀ z ∈ Icc s0 z2, 0 ≤ Nf S K.G K.lam z) ∧
      (∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z ≠ 0 → deriv K.G z = S.m z) ∧
      (∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z = 0 →
        deriv K.G z * (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) = -R.Tpp z / S.Tp z) ∧
      (∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z = 0 → deriv K.G z < S.m z →
        -R.Tpp z / S.Tp z < (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) * S.m z) ∧
      (∀ z ∈ Ioo (0:ℝ) 1, Nf S K.G K.lam z < 0 ↔ (z < s0 ∨ z1 < z)) := by
  refine ⟨lam_pos K, fun H hH hI => K_optimal K hH hI, fun H hH hI hU => K_unique K hH hI hU, ?_⟩
  obtain ⟨z1, hz1, hN0, hneg, hflat⟩ := step1 K R
  have ha1 := step2 K R hz1 hN0 hneg hflat
  have hNa := N_a_nonneg K R hz1 hN0 hflat ha1
  obtain ⟨s0, hs0, hneg0, hnn⟩ := step5 K R hNa
  have hmidpos := fun z (hz : z ∈ Ico R.a z1) => N_pos_mid K R hz1 hN0 hflat hz
  refine ⟨s0, R.a, z1, hs0.1, hs0.2, le_rfl, ha1, hz1.2, ?_, hflat, ?_, hnn, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases hz.2.lt_or_eq with h | h
    · rcases hz.1.lt_or_eq with h' | h'
      · rw [G_flat_of_N_neg K le_rfl hz.1 (by linarith [hs0.2, R.hab, S.hb1])
          (fun t ht => hneg0 t ⟨ht.1, ht.2.trans h⟩), K.adm.2.1]
      · rw [← h', K.adm.2.1]
    · rw [h, G_flat_of_N_neg K le_rfl hs0.1 (by linarith [hs0.2, R.hab, S.hb1]) hneg0, K.adm.2.1]
  · filter_upwards [K.SR] with z h hz
    have hz0 : 0 < z := by linarith [hz.1, R.ha0]
    exact (h ⟨hz0, by linarith [hz.2, hz1.2]⟩).2 (hmidpos z ⟨hz.1.le, hz.2⟩)
  · filter_upwards [K.SR] with z h hz hN
    have hz0 : 0 < z := by linarith [hz.1, hs0.1]
    exact (h ⟨hz0, by linarith [hz.2, ha1, hz1.2]⟩).2
      (lt_of_le_of_ne (hnn z ⟨hz.1.le, hz.2.le⟩) (Ne.symm hN))
  · filter_upwards [slope_on_Z K R] with z h hz hN
    exact h ⟨by linarith [hz.1, hs0.1], by linarith [hz.2, R.hab, S.hb1]⟩ hN
  · filter_upwards [coins_only_where K R] with z h hz hN
    exact h ⟨by linarith [hz.1, hs0.1], by linarith [hz.2, R.hab, S.hb1]⟩ hN
  · intro z hz
    constructor
    · intro hN
      by_contra hc
      push Not at hc
      rcases le_or_gt z R.a with h | h
      · linarith [hnn z ⟨hc.1, h⟩]
      · rcases hc.2.lt_or_eq with h' | h'
        · linarith [hmidpos z ⟨h.le, h'⟩]
        · rw [h', hN0] at hN; linarith
    · rintro (h | h)
      · exact hneg0 z ⟨hz.1, h⟩
      · exact hneg z ⟨h, hz.2⟩

/-- without coinsurance (`G' = m` a.e. on `Z`) the optimum has the deductible/threefold G-form
`G' = m·1_{(s0,z1)}` a.e. -/
lemma threefold_of_no_coins {s0 z2 z1 : ℝ}
    (hneg : ∀ z ∈ Ioo (0:ℝ) 1, Nf S K.G K.lam z < 0 ↔ (z < s0 ∨ z1 < z))
    (hmid : ∀ᵐ z, z ∈ Ioo z2 z1 → deriv K.G z = S.m z)
    (hoff : ∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z ≠ 0 → deriv K.G z = S.m z)
    (hnoc : ∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z = 0 → deriv K.G z = S.m z) :
    ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv K.G z = if s0 < z ∧ z < z1 then S.m z else 0 := by
  filter_upwards [K.SR, hmid, hoff, hnoc, ae_ne' s0, ae_ne' z2, ae_ne' z1, ae_ne' 1]
    with z h1 h2 h3 h4 n1 n2 n3 n4 hz
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1, lt_of_le_of_ne hz.2 n4⟩
  split_ifs with hc
  · rcases lt_or_gt_of_ne n2 with h | h
    · by_cases hN : Nf S K.G K.lam z = 0
      · exact h4 ⟨hc.1, h⟩ hN
      · exact h3 ⟨hc.1, h⟩ hN
    · exact h2 ⟨h, hc.2⟩
  · have : z < s0 ∨ z1 < z := by
      by_contra hh
      push Not at hh
      exact hc ⟨lt_of_le_of_ne hh.1 (Ne.symm n1), lt_of_le_of_ne hh.2 n3⟩
    exact (h1 hz).1 ((hneg z hz').2 this)

lemma G_le_Q {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    K.G z ≤ ∫ t in (0:ℝ)..z, S.m t ∧ ∫ t in (0:ℝ)..z, S.m t ≤ S.M := by
  have hint : IntervalIntegrable (deriv K.G) volume 0 z :=
    (K.adm.1.mono (by rw [uIcc_of_le hz.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hz.2)).intervalIntegrable_deriv
  have hm : IntervalIntegrable S.m volume 0 z := S.m_int.mono_set
    (by rw [uIcc_of_le hz.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hz.2)
  constructor
  · rw [K.adm.eq_int S hz]
    refine intervalIntegral.integral_mono_ae_restrict hz.1 hint hm ?_
    filter_upwards [ae_restrict_Icc (z := z) (P := fun x => 0 ≤ deriv K.G x ∧ deriv K.G x ≤ S.m x)
      K.adm.2.2 hz.2] with x hx
    exact hx.2
  · have h2 : 0 ≤ ∫ x in z..1, S.m x := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hz.2 ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne_one, ae_ne_zero] with x h1 h0 hxI
      exact S.m_nonneg x ⟨lt_of_le_of_ne (hz.1.trans hxI.1) (Ne.symm h0), lt_of_le_of_ne hxI.2 h1⟩
    have h3 := intervalIntegral.integral_add_adjacent_intervals hm
      (S.m_int.mono_set (by rw [uIcc_of_le hz.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hz.1 le_rfl))
    linarith [S.M_eq]

/-- **ins:cor:W**, first sentence: under (W) a.e. on `(0,a)` the optimum is a deductible or a
threefold contract (G-form `G' = m·1_{(s0,z1)}`).  `Q z = ∫_0^z m` is `F⁻¹(z)`. -/
theorem cor_W (hu2c : ContinuousOn R.u2 (Ioi 0))
    (hW : ∀ᵐ z, z ∈ Ioo (0:ℝ) R.a →
      S.m z * sSup ((fun y => -R.u2 y / S.u' y) '' Icc (S.w - ∫ t in (0:ℝ)..z, S.m t) S.w)
        ≤ -R.Tpp z / S.Tp z) :
    ∃ s0 z1 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv K.G z = if s0 < z ∧ z < z1 then S.m z else 0 := by
  obtain ⟨-, -, -, s0, z2, z1, hs0, h02, h2a, ha1, hz1, -, -, hmid, -, hoff, hslope, -, hneg⟩ :=
    thm_S K R
  refine ⟨s0, z1, threefold_of_no_coins K hneg hmid hoff ?_⟩
  filter_upwards [hslope, hW, K.adm.2.2] with z hs hw hb hz hN
  have hzI : z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2, h2a, R.hab, S.hb1]⟩
  have hz01 : z ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hz.1], hzI.2⟩
  have hgm := (hb hz01).2
  have hsl := hs hz hN
  have hwz := hw ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨hGQ, hQM⟩ := G_le_Q K hzI
  have hG0 := G_nonneg K hzI
  set Q := ∫ t in (0:ℝ)..z, S.m t
  have hQpos : 0 < S.w - Q := by linarith [S.wM]
  have hsub : Icc (S.w - Q) S.w ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le hQpos hy.1
  have hcont : ContinuousOn (fun y => -R.u2 y / S.u' y) (Icc (S.w - Q) S.w) :=
    ((hu2c.mono hsub).neg).div (S.u'_cont.mono hsub) (fun y hy => (S.u'_pos y (hsub hy)).ne')
  have hbdd := isCompact_Icc.bddAbove_image hcont
  have hmem : S.w - K.G z ∈ Icc (S.w - Q) S.w := ⟨by linarith, by linarith⟩
  have hle := le_csSup hbdd (mem_image_of_mem _ hmem)
  have hwG := wealth_pos K hzI
  have hAu : 0 < -R.u2 (S.w - K.G z) / S.u' (S.w - K.G z) :=
    div_pos (by linarith [R.u2_neg _ hwG]) (S.u'_pos _ hwG)
  have hm0 : 0 ≤ S.m z := S.m_nonneg z ⟨hz01.1, lt_of_le_of_lt (by linarith [hz.2, h2a]) (R.hab.trans S.hb1)⟩
  have h1 := mul_le_mul_of_nonneg_left hle hm0
  -- m·A_u ≤ A_T = G'·A_u  ⇒  m ≤ G'
  have h2 : S.m z * (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z))
      ≤ deriv K.G z * (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) := by linarith
  have h3 := le_of_mul_le_mul_right h2 hAu
  linarith

/-- **ins:thm:T (i)**: exponential utility, `A_T/m` nonincreasing on `(0,a]`, `α ≤ α_a`:
the optimum is a deductible or a threefold contract, for every budget (every premium). -/
theorem T_i {α : ℝ} (hα : 0 < α) (hu' : ∀ y, S.u' y = α * Real.exp (-α * y))
    (hm : ∀ z ∈ Ioc (0:ℝ) R.a, 0 < S.m z)
    (hmono : AntitoneOn (fun z => (-R.Tpp z / S.Tp z) / S.m z) (Ioc 0 R.a))
    (hαa : α ≤ (-R.Tpp R.a / S.Tp R.a) / S.m R.a) :
    ∃ s0 z1 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv K.G z = if s0 < z ∧ z < z1 then S.m z else 0 := by
  have hu2e : ∀ y, 0 < y → R.u2 y = -α^2 * Real.exp (-α * y) := by
    intro y hy
    have h1 : HasDerivAt (fun y => α * Real.exp (-α * y)) (α * (Real.exp (-α * y) * (-α * 1))) y :=
      (((hasDerivAt_id y).const_mul (-α)).exp).const_mul α
    have hfun : S.u' = fun y => α * Real.exp (-α * y) := funext hu'
    have h2 := R.hu2 y hy
    rw [hfun] at h2
    rw [h2.unique h1]; ring
  have hAu : ∀ y, 0 < y → -R.u2 y / S.u' y = α := by
    intro y hy
    rw [hu2e y hy, hu' y]
    have := Real.exp_pos (-α * y)
    field_simp
  have hu2c : ContinuousOn R.u2 (Ioi 0) := by
    have : ContinuousOn (fun y => -α^2 * Real.exp (-α * y)) (Ioi 0) := by fun_prop
    exact this.congr (fun y hy => hu2e y hy)
  refine cor_W K R hu2c ?_
  refine Filter.Eventually.of_forall (fun z hz => ?_)
  have hzI : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le, by linarith [hz.2, R.hab, S.hb1]⟩
  obtain ⟨-, hQM⟩ := G_le_Q K hzI
  have hQ0 : 0 ≤ ∫ t in (0:ℝ)..z, S.m t := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hzI.1 ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_zero] with x h0 hxI
    exact S.m_nonneg x ⟨lt_of_le_of_ne hxI.1 (Ne.symm h0), by linarith [hxI.2, hzI.2, hz.2, R.hab, S.hb1]⟩
  have himg : (fun y => -R.u2 y / S.u' y) '' Icc (S.w - ∫ t in (0:ℝ)..z, S.m t) S.w = {α} := by
    apply Set.eq_singleton_iff_unique_mem.2
    constructor
    · exact ⟨S.w, ⟨by linarith, le_rfl⟩, hAu _ (by linarith [S.wM])⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hAu y (by linarith [hy.1, S.wM])
  rw [himg, csSup_singleton]
  have hmz := hm z ⟨hz.1, hz.2.le⟩
  have hma := hm R.a ⟨R.ha0, le_rfl⟩
  have h1 : (-R.Tpp R.a / S.Tp R.a) / S.m R.a ≤ (-R.Tpp z / S.Tp z) / S.m z :=
    hmono ⟨hz.1, hz.2.le⟩ ⟨R.ha0, le_rfl⟩ hz.2.le
  have h2 : α ≤ (-R.Tpp z / S.Tp z) / S.m z := hαa.trans h1
  rw [le_div_iff₀ hmz] at h2
  linarith

end main

end KKTsec

end InsS

#print axioms InsS.K_unique
#print axioms InsS.slope_on_Z
#print axioms InsS.step5
#print axioms InsS.thm_S
#print axioms InsS.cor_W
#print axioms InsS.T_i
