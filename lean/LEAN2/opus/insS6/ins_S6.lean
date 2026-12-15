/-
ins:thm:S, last sentence (the band count) and the bundled theorem `ins_thm_S_complete`.
Claim: claims/ins.tex, Theorem ins:thm:S; proof: proofs/ins.tex, insP:thm:S, Step 6.
Imports ins_S_kkt (opus/insS: `InsSF.exists_KKT`, `InsSF.ins_thm_S_full`), which imports the
base haiku/insT0 (`InsB.Setup`, `InsS.Std`, `InsS.KKT`, `InsS.thm_S`, `slope_on_Z`, ...).

Hypotheses: those of `ins_thm_S_full` plus `hu2c : ContinuousOn R.u2 (Ioi 0)`, i.e. u'' continuous
(u ∈ C², which the claim assumes).  NO continuity of T'' is used (the earlier wave5/C/ins_thm_S6.lean
assumed T'' continuous; here the comparison for log T' uses Mathlib's
`intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le`, valid for an everywhere
differentiable function with a possibly non-integrable derivative).

Definitions (D = A_u(W_Δ - G*) m - A_T, `Dfun`):
* `MaxK K R c k1 k2`: (k1,k2) ⊆ [0,c] is a maximal open interval with D > 0 a.e.
  (c = 1: whole problem interval, as in the claim; c = a: the proof's "K ⊂ (0,a)"; any c ∈ [a,1]).
* `Band K x y` (the proof's definition): a maximal interval of positive length on which
  0 < I*' < 1 a.e., i.e. 0 < G*' < m a.e. (I*' = 1 - G*'/m).
* `ZBand K x y`: a maximal interval of positive length inside Z = {N = 0} on which G*' < m a.e.
  (coinsurance read through the claim's "on Z the contract is coinsurance").
  If T'' < 0 a.e. on (0,a) the two notions coincide (`Band_iff`).

Results:
* `noCover_neg`: on every component (p,q) of {N > 0} (a no-cover band, G*' = m a.e.),
  D < 0 on a set of positive measure.
* `ZBand_count`: if {MaxK c} is finite (c ∈ [a,1]), the Z-bands are finitely many and
  #Z-bands ≤ #MaxK (an injection band ↦ the maximal K containing it: two bands in one K are
  joined through `Z_interval`, contradicting maximality).
* `ZBand_separation`: for Z-bands (x1,y1), (x2,y2) with y1 ≤ x2 (in particular consecutive ones):
  y1 < x2; {z ∈ (y1,x2) : D ≤ 0 ∧ G*' = m} has positive measure; and every point of the gap with
  N ≠ 0 lies in a component (p,q) ⊆ [y1,x2] of {N > 0} with G*' = m a.e. on (p,q) and D < 0 on a
  subset of (p,q) of positive measure.
* `Band_count`, `Band_separation`: the same for the proof's bands, under T'' < 0 a.e. on (0,a)
  (the proof's own assumption "T'' < 0 a.e. on (0,b), assumed in the description of the shapes").
  Without it the count can fail for the proof's definition (informal argument, not formalised):
  if T'' = 0 on a fat Cantor set inside
  the coinsurance arc, G*' = 0 there and the arc splits into infinitely many bands.
* `ins_thm_S_complete`: `ins_thm_S_full` (existence, uniqueness, λ* > 0, structure) and all of the
  above for the same optimum.

Not proved (and not provable as literally stated, as far as we can see): that the WHOLE gap between
two consecutive bands is a no-cover band (G*' = m a.e. on (y1,x2)).  The document's argument
("between them there is no coinsurance") assumes coinsurance only occurs in bands; a nowhere-dense
part of Z of positive measure with G*' < m is not excluded by the hypotheses.
-/
import ins_S_kkt

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsS6
open InsB InsS

/-! ## generic: maximal intervals of an a.e. property -/

/-- `(x,y) ⊆ [0,c]` has positive length and `P` holds a.e. on it -/
def AeIv (c : ℝ) (P : ℝ → Prop) (x y : ℝ) : Prop := 0 ≤ x ∧ x < y ∧ y ≤ c ∧ ∀ᵐ z, z ∈ Ioo x y → P z

/-- maximal (for inclusion of open intervals) among the intervals satisfying `I` -/
def MaxIv (I : ℝ → ℝ → Prop) (x y : ℝ) : Prop :=
  I x y ∧ ∀ x' y', I x' y' → x' ≤ x → y ≤ y' → x' = x ∧ y' = y

lemma AeIv.union {c : ℝ} {P : ℝ → Prop} {a1 b1 a2 b2 x y : ℝ} (h1 : AeIv c P a1 b1) (h2 : AeIv c P a2 b2)
    (hxy : x < y) (h1x : a1 ≤ x) (h1y : y ≤ b1) (h2x : a2 ≤ x) (h2y : y ≤ b2) :
    AeIv c P (min a1 a2) (max b1 b2) := by
  refine ⟨le_min h1.1 h2.1, lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) h1.2.1) (le_max_left _ _),
    max_le h1.2.2.1 h2.2.2.1, ?_⟩
  filter_upwards [h1.2.2.2, h2.2.2.2] with z hz1 hz2 hz
  by_cases hzy : z < y
  · by_cases ha : a1 < z
    · exact hz1 ⟨ha, by linarith⟩
    · have : a2 < z := by
        rcases min_lt_iff.1 hz.1 with h | h
        · exact absurd h ha
        · exact h
      exact hz2 ⟨this, by linarith⟩
  · push Not at hzy
    rcases lt_max_iff.1 hz.2 with h | h
    · exact hz1 ⟨by linarith, h⟩
    · exact hz2 ⟨by linarith, h⟩

/-- every interval with an a.e. property lies in a maximal one -/
lemma exists_maxIv {c : ℝ} {P : ℝ → Prop} {x y : ℝ} (h : AeIv c P x y) :
    ∃ x' y', MaxIv (AeIv c P) x' y' ∧ x' ≤ x ∧ y ≤ y' := by
  set 𝒮 := {p : ℝ × ℝ | AeIv c P p.1 p.2 ∧ p.1 ≤ x ∧ y ≤ p.2} with h𝒮
  have hmem : (x, y) ∈ 𝒮 := ⟨h, le_rfl, le_rfl⟩
  have hL1 : (Prod.fst '' 𝒮).Nonempty := ⟨x, (x,y), hmem, rfl⟩
  have hU1 : (Prod.snd '' 𝒮).Nonempty := ⟨y, (x,y), hmem, rfl⟩
  have hLb : BddBelow (Prod.fst '' 𝒮) := ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact hp.1.1⟩
  have hUb : BddAbove (Prod.snd '' 𝒮) := ⟨c, by rintro _ ⟨p, hp, rfl⟩; exact hp.1.2.2.1⟩
  set L := sInf (Prod.fst '' 𝒮)
  set U := sSup (Prod.snd '' 𝒮)
  have hLx : L ≤ x := csInf_le hLb ⟨(x,y), hmem, rfl⟩
  have hyU : y ≤ U := le_csSup hUb ⟨(x,y), hmem, rfl⟩
  have hL0 : 0 ≤ L := le_csInf hL1 (by rintro _ ⟨p, hp, rfl⟩; exact hp.1.1)
  have hU1' : U ≤ c := csSup_le hU1 (by rintro _ ⟨p, hp, rfl⟩; exact hp.1.2.2.1)
  have hxy := h.2.1
  -- the union of two members is a member
  have hun : ∀ p ∈ 𝒮, ∀ p' ∈ 𝒮, (min p.1 p'.1, max p.2 p'.2) ∈ 𝒮 := by
    intro p hp p' hp'
    exact ⟨AeIv.union hp.1 hp'.1 hxy hp.2.1 hp.2.2 hp'.2.1 hp'.2.2,
      min_le_of_left_le hp.2.1, le_max_of_le_left hp.2.2⟩
  have hae : ∀ᵐ z, z ∈ Ioo L U → P z := by
    have hn : ∀ n : ℕ, ∀ᵐ z, z ∈ Ioo (L + 1 / ((n:ℝ) + 1)) (U - 1 / ((n:ℝ) + 1)) → P z := by
      intro n
      have hε : 0 < 1 / ((n:ℝ) + 1) := by positivity
      obtain ⟨_, ⟨p, hp, rfl⟩, hp1⟩ := exists_lt_of_csInf_lt hL1 (show L < L + 1 / ((n:ℝ) + 1) by linarith)
      obtain ⟨_, ⟨p', hp', rfl⟩, hp2⟩ := exists_lt_of_lt_csSup hU1 (show U - 1 / ((n:ℝ) + 1) < U by linarith)
      have hq := hun p hp p' hp'
      filter_upwards [hq.1.2.2.2] with z hz hzI
      exact hz ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith [hzI.1]),
        lt_of_lt_of_le (by linarith [hzI.2]) (le_max_right _ _)⟩
    filter_upwards [ae_all_iff.2 hn] with z hz hzI
    obtain ⟨n, hn1⟩ := exists_nat_one_div_lt (show 0 < min (z - L) (U - z) from
      lt_min (by linarith [hzI.1]) (by linarith [hzI.2]))
    exact hz n ⟨by linarith [min_le_left (z - L) (U - z)], by linarith [min_le_right (z - L) (U - z)]⟩
  have hLU : AeIv c P L U := ⟨hL0, by linarith, hU1', hae⟩
  refine ⟨L, U, ⟨hLU, fun x' y' h' hx' hy' => ?_⟩, hLx, hyU⟩
  have hm : (x', y') ∈ 𝒮 := ⟨h', le_trans hx' hLx, le_trans hyU hy'⟩
  exact ⟨le_antisymm hx' (csInf_le hLb ⟨_, hm, rfl⟩), le_antisymm (le_csSup hUb ⟨_, hm, rfl⟩) hy'⟩

/-! ## the difference `D = A_u(W_Δ - G*) m - A_T` and the no-cover lemma -/

lemma deriv_nonneg_of_right {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : ∀ᶠ y in 𝓝[>] x, f x ≤ f y) : 0 ≤ f' := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (by simp)).1 hf.hasDerivWithinAt
  refine ge_of_tendsto ht ?_
  filter_upwards [h, self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field]
  simp only [mem_Ioi] at hyx
  exact div_nonneg (by linarith) (by linarith)

lemma contDiffOn_one_of_deriv {f f' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hc : ContinuousOn f' s) : ContDiffOn ℝ 1 f s := by
  have : ContDiffOn ℝ (0 + 1) f s := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hc.congr (fun x hx => (hd x hx).deriv)
  simpa using this

variable {S : Setup}

/-- `D(z) = A_u(W_Δ - G*(z)) m(z) - A_T(z)` -/
noncomputable def Dfun (K : KKT S) (R : Std S) (z : ℝ) : ℝ :=
  (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) * S.m z - (-R.Tpp z / S.Tp z)

section core
variable (K : KKT S) (R : Std S)

/-- `log u'(W_Δ - G*)` is absolutely continuous (uses `u ∈ C²`) -/
lemma logU_ac (hu2c : ContinuousOn R.u2 (Ioi 0)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    AbsolutelyContinuousOnInterval (fun z => Real.log (S.u' (S.w - K.G z))) x y := by
  have hM : 0 < S.w - S.M := by linarith [S.wM]
  have hsub : Icc (S.w - S.M) S.w ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hM ht.1
  have hcd : ContDiffOn ℝ 1 (fun y => Real.log (S.u' y)) (Icc (S.w - S.M) S.w) :=
    (((contDiffOn_one_of_deriv isOpen_Ioi R.hu2 hu2c).log
      (fun y hy => (S.u'_pos y hy).ne'))).mono hsub
  obtain ⟨L, hL⟩ := hcd.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hGac : AbsolutelyContinuousOnInterval K.G x y :=
    K.adm.1.mono (by rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  have hgac : AbsolutelyContinuousOnInterval (fun z => S.w - K.G z) x y :=
    ((LipschitzWith.const (α := ℝ) S.w).lipschitzOnWith.absolutelyContinuousOnInterval).sub hGac
  have hmaps : MapsTo (fun z => S.w - K.G z) (uIcc x y) (Icc (S.w - S.M) S.w) := by
    intro z hz
    rw [uIcc_of_le hxy] at hz
    have hzI : z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have := K.adm.bounds S hzI
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  exact hL.comp_absolutelyContinuousOnInterval hmaps hgac

/-- **No-cover lemma** (proof of Step 6): on a component `(p,q)` of `{N > 0}` (a no-cover band:
`G*' = m` there) the difference `D` is negative on a set of positive measure.  Only `u ∈ C²`
is used; no continuity of `T''` is needed (the comparison for `log T'` is Mathlib's
`integral_le_sub_of_hasDeriv_right_of_le`, valid for an everywhere-differentiable function). -/
theorem noCover_neg (hu2c : ContinuousOn R.u2 (Ioi 0))
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hNp : Nf S K.G K.lam p = 0) (hNq : Nf S K.G K.lam q = 0)
    (hpos : ∀ t ∈ Ioo p q, 0 < Nf S K.G K.lam t) :
    0 < volume {z | z ∈ Ioo p q ∧ Dfun K R z < 0} := by
  by_contra hcon
  have h0 : volume {z | z ∈ Ioo p q ∧ Dfun K R z < 0} = 0 := le_antisymm (not_lt.1 hcon) bot_le
  have hD : ∀ᵐ z, z ∈ Ioo p q → 0 ≤ Dfun K R z := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) h0
    simp only [mem_ofPred_eq, not_imp, not_le] at hz
    exact hz
  have hGm : ∀ᵐ z, z ∈ Ioo p q → deriv K.G z = S.m z := by
    filter_upwards [K.SR] with z h hz
    exact (h ⟨by linarith [hz.1], by linarith [hz.2]⟩).2 (hpos z hz)
  have hdiff := K.adm.1.ae_differentiableAt
  set Λ : ℝ → ℝ := fun z => Real.log (S.u' (S.w - K.G z)) with hΛ
  set Lt : ℝ → ℝ := fun z => Real.log (S.Tp z) with hLt
  -- a.e. on (p,q): -(Λ') ≤ (log T')' = T''/T'
  have hder : ∀ᵐ z, z ∈ Ioo p q → -(deriv Λ z) ≤ R.Tpp z / S.Tp z := by
    filter_upwards [hD, hGm, hdiff] with z hDz hGz hdz hz
    have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hGd : HasDerivAt K.G (deriv K.G z) z :=
      (hdz (by rw [uIcc_of_le zero_le_one]; exact ⟨hzI.1.le, hzI.2.le⟩)).hasDerivAt
    have hwz := wealth_pos K ⟨hzI.1.le, hzI.2.le⟩
    have hu := S.u'_pos _ hwz
    have hT := S.Tp_pos z hzI
    have h1 : HasDerivAt Λ (R.u2 (S.w - K.G z) * (0 - deriv K.G z) / S.u' (S.w - K.G z)) z :=
      ((R.hu2 _ hwz).comp z ((hasDerivAt_const z S.w).sub hGd)).log hu.ne'
    rw [h1.deriv]
    have hDz' := hDz hz
    unfold Dfun at hDz'
    rw [← hGz hz] at hDz'
    have e1 : -(R.u2 (S.w - K.G z) * (0 - deriv K.G z) / S.u' (S.w - K.G z)) =
        -((-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) * deriv K.G z) := by ring
    rw [e1]
    have e2 : R.Tpp z / S.Tp z = -(-R.Tpp z / S.Tp z) := by ring
    rw [e2]
    linarith
  -- ψ(p) ≤ ψ(t) on [p,q]
  have hmono : ∀ t ∈ Icc p q, S.u' (S.w - K.G p) * S.Tp p ≤ S.u' (S.w - K.G t) * S.Tp t := by
    intro t ht
    rcases ht.1.eq_or_lt with h | hpt
    · rw [h]
    have htI : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have hIcc : Icc p t ⊆ Ioo (0:ℝ) 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
    have hac := logU_ac K R hu2c hp.le hpt.le (by linarith [ht.2])
    have hFTC := hac.integral_deriv_eq_sub
    have hint : IntegrableOn (fun s => -(deriv Λ s)) (Icc p t) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hpt.le).1 hac.intervalIntegrable_deriv).neg
    set φt : ℝ → ℝ := fun s => min (-(deriv Λ s)) (R.Tpp s / S.Tp s) with hφt
    have hae : ∀ᵐ s, s ∈ Ioo p t → φt s = -(deriv Λ s) := by
      filter_upwards [hder] with s hs hsI
      exact min_eq_left (hs ⟨hsI.1, lt_of_lt_of_le hsI.2 ht.2⟩)
    have hφint : IntegrableOn φt (Icc p t) := by
      refine hint.congr_fun_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae, ae_ne' p, ae_ne' t] with s hs h1 h2 hsI
      exact (hs ⟨lt_of_le_of_ne hsI.1 (Ne.symm h1), lt_of_le_of_ne hsI.2 h2⟩).symm
    have hLtd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt Lt (R.Tpp s / S.Tp s) s :=
      fun s hs => (R.hTpp s hs).log (S.Tp_pos s hs).ne'
    have hLtc : ContinuousOn Lt (Icc p t) :=
      fun s hs => (hLtd s (hIcc hs)).continuousAt.continuousWithinAt
    have hineq := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hpt.le hLtc
      (fun s hs => (hLtd s (hIcc (Ioo_subset_Icc_self hs))).hasDerivWithinAt) hφint
      (fun s _ => min_le_right _ _)
    have hcongr : ∫ s in p..t, φt s = ∫ s in p..t, -(deriv Λ s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae, ae_ne' t] with s hs h2 hsI
      rw [uIoc_of_le hpt.le] at hsI
      exact hs ⟨hsI.1, lt_of_le_of_ne hsI.2 h2⟩
    rw [hcongr, intervalIntegral.integral_neg, hFTC] at hineq
    -- log ψ(p) ≤ log ψ(t)
    have hpI : p ∈ Icc (0:ℝ) 1 := ⟨hp.le, by linarith⟩
    have htI' : t ∈ Icc (0:ℝ) 1 := ⟨htI.1.le, htI.2.le⟩
    have hup := S.u'_pos _ (wealth_pos K hpI)
    have hut := S.u'_pos _ (wealth_pos K htI')
    have hTp := S.Tp_pos p ⟨hp, by linarith⟩
    have hTt := S.Tp_pos t htI
    have hlog : Real.log (S.u' (S.w - K.G p) * S.Tp p) ≤ Real.log (S.u' (S.w - K.G t) * S.Tp t) := by
      rw [Real.log_mul hup.ne' hTp.ne', Real.log_mul hut.ne' hTt.ne']
      simp only [hLt] at hineq
      linarith
    exact (Real.log_le_log_iff (mul_pos hup hTp) (mul_pos hut hTt)).1 hlog
  -- φ(p) ≤ 0 since N(p) = 0 and N > 0 to the right
  have hpI : p ∈ Ioo (0:ℝ) 1 := ⟨hp, by linarith⟩
  have hφp : phi S K.G K.lam p ≤ 0 := by
    have := deriv_nonneg_of_right (N_hasDeriv K hpI) (by
      filter_upwards [Ioo_mem_nhdsGT hpq] with y hy; rw [hNp]; exact (hpos y hy).le)
    linarith
  have hφ : ∀ t ∈ Icc p q, phi S K.G K.lam t ≤ 0 := by
    intro t ht
    have := hmono t ht
    have e1 : phi S K.G K.lam t = K.lam - S.u' (S.w - K.G t) * S.Tp t := rfl
    have e2 : phi S K.G K.lam p = K.lam - S.u' (S.w - K.G p) * S.Tp p := rfl
    linarith
  set t := (p + q) / 2 with htd
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨by rw [htd]; linarith, by rw [htd]; linarith⟩
  have hqI : q ∈ Icc (0:ℝ) 1 := ⟨by linarith, hq.le⟩
  have hsub := N_sub K htI hqI
  have hle : ∫ s in t..q, phi S K.G K.lam s ≤ ∫ s in t..q, (0:ℝ) :=
    intervalIntegral.integral_mono_on (by rw [htd]; linarith) (phi_ii K htI hqI) intervalIntegrable_const
      (fun s hs => hφ s ⟨by linarith [hs.1, htd], hs.2⟩)
  simp only [intervalIntegral.integral_zero] at hle
  have := hpos t ⟨by rw [htd]; linarith, by rw [htd]; linarith⟩
  linarith

/-! ## intervals of `Z = {N = 0}`, maximal intervals of `{D > 0}` -/

/-- where `N = 0` on an interval and `D > 0` a.e. there, `G*' < m` a.e. (coinsurance) -/
lemma lt_m_of_Z {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hN : ∀ z ∈ Ioo x y, Nf S K.G K.lam z = 0)
    (hD : ∀ᵐ z, z ∈ Ioo x y → 0 < Dfun K R z) : ∀ᵐ z, z ∈ Ioo x y → deriv K.G z < S.m z := by
  filter_upwards [hD, slope_on_Z K R] with z hDz hs hz
  have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsl := hs hzI (hN z hz)
  have hw := wealth_pos K ⟨hzI.1.le, hzI.2.le⟩
  have hAu : 0 < -R.u2 (S.w - K.G z) / S.u' (S.w - K.G z) :=
    div_pos (by linarith [R.u2_neg _ hw]) (S.u'_pos _ hw)
  have hD' := hDz hz
  unfold Dfun at hD'
  rw [← hsl] at hD'
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_left hc hAu.le]

/-- where `N = 0` and `G*' < m`, `D > 0` (a.e.) -/
lemma D_pos_of_Z {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hN : ∀ z ∈ Ioo x y, Nf S K.G K.lam z = 0)
    (hm : ∀ᵐ z, z ∈ Ioo x y → deriv K.G z < S.m z) : ∀ᵐ z, z ∈ Ioo x y → 0 < Dfun K R z := by
  filter_upwards [hm, coins_only_where K R] with z hmz hc hz
  have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have := hc hzI (hN z hz) (hmz hz)
  unfold Dfun; linarith

/-- the shape facts used below (Steps 1, 2, 4, 5 of the proof) -/
lemma shape : ∃ s0 z1 : ℝ, 0 ≤ s0 ∧ s0 ≤ R.a ∧
    (∀ t ∈ Ioo (0:ℝ) 1, Nf S K.G K.lam t = 0 → (s0 ≤ t ∧ t ≤ R.a) ∨ t = z1) ∧
    (∀ t ∈ Icc s0 R.a, 0 ≤ Nf S K.G K.lam t) := by
  obtain ⟨z1, hz1, hN0, hneg, hflat⟩ := step1 K R
  have ha1 := step2 K R hz1 hN0 hneg hflat
  have hNa := N_a_nonneg K R hz1 hN0 hflat ha1
  obtain ⟨s0, hs0, hneg0, hnn⟩ := step5 K R hNa
  refine ⟨s0, z1, hs0.1, hs0.2, fun t ht hNt => ?_, hnn⟩
  by_cases h1 : t < s0
  · exact absurd hNt (hneg0 t ⟨ht.1, h1⟩).ne
  push Not at h1
  by_cases h2 : t ≤ R.a
  · exact Or.inl ⟨h1, h2⟩
  push Not at h2
  rcases lt_trichotomy t z1 with h3 | h3 | h3
  · exact absurd hNt (N_pos_mid K R hz1 hN0 hflat ⟨h2.le, h3⟩).ne'
  · exact Or.inr h3
  · exact absurd hNt (hneg t ⟨h3, ht.2⟩).ne

/-- `N = 0` on an open interval in `[0,1]` gives `N = 0` on its closure -/
lemma N_zero_closure {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (hN : ∀ z ∈ Ioo x y, Nf S K.G K.lam z = 0) : ∀ z ∈ Icc x y, Nf S K.G K.lam z = 0 := by
  intro z hz
  have hc : ContinuousWithinAt (Nf S K.G K.lam) (Ioo x y) z :=
    (N_cont K z ⟨by linarith [hz.1], by linarith [hz.2]⟩).mono
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hcl : z ∈ closure (Ioo x y) := by rw [closure_Ioo hxy.ne]; exact hz
  have := hc.mem_closure_image hcl
  have hsub : Nf S K.G K.lam '' Ioo x y ⊆ {0} := by
    rintro _ ⟨t, ht, rfl⟩; exact hN t ht
  have := closure_mono hsub this
  rwa [closure_singleton] at this

/-- a positive-length interval of `Z` lies in `[s0, a]` -/
lemma Z_in {s0 z1 : ℝ} (hZ : ∀ t ∈ Ioo (0:ℝ) 1, Nf S K.G K.lam t = 0 → (s0 ≤ t ∧ t ≤ R.a) ∨ t = z1)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) (hN : ∀ z ∈ Ioo x y, Nf S K.G K.lam z = 0) :
    s0 ≤ x ∧ y ≤ R.a := by
  -- two distinct points of `(x, y)` near any given point
  have key : ∀ t ∈ Ioo x y, s0 ≤ t ∧ t ≤ R.a ∨ t = z1 := fun t ht =>
    hZ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (hN t ht)
  constructor
  · by_contra hc
    push Not at hc
    -- a point of (x, min y s0)
    set t := (x + min y s0) / 2
    have hm : x < min y s0 := lt_min hxy hc
    have ht : t ∈ Ioo x y := ⟨by simp only [t]; linarith, by simp only [t]; linarith [min_le_left y s0]⟩
    rcases key t ht with h | h
    · linarith [h.1, min_le_right y s0, show t < min y s0 by simp only [t]; linarith]
    · -- then t = z1 ≥ a ≥ s0 > t: impossible unless contradiction below
      have t2 : (x + t) / 2 ∈ Ioo x y := ⟨by linarith [ht.1], by linarith [ht.2, ht.1]⟩
      rcases key _ t2 with h' | h'
      · linarith [h'.1, min_le_right y s0, show t < min y s0 by simp only [t]; linarith]
      · linarith [ht.1]
  · by_contra hc
    push Not at hc
    set c := max x R.a
    have hcy : c < y := max_lt hxy hc
    have t1 : (c + y) / 2 ∈ Ioo x y := ⟨by linarith [le_max_left x R.a], by linarith⟩
    have t2 : (c + 3 * y) / 4 ∈ Ioo x y := ⟨by linarith [le_max_left x R.a], by linarith⟩
    have ha1 : R.a < (c + y) / 2 := by linarith [le_max_right x R.a]
    have ha2 : R.a < (c + 3 * y) / 4 := by linarith [le_max_right x R.a]
    rcases key _ t1 with h | h
    · linarith [h.2]
    rcases key _ t2 with h' | h'
    · linarith [h'.2]
    · linarith

/-- **Step 6, "Z ∩ K is an interval"**: two zeros `z' < z''` of `N`, with `N ≥ 0` between them
and `D ≥ 0` a.e. between them, enclose only zeros. -/
lemma Z_interval (hu2c : ContinuousOn R.u2 (Ioi 0)) {z' z'' : ℝ} (hz' : 0 < z') (hz'' : z'' < 1)
    (hN' : Nf S K.G K.lam z' = 0) (hN'' : Nf S K.G K.lam z'' = 0)
    (hnn : ∀ t ∈ Icc z' z'', 0 ≤ Nf S K.G K.lam t)
    (hD : ∀ᵐ z, z ∈ Ioo z' z'' → 0 ≤ Dfun K R z) :
    ∀ t ∈ Icc z' z'', Nf S K.G K.lam t = 0 := by
  intro t ht
  by_contra hne
  have htpos : 0 < Nf S K.G K.lam t := lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
  set f := fun x => -Nf S K.G K.lam x with hf
  have hfc : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → ContinuousOn f (Icc x y) :=
    fun x y hx hy => ((N_cont K).mono (Icc_subset_Icc hx hy)).neg
  obtain ⟨s1, hs1, hf1, hneg1⟩ := cross_down ht.1 (hfc z' t hz'.le (by linarith [ht.2]))
    (by simp [hf, hN']) (by simp [hf, htpos])
  obtain ⟨s2, hs2, hf2, hneg2⟩ := cross_up ht.2 (hfc t z'' (by linarith [ht.1]) hz''.le)
    (by simp [hf, htpos]) (by simp [hf, hN''])
  have hN1 : Nf S K.G K.lam s1 = 0 := by simpa [hf] using hf1
  have hN2 : Nf S K.G K.lam s2 = 0 := by simpa [hf] using hf2
  have hpos : ∀ r ∈ Ioo s1 s2, 0 < Nf S K.G K.lam r := by
    intro r hr
    rcases le_or_gt r t with h | h
    · have := hneg1 r ⟨hr.1, h⟩; simp only [hf] at this; linarith
    · have := hneg2 r ⟨h.le, hr.2⟩; simp only [hf] at this; linarith
  have hsep := noCover_neg K R hu2c (by linarith [hs1.1]) (by linarith [hs1.2, hs2.1])
    (by linarith [hs2.2]) hN1 hN2 hpos
  have hnull : volume {z | z ∈ Ioo s1 s2 ∧ Dfun K R z < 0} = 0 := by
    rw [ae_iff] at hD
    refine measure_mono_null (fun z hz => ?_) hD
    simp only [mem_ofPred_eq, not_imp, not_le]
    exact ⟨⟨lt_of_le_of_lt hs1.1 hz.1.1, lt_of_lt_of_le hz.1.2 hs2.2⟩, hz.2⟩
  rw [hnull] at hsep
  exact lt_irrefl _ hsep

end core

/-! ## bands -/

/-- an interval of `{D > 0 a.e.}` inside `[0,c]`; `MaxK K R c` = a *maximal* open interval
inside `[0,c]` on which `A_u(W_Δ - G*) m - A_T > 0` a.e.  The claim leaves the ambient interval
unspecified: `c = 1` is the whole problem interval, `c = a` the reading `K ⊂ (0,a)` of the proof. -/
def KIv (K : KKT S) (R : Std S) (c : ℝ) : ℝ → ℝ → Prop := AeIv c (fun z => 0 < Dfun K R z)
def MaxK (K : KKT S) (R : Std S) (c : ℝ) : ℝ → ℝ → Prop := MaxIv (KIv K R c)

/-- a positive-length interval inside `Z = {N = 0}` on which the cover is partial (`G*' < m`
a.e., i.e. `I*' > 0`); `ZBand` = a maximal one (coinsurance band read as a maximal interval of
`Z` with partial cover) -/
def ZIv (K : KKT S) (x y : ℝ) : Prop :=
  0 ≤ x ∧ x < y ∧ y ≤ 1 ∧ (∀ z ∈ Ioo x y, Nf S K.G K.lam z = 0) ∧
    ∀ᵐ z, z ∈ Ioo x y → deriv K.G z < S.m z
def ZBand (K : KKT S) : ℝ → ℝ → Prop := MaxIv (ZIv K)

/-- the proof's definition: a positive-length interval on which `0 < I*' < 1` a.e., i.e.
`0 < G*' < m` a.e.; `Band` = a maximal one (**coinsurance band**, proofs/ins.tex Step 6) -/
def CIv (K : KKT S) : ℝ → ℝ → Prop := AeIv 1 (fun z => 0 < deriv K.G z ∧ deriv K.G z < S.m z)
def Band (K : KKT S) : ℝ → ℝ → Prop := MaxIv (CIv K)

section bands
variable (K : KKT S) (R : Std S)

lemma ZIv.union {x1 y1 x2 y2 : ℝ} (h1 : ZIv K x1 y1) (h2 : ZIv K x2 y2) (hov1 : x1 < y2)
    (hov2 : x2 < y1) : ZIv K (min x1 x2) (max y1 y2) := by
  have hcov : ∀ z ∈ Ioo (min x1 x2) (max y1 y2), z ∈ Ioo x1 y1 ∨ z ∈ Ioo x2 y2 := by
    intro z hz
    rcases min_lt_iff.1 hz.1 with ha | ha <;> rcases lt_max_iff.1 hz.2 with hb | hb
    · exact Or.inl ⟨ha, hb⟩
    · by_cases hzy : z < y1
      · exact Or.inl ⟨ha, hzy⟩
      · exact Or.inr ⟨by linarith, hb⟩
    · by_cases hzy : z < y2
      · exact Or.inr ⟨ha, hzy⟩
      · exact Or.inl ⟨by linarith, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  refine ⟨le_min h1.1 h2.1, lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) h1.2.1) (le_max_left _ _),
    max_le h1.2.2.1 h2.2.2.1, fun z hz => ?_, ?_⟩
  · rcases hcov z hz with h | h
    · exact h1.2.2.2.1 z h
    · exact h2.2.2.2.1 z h
  · filter_upwards [h1.2.2.2.2, h2.2.2.2.2] with z hz1 hz2 hz
    rcases hcov z hz with h | h
    · exact hz1 h
    · exact hz2 h

/-- two different Z-bands do not overlap -/
lemma ZBand.disjoint {x1 y1 x2 y2 : ℝ} (h1 : ZBand K x1 y1) (h2 : ZBand K x2 y2)
    (hne : (x1, y1) ≠ (x2, y2)) : y1 ≤ x2 ∨ y2 ≤ x1 := by
  by_contra hc
  push Not at hc
  have hu := ZIv.union K h1.1 h2.1 hc.2 hc.1
  obtain ⟨e1, e2⟩ := h1.2 _ _ hu (min_le_left _ _) (le_max_left _ _)
  obtain ⟨e3, e4⟩ := h2.2 _ _ hu (min_le_right _ _) (le_max_right _ _)
  exact hne (by rw [Prod.mk.injEq]; constructor <;> linarith)

/-- a Z-band is a `{D > 0}`-interval -/
lemma ZIv.kiv {c : ℝ} (hc : R.a ≤ c) {x y : ℝ} (h : ZIv K x y) : KIv K R c x y := by
  obtain ⟨s0, z1, -, -, hZ, -⟩ := shape K R
  have hl := Z_in K R hZ h.1 h.2.1 h.2.2.1 h.2.2.2.1
  exact ⟨h.1, h.2.1, le_trans hl.2 hc, D_pos_of_Z K R h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩

/-- **Step 6, one band per `K`**: two Z-bands inside the same `{D > 0}`-interval coincide. -/
lemma ZBand.unique_in_K (hu2c : ContinuousOn R.u2 (Ioi 0)) {x1 y1 x2 y2 k1 k2 : ℝ}
    {c : ℝ} (h1 : ZBand K x1 y1) (h2 : ZBand K x2 y2) (hK : KIv K R c k1 k2)
    (hk1 : k1 ≤ x1) (hk1' : y1 ≤ k2) (hk2 : k1 ≤ x2) (hk2' : y2 ≤ k2) :
    (x1, y1) = (x2, y2) := by
  obtain ⟨s0, z1, hs00, hs0a, hZ, hnn⟩ := shape K R
  -- the ordered case
  have ord : ∀ {a1 b1 a2 b2 : ℝ}, ZBand K a1 b1 → ZBand K a2 b2 → k1 ≤ a1 → b2 ≤ k2 → b1 ≤ a2 → False := by
    intro a1 b1 a2 b2 g1 g2 hka hkb hba
    have hl1 := Z_in K R hZ g1.1.1 g1.1.2.1 g1.1.2.2.1 g1.1.2.2.2.1
    have hl2 := Z_in K R hZ g2.1.1 g2.1.2.1 g2.1.2.2.1 g2.1.2.2.2.1
    set z' := (a1 + b1) / 2
    set z'' := (a2 + b2) / 2
    have hz'm : z' ∈ Ioo a1 b1 := ⟨by simp only [z']; linarith [g1.1.2.1], by simp only [z']; linarith [g1.1.2.1]⟩
    have hz''m : z'' ∈ Ioo a2 b2 := ⟨by simp only [z'']; linarith [g2.1.2.1], by simp only [z'']; linarith [g2.1.2.1]⟩
    have hz'0 : 0 < z' := lt_of_le_of_lt g1.1.1 hz'm.1
    have hz''1 : z'' < 1 := lt_of_lt_of_le hz''m.2 g2.1.2.2.1
    have hzz : z' < z'' := by linarith [hz'm.2, hz''m.1]
    have hN0 := Z_interval K R hu2c hz'0 hz''1 (g1.1.2.2.2.1 z' hz'm) (g2.1.2.2.2.1 z'' hz''m)
      (fun t ht => hnn t ⟨by linarith [ht.1, hz'm.1], by linarith [ht.2, hz''m.2]⟩)
      (by filter_upwards [hK.2.2.2] with z hz hzI
          exact (hz ⟨by linarith [hzI.1, hz'm.1], by linarith [hzI.2, hz''m.2]⟩).le)
    -- `(a1, b2)` is a Z-interval
    have hNall : ∀ z ∈ Ioo a1 b2, Nf S K.G K.lam z = 0 := by
      intro z hz
      by_cases hza : z ≤ z'
      · exact g1.1.2.2.2.1 z ⟨hz.1, by linarith [hz'm.2]⟩
      · by_cases hzb : z'' ≤ z
        · exact g2.1.2.2.2.1 z ⟨by linarith [hz''m.1], hz.2⟩
        · push Not at hza hzb; exact hN0 z ⟨hza.le, hzb.le⟩
    have hm := lt_m_of_Z K R g1.1.1 g2.1.2.2.1 hNall
      (by filter_upwards [hK.2.2.2] with z hz hzI
          exact hz ⟨by linarith [hzI.1], by linarith [hzI.2]⟩)
    have hzi : ZIv K a1 b2 := ⟨g1.1.1, by linarith [g1.1.2.1, g2.1.2.1], g2.1.2.2.1, hNall, hm⟩
    obtain ⟨-, e⟩ := g1.2 _ _ hzi le_rfl (by linarith [g2.1.2.1])
    linarith [g2.1.2.1]
  by_contra hne
  rcases ZBand.disjoint K h1 h2 hne with h | h
  · exact ord h1 h2 hk1 hk2' h
  · exact ord h2 h1 hk2 hk1' h

/-- **Band count (Z-bands)**: if there are finitely many maximal open intervals on which
`A_u(W_Δ - G*) m - A_T > 0` a.e., there are finitely many Z-bands and at most that many. -/
theorem ZBand_count (hu2c : ContinuousOn R.u2 (Ioi 0)) {c : ℝ} (hc : R.a ≤ c)
    (hfin : {k : ℝ × ℝ | MaxK K R c k.1 k.2}.Finite) :
    {b : ℝ × ℝ | ZBand K b.1 b.2}.Finite ∧
      {b : ℝ × ℝ | ZBand K b.1 b.2}.ncard ≤ {k : ℝ × ℝ | MaxK K R c k.1 k.2}.ncard := by
  have hex : ∀ b ∈ {b : ℝ × ℝ | ZBand K b.1 b.2},
      ∃ k : ℝ × ℝ, MaxK K R c k.1 k.2 ∧ k.1 ≤ b.1 ∧ b.2 ≤ k.2 := by
    intro b hb
    obtain ⟨x', y', hm, h1, h2⟩ := exists_maxIv (ZIv.kiv K R hc hb.1)
    exact ⟨(x', y'), hm, h1, h2⟩
  classical
  let f : ℝ × ℝ → ℝ × ℝ := fun b =>
    if h : ∃ k : ℝ × ℝ, MaxK K R c k.1 k.2 ∧ k.1 ≤ b.1 ∧ b.2 ≤ k.2 then h.choose else b
  have hf : ∀ b ∈ {b : ℝ × ℝ | ZBand K b.1 b.2},
      MaxK K R c (f b).1 (f b).2 ∧ (f b).1 ≤ b.1 ∧ b.2 ≤ (f b).2 := by
    intro b hb
    have h := hex b hb
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  have hmaps : ∀ b ∈ {b : ℝ × ℝ | ZBand K b.1 b.2}, f b ∈ {k : ℝ × ℝ | MaxK K R c k.1 k.2} :=
    fun b hb => (hf b hb).1
  have hinj : InjOn f {b : ℝ × ℝ | ZBand K b.1 b.2} := by
    intro b1 hb1 b2 hb2 he
    obtain ⟨hm1, h11, h12⟩ := hf b1 hb1
    obtain ⟨-, h21, h22⟩ := hf b2 hb2
    rw [he] at hm1 h11 h12
    exact ZBand.unique_in_K K R hu2c hb1 hb2 hm1.1 h11 h12 h21 h22
  refine ⟨Set.Finite.of_finite_image (hfin.subset (by rintro _ ⟨b, hb, rfl⟩; exact hmaps b hb)) hinj,
    Set.ncard_le_ncard_of_injOn f hmaps hinj hfin⟩

lemma pos_of_ae_sub {A B : Set ℝ} (hA : 0 < volume A) (h : ∀ᵐ z, z ∈ A → z ∈ B) :
    0 < volume B :=
  lt_of_lt_of_le hA (measure_mono_ae h)

/-- **Separation (Z-bands)**: for two Z-bands `(x1,y1)` before `(x2,y2)` (in particular two
consecutive ones): they are separated by a gap `y1 < x2`; on a subset of the gap of positive
measure there is no cover (`G*' = m`) and `A_u m - A_T ≤ 0`; and if `N ≠ 0` somewhere in the gap,
the gap contains a no-cover band `(p,q)` (a component of `{N > 0}`, `G*' = m` a.e.) on which
`A_u m - A_T < 0` on a set of positive measure. -/
theorem ZBand_separation (hu2c : ContinuousOn R.u2 (Ioi 0)) {x1 y1 x2 y2 : ℝ}
    (h1 : ZBand K x1 y1) (h2 : ZBand K x2 y2) (hle : y1 ≤ x2) :
    y1 < x2 ∧
    0 < volume {z | z ∈ Ioo y1 x2 ∧ Dfun K R z ≤ 0 ∧ deriv K.G z = S.m z} ∧
    (∀ t ∈ Ioo y1 x2, Nf S K.G K.lam t ≠ 0 → ∃ p q : ℝ, y1 ≤ p ∧ p < t ∧ t < q ∧ q ≤ x2 ∧
      Nf S K.G K.lam p = 0 ∧ Nf S K.G K.lam q = 0 ∧ (∀ s ∈ Ioo p q, 0 < Nf S K.G K.lam s) ∧
      (∀ᵐ z, z ∈ Ioo p q → deriv K.G z = S.m z) ∧
      0 < volume {z | z ∈ Ioo p q ∧ Dfun K R z < 0}) := by
  obtain ⟨s0, z1, hs00, hs0a, hZ, hnn⟩ := shape K R
  have hl1 := Z_in K R hZ h1.1.1 h1.1.2.1 h1.1.2.2.1 h1.1.2.2.2.1
  have hl2 := Z_in K R hZ h2.1.1 h2.1.2.1 h2.1.2.2.1 h2.1.2.2.2.1
  have hc1 := N_zero_closure K h1.1.1 h1.1.2.1 h1.1.2.2.1 h1.1.2.2.2.1
  have hc2 := N_zero_closure K h2.1.1 h2.1.2.1 h2.1.2.2.1 h2.1.2.2.2.1
  have hNy1 : Nf S K.G K.lam y1 = 0 := hc1 y1 ⟨h1.1.2.1.le, le_rfl⟩
  have hNx2 : Nf S K.G K.lam x2 = 0 := hc2 x2 ⟨le_rfl, h2.1.2.1.le⟩
  have hx1 := h1.1.1
  have hxy1 := h1.1.2.1
  have hxy2 := h2.1.2.1
  have hy2 := h2.1.2.2.1
  have hnn' : ∀ t ∈ Icc y1 x2, 0 ≤ Nf S K.G K.lam t := fun t ht =>
    hnn t ⟨by linarith [ht.1, hl1.1], by linarith [ht.2, hl2.2]⟩
  -- if `N = 0` on the gap and `G*' < m` a.e. there, `(x1, y2)` would be a Z-interval
  have glue : (∀ z ∈ Ioo y1 x2, Nf S K.G K.lam z = 0) →
      (∀ᵐ z, z ∈ Ioo y1 x2 → deriv K.G z < S.m z) → False := by
    intro hN hm
    have hNall : ∀ z ∈ Ioo x1 y2, Nf S K.G K.lam z = 0 := by
      intro z hz
      rcases lt_or_ge z y1 with h | h
      · exact h1.1.2.2.2.1 z ⟨hz.1, h⟩
      rcases h.eq_or_lt with h' | h'
      · rw [← h']; exact hNy1
      rcases lt_or_ge z x2 with h'' | h''
      · exact hN z ⟨h', h''⟩
      · exact hc2 z ⟨h'', hz.2.le⟩
    have hmall : ∀ᵐ z, z ∈ Ioo x1 y2 → deriv K.G z < S.m z := by
      filter_upwards [h1.1.2.2.2.2, h2.1.2.2.2.2, hm, ae_ne' y1, ae_ne' x2] with z a1 a2 a3 n1 n2 hz
      rcases lt_or_gt_of_ne n1 with h | h
      · exact a1 ⟨hz.1, h⟩
      rcases lt_or_gt_of_ne n2 with h' | h'
      · exact a3 ⟨h, h'⟩
      · exact a2 ⟨h', hz.2⟩
    have hzi : ZIv K x1 y2 := ⟨hx1, by linarith, hy2, hNall, hmall⟩
    obtain ⟨-, e⟩ := h1.2 _ _ hzi le_rfl (by linarith)
    linarith
  have hgap : y1 < x2 := by
    rcases hle.lt_or_eq with h | h
    · exact h
    exfalso
    exact glue (fun z hz => absurd (lt_trans hz.1 hz.2) (by rw [h]; exact lt_irrefl _))
      (Filter.Eventually.of_forall (fun z hz => absurd (lt_trans hz.1 hz.2) (by rw [h]; exact lt_irrefl _)))
  -- the no-cover band through a point with `N ≠ 0`
  have hband : ∀ t ∈ Ioo y1 x2, Nf S K.G K.lam t ≠ 0 → ∃ p q : ℝ, y1 ≤ p ∧ p < t ∧ t < q ∧ q ≤ x2 ∧
      Nf S K.G K.lam p = 0 ∧ Nf S K.G K.lam q = 0 ∧ (∀ s ∈ Ioo p q, 0 < Nf S K.G K.lam s) ∧
      (∀ᵐ z, z ∈ Ioo p q → deriv K.G z = S.m z) ∧
      0 < volume {z | z ∈ Ioo p q ∧ Dfun K R z < 0} := by
    intro t ht hNt
    have htpos : 0 < Nf S K.G K.lam t := lt_of_le_of_ne (hnn' t ⟨ht.1.le, ht.2.le⟩) (Ne.symm hNt)
    set f := fun x => -Nf S K.G K.lam x with hf
    have hfc : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → ContinuousOn f (Icc x y) :=
      fun x y hx hy => ((N_cont K).mono (Icc_subset_Icc hx hy)).neg
    obtain ⟨p, hp, hfp, hneg1⟩ := cross_down ht.1.le (hfc y1 t (by linarith) (by linarith [ht.2]))
      (by simp [hf, hNy1]) (by simp [hf, htpos])
    obtain ⟨q, hq, hfq, hneg2⟩ := cross_up ht.2.le (hfc t x2 (by linarith [ht.1]) (by linarith))
      (by simp [hf, htpos]) (by simp [hf, hNx2])
    have hNp : Nf S K.G K.lam p = 0 := by simpa [hf] using hfp
    have hNq : Nf S K.G K.lam q = 0 := by simpa [hf] using hfq
    have hpos : ∀ r ∈ Ioo p q, 0 < Nf S K.G K.lam r := by
      intro r hr
      rcases le_or_gt r t with h | h
      · have := hneg1 r ⟨hr.1, h⟩; simp only [hf] at this; linarith
      · have := hneg2 r ⟨h.le, hr.2⟩; simp only [hf] at this; linarith
    refine ⟨p, q, hp.1, hp.2, hq.1, hq.2, hNp, hNq, hpos, ?_, ?_⟩
    · filter_upwards [K.SR] with z h hz
      exact (h ⟨by linarith [hz.1, hp.1], by linarith [hz.2, hq.2]⟩).2 (hpos z hz)
    · exact noCover_neg K R hu2c (by linarith [hp.1]) (by linarith [hp.2, hq.1]) (by linarith [hq.2])
        hNp hNq hpos
  refine ⟨hgap, ?_, hband⟩
  by_cases hex : ∃ t ∈ Ioo y1 x2, Nf S K.G K.lam t ≠ 0
  · obtain ⟨t, ht, hNt⟩ := hex
    obtain ⟨p, q, hp1, -, -, hq2, -, -, -, hGm, hvol⟩ := hband t ht hNt
    refine pos_of_ae_sub hvol ?_
    filter_upwards [hGm] with z hz hzA
    exact ⟨⟨lt_of_le_of_lt hp1 hzA.1.1, lt_of_lt_of_le hzA.1.2 hq2⟩, hzA.2.le, hz hzA.1⟩
  · push Not at hex
    have hnot : ¬ ∀ᵐ z, z ∈ Ioo y1 x2 → deriv K.G z < S.m z := fun hm => glue hex hm
    rw [ae_iff] at hnot
    have hvol : 0 < volume {z | ¬ (z ∈ Ioo y1 x2 → deriv K.G z < S.m z)} := pos_iff_ne_zero.2 hnot
    refine pos_of_ae_sub hvol ?_
    filter_upwards [K.adm.2.2, slope_on_Z K R] with z hb hs hz
    simp only [not_imp, not_lt] at hz
    obtain ⟨hzI, hge⟩ := hz
    have hz01 : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
    have heq : deriv K.G z = S.m z := le_antisymm (hb ⟨hz01.1, hz01.2.le⟩).2 hge
    have hsl := hs hz01 (hex z hzI)
    refine ⟨hzI, ?_, heq⟩
    unfold Dfun
    rw [← hsl, heq]
    linarith

/-! ### the proof's definition of a coinsurance band (`0 < I*' < 1` a.e.) -/

/-- an interval with `0 < G*' < m` a.e. lies in `Z = {N = 0}` (off `Z` the slope is `0` or `m`) -/
lemma CIv.in_Z {x y : ℝ} (h : CIv K x y) : ∀ z ∈ Ioo x y, Nf S K.G K.lam z = 0 := by
  intro t ht
  by_contra hne
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.1, ht.1], by linarith [h.2.2.1, ht.2]⟩
  have hNc := (N_hasDeriv K htI).continuousAt
  -- a small interval around `t` inside `(x,y)` on which `N` has the sign of `N t`
  have key : ∀ P : ℝ → Prop, (∀ᶠ s in 𝓝 t, P s) → (∀ᵐ s, P s → s ∈ Ioo x y → False) → False := by
    intro P hP hae
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hP.and (isOpen_Ioo.mem_nhds ht))
    have hnull : volume (Ioo (t - ε) (t + ε)) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with s hs hsI
      have hd : dist s t < ε := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hsI.1, hsI.2]
      exact hs (hball hd).1 (hball hd).2
    rw [Real.volume_Ioo] at hnull
    have : (0:ℝ) < t + ε - (t - ε) := by linarith
    exact (ENNReal.ofReal_pos.2 this).ne' hnull
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine key (fun s => Nf S K.G K.lam s < 0) (hNc.eventually (Iio_mem_nhds hneg)) ?_
    filter_upwards [K.SR, h.2.2.2] with s hs hc hN hsI
    have hsI' : s ∈ Ioc (0:ℝ) 1 := ⟨by linarith [h.1, hsI.1], by linarith [h.2.2.1, hsI.2]⟩
    have := (hs hsI').1 hN
    linarith [(hc hsI).1]
  · refine key (fun s => 0 < Nf S K.G K.lam s) (hNc.eventually (Ioi_mem_nhds hpos)) ?_
    filter_upwards [K.SR, h.2.2.2] with s hs hc hN hsI
    have hsI' : s ∈ Ioc (0:ℝ) 1 := ⟨by linarith [h.1, hsI.1], by linarith [h.2.2.1, hsI.2]⟩
    have := (hs hsI').2 hN
    linarith [(hc hsI).2]

lemma CIv.zIv {x y : ℝ} (h : CIv K x y) : ZIv K x y :=
  ⟨h.1, h.2.1, h.2.2.1, CIv.in_Z K h, by filter_upwards [h.2.2.2] with z hz hzI; exact (hz hzI).2⟩

/-- if `T'' < 0` a.e. on `(0,a)`, a Z-interval has `G*' > 0` a.e. -/
lemma ZIv.cIv (hTpp : ∀ᵐ z, z ∈ Ioo (0:ℝ) R.a → R.Tpp z < 0) {x y : ℝ} (h : ZIv K x y) :
    CIv K x y := by
  obtain ⟨s0, z1, hs00, hs0a, hZ, -⟩ := shape K R
  have hl := Z_in K R hZ h.1 h.2.1 h.2.2.1 h.2.2.2.1
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  filter_upwards [h.2.2.2.2, slope_on_Z K R, hTpp] with z hm hs hT hz
  have hz01 : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1, h.1], by linarith [hz.2, h.2.2.1]⟩
  have hsl := hs hz01 (h.2.2.2.1 z hz)
  have hTz := hT ⟨hz01.1, by linarith [hz.2, hl.2]⟩
  have hw := wealth_pos K ⟨hz01.1.le, hz01.2.le⟩
  have hAu : 0 < -R.u2 (S.w - K.G z) / S.u' (S.w - K.G z) :=
    div_pos (by linarith [R.u2_neg _ hw]) (S.u'_pos _ hw)
  have hAT : 0 < -R.Tpp z / S.Tp z := div_pos (by linarith) (S.Tp_pos z hz01)
  refine ⟨?_, hm hz⟩
  rw [← hsl] at hAT
  exact pos_of_mul_pos_left hAT hAu.le

/-- under `T'' < 0` a.e. on `(0,a)` the two readings of "coinsurance band" agree -/
lemma Band_iff (hTpp : ∀ᵐ z, z ∈ Ioo (0:ℝ) R.a → R.Tpp z < 0) {x y : ℝ} :
    Band K x y ↔ ZBand K x y := by
  constructor
  · intro h
    exact ⟨CIv.zIv K h.1, fun x' y' h' hx hy => h.2 x' y' (ZIv.cIv K R hTpp h') hx hy⟩
  · intro h
    exact ⟨ZIv.cIv K R hTpp h.1, fun x' y' h' hx hy => h.2 x' y' (CIv.zIv K h') hx hy⟩

/-- **Band count, proof's definition** (`0 < I*' < 1` a.e.), under `T'' < 0` a.e. on `(0,a)`. -/
theorem Band_count (hu2c : ContinuousOn R.u2 (Ioi 0))
    (hTpp : ∀ᵐ z, z ∈ Ioo (0:ℝ) R.a → R.Tpp z < 0) {c : ℝ} (hc : R.a ≤ c)
    (hfin : {k : ℝ × ℝ | MaxK K R c k.1 k.2}.Finite) :
    {b : ℝ × ℝ | Band K b.1 b.2}.Finite ∧
      {b : ℝ × ℝ | Band K b.1 b.2}.ncard ≤ {k : ℝ × ℝ | MaxK K R c k.1 k.2}.ncard := by
  have e : {b : ℝ × ℝ | Band K b.1 b.2} = {b : ℝ × ℝ | ZBand K b.1 b.2} := by
    ext b; exact Band_iff K R hTpp
  rw [e]
  exact ZBand_count K R hu2c hc hfin

/-- **Separation, proof's definition**, under `T'' < 0` a.e. on `(0,a)`. -/
theorem Band_separation (hu2c : ContinuousOn R.u2 (Ioi 0))
    (hTpp : ∀ᵐ z, z ∈ Ioo (0:ℝ) R.a → R.Tpp z < 0) {x1 y1 x2 y2 : ℝ}
    (h1 : Band K x1 y1) (h2 : Band K x2 y2) (hle : y1 ≤ x2) :
    y1 < x2 ∧
    0 < volume {z | z ∈ Ioo y1 x2 ∧ Dfun K R z ≤ 0 ∧ deriv K.G z = S.m z} ∧
    (∀ t ∈ Ioo y1 x2, Nf S K.G K.lam t ≠ 0 → ∃ p q : ℝ, y1 ≤ p ∧ p < t ∧ t < q ∧ q ≤ x2 ∧
      Nf S K.G K.lam p = 0 ∧ Nf S K.G K.lam q = 0 ∧ (∀ s ∈ Ioo p q, 0 < Nf S K.G K.lam s) ∧
      (∀ᵐ z, z ∈ Ioo p q → deriv K.G z = S.m z) ∧
      0 < volume {z | z ∈ Ioo p q ∧ Dfun K R z < 0}) :=
  ZBand_separation K R hu2c ((Band_iff K R hTpp).1 h1) ((Band_iff K R hTpp).1 h2) hle

end bands

/-! ## ins:thm:S, complete -/

/-- **ins:thm:S, complete** (`InsSF.ins_thm_S_full` plus the band count of the last sentence).
Standing assumptions (`Setup`, `Std`), `u ∈ C²` with `u'' < 0` (`R.u2_neg`, `hu2c`), (eq4)
(`M < w` in `Setup`), and a budget `0 < Δ < E X`.  For the optimum `K` (existence, uniqueness,
`λ* > 0` and the structure of Theorem S as in `ins_thm_S_full`):
* (Z-bands, no further hypothesis) if the maximal open intervals of `{A_u(W_Δ-G*) m - A_T > 0 a.e.}`
  are finitely many, the Z-bands are finitely many and at most that many; two Z-bands, the first
  before the second, are separated by a gap containing a set of positive measure with no cover and
  `A_u m - A_T ≤ 0`, and every component of `{N > 0}` in the gap is a no-cover band with
  `A_u m - A_T < 0` on a set of positive measure;
* (bands in the proof's sense, `0 < I*' < 1` a.e.) the same, if `T'' < 0` a.e. on `(0,a)`
  (then the two notions coincide). -/
theorem ins_thm_S_complete (R : Std S) (hu2c : ContinuousOn R.u2 (Ioi 0)) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ1 : Δ < ∫ z in (0:ℝ)..1, InsSF.Q S z) :
    ∃ K : KKT S, K.Δ = Δ ∧
    0 < K.lam ∧
    (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S K.G) ∧
    (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S K.G ≤ Uf S H →
      ∀ z ∈ Icc (0:ℝ) 1, H z = K.G z) ∧
    (∃ s0 z2 z1 : ℝ, 0 ≤ s0 ∧ s0 ≤ z2 ∧ z2 ≤ R.a ∧ R.a ≤ z1 ∧ z1 < 1 ∧
      (∀ z ∈ Icc 0 s0, K.G z = 0) ∧
      (∀ z ∈ Icc z1 1, K.G z = K.G z1) ∧
      (∀ᵐ z, z ∈ Ioo z2 z1 → deriv K.G z = S.m z) ∧
      (∀ z ∈ Icc s0 z2, 0 ≤ Nf S K.G K.lam z) ∧
      (∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z ≠ 0 → deriv K.G z = S.m z) ∧
      (∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z = 0 →
        deriv K.G z * (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) = -R.Tpp z / S.Tp z) ∧
      (∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z = 0 → deriv K.G z < S.m z →
        -R.Tpp z / S.Tp z < (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) * S.m z) ∧
      (∀ z ∈ Ioo (0:ℝ) 1, Nf S K.G K.lam z < 0 ↔ (z < s0 ∨ z1 < z))) ∧
    -- band count and separation, coinsurance band = maximal interval of `Z` with `G*' < m`
    (∀ c : ℝ, R.a ≤ c → c ≤ 1 → {k : ℝ × ℝ | MaxK K R c k.1 k.2}.Finite →
      {b : ℝ × ℝ | ZBand K b.1 b.2}.Finite ∧
      {b : ℝ × ℝ | ZBand K b.1 b.2}.ncard ≤ {k : ℝ × ℝ | MaxK K R c k.1 k.2}.ncard) ∧
    (∀ x1 y1 x2 y2 : ℝ, ZBand K x1 y1 → ZBand K x2 y2 → y1 ≤ x2 →
      y1 < x2 ∧
      0 < volume {z | z ∈ Ioo y1 x2 ∧ Dfun K R z ≤ 0 ∧ deriv K.G z = S.m z} ∧
      (∀ t ∈ Ioo y1 x2, Nf S K.G K.lam t ≠ 0 → ∃ p q : ℝ, y1 ≤ p ∧ p < t ∧ t < q ∧ q ≤ x2 ∧
        Nf S K.G K.lam p = 0 ∧ Nf S K.G K.lam q = 0 ∧ (∀ s ∈ Ioo p q, 0 < Nf S K.G K.lam s) ∧
        (∀ᵐ z, z ∈ Ioo p q → deriv K.G z = S.m z) ∧
        0 < volume {z | z ∈ Ioo p q ∧ Dfun K R z < 0})) ∧
    -- the proof's definition (`0 < I*' < 1` a.e.), under `T'' < 0` a.e. on `(0,a)`
    ((∀ᵐ z, z ∈ Ioo (0:ℝ) R.a → R.Tpp z < 0) →
      (∀ x y : ℝ, Band K x y ↔ ZBand K x y) ∧
      (∀ c : ℝ, R.a ≤ c → c ≤ 1 → {k : ℝ × ℝ | MaxK K R c k.1 k.2}.Finite →
        {b : ℝ × ℝ | Band K b.1 b.2}.Finite ∧
        {b : ℝ × ℝ | Band K b.1 b.2}.ncard ≤ {k : ℝ × ℝ | MaxK K R c k.1 k.2}.ncard) ∧
      (∀ x1 y1 x2 y2 : ℝ, Band K x1 y1 → Band K x2 y2 → y1 ≤ x2 →
        y1 < x2 ∧
        0 < volume {z | z ∈ Ioo y1 x2 ∧ Dfun K R z ≤ 0 ∧ deriv K.G z = S.m z} ∧
        (∀ t ∈ Ioo y1 x2, Nf S K.G K.lam t ≠ 0 → ∃ p q : ℝ, y1 ≤ p ∧ p < t ∧ t < q ∧ q ≤ x2 ∧
          Nf S K.G K.lam p = 0 ∧ Nf S K.G K.lam q = 0 ∧ (∀ s ∈ Ioo p q, 0 < Nf S K.G K.lam s) ∧
          (∀ᵐ z, z ∈ Ioo p q → deriv K.G z = S.m z) ∧
          0 < volume {z | z ∈ Ioo p q ∧ Dfun K R z < 0}))) := by
  obtain ⟨K, hK, -⟩ := InsSF.exists_KKT hΔ0 hΔ1
  subst hK
  obtain ⟨hlam, hopt, huniq, hshape⟩ := thm_S K R
  exact ⟨K, rfl, hlam, hopt, huniq, hshape,
    fun _ hc _ hfin => ZBand_count K R hu2c hc hfin,
    fun _ _ _ _ h1 h2 hle => ZBand_separation K R hu2c h1 h2 hle,
    fun hTpp => ⟨fun _ _ => Band_iff K R hTpp, fun _ hc _ hfin => Band_count K R hu2c hTpp hc hfin,
      fun _ _ _ _ h1 h2 hle => Band_separation K R hu2c hTpp h1 h2 hle⟩⟩

end InsS6

#print axioms InsS6.exists_maxIv
#print axioms InsS6.noCover_neg
#print axioms InsS6.Z_interval
#print axioms InsS6.ZBand.unique_in_K
#print axioms InsS6.ZBand_count
#print axioms InsS6.ZBand_separation
#print axioms InsS6.CIv.in_Z
#print axioms InsS6.Band_iff
#print axioms InsS6.Band_count
#print axioms InsS6.Band_separation
#print axioms InsS6.ins_thm_S_complete
