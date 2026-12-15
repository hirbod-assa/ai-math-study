/-
ins:thm:S, Step 6 (counting bands), claims/ins.tex l.104; proof proofs/ins.tex l.228-244.

(a) Claim (words).  If there are finitely many maximal open intervals on which
D := A_u(W_Delta - G*) m - A_T > 0 a.e., the number of coinsurance bands is at most that number,
and two consecutive bands are separated by a no-cover band on which D <= 0 on a set of positive
measure (it may vanish identically there).

(b) Lean.  Setting of ins_thm_S.lean (`Setup`, `Std`, `KKT`), plus T'' continuous on (0,1)
(`hTppc`) and u'' continuous on (0,inf) (`hu2c`, u in C^2).  `Dfun z = A_u(w-G z) m z - A_T z`.
* `band_separation`: for every component (p,q) of {N > 0} inside (0,1) (N(p) = N(q) = 0, N > 0
  on (p,q)), the set {z in (p,q) : D z < 0} has positive measure.  (A component of {N > 0} is a
  no-cover band: G' = m there by (SR).)  This is the document's separation statement, for any
  no-cover band that is a component of {N > 0}.
* `Z_interval_in_K`: if D > 0 a.e. on an open interval (k1,k2) inside (0,1), and z' < z'' in it
  are zeros of N with N >= 0 on [z',z''] (true on [s0,z2] by Theorem S), then N = 0 on
  [z',z'']: Z meets (k1,k2) in an interval.  This is the step "Z cap K is an interval".
(c) Differences.  The final counting (each coinsurance band lies in Z and, up to null sets, in
one K; two bands in one K lie in the interval Z cap K, so they are one band) is the
combinatorial wrap-up and is not formalised; neither is the borderline example.  T in C^2 on
(0,1) is assumed (the document assumes T twice differentiable; its proof uses that psi is
absolutely continuous with psi' = psi (A_u m - A_T), which needs more than pointwise T'').
CONDITIONAL on the known facts (structure `KKT`), as Theorem S.
-/
import ins_thm_S

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsS
open InsB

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

variable {S : Setup} (K : KKT S) (R : Std S)

/-- `D = A_u(w - G) m - A_T` -/
noncomputable def Dfun (z : ℝ) : ℝ :=
  (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) * S.m z - (-R.Tpp z / S.Tp z)

/-- `ψ = u'(w - G) T'` -/
noncomputable def psi (z : ℝ) : ℝ := S.u' (S.w - K.G z) * S.Tp z

lemma psi_ac (hTppc : ContinuousOn R.Tpp (Ioo 0 1)) (hu2c : ContinuousOn R.u2 (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    AbsolutelyContinuousOnInterval (psi K) x y := by
  have hM : 0 < S.w - S.M := by linarith [S.wM]
  have hsub : Icc (S.w - S.M) S.w ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hM ht.1
  have hcd : ContDiffOn ℝ 1 S.u' (Icc (S.w - S.M) S.w) :=
    (contDiffOn_one_of_deriv isOpen_Ioi R.hu2 hu2c).mono hsub
  obtain ⟨L, hL⟩ := hcd.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hGac : AbsolutelyContinuousOnInterval K.G x y :=
    K.adm.1.mono (by rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.le hy.le)
  have hgac : AbsolutelyContinuousOnInterval (fun z => S.w - K.G z) x y :=
    ((LipschitzWith.const (α := ℝ) S.w).lipschitzOnWith.absolutelyContinuousOnInterval).sub hGac
  have hmaps : MapsTo (fun z => S.w - K.G z) (uIcc x y) (Icc (S.w - S.M) S.w) := by
    intro z hz
    rw [uIcc_of_le hxy] at hz
    have hzI : z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have := K.adm.bounds S hzI
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have h1 := hL.comp_absolutelyContinuousOnInterval hmaps hgac
  have hTcd : ContDiffOn ℝ 1 S.Tp (uIcc x y) :=
    (contDiffOn_one_of_deriv isOpen_Ioo R.hTpp hTppc).mono
      (by rw [uIcc_of_le hxy]; exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact h1.mul hTcd.absolutelyContinuousOnInterval

/-- Step 6, separation: on a component `(p,q)` of `{N > 0}`, `D < 0` on a set of positive measure. -/
theorem band_separation (hTppc : ContinuousOn R.Tpp (Ioo 0 1)) (hu2c : ContinuousOn R.u2 (Ioi 0))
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
  -- G' = m a.e. on (p,q)
  have hGm : ∀ᵐ z, z ∈ Ioo p q → deriv K.G z = S.m z := by
    filter_upwards [K.SR] with z h hz
    exact (h ⟨by linarith [hz.1], by linarith [hz.2]⟩).2 (hpos z hz)
  have hdiff := K.adm.1.ae_differentiableAt
  -- derivative of ψ is ψ·D ≥ 0 a.e. on (p,q)
  have hder : ∀ᵐ z, z ∈ Ioo p q → 0 ≤ deriv (psi K) z := by
    filter_upwards [hD, hGm, hdiff] with z hDz hGz hdz hz
    have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hGd : HasDerivAt K.G (deriv K.G z) z :=
      (hdz (by rw [uIcc_of_le zero_le_one]; exact ⟨hzI.1.le, hzI.2.le⟩)).hasDerivAt
    have hwz := wealth_pos K ⟨hzI.1.le, hzI.2.le⟩
    have hψ : HasDerivAt (psi K)
        (R.u2 (S.w - K.G z) * (0 - deriv K.G z) * S.Tp z + S.u' (S.w - K.G z) * R.Tpp z) z :=
      (((R.hu2 _ hwz).comp z ((hasDerivAt_const z S.w).sub hGd)).mul (R.hTpp z hzI))
    rw [hψ.deriv]
    have hu := S.u'_pos _ hwz
    have hT := S.Tp_pos z hzI
    have e : R.u2 (S.w - K.G z) * (0 - deriv K.G z) * S.Tp z + S.u' (S.w - K.G z) * R.Tpp z
        = (S.u' (S.w - K.G z) * S.Tp z) * Dfun K R z := by
      unfold Dfun; rw [hGz hz]; field_simp; ring
    rw [e]
    exact mul_nonneg (mul_pos hu hT).le (hDz hz)
  -- ψ nondecreasing on [p,q]
  have hmono : ∀ t ∈ Icc p q, psi K p ≤ psi K t := by
    intro t ht
    have hac := psi_ac K R hTppc hu2c hp ht.1 (lt_of_le_of_lt ht.2 hq)
    have e := hac.integral_deriv_eq_sub
    have : 0 ≤ ∫ s in p..t, deriv (psi K) s := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hder, ae_ne' p, ae_ne' t] with s hs h1 h2 hsI
      exact hs ⟨lt_of_le_of_ne hsI.1 (Ne.symm h1), lt_of_lt_of_le (lt_of_le_of_ne hsI.2 h2) ht.2⟩
    linarith
  -- φ(p) ≤ 0 since N(p) = 0 and N > 0 to the right
  have hpI : p ∈ Ioo (0:ℝ) 1 := ⟨hp, by linarith⟩
  have hφp : phi S K.G K.lam p ≤ 0 := by
    have := deriv_nonneg_of_right (N_hasDeriv K hpI) (by
      filter_upwards [Ioo_mem_nhdsGT hpq] with y hy; rw [hNp]; exact (hpos y hy).le)
    linarith
  have hφ : ∀ t ∈ Icc p q, phi S K.G K.lam t ≤ 0 := by
    intro t ht
    have := hmono t ht
    unfold psi at this
    have e1 : phi S K.G K.lam t = K.lam - S.u' (S.w - K.G t) * S.Tp t := rfl
    have e2 : phi S K.G K.lam p = K.lam - S.u' (S.w - K.G p) * S.Tp p := rfl
    linarith
  -- then N(t) ≤ N(q) = 0 for t = (p+q)/2
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = (p + q) / 2 := ⟨_, rfl⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨by rw [htd]; linarith, by rw [htd]; linarith⟩
  have hqI : q ∈ Icc (0:ℝ) 1 := ⟨by linarith, hq.le⟩
  have hsub := N_sub K htI hqI
  have hle : ∫ s in t..q, phi S K.G K.lam s ≤ ∫ s in t..q, (0:ℝ) :=
    intervalIntegral.integral_mono_on (by rw [htd]; linarith) (phi_ii K htI hqI) intervalIntegrable_const
      (fun s hs => hφ s ⟨by linarith [hs.1, htd], hs.2⟩)
  simp only [intervalIntegral.integral_zero] at hle
  have := hpos t ⟨by rw [htd]; linarith, by rw [htd]; linarith⟩
  linarith

/-- Step 6, "`Z ∩ K` is an interval": on an interval where `D > 0` a.e., two zeros of `N` with
`N ≥ 0` between them (as on `[s0,z2]`) enclose only zeros. -/
theorem Z_interval_in_K (hTppc : ContinuousOn R.Tpp (Ioo 0 1)) (hu2c : ContinuousOn R.u2 (Ioi 0))
    {k1 k2 : ℝ} (hk1 : 0 ≤ k1) (hk2 : k2 ≤ 1) (hDK : ∀ᵐ z, z ∈ Ioo k1 k2 → 0 < Dfun K R z)
    {z' z'' : ℝ} (hz' : z' ∈ Ioo k1 k2) (hz'' : z'' ∈ Ioo k1 k2)
    (hN' : Nf S K.G K.lam z' = 0) (hN'' : Nf S K.G K.lam z'' = 0)
    (hnn : ∀ t ∈ Icc z' z'', 0 ≤ Nf S K.G K.lam t) :
    ∀ t ∈ Icc z' z'', Nf S K.G K.lam t = 0 := by
  intro t ht
  by_contra hne
  have htpos : 0 < Nf S K.G K.lam t := lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
  set f := fun x => -Nf S K.G K.lam x with hf
  have hfc : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → ContinuousOn f (Icc x y) :=
    fun x y hx hy => ((N_cont K).mono (Icc_subset_Icc hx hy)).neg
  have hz'0 : 0 ≤ z' := by linarith [hz'.1]
  have hz''1 : z'' ≤ 1 := by linarith [hz''.2]
  obtain ⟨s1, hs1, hf1, hneg1⟩ := cross_down ht.1 (hfc z' t hz'0 (by linarith [ht.2]))
    (by simp [hf, hN']) (by simp [hf, htpos])
  obtain ⟨s2, hs2, hf2, hneg2⟩ := cross_up ht.2 (hfc t z'' (by linarith [ht.1]) hz''1)
    (by simp [hf, htpos]) (by simp [hf, hN''])
  have hN1 : Nf S K.G K.lam s1 = 0 := by simpa [hf] using hf1
  have hN2 : Nf S K.G K.lam s2 = 0 := by simpa [hf] using hf2
  have hp : 0 < s1 := lt_of_le_of_lt hk1 (lt_of_lt_of_le hz'.1 hs1.1)
  have hq : s2 < 1 := lt_of_lt_of_le (lt_of_le_of_lt hs2.2 hz''.2) hk2
  have hpos : ∀ r ∈ Ioo s1 s2, 0 < Nf S K.G K.lam r := by
    intro r hr
    rcases le_or_gt r t with h | h
    · have := hneg1 r ⟨hr.1, h⟩; simp only [hf] at this; linarith
    · have := hneg2 r ⟨h.le, hr.2⟩; simp only [hf] at this; linarith
  have hsep := band_separation K R hTppc hu2c hp (by linarith [hs1.2, hs2.1]) hq hN1 hN2 hpos
  have hnull : volume {z | z ∈ Ioo s1 s2 ∧ Dfun K R z < 0} = 0 := by
    rw [ae_iff] at hDK
    refine measure_mono_null (fun z hz => ?_) hDK
    simp only [mem_ofPred_eq, not_imp, not_lt]
    exact ⟨⟨lt_of_lt_of_le hz'.1 (hs1.1.trans hz.1.1.le),
      lt_of_lt_of_le (hz.1.2.trans_le hs2.2) hz''.2.le⟩, hz.2.le⟩
  rw [hnull] at hsep
  exact lt_irrefl _ hsep

end InsS

#print axioms InsS.band_separation
#print axioms InsS.Z_interval_in_K
