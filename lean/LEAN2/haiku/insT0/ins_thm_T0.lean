/-
ins:thm:T, part (ii), the case c = 0 (endpoint).  File: ins_thm_T0.lean (imports ins_thm_T2, which imports
ins_thm_T; both copied unchanged from PROOF/LEAN2/codex2/C and built into lib/).

(a) Claim (words).  Exponential utility u(x) = 1 - exp(-alpha x); m continuous and positive on (0,a]; A_T/m
nonincreasing on (0,a] (not used in the c = 0 argument below); alpha_a = A_T(a)/m(a) < alpha; A_T = -T''/T';
c = inf{z : alpha m > A_T on (z,a)} = 0.  Then Delta(s0) = (1/alpha)[int_{s0}^a ln(T'(s0)/T'(z)) dz
+ (1-a) ln(T'(s0)/T'(a))] has the limit Delta(0+) as s0 -> 0+ (the claim reads Delta(0) := Delta(0+)), and for
every Delta in (0, Delta(0+)] the unique optimum of (eqP) with budget Delta is the contract with arc
G* = (1/alpha) ln(T'(s0)/T'(z)) on [s0,a] (for Delta = Delta(0+): s0 = 0, arc (1/alpha) ln(T'(0+)/T'(z))),
and it is not a deductible or threefold contract.

(b) Lean statements.
  InsB.T0_limit      : T'(s) -> T0 as s -> 0+ for some T0 > T'(a)  (from H on (0,a) and monotonicity).
  InsB.budget0_eq    : budget(0) with T'(0) := T0 equals the claim's Delta(0+) formula.
  InsB.budget_tendsto: Delta(s0) -> Delta(0+) as s0 -> 0+.
  InsB.EP.optimal, InsB.EP.unique : the endpoint contract G* is optimal and unique among admissible H with
                     int H >= int G*.   InsB.EP.not_threefold : not deductible/threefold.
  InsB.T_ii_zero     : the main statement (below).

(c) Lean definitions against the document.
  Setup (ins_thm_T.lean): T, Tp = T', u, u', m, M, w with the standing data (T(1)=1, T' > 0 on (0,1),
  T' strictly decreasing on (0,b), strictly increasing on (b,1), m >= 0 integrable, M = int m < w).
  Adm S H: AC on [0,1], H(0)=0, 0 <= H' <= m a.e.  = the admissible class of (eqP).  Uf S H = int u(w-H) T'.
  budget alpha a L s = ((1-s)L(s) - int_s^a L - (1-a)L(a))/alpha with L = log T'; equals Delta(s0) by budget_eq.
  Te S T0 z = T'(z) for z > 0 and T0 for z = 0 (the extension of T' to 0 by its limit).
  EP.L E z = log Te(z);  EP.g E t = (A_T(t)/alpha) on (0,a], 0 after a  (A_T/alpha = -Tpp/(Tp alpha));
  EP.Gh E z = alpha^{-1}(log T0 - log Te z), the arc at s0 = 0;  EP.Gs E z = int_0^z g (the endpoint contract);
  lam E = u'(w) T0 (the multiplier);  Cset S alpha a Tpp = {z in [0,a) : A_T < alpha m on (z,a)}.
  The claim's c is sInf (Cset): hypothesis hc0 : sInf (Cset ...) = 0.

(d) Differences (all deliberate; none weakens the claim silently).
  1. Lean sInf of a set unbounded below is junk; so c is defined as sInf of Cset, a subset of [0,a) (the
     document's z in (0,a) implicitly). Nonemptiness of Cset is PROVED from alpha > alpha_a (hypothesis hαa:
     A_T(a)/m(a) < alpha, with m(a) > 0 and m continuous on (0,a]); it is not an extra hypothesis.
  2. u: only u' is fixed (hu' : u' y = alpha exp(-alpha y)); u itself is any primitive (Setup.u_der). Optimal
     contracts do not change under adding a constant to u, so this covers u = 1 - exp(-alpha x).
  3. Not used: A_T/m nonincreasing, T'(0+) > 1, T'(1-) = +inf, u strictly increasing (only u' > 0 in Setup),
     m positive on (0,a] (only m(a) > 0 used).  The c = 0 argument needs T'(0+) finite; this is DERIVED from
     H on (0,a) via arc_le_M (the bound T'(s) <= T'(a) exp(alpha M)).
  4. The premium-to-budget translation Delta = EX - pi/(1+rho) and the interval of premia is not formalised
     (as in T_ii); the statement is in the budget Delta of (eqP).
  5. "Deductible or threefold" is the G-form: no a.e. G' = m 1_{(z1,z2)} (propB_shape style).
  6. Part (i) is not in this file (see ins_thm_S.lean: conditional on a KKT hypothesis).
  7. The numerical data alpha_a = 1.7032849... of Example/Theorem are NOT checked here.
  8. The c > 0 case is ins_thm_T2.lean (InsB.T_ii), used for Delta < Delta(0+).
-/
import ins_thm_T2

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsB

variable (S : Setup)

/-- Tpp is nonpositive where T' is decreasing. -/
lemma Tpp_nonpos {Tpp : ℝ → ℝ} (hTpp : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt S.Tp (Tpp z) z)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) S.b) : Tpp x ≤ 0 := by
  have hacc : AccPt x (𝓟 (Ioo (0:ℝ) S.b)) := by
    rw [accPt_principal_iff_nhdsWithin]
    have h : Ioo (0:ℝ) S.b ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have : 𝓝[Ioo (0:ℝ) S.b \ {x}] x = 𝓝[≠] x := by
      rw [sdiff_eq_compl_inter, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds h)]
    rw [this]; infer_instance
  have hx1 : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, hx.2.trans S.hb1⟩
  exact (hTpp x hx1).hasDerivWithinAt (s := Ioo (0:ℝ) S.b) |>.nonpos_of_antitoneOn hacc
    (S.Tp_anti.antitoneOn)

/-- Under (H) on (0,a): `T'(s) ≤ T'(a) e^{alpha M}` for `s` in (0,a). -/
lemma Tp_le_bound {α a : ℝ} (hα : 0 < α) {Tpp : ℝ → ℝ}
    (hTpp : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt S.Tp (Tpp z) z) (hTppc : ContinuousOn Tpp (Ioo 0 1))
    (ha1 : a < 1) (hH : ∀ t ∈ Ioo (0:ℝ) a, -(Tpp t) / S.Tp t ≤ α * S.m t)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) a) :
    S.Tp s ≤ S.Tp a * Real.exp (α * S.M) := by
  have hb := arc_le_M S hα Tpp hTpp hTppc hs.1 hs.2.le ha1
    (fun t ht => hH t ⟨hs.1.trans ht.1, ht.2⟩)
  have h2 := mul_le_mul_of_nonneg_left hb hα.le
  rw [← mul_assoc, mul_one_div_cancel hα.ne', one_mul] at h2
  have hTa : 0 < S.Tp a := S.Tp_pos a ⟨hs.1.trans hs.2, ha1⟩
  have hTs : 0 < S.Tp s := S.Tp_pos s ⟨hs.1, hs.2.trans ha1⟩
  have hlog : Real.log (S.Tp s) ≤ Real.log (S.Tp a) + α * S.M := by linarith
  have := (Real.log_le_iff_le_exp hTs).1 hlog
  rwa [Real.exp_add, Real.exp_log hTa] at this

/-- The limit of `T'` at `0+` exists; it is positive, exceeds `T'(a)` and dominates `T'` on (0,a). -/
lemma T0_limit {α a : ℝ} (hα : 0 < α) {Tpp : ℝ → ℝ}
    (hTpp : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt S.Tp (Tpp z) z) (hTppc : ContinuousOn Tpp (Ioo 0 1))
    (ha0 : 0 < a) (hab : a < S.b) (ha1 : a < 1)
    (hH : ∀ t ∈ Ioo (0:ℝ) a, -(Tpp t) / S.Tp t ≤ α * S.m t) :
    ∃ T0 : ℝ, Tendsto S.Tp (𝓝[>] 0) (𝓝 T0) ∧ S.Tp a < T0 ∧ ∀ s ∈ Ioo (0:ℝ) a, S.Tp s ≤ T0 := by
  have hanti : AntitoneOn S.Tp (Ioo (0:ℝ) a) :=
    S.Tp_anti.antitoneOn.mono (Ioo_subset_Ioo_right hab.le)
  have hbdd : BddAbove (S.Tp '' Ioo (0:ℝ) a) := by
    refine ⟨S.Tp a * Real.exp (α * S.M), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Tp_le_bound S hα hTpp hTppc ha1 hH hs
  have hlim := hanti.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 ha0) hbdd
  refine ⟨sSup (S.Tp '' Ioo (0:ℝ) a), hlim, ?_, fun s hs => le_csSup hbdd ⟨s, hs, rfl⟩⟩
  have hm : a / 2 ∈ Ioo (0:ℝ) a := ⟨by linarith, by linarith⟩
  have h1 : S.Tp (a/2) ≤ sSup (S.Tp '' Ioo (0:ℝ) a) := le_csSup hbdd ⟨a/2, hm, rfl⟩
  have h2 : S.Tp a < S.Tp (a/2) :=
    S.Tp_anti ⟨by linarith [hm.1], by linarith [hm.2, hab]⟩ ⟨ha0, hab⟩ (by linarith)
  linarith

/-- `T'` with its value at `0` replaced by the limit `T0`. -/
noncomputable def Te (T0 : ℝ) (z : ℝ) : ℝ := if z = 0 then T0 else S.Tp z

lemma Te_pos {T0 a : ℝ} (hT0 : 0 < T0) (ha1 : a < 1) {z : ℝ} (hz : z ∈ Icc (0:ℝ) a) :
    0 < Te S T0 z := by
  unfold Te
  split_ifs with h
  · exact hT0
  · exact S.Tp_pos z ⟨lt_of_le_of_ne hz.1 (Ne.symm h), hz.2.trans_lt ha1⟩

lemma Te_contOn {T0 a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlim : Tendsto S.Tp (𝓝[>] 0) (𝓝 T0)) : ContinuousOn (Te S T0) (Icc 0 a) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    have h1 : Tendsto (Te S T0) (𝓝[>] (0:ℝ)) (𝓝 T0) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ 0 := ne_of_gt hz
      simp [Te, hz']
    have h2 : ContinuousWithinAt (Te S T0) (Ioi 0) 0 := by
      unfold ContinuousWithinAt
      rw [show Te S T0 0 = T0 by simp [Te]]
      exact h1
    exact (continuousWithinAt_Ioi_iff_Ici.1 h2).mono Icc_subset_Ici_self
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ha1
    have hc : ContinuousAt S.Tp x := S.Tp_cont.continuousAt (Ioo_mem_nhds hxpos hx1)
    have he : Te S T0 =ᶠ[𝓝 x] S.Tp := by
      filter_upwards [Ioi_mem_nhds hxpos] with z hz
      have hz' : z ≠ 0 := ne_of_gt hz
      simp [Te, hz']
    exact (hc.congr he.symm).continuousWithinAt

lemma budget_Le_eq {α a T0 s : ℝ} (hs : s ∈ Ioc (0:ℝ) a) :
    budget α a (fun z => Real.log (Te S T0 z)) s = budget α a (fun z => Real.log (S.Tp z)) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs.1
  have ha0 : a ≠ 0 := ne_of_gt (hs.1.trans_le hs.2)
  have hI : (∫ z in s..a, Real.log (Te S T0 z)) = ∫ z in s..a, Real.log (S.Tp z) := by
    refine intervalIntegral.integral_congr (fun z hz => ?_)
    rw [uIcc_of_le hs.2] at hz
    have hz0 : z ≠ 0 := ne_of_gt (lt_of_lt_of_le hs.1 hz.1)
    simp [Te, hz0]
  simp only [budget]
  rw [hI]
  simp [Te, hs0, ha0]

lemma budget_tendsto {α a T0 : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT0 : 0 < T0)
    (hlim : Tendsto S.Tp (𝓝[>] 0) (𝓝 T0)) :
    Tendsto (budget α a (fun z => Real.log (S.Tp z))) (𝓝[>] 0)
      (𝓝 (budget α a (fun z => Real.log (Te S T0 z)) 0)) := by
  have hL : ContinuousOn (fun z => Real.log (Te S T0 z)) (Icc 0 a) :=
    ContinuousOn.log (Te_contOn S ha0 ha1 hlim) (fun z hz => (Te_pos S hT0 ha1 hz).ne')
  have hc : ContinuousOn (budget α a (fun z => Real.log (Te S T0 z))) (Icc 0 a) :=
    budget_continuous ha0.le hL
  have hcw : ContinuousWithinAt (budget α a (fun z => Real.log (Te S T0 z))) (Ioi 0) 0 := by
    apply ContinuousWithinAt.mono_of_mem_nhdsWithin (hc 0 ⟨le_rfl, ha0.le⟩)
    exact mem_of_superset (Ioc_mem_nhdsGT ha0) Ioc_subset_Icc_self
  have hEq : budget α a (fun z => Real.log (Te S T0 z)) =ᶠ[𝓝[>] (0:ℝ)]
      budget α a (fun z => Real.log (S.Tp z)) := by
    filter_upwards [Ioo_mem_nhdsGT ha0] with s hs
    exact budget_Le_eq S ⟨hs.1, hs.2.le⟩
  exact Tendsto.congr' hEq hcw

lemma budget0_eq {α a T0 : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT0 : 0 < T0)
    (hlim : Tendsto S.Tp (𝓝[>] 0) (𝓝 T0)) :
    budget α a (fun z => Real.log (Te S T0 z)) 0 =
      (∫ z in (0:ℝ)..a, (1/α) * Real.log (T0 / S.Tp z)) + (1-a) * ((1/α) * Real.log (T0 / S.Tp a)) := by
  have hL : ContinuousOn (fun z => Real.log (Te S T0 z)) (Icc 0 a) :=
    ContinuousOn.log (Te_contOn S ha0 ha1 hlim) (fun z hz => (Te_pos S hT0 ha1 hz).ne')
  have hi : IntervalIntegrable (fun z => Real.log (Te S T0 z)) volume 0 a :=
    hL.intervalIntegrable_of_Icc ha0.le
  have h0 : Te S T0 0 = T0 := by simp [Te]
  have hTa : Te S T0 a = S.Tp a := by simp [Te, ne_of_gt ha0]
  rw [budget_eq hi]
  rw [h0, hTa]
  congr 1
  · apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [uIoc_of_le ha0.le] at hx
    have hxne : x ≠ 0 := ne_of_gt hx.1
    have hxp : 0 < S.Tp x := S.Tp_pos x ⟨hx.1, hx.2.trans_lt ha1⟩
    show (1/α) * (Real.log T0 - Real.log (Te S T0 x)) = (1/α) * Real.log (T0 / S.Tp x)
    simp only [Te, if_neg hxne]
    rw [Real.log_div hT0.ne' hxp.ne']
  · rw [Real.log_div hT0.ne' (S.Tp_pos a ⟨ha0, ha1⟩).ne']

/-- Data of the endpoint case `c = 0`: `alpha`, the tangent point `a`, the derivative `Tpp = T''`,
the strict inequality `A_T < alpha m` on `(0,a)`, and the limit `T0 = T'(0+)` (with `T'(a) < T0`). -/
structure EP (S : Setup) where
  α : ℝ
  hα : 0 < α
  Tpp : ℝ → ℝ
  hTpp : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt S.Tp (Tpp z) z
  hTppc : ContinuousOn Tpp (Ioo 0 1)
  a : ℝ
  ha0 : 0 < a
  hab : a < S.b
  ha : S.Tp a * (1 - a) = 1 - S.T a
  hH : ∀ t ∈ Ioo (0:ℝ) a, -(Tpp t) / S.Tp t < α * S.m t
  T0 : ℝ
  hT0 : 0 < T0
  hlim : Tendsto S.Tp (𝓝[>] 0) (𝓝 T0)
  hTa : S.Tp a < T0
  hu' : ∀ y, S.u' y = α * Real.exp (-α * y)

namespace EP

/-- `log T'` with `T'(0)` read as `T0`. -/
noncomputable def L {S : Setup} (E : EP S) (z : ℝ) : ℝ := Real.log (Te S E.T0 z)

/-- the density of the endpoint contract: `A_T/alpha` on `(0,a]`, zero after `a`. -/
noncomputable def g {S : Setup} (E : EP S) (t : ℝ) : ℝ :=
  (Ioc (0:ℝ) E.a).indicator (fun t => (-(E.Tpp t) / S.Tp t) / E.α) t

/-- the arc `alpha^{-1} (log T'(0) - log T'(z))` -/
noncomputable def Gh {S : Setup} (E : EP S) (z : ℝ) : ℝ := (1 / E.α) * (E.L 0 - E.L z)

/-- the endpoint contract -/
noncomputable def Gs {S : Setup} (E : EP S) (z : ℝ) : ℝ := ∫ t in (0:ℝ)..z, E.g t

lemma a_lt_one {S : Setup} (E : EP S) : E.a < 1 := E.hab.trans S.hb1

lemma Tpp_nonpos_mem {S : Setup} (E : EP S) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) E.a) : E.Tpp t ≤ 0 :=
  Tpp_nonpos S E.hTpp ⟨ht.1, ht.2.trans_lt E.hab⟩

lemma g_of_mem {S : Setup} (E : EP S) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) E.a) :
    E.g t = (-(E.Tpp t) / S.Tp t) / E.α := by
  unfold g; exact Set.indicator_of_mem ht _

lemma g_of_gt {S : Setup} (E : EP S) {t : ℝ} (ht : E.a < t) : E.g t = 0 := by
  unfold g
  exact Set.indicator_of_notMem (fun h => absurd h.2 (not_le.2 ht)) _

lemma g_nonneg_mem {S : Setup} (E : EP S) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) E.a) : 0 ≤ E.g t := by
  rw [E.g_of_mem ⟨ht.1, ht.2.le⟩]
  have hT : 0 < S.Tp t := S.Tp_pos t ⟨ht.1, ht.2.trans E.a_lt_one⟩
  exact div_nonneg (div_nonneg (neg_nonneg.2 (E.Tpp_nonpos_mem ⟨ht.1, ht.2.le⟩)) hT.le) E.hα.le

lemma g_lt_m {S : Setup} (E : EP S) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) E.a) : E.g t < S.m t := by
  rw [E.g_of_mem ⟨ht.1, ht.2.le⟩, div_lt_iff₀ E.hα]
  have := E.hH t ht
  linarith [mul_comm (S.m t) E.α]

lemma g_bounds {S : Setup} (E : EP S) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hta : t ≠ E.a) :
    0 ≤ E.g t ∧ E.g t ≤ S.m t := by
  by_cases h : t ≤ E.a
  · have hlt : t < E.a := lt_of_le_of_ne h hta
    exact ⟨E.g_nonneg_mem ⟨ht.1, hlt⟩, (E.g_lt_m ⟨ht.1, hlt⟩).le⟩
  · push Not at h
    rw [E.g_of_gt h]
    exact ⟨le_rfl, S.m_nonneg t ht⟩

lemma L_cont {S : Setup} (E : EP S) : ContinuousOn E.L (Icc 0 E.a) :=
  ContinuousOn.log (Te_contOn S E.ha0 E.a_lt_one E.hlim)
    (fun z hz => (Te_pos S E.hT0 E.a_lt_one hz).ne')

lemma Gh_cont {S : Setup} (E : EP S) : ContinuousOn E.Gh (Icc 0 E.a) :=
  ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const E.L_cont)

lemma Gh_zero {S : Setup} (E : EP S) : E.Gh 0 = 0 := by
  simp [Gh]

lemma Gh_hasDeriv {S : Setup} (E : EP S) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) E.a) : HasDerivAt E.Gh (E.g x) x := by
  have hx1 : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, hx.2.trans E.a_lt_one⟩
  have hTp : S.Tp x ≠ 0 := (S.Tp_pos x hx1).ne'
  have hd : HasDerivAt (fun y => (1/E.α) * (Real.log E.T0 - Real.log (S.Tp y)))
      ((1/E.α) * (0 - E.Tpp x / S.Tp x)) x :=
    ((hasDerivAt_const x (Real.log E.T0)).sub ((E.hTpp x hx1).log hTp)).const_mul (1/E.α)
  have hev : E.Gh =ᶠ[𝓝 x] (fun y => (1/E.α) * (Real.log E.T0 - Real.log (S.Tp y))) := by
    filter_upwards [Ioi_mem_nhds hx.1] with y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    have h0 : E.L 0 = Real.log E.T0 := by simp [L, Te]
    have hyL : E.L y = Real.log (S.Tp y) := by simp [L, Te, hy0]
    simp only [Gh, h0, hyL]
  have hd' := hd.congr_of_eventuallyEq hev
  rw [E.g_of_mem ⟨hx.1, hx.2.le⟩]
  convert hd' using 1
  ring

lemma int0a {S : Setup} (E : EP S) : IntervalIntegrable (E.g) volume 0 E.a := by
  have hmin : min (0:ℝ) E.a = 0 := min_eq_left E.ha0.le
  have hmax : max (0:ℝ) E.a = E.a := max_eq_right E.ha0.le
  refine intervalIntegrable_deriv_of_nonneg (g := E.Gh) ?_ ?_ ?_
  · rw [uIcc_of_le E.ha0.le]; exact E.Gh_cont
  · intro x hx; rw [hmin, hmax] at hx; exact E.Gh_hasDeriv hx
  · intro x hx; rw [hmin, hmax] at hx; exact E.g_nonneg_mem hx

lemma int_a1 {S : Setup} (E : EP S) : IntervalIntegrable (E.g) volume E.a 1 := by
  refine intervalIntegrable_iff.2 ?_
  rw [uIoc_of_le E.a_lt_one.le]
  exact (integrableOn_zero).congr_fun (fun t ht => (E.g_of_gt ht.1).symm) measurableSet_Ioc

lemma int01 {S : Setup} (E : EP S) : IntervalIntegrable (E.g) volume 0 1 := E.int0a.trans E.int_a1

lemma Gs_eq_Gh {S : Setup} (E : EP S) {z : ℝ} (hz : z ∈ Icc (0:ℝ) E.a) : E.Gs z = E.Gh z := by
  rcases hz.1.eq_or_lt with h0 | hpos
  · subst h0
    simp [Gs, E.Gh_zero]
  · have hcont : ContinuousOn E.Gh (Icc 0 z) := E.Gh_cont.mono (Icc_subset_Icc le_rfl hz.2)
    have hd : ∀ x ∈ Ioo (0:ℝ) z, HasDerivAt E.Gh (E.g x) x :=
      fun x hx => E.Gh_hasDeriv ⟨hx.1, hx.2.trans_le hz.2⟩
    have hint : IntervalIntegrable (E.g) volume 0 z := E.int0a.mono_set (by
      rw [uIcc_of_le hpos.le, uIcc_of_le E.ha0.le]; exact Icc_subset_Icc le_rfl hz.2)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpos.le hcont hd hint
    unfold Gs
    rw [this, E.Gh_zero, sub_zero]

lemma Gs_eq_const {S : Setup} (E : EP S) {z : ℝ} (hz : z ∈ Icc E.a 1) : E.Gs z = E.Gh E.a := by
  have hiaz : IntervalIntegrable (E.g) volume E.a z := E.int_a1.mono_set (by
    rw [uIcc_of_le hz.1, uIcc_of_le E.a_lt_one.le]; exact Icc_subset_Icc le_rfl hz.2)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals E.int0a hiaz
  have h0 : ∫ t in E.a..z, E.g t = ∫ t in E.a..z, (0:ℝ) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le hz.1] at ht; exact E.g_of_gt ht.1))
  have hA := E.Gs_eq_Gh ⟨E.ha0.le, le_rfl⟩
  unfold Gs at hA ⊢
  rw [← hsplit, h0, intervalIntegral.integral_zero, add_zero]
  exact hA

lemma deriv_ae {S : Setup} (E : EP S) : ∀ᵐ x : ℝ, x ∈ Ioc (0:ℝ) 1 → deriv E.Gs x = E.g x := by
  filter_upwards [(E.int01).ae_hasDerivAt_integral] with x hd hx
  have hxm : x ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩
  exact (hd hxm 0 (by simp)).deriv

lemma Gs_adm {S : Setup} (E : EP S) : Adm S E.Gs := by
  refine ⟨(E.int01).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp),
    by simp [Gs], ?_⟩
  have hae : ∀ᵐ x : ℝ, x ≠ E.a := by simp [ae_iff, measure_singleton]
  filter_upwards [E.deriv_ae, hae, ae_ne_one] with x hd hxa h1 hx
  rw [hd hx]
  exact E.g_bounds ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩ hxa


/-- the multiplier `lambda = u'(w) T'(0)` of the endpoint contract -/
noncomputable def lam {S : Setup} (E : EP S) : ℝ := S.u' S.w * E.T0

lemma lam_pos {S : Setup} (E : EP S) : 0 < E.lam := by
  unfold lam; rw [E.hu']
  exact mul_pos (mul_pos E.hα (Real.exp_pos _)) E.hT0

lemma L_zero {S : Setup} (E : EP S) : E.L 0 = Real.log E.T0 := by simp [L, Te]

lemma L_of_pos {S : Setup} (E : EP S) {t : ℝ} (ht : 0 < t) : E.L t = Real.log (S.Tp t) := by
  simp [L, Te, ne_of_gt ht]

lemma arc_eq {S : Setup} (E : EP S) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) E.a) :
    E.Gs t = (1/E.α) * (Real.log E.T0 - Real.log (S.Tp t)) := by
  rw [E.Gs_eq_Gh ⟨ht.1.le, ht.2⟩]
  unfold Gh
  rw [E.L_zero, E.L_of_pos ht.1]

lemma arc_phi {S : Setup} (E : EP S) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) E.a) :
    S.u' (S.w - E.Gs t) * S.Tp t = E.lam := by
  have hT : S.Tp t ≠ 0 := (S.Tp_pos t ⟨ht.1, ht.2.trans_lt E.a_lt_one⟩).ne'
  have hTp := S.Tp_pos t ⟨ht.1, ht.2.trans_lt E.a_lt_one⟩
  have h1 : E.α * ((1/E.α) * (Real.log E.T0 - Real.log (S.Tp t)))
      = Real.log E.T0 - Real.log (S.Tp t) := by
    rw [← mul_assoc, mul_one_div_cancel E.hα.ne', one_mul]
  have key : -E.α * (S.w - (1/E.α) * (Real.log E.T0 - Real.log (S.Tp t)))
      = -E.α * S.w + (Real.log E.T0 - Real.log (S.Tp t)) := by linear_combination h1
  have hexp : Real.exp (-E.α * (S.w - (1/E.α) * (Real.log E.T0 - Real.log (S.Tp t))))
      = Real.exp (-E.α * S.w) * (E.T0 / S.Tp t) := by
    rw [key, Real.exp_add, Real.exp_sub, Real.exp_log E.hT0, Real.exp_log hTp]
  rw [E.arc_eq ht]
  unfold lam
  rw [E.hu', E.hu' S.w]
  rw [hexp]
  field_simp

lemma phi_mid {S : Setup} (E : EP S) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) E.a) :
    phi S E.Gs E.lam t = 0 := by
  unfold phi; rw [E.arc_phi ht, sub_self]

lemma ck_Tp {S : Setup} (E : EP S) : S.u' (S.w - E.Gs E.a) * S.Tp E.a = E.lam :=
  E.arc_phi ⟨E.ha0, le_rfl⟩

lemma ck_pos {S : Setup} (E : EP S) : 0 < S.u' (S.w - E.Gs E.a) :=
  S.u'_pos _ (E.Gs_adm.wealth S ⟨E.ha0.le, E.a_lt_one.le⟩)

lemma Nf_formula {S : Setup} (E : EP S) {z : ℝ} (hz : z ∈ Icc E.a 1) :
    Nf S E.Gs E.lam z = E.lam * (1 - z) - S.u' (S.w - E.Gs E.a) * (1 - S.T z) := by
  have hz0 : 0 < z := E.ha0.trans_le hz.1
  have hI : EqOn (phi S E.Gs E.lam) (fun t => E.lam - S.u' (S.w - E.Gs E.a) * S.Tp t) (uIcc z 1) := by
    intro t ht
    rw [uIcc_of_le hz.2] at ht
    have hta : t ∈ Icc E.a 1 := ⟨hz.1.trans ht.1, ht.2⟩
    unfold phi
    rw [E.Gs_eq_const hta, E.Gs_eq_const ⟨le_rfl, E.a_lt_one.le⟩]
  have hTi : IntervalIntegrable S.Tp volume z 1 := (Tp_int S).mono_set (by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hz.2]; exact Icc_subset_Icc hz0.le le_rfl)
  unfold Nf
  rw [intervalIntegral.integral_congr hI]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hTi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, int_Tp S hz0 hz.2]
  simp only [smul_eq_mul]
  ring

lemma Nf_mid {S : Setup} (E : EP S) {z : ℝ} (hz : z ∈ Icc (0:ℝ) E.a) :
    Nf S E.Gs E.lam z = 0 := by
  have hphi01 := phi_int S E.Gs_adm E.lam
  have h1 : IntervalIntegrable (phi S E.Gs E.lam) volume z E.a := hphi01.mono_set (by
    rw [uIcc_of_le hz.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hz.1 E.a_lt_one.le)
  have h2 : IntervalIntegrable (phi S E.Gs E.lam) volume E.a 1 := hphi01.mono_set (by
    rw [uIcc_of_le E.a_lt_one.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc E.ha0.le le_rfl)
  have hA : ∫ t in z..E.a, phi S E.Gs E.lam t = ∫ t in z..E.a, (0:ℝ) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le hz.2] at ht
      exact E.phi_mid ⟨lt_of_le_of_lt hz.1 ht.1, ht.2⟩))
  have hNa : Nf S E.Gs E.lam E.a = 0 := by
    rw [E.Nf_formula ⟨le_rfl, E.a_lt_one.le⟩, ← E.ck_Tp]
    linear_combination (S.u' (S.w - E.Gs E.a)) * E.ha
  unfold Nf at hNa
  unfold Nf
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hA, intervalIntegral.integral_zero,
    zero_add]
  exact hNa

lemma Nf_nonpos {S : Setup} (E : EP S) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    Nf S E.Gs E.lam z ≤ 0 := by
  by_cases h : z ≤ E.a
  · rw [E.Nf_mid ⟨hz.1, h⟩]
  · push Not at h
    have hz' : z ∈ Icc E.a 1 := ⟨h.le, hz.2⟩
    rw [E.Nf_formula hz']
    have hT := T_le_L S E.ha0 E.hab E.ha hz'
    have hck := E.ck_pos
    have h1 : S.Tp E.a * (1 - z) ≤ 1 - S.T z := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hck.le
    have h3 : E.lam * (1 - z) = S.u' (S.w - E.Gs E.a) * (S.Tp E.a * (1 - z)) := by
      rw [← E.ck_Tp]; ring
    rw [h3]
    linarith

lemma NG {S : Setup} (E : EP S) :
    ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → Nf S E.Gs E.lam z * deriv E.Gs z = 0 := by
  filter_upwards [E.deriv_ae] with z hd hz
  rw [hd hz]
  by_cases h : z ≤ E.a
  · rw [E.Nf_mid ⟨hz.1.le, h⟩, zero_mul]
  · push Not at h
    rw [E.g_of_gt h, mul_zero]

lemma N_le {S : Setup} (E : EP S) : ∀ z ∈ Icc (0:ℝ) 1, Nf S E.Gs E.lam z ≤ 0 :=
  fun z hz => E.Nf_nonpos hz

/-- Optimality of the endpoint contract among admissible `H` with `int H >= Delta(0+)`. -/
theorem optimal {S : Setup} (E : EP S) {H : ℝ → ℝ} (hH : Adm S H)
    (hI : ∫ z in (0:ℝ)..1, E.Gs z ≤ ∫ z in (0:ℝ)..1, H z) : Uf S H ≤ Uf S E.Gs := by
  have := suff S E.Gs_adm hH E.lam_pos.le hI E.N_le E.NG
  have h0 : 0 ≤ ∫ z in (0:ℝ)..1, Efun S E.Gs H z * S.Tp z := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_zero, ae_ne_one] with x h0 h1 hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
    exact mul_nonneg (Efun_nonneg S E.Gs_adm hH hx) (S.Tp_pos x hx').le
  linarith

/-- Uniqueness of the endpoint contract. -/
theorem unique {S : Setup} (E : EP S) {H : ℝ → ℝ} (hH : Adm S H)
    (hI : ∫ z in (0:ℝ)..1, E.Gs z ≤ ∫ z in (0:ℝ)..1, H z)
    (hU : Uf S E.Gs ≤ Uf S H) : ∀ z ∈ Icc (0:ℝ) 1, H z = E.Gs z := by
  have hs := suff S E.Gs_adm hH E.lam_pos.le hI E.N_le E.NG
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)), 0 ≤ Efun S E.Gs H x * S.Tp x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ne_one] with x h1 hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩
    exact mul_nonneg (Efun_nonneg S E.Gs_adm hH ⟨hx.1.le, hx.2⟩) (S.Tp_pos x hx').le
  have hint : IntervalIntegrable (fun z => Efun S E.Gs H z * S.Tp z) volume 0 1 :=
    ii_mul_Tp S (Efun_cont S E.Gs_adm hH)
  have h0 : 0 ≤ ∫ z in (0:ℝ)..1, Efun S E.Gs H z * S.Tp z := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_zero, ae_ne_one] with x h0 h1 hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
    exact mul_nonneg (Efun_nonneg S E.Gs_adm hH hx) (S.Tp_pos x hx').le
  have hz : ∫ z in (0:ℝ)..1, Efun S E.Gs H z * S.Tp z = 0 := by linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one hnn hint] at hz
  have hae : (fun z => H z - E.Gs z) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] fun _ => (0:ℝ) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hz.mono (fun x hx => hx) |> fun h => (ae_restrict_iff' measurableSet_Ioc).1 h,
      ae_ne_one] with x hx h1 hxI
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hxI.1, lt_of_le_of_ne hxI.2 h1⟩
    have hE : Efun S E.Gs H x = 0 := by
      have := hx hxI
      simp only [Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_right (S.Tp_pos x hx').ne'
    by_contra hne
    have := Efun_pos S E.Gs_adm hH ⟨hxI.1.le, hxI.2⟩ (fun h => hne (by simp [h]))
    linarith
  intro z hz'
  have := Measure.eqOn_Icc_of_ae_eq volume (zero_ne_one (α := ℝ)) hae
    ((hH.contOn S).sub (E.Gs_adm.contOn S)) continuousOn_const hz'
  simp only at this
  linarith


/-- shape: the endpoint contract is neither a deductible nor a threefold contract (no zero piece
`G' = m 1_{(z1,z2)}`), since `G'=A_T/alpha < m` on `(0,a)` and `G(a) > 0`. -/
theorem not_threefold {S : Setup} (E : EP S) :
    ¬ ∃ z1 z2 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv E.Gs z = if z1 < z ∧ z < z2 then S.m z else 0 := by
  rintro ⟨z1, z2, h⟩
  have hz0 : ∀ᵐ z : ℝ, z ∈ Ioo (0:ℝ) E.a → E.g z = 0 := by
    filter_upwards [h, E.deriv_ae] with z hz hd hza
    have hzI : z ∈ Ioc (0:ℝ) 1 := ⟨hza.1, (hza.2.trans E.a_lt_one).le⟩
    have e : E.g z = if z1 < z ∧ z < z2 then S.m z else 0 := (hd hzI).symm.trans (hz hzI)
    by_cases hc : z1 < z ∧ z < z2
    · exfalso
      rw [if_pos hc] at e
      exact (E.g_lt_m hza).ne e
    · rw [if_neg hc] at e
      exact e
  have hint0 : ∫ t in (0:ℝ)..E.a, E.g t = 0 := by
    have hae : ∀ᵐ x : ℝ, x ≠ E.a := by simp [ae_iff, measure_singleton]
    have : ∫ t in (0:ℝ)..E.a, E.g t = ∫ t in (0:ℝ)..E.a, (0:ℝ) :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards [hz0, hae] with t ht hta hι
        rw [uIoc_of_le E.ha0.le] at hι
        exact ht ⟨hι.1, lt_of_le_of_ne hι.2 hta⟩)
    rw [this, intervalIntegral.integral_zero]
  have hGa : E.Gs E.a = 0 := hint0
  have hpos : 0 < E.Gh E.a := by
    unfold Gh
    rw [E.L_zero, E.L_of_pos E.ha0]
    apply mul_pos (one_div_pos.2 E.hα)
    exact sub_pos.2 (Real.log_lt_log (S.Tp_pos E.a ⟨E.ha0, E.a_lt_one⟩) E.hTa)
  have := E.Gs_eq_Gh ⟨E.ha0.le, le_rfl⟩
  linarith

/-- the budget of the endpoint contract is the formula `Delta(0+)` -/
lemma int_Gs {S : Setup} (E : EP S) :
    ∫ z in (0:ℝ)..1, E.Gs z = budget E.α E.a E.L 0 := by
  have hcont : ContinuousOn E.Gs (Icc 0 1) := E.Gs_adm.contOn S
  have hi01 : IntervalIntegrable E.Gs volume 0 1 := hcont.intervalIntegrable_of_Icc zero_le_one
  have hia : IntervalIntegrable E.Gs volume 0 E.a := hi01.mono_set (by
    rw [uIcc_of_le zero_le_one, uIcc_of_le E.ha0.le]; exact Icc_subset_Icc le_rfl E.a_lt_one.le)
  have hba : IntervalIntegrable E.Gs volume E.a 1 := hi01.mono_set (by
    rw [uIcc_of_le zero_le_one, uIcc_of_le E.a_lt_one.le]; exact Icc_subset_Icc E.ha0.le le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hia hba]
  have h1 : ∫ z in (0:ℝ)..E.a, E.Gs z = ∫ z in (0:ℝ)..E.a, E.Gh z :=
    intervalIntegral.integral_congr (fun z hz => by
      rw [uIcc_of_le E.ha0.le] at hz; exact E.Gs_eq_Gh hz)
  have h2 : ∫ z in E.a..1, E.Gs z = ∫ z in E.a..1, E.Gh E.a :=
    intervalIntegral.integral_congr (fun z hz => by
      rw [uIcc_of_le E.a_lt_one.le] at hz; exact E.Gs_eq_const hz)
  have hi : IntervalIntegrable E.L volume 0 E.a := E.L_cont.intervalIntegrable_of_Icc E.ha0.le
  rw [h1, h2, intervalIntegral.integral_const, smul_eq_mul, budget_eq hi]
  rfl

end EP

/-- the set `{z in [0,a) : A_T < alpha m on (z,a)}` whose infimum is `c` -/
def Cset (S : Setup) (α a : ℝ) (Tpp : ℝ → ℝ) : Set ℝ :=
  {z | z ∈ Ico (0:ℝ) a ∧ ∀ y ∈ Ioo z a, -(Tpp y) / S.Tp y < α * S.m y}

lemma P0_of_sInf (S : Setup) {α a : ℝ} {Tpp : ℝ → ℝ} (hne : (Cset S α a Tpp).Nonempty)
    (hc0 : sInf (Cset S α a Tpp) = 0) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) a) :
    -(Tpp y) / S.Tp y < α * S.m y := by
  obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne
    (show sInf (Cset S α a Tpp) < y by rw [hc0]; exact hy.1)
  exact hz.2 y ⟨hzy, hy.2⟩

lemma Cset_nonempty (S : Setup) {α a : ℝ} {Tpp : ℝ → ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hTppc : ContinuousOn Tpp (Ioo 0 1)) (hm : ContinuousOn S.m (Ioc 0 a)) (hma : 0 < S.m a)
    (hαa : (-(Tpp a) / S.Tp a) / S.m a < α) : (Cset S α a Tpp).Nonempty := by
  have hTa : 0 < S.Tp a := S.Tp_pos a ⟨ha0, ha1⟩
  have hαa' : -(Tpp a) / S.Tp a < α * S.m a := (div_lt_iff₀ hma).1 hαa
  have hAc : ContinuousAt (fun y => -(Tpp y) / S.Tp y) a :=
    ((hTppc.continuousAt (Ioo_mem_nhds ha0 ha1)).neg).div
      (S.Tp_cont.continuousAt (Ioo_mem_nhds ha0 ha1)) hTa.ne'
  have hg : ContinuousWithinAt (fun y => -(Tpp y) / S.Tp y - α * S.m y) (Ioc 0 a) a :=
    hAc.continuousWithinAt.sub (continuousWithinAt_const.mul (hm a ⟨ha0, le_rfl⟩))
  have hlt : (-(Tpp a) / S.Tp a - α * S.m a) < 0 := by linarith
  have hev := hg.tendsto.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨max 0 (a - ε/2), ⟨le_max_left _ _, max_lt ha0 (by linarith)⟩, fun y hy => ?_⟩
  have hy0 : 0 < y := lt_of_le_of_lt (le_max_left _ _) hy.1
  have hyb : a - ε/2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
  have hdist : dist y a < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.2]
  have h' : (-(Tpp y) / S.Tp y - α * S.m y) < 0 := hball hdist ⟨hy0, hy.2.le⟩
  linarith

lemma Te_of_pos (S : Setup) {T0 z : ℝ} (hz : 0 < z) : Te S T0 z = S.Tp z := by
  simp [Te, ne_of_gt hz]

/-- **ins:thm:T (ii), case c = 0** (endpoint).  Let `c = inf{z in [0,a): alpha m > A_T on (z,a)}`
(Lean `sInf` of the set `Cset`), `c = 0`.  Then `T'(0+)` exists and is positive, the budget
`Delta(s0)` has the limit `Delta(0+)` as `s0 -> 0+`, and every `Delta in (0, Delta(0+)]` is the budget
of a unique optimal contract of the Proposition-B form: for `Delta < Delta(0+)` (through `T_ii` at a
positive `c'`), and for `Delta = Delta(0+)` the endpoint contract with arc `alpha^{-1}(ln T'(0+) - ln T'(z))`. -/
theorem T_ii_zero {α : ℝ} (hα : 0 < α) (hu' : ∀ y, S.u' y = α * Real.exp (-α * y))
    (Tpp : ℝ → ℝ) (hTpp : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt S.Tp (Tpp z) z)
    (hTppc : ContinuousOn Tpp (Ioo 0 1))
    {a : ℝ} (ha0 : 0 < a) (hab : a < S.b) (ha : S.Tp a * (1 - a) = 1 - S.T a)
    (hm : ContinuousOn S.m (Ioc 0 a)) (hma : 0 < S.m a) (hαa : (-(Tpp a) / S.Tp a) / S.m a < α)
    (hc0 : sInf (Cset S α a Tpp) = 0) :
    ∃ T0 : ℝ, 0 < T0 ∧ Tendsto S.Tp (𝓝[>] 0) (𝓝 T0) ∧
      Tendsto (budget α a (fun z => Real.log (S.Tp z))) (𝓝[>] 0)
        (𝓝 ((∫ z in (0:ℝ)..a, (1/α) * Real.log (T0 / S.Tp z))
          + (1-a) * ((1/α) * Real.log (T0 / S.Tp a)))) ∧
      ∀ Δ ∈ Ioc (0:ℝ) ((∫ z in (0:ℝ)..a, (1/α) * Real.log (T0 / S.Tp z))
          + (1-a) * ((1/α) * Real.log (T0 / S.Tp a))),
        ∃ s0 ∈ Ico (0:ℝ) a, budget α a (fun z => Real.log (Te S T0 z)) s0 = Δ ∧
        ∃ Gs : ℝ → ℝ, Adm S Gs ∧
          (∀ z ∈ Icc s0 a, Gs z = (1/α) * (Real.log (Te S T0 s0) - Real.log (Te S T0 z))) ∧
          (∫ z in (0:ℝ)..1, Gs z = Δ) ∧
          (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S Gs) ∧
          (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S Gs ≤ Uf S H →
            ∀ z ∈ Icc (0:ℝ) 1, H z = Gs z) ∧
          ¬ ∃ z1 z2 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 →
            deriv Gs z = if z1 < z ∧ z < z2 then S.m z else 0 := by
  have ha1 : a < 1 := hab.trans S.hb1
  have hne := Cset_nonempty S ha0 ha1 hTppc hm hma hαa
  have hP0 : ∀ y ∈ Ioo (0:ℝ) a, -(Tpp y) / S.Tp y < α * S.m y :=
    fun y hy => P0_of_sInf S hne hc0 hy
  obtain ⟨T0, hlim, hTa, _⟩ := T0_limit S hα hTpp hTppc ha0 hab ha1
    (fun t ht => (hP0 t ht).le)
  have hT0 : 0 < T0 := lt_trans (S.Tp_pos a ⟨ha0, ha1⟩) hTa
  have hB := budget_tendsto (α := α) S ha0 ha1 hT0 hlim
  rw [budget0_eq S ha0 ha1 hT0 hlim] at hB
  refine ⟨T0, hT0, hlim, hB, ?_⟩
  intro Δ hΔ
  rcases hΔ.2.lt_or_eq with hlt | heq
  · -- Delta < Delta(0+): the case c > 0 of part (ii) at a point c' with budget(c') > Delta
    obtain ⟨c', hc'1, hc'2⟩ := (((tendsto_order.1 hB).1 Δ hlt).and (Ioo_mem_nhdsGT ha0)).exists
    have hcH : ∀ z ∈ Ioo c' a, -(Tpp z) / S.Tp z < α * S.m z :=
      fun z hz => hP0 z ⟨hc'2.1.trans hz.1, hz.2⟩
    obtain ⟨_, _, _, hall⟩ := T_ii S hα hu' Tpp hTpp hTppc hc'2.1 hc'2.2 hab ha hcH
    obtain ⟨hex, hF⟩ := hall Δ ⟨hΔ.1, hc'1.le⟩
    obtain ⟨s0, ⟨hs0, hs0eq⟩, -⟩ := hex
    obtain ⟨F, hFs, hFa, hGh, hint, hopt, huniq, hthree⟩ := hF s0 hs0 hs0eq
    have hs0pos : 0 < s0 := lt_of_lt_of_le hc'2.1 hs0.1
    refine ⟨s0, ⟨hs0pos.le, hs0.2⟩, (budget_Le_eq S ⟨hs0pos, hs0.2.le⟩).trans hs0eq, F.Gs,
      F.Gs_adm, ?_, hint, hopt, huniq, hthree⟩
    intro z hz
    have hz' : z ∈ Icc F.s0 F.a := by rw [hFs, hFa]; exact hz
    have hzpos : 0 < z := lt_of_lt_of_le hs0pos hz.1
    rw [F.Gs_mid hz', hGh z hz, Te_of_pos S hs0pos, Te_of_pos S hzpos]
  · -- Delta = Delta(0+): the endpoint contract
    let E : EP S :=
      { α := α, hα := hα, Tpp := Tpp, hTpp := hTpp, hTppc := hTppc, a := a, ha0 := ha0,
        hab := hab, ha := ha, hH := hP0, T0 := T0, hT0 := hT0, hlim := hlim, hTa := hTa,
        hu' := hu' }
    have hG : ∫ z in (0:ℝ)..1, E.Gs z = Δ := by
      rw [E.int_Gs]
      exact (budget0_eq S ha0 ha1 hT0 hlim).trans heq.symm
    refine ⟨0, ⟨le_rfl, ha0⟩, ?_, E.Gs, E.Gs_adm, ?_, hG,
      fun H hH hI => E.optimal hH (by rw [hG]; exact hI),
      fun H hH hI hU => E.unique hH (by rw [hG]; exact hI) hU, E.not_threefold⟩
    · exact (budget0_eq S ha0 ha1 hT0 hlim).trans heq.symm
    · intro z hz
      rw [E.Gs_eq_Gh ⟨hz.1, hz.2⟩]
      exact rfl

end InsB

#print axioms InsB.T_ii_zero
#print axioms InsB.EP.optimal
#print axioms InsB.EP.unique
#print axioms InsB.EP.not_threefold
#print axioms InsB.EP.int_Gs
#print axioms InsB.Cset_nonempty
#print axioms InsB.P0_of_sInf
#print axioms InsB.T0_limit
#print axioms InsB.budget_tendsto
#print axioms InsB.budget0_eq
