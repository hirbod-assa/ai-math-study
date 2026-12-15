/-
Claim ins:thm:T (sharp threshold under exponential utility), claims/ins.tex l.122-132; proof
proofs/ins.tex "The threshold under exponential utility".  THIS FILE PROVES ONLY THE CORE OF PART (ii):
SPECIALISED.  It contains the whole of inspropB.lean (namespace InsB, copied; see its docstring for
Proposition B) and, at the end, `T_ii_core`.

`T_ii_core` (words): u(x)=1-e^{-alpha x} (u'(y)=alpha e^{-alpha y}); T' is C^1 (Tpp = T'' continuous on (0,1));
s0 in (0,a), a<b the tangent point; if A_T=-T''/T' <= alpha*m on (s0,a) (condition (H) with A_u=alpha) and the
arc stays in the wealth domain, then the arc is Gh=alpha^{-1}(ln T'(s0) - ln T'(z)) (independent of w), and
G* of Proposition B is the unique optimum for every admissible competitor with budget int H >= int G*, where
int G* = alpha^{-1}[ int_{s0}^a ln(T'(s0)/T'(z)) dz + (1-a) ln(T'(s0)/T'(a)) ] = Delta(s0) of the document.
NOT done: (i) (needs thm:S/cor:W); the c=0 limit contract, the closed-form optimal value, and the numerical data
(alpha_a=1.7032849...).  The hypotheses A_T/m nonincreasing, m continuous and positive are not used by this
core. The added budget lemmas use L = log T' and identify the integral formula, continuity, strict
decrease, and bijection on [c,a) when L extends continuously and strictly decreasingly to [c,a].
The comparison lemma gives the two consequences of monotonicity of A_T/m used at the threshold.
-/
import Mathlib

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsB

structure Setup where
  T : ℝ → ℝ
  Tp : ℝ → ℝ
  b : ℝ
  u : ℝ → ℝ
  u' : ℝ → ℝ
  m : ℝ → ℝ
  M : ℝ
  w : ℝ
  hb0 : 0 < b
  hb1 : b < 1
  T_cont : ContinuousOn T (Icc 0 1)
  T1 : T 1 = 1
  T_der : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt T (Tp z) z
  Tp_cont : ContinuousOn Tp (Ioo 0 1)
  Tp_pos : ∀ z ∈ Ioo (0:ℝ) 1, 0 < Tp z
  Tp_anti : StrictAntiOn Tp (Ioo 0 b)
  Tp_mono : StrictMonoOn Tp (Ioo b 1)
  u_der : ∀ y, 0 < y → HasDerivAt u (u' y) y
  u'_pos : ∀ y, 0 < y → 0 < u' y
  u'_anti : StrictAntiOn u' (Ioi 0)
  u'_cont : ContinuousOn u' (Ioi 0)
  m_int : IntervalIntegrable m volume 0 1
  m_nonneg : ∀ z ∈ Ioo (0:ℝ) 1, 0 ≤ m z
  M_eq : ∫ z in (0:ℝ)..1, m z = M
  wM : M < w

variable (S : Setup)

lemma Tp_int : IntervalIntegrable S.Tp volume 0 1 := by
  have := intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := S.T) (g' := S.Tp) (a := 0) (b := 1)
    (by rw [uIcc_of_le zero_le_one]; exact S.T_cont)
    (by simpa using S.T_der) (by simpa using fun x hx => (S.Tp_pos x hx).le)
  exact this

lemma int_Tp {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) : ∫ t in z..1, S.Tp t = 1 - S.T z := by
  have hint : IntervalIntegrable S.Tp volume z 1 :=
    (Tp_int S).mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hz1]; exact Icc_subset_Icc hz0.le le_rfl)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz1
    (S.T_cont.mono (Icc_subset_Icc hz0.le le_rfl))
    (fun x hx => S.T_der x ⟨by linarith [hx.1], hx.2⟩) hint, S.T1]


/-- the tangent line at the tangent point `a` lies above `T` on `[a,1]` -/
lemma T_le_L {a : ℝ} (ha0 : 0 < a) (hab : a < S.b) (ha : S.Tp a * (1 - a) = 1 - S.T a)
    {z : ℝ} (hz : z ∈ Icc a 1) : S.T z ≤ 1 - S.Tp a * (1 - z) := by
  have hTa : S.T a = 1 - S.Tp a * (1 - a) := by linarith
  -- first piece: a ≤ z ≤ b
  have piece1 : ∀ z, a ≤ z → z ≤ S.b → S.T z ≤ 1 - S.Tp a * (1 - z) := by
    intro z h1 h2
    rcases h1.eq_or_lt with h | h
    · subst h; linarith
    · have hcont : ContinuousOn S.T (Icc a z) :=
        S.T_cont.mono (Icc_subset_Icc ha0.le (by linarith [S.hb1]))
      obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope S.T S.Tp h hcont
        (fun x hx => S.T_der x ⟨by linarith [hx.1], by linarith [hx.2, S.hb1]⟩)
      have hlt : S.Tp c < S.Tp a :=
        S.Tp_anti ⟨ha0, hab⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ hc.1
      have : S.T z - S.T a < S.Tp a * (z - a) := by
        have e : S.T z - S.T a = S.Tp c * (z - a) := by
          rw [hcd]; field_simp
        rw [e]; exact mul_lt_mul_of_pos_right hlt (by linarith)
      linarith
  rcases le_or_gt z S.b with h | h
  · exact piece1 z hz.1 h
  · -- convexity of T on [b,1]
    have hconv : ConvexOn ℝ (Icc S.b 1) S.T := by
      refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (S.T_cont.mono (Icc_subset_Icc S.hb0.le le_rfl)) ?_ ?_
      · rw [interior_Icc]
        exact fun x hx => (S.T_der x ⟨by linarith [hx.1, S.hb0], hx.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx y hy hxy
        rw [(S.T_der x ⟨by linarith [hx.1, S.hb0], hx.2⟩).deriv, (S.T_der y ⟨by linarith [hy.1, S.hb0], hy.2⟩).deriv]
        rcases hxy.lt_or_eq with h | h
        · exact (S.Tp_mono hx hy h).le
        · rw [h]
    have hTb := piece1 S.b hab.le le_rfl
    rcases hz.2.eq_or_lt with h1 | h1
    · subst h1; rw [S.T1]; linarith
    · -- z = θ b + (1-θ) 1 with θ = (1-z)/(1-b)
      have hne : (1 - S.b) ≠ 0 := by linarith [S.hb1]
      obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 - z) / (1 - S.b) := ⟨_, rfl⟩
      have hθm : θ * (1 - S.b) = 1 - z := by rw [hθ]; exact div_mul_cancel₀ _ hne
      have hθ0 : 0 < θ := by rw [hθ]; exact div_pos (by linarith) (by linarith [S.hb1])
      have hθ1 : 0 ≤ 1 - θ := by nlinarith [S.hb0]
      have := hconv.2 (show S.b ∈ Icc S.b 1 from ⟨le_rfl, S.hb1.le⟩) (show (1:ℝ) ∈ Icc S.b 1 from ⟨S.hb1.le, le_rfl⟩)
        hθ0.le hθ1 (by ring)
      simp only [smul_eq_mul] at this
      have hz' : θ * S.b + (1 - θ) * 1 = z := by linear_combination (-1 : ℝ) * hθm
      rw [hz', S.T1] at this
      have hLb : S.T S.b ≤ 1 - S.Tp a * (1 - S.b) := hTb
      have h2 : θ * S.T S.b ≤ θ * (1 - S.Tp a * (1 - S.b)) :=
        mul_le_mul_of_nonneg_left hLb hθ0.le
      have h3 : θ * (1 - S.Tp a * (1 - S.b)) + (1 - θ) * 1 = 1 - S.Tp a * (1 - z) := by
        rw [← hθm]; ring
      linarith


/-! ## admissible functions -/

lemma ae_ne_zero : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
lemma ae_ne_one : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]

lemma ae_restrict_Icc {P : ℝ → Prop} {z : ℝ} (h : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → P x) (hz : z ≤ 1) :
    ∀ᵐ x ∂(volume.restrict (Icc 0 z)), P x := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h, ae_ne_zero] with x hx hx0 hxI
  exact hx ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx0), le_trans hxI.2 hz⟩

/-- admissible retained-loss functions of problem (eqP) (without the premium constraint) -/
def Adm (H : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval H 0 1 ∧ H 0 = 0 ∧
    ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → 0 ≤ deriv H z ∧ deriv H z ≤ S.m z

lemma Adm.eq_int {H : ℝ → ℝ} (h : Adm S H) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    H z = ∫ x in (0:ℝ)..z, deriv H x := by
  have hac : AbsolutelyContinuousOnInterval H 0 z :=
    h.1.mono (by rw [uIcc_of_le hz.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hz.2)
  rw [hac.integral_deriv_eq_sub, h.2.1]; ring

lemma Adm.bounds {H : ℝ → ℝ} (h : Adm S H) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ H z ∧ H z ≤ S.M := by
  have hint : ∀ y ∈ Icc (0:ℝ) 1, IntervalIntegrable (deriv H) volume 0 y := fun y hy =>
    (h.1.mono (by rw [uIcc_of_le hy.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_deriv
  rw [h.eq_int S hz]
  constructor
  · refine intervalIntegral.integral_nonneg_of_ae_restrict hz.1 ?_
    filter_upwards [ae_restrict_Icc (z := z) (P := fun x => 0 ≤ deriv H x ∧ deriv H x ≤ S.m x) h.2.2 hz.2] with x hx
    exact hx.1
  · have hm : IntervalIntegrable S.m volume 0 z := S.m_int.mono_set
      (by rw [uIcc_of_le hz.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hz.2)
    have h1 : ∫ x in (0:ℝ)..z, deriv H x ≤ ∫ x in (0:ℝ)..z, S.m x := by
      refine intervalIntegral.integral_mono_ae_restrict hz.1 (hint z hz) hm ?_
      filter_upwards [ae_restrict_Icc (z := z) (P := fun x => 0 ≤ deriv H x ∧ deriv H x ≤ S.m x) h.2.2 hz.2] with x hx
      exact hx.2
    have h2 : 0 ≤ ∫ x in z..1, S.m x := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hz.2 ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne_one, ae_ne_zero] with x h1 h0 hxI
      exact S.m_nonneg x ⟨lt_of_le_of_ne (hz.1.trans hxI.1) (Ne.symm h0), lt_of_le_of_ne hxI.2 h1⟩
    have h3 := intervalIntegral.integral_add_adjacent_intervals hm
      (S.m_int.mono_set (by rw [uIcc_of_le hz.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hz.1 le_rfl))
    linarith [S.M_eq]


/-! ## tangent inequality, sufficiency of the sign rule -/

lemma tangent {y0 y : ℝ} (h0 : 0 < y0) (hy : 0 < y) :
    S.u y - S.u y0 ≤ S.u' y0 * (y - y0) ∧ (y ≠ y0 → S.u y - S.u y0 < S.u' y0 * (y - y0)) := by
  rcases lt_trichotomy y y0 with h | h | h
  · have hcont : ContinuousOn S.u (Icc y y0) := fun x hx =>
      (S.u_der x (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope S.u S.u' h hcont
      (fun x hx => S.u_der x (by linarith [hx.1]))
    have hlt : S.u' y0 < S.u' c :=
      S.u'_anti (show c ∈ Ioi (0:ℝ) from by simp only [mem_Ioi]; linarith [hc.1]) (show y0 ∈ Ioi (0:ℝ) from h0) hc.2
    have e : S.u y0 - S.u y = S.u' c * (y0 - y) := by rw [hcd]; field_simp
    have : S.u' y0 * (y0 - y) < S.u' c * (y0 - y) := mul_lt_mul_of_pos_right hlt (by linarith)
    have hh : S.u y - S.u y0 < S.u' y0 * (y - y0) := by nlinarith
    exact ⟨hh.le, fun _ => hh⟩
  · subst h; simp
  · have hcont : ContinuousOn S.u (Icc y0 y) := fun x hx =>
      (S.u_der x (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope S.u S.u' h hcont
      (fun x hx => S.u_der x (by linarith [hx.1]))
    have hlt : S.u' c < S.u' y0 :=
      S.u'_anti (show y0 ∈ Ioi (0:ℝ) from h0) (show c ∈ Ioi (0:ℝ) from by simp only [mem_Ioi]; linarith [hc.1]) hc.1
    have e : S.u y - S.u y0 = S.u' c * (y - y0) := by rw [hcd]; field_simp
    have hh : S.u y - S.u y0 < S.u' y0 * (y - y0) := by
      rw [e]; exact mul_lt_mul_of_pos_right hlt (by linarith)
    exact ⟨hh.le, fun _ => hh⟩

lemma Adm.wealth {H : ℝ → ℝ} (h : Adm S H) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : 0 < S.w - H z := by
  linarith [(h.bounds S hz).2, S.wM]

lemma Adm.contOn {H : ℝ → ℝ} (h : Adm S H) : ContinuousOn H (Icc 0 1) := by
  have := h.1.continuousOn
  rwa [uIcc_of_le zero_le_one] at this

lemma Adm.cont_u {H : ℝ → ℝ} (h : Adm S H) : ContinuousOn (fun z => S.u (S.w - H z)) (Icc 0 1) := by
  intro z hz
  have h1 : ContinuousAt S.u (S.w - H z) := (S.u_der _ (h.wealth S hz)).continuousAt
  have hf : ContinuousWithinAt (fun z => S.w - H z) (Icc 0 1) z :=
    continuousWithinAt_const.sub (h.contOn S z hz)
  exact ContinuousAt.comp_continuousWithinAt (f := fun z => S.w - H z) h1 hf

lemma Adm.cont_u' {H : ℝ → ℝ} (h : Adm S H) : ContinuousOn (fun z => S.u' (S.w - H z)) (Icc 0 1) := by
  refine S.u'_cont.comp (continuousOn_const.sub (h.contOn S)) (fun z hz => ?_)
  exact h.wealth S hz

noncomputable def phi (Gs : ℝ → ℝ) (lam z : ℝ) : ℝ := lam - S.u' (S.w - Gs z) * S.Tp z
noncomputable def Nf (Gs : ℝ → ℝ) (lam z : ℝ) : ℝ := ∫ t in z..1, phi S Gs lam t
noncomputable def Uf (H : ℝ → ℝ) : ℝ := ∫ z in (0:ℝ)..1, S.u (S.w - H z) * S.Tp z

lemma ii_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) : IntervalIntegrable f volume 0 1 :=
  hf.intervalIntegrable_of_Icc zero_le_one

lemma ii_mul_Tp {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun z => g z * S.Tp z) volume 0 1 :=
  (Tp_int S).continuousOn_mul (by rwa [uIcc_of_le zero_le_one])

lemma phi_int {Gs : ℝ → ℝ} (h : Adm S Gs) (lam : ℝ) : IntervalIntegrable (phi S Gs lam) volume 0 1 :=
  (intervalIntegrable_const (c := lam)).sub (ii_mul_Tp S (h.cont_u' S))

lemma Uf_int {H : ℝ → ℝ} (h : Adm S H) : IntervalIntegrable (fun z => S.u (S.w - H z) * S.Tp z) volume 0 1 :=
  ii_mul_Tp S (h.cont_u S)


lemma Nf_eq (Gs : ℝ → ℝ) (lam : ℝ) :
    Nf S Gs lam = fun z => -(∫ v in (1:ℝ)..z, phi S Gs lam v) := by
  funext z; unfold Nf; rw [intervalIntegral.integral_symm]

lemma Nf_ac {Gs : ℝ → ℝ} (h : Adm S Gs) (lam : ℝ) :
    AbsolutelyContinuousOnInterval (Nf S Gs lam) 0 1 := by
  rw [Nf_eq]
  exact ((phi_int S h lam).absolutelyContinuousOnInterval_intervalIntegral (c := 1)
    (by simp)).neg

lemma Nf_deriv {Gs : ℝ → ℝ} (h : Adm S Gs) (lam : ℝ) :
    ∀ᵐ x, x ∈ uIcc (0:ℝ) 1 → HasDerivAt (Nf S Gs lam) (-phi S Gs lam x) x := by
  filter_upwards [(phi_int S h lam).ae_hasDerivAt_integral] with x hx hxm
  have := (hx hxm 1 (by simp)).neg
  rw [Nf_eq]; exact this

lemma ibp {Gs H : ℝ → ℝ} (hG : Adm S Gs) (hH : Adm S H) (lam : ℝ) :
    ∫ z in (0:ℝ)..1, phi S Gs lam z * (H z - Gs z)
      = ∫ z in (0:ℝ)..1, Nf S Gs lam z * (deriv H z - deriv Gs z) := by
  have hD : AbsolutelyContinuousOnInterval (H - Gs) 0 1 := hH.1.sub hG.1
  have key := (Nf_ac S hG lam).integral_mul_deriv_eq_deriv_mul hD
  have hN1 : Nf S Gs lam 1 = 0 := by simp [Nf]
  have hD0 : (H - Gs) 0 = 0 := by simp [hH.2.1, hG.2.1]
  rw [hN1, hD0] at key
  have e1 : ∫ x in (0:ℝ)..1, Nf S Gs lam x * deriv (H - Gs) x
      = ∫ x in (0:ℝ)..1, Nf S Gs lam x * (deriv H x - deriv Gs x) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hH.1.ae_differentiableAt, hG.1.ae_differentiableAt] with x hx1 hx2 hxm
    have hxm' : x ∈ uIcc (0:ℝ) 1 := uIoc_subset_uIcc hxm
    rw [deriv_sub (hx1 hxm') (hx2 hxm')]
  have e2 : ∫ x in (0:ℝ)..1, deriv (Nf S Gs lam) x * (H - Gs) x
      = -∫ x in (0:ℝ)..1, phi S Gs lam x * (H x - Gs x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Nf_deriv S hG lam] with x hx hxm
    rw [(hx (uIoc_subset_uIcc hxm)).deriv]; simp
  rw [e1, e2] at key
  linarith


/-- the (nonnegative) concavity gap of `u` at the candidate `Gs` in direction `H` -/
noncomputable def Efun (Gs H : ℝ → ℝ) (z : ℝ) : ℝ :=
  S.u' (S.w - Gs z) * (Gs z - H z) - (S.u (S.w - H z) - S.u (S.w - Gs z))

lemma Efun_nonneg {Gs H : ℝ → ℝ} (hG : Adm S Gs) (hH : Adm S H) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ Efun S Gs H z := by
  have := (tangent S (hG.wealth S hz) (hH.wealth S hz)).1
  unfold Efun; nlinarith

lemma Efun_pos {Gs H : ℝ → ℝ} (hG : Adm S Gs) (hH : Adm S H) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (hne : H z ≠ Gs z) : 0 < Efun S Gs H z := by
  have := (tangent S (hG.wealth S hz) (hH.wealth S hz)).2 (by intro h; apply hne; linarith)
  unfold Efun; nlinarith

lemma Efun_cont {Gs H : ℝ → ℝ} (hG : Adm S Gs) (hH : Adm S H) :
    ContinuousOn (Efun S Gs H) (Icc 0 1) := by
  unfold Efun
  exact (((hG.cont_u' S).mul (hG.contOn S |>.sub (hH.contOn S))).sub
    ((hH.cont_u S).sub (hG.cont_u S)))

/-- Sufficiency of the sign rule (the document's Lemma `lem:suff`), with the strict-concavity gap. -/
theorem suff {Gs H : ℝ → ℝ} {lam : ℝ} (hG : Adm S Gs) (hH : Adm S H) (hlam : 0 ≤ lam)
    (hI : ∫ z in (0:ℝ)..1, Gs z ≤ ∫ z in (0:ℝ)..1, H z)
    (hN : ∀ z ∈ Icc (0:ℝ) 1, Nf S Gs lam z ≤ 0)
    (hNG : ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → Nf S Gs lam z * deriv Gs z = 0) :
    Uf S H + ∫ z in (0:ℝ)..1, Efun S Gs H z * S.Tp z ≤ Uf S Gs := by
  have hGi : IntervalIntegrable Gs volume 0 1 := ii_Icc (hG.contOn S)
  have hHi : IntervalIntegrable H volume 0 1 := ii_Icc (hH.contOn S)
  -- (1) the integration-by-parts term is nonpositive
  have hint : ∫ z in (0:ℝ)..1, Nf S Gs lam z * (deriv H z - deriv Gs z) ≤ 0 := by
    have h0 : 0 ≤ ∫ z in (0:ℝ)..1, -(Nf S Gs lam z * (deriv H z - deriv Gs z)) := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
      filter_upwards [ae_restrict_Icc (z := 1)
        (P := fun x => 0 ≤ -(Nf S Gs lam x * (deriv H x - deriv Gs x)))
        (by
          filter_upwards [hH.2.2, hNG] with x h1 h2 hx
          have hNx := hN x ⟨hx.1.le, hx.2⟩
          have := h1 hx
          have h3 := h2 hx
          have : Nf S Gs lam x * (deriv H x - deriv Gs x) = Nf S Gs lam x * deriv H x := by
            rw [mul_sub, h3, sub_zero]
          rw [this]
          nlinarith [this, hNx, (h1 hx).1]) le_rfl] with x hx
      exact hx
    rw [intervalIntegral.integral_neg] at h0
    linarith
  have hphi : ∫ z in (0:ℝ)..1, phi S Gs lam z * (H z - Gs z) ≤ 0 := by
    rw [ibp S hG hH lam]; exact hint
  -- (2) algebra
  have hA : ∫ z in (0:ℝ)..1, (S.u' (S.w - Gs z) * S.Tp z) * (Gs z - H z) ≤ 0 := by
    have hpi : IntervalIntegrable (fun z => phi S Gs lam z * (H z - Gs z)) volume 0 1 :=
      (phi_int S hG lam).mul_continuousOn (by
        rw [uIcc_of_le zero_le_one]; exact (hH.contOn S).sub (hG.contOn S))
    have hli : IntervalIntegrable (fun z => lam * (Gs z - H z)) volume 0 1 := (hGi.sub hHi).const_mul lam
    have e : ∀ z, (S.u' (S.w - Gs z) * S.Tp z) * (Gs z - H z)
        = lam * (Gs z - H z) + phi S Gs lam z * (H z - Gs z) := by
      intro z; unfold phi; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add hli hpi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hGi hHi]
    nlinarith [mul_nonneg hlam (sub_nonneg.mpr hI)]
  -- (3) the identity
  have hEi : IntervalIntegrable (fun z => Efun S Gs H z * S.Tp z) volume 0 1 := ii_mul_Tp S (Efun_cont S hG hH)
  have hUH := Uf_int S hH
  have hUG := Uf_int S hG
  have hpsi : IntervalIntegrable (fun z => (S.u' (S.w - Gs z) * S.Tp z) * (Gs z - H z)) volume 0 1 := by
    have : IntervalIntegrable (fun z => (S.u' (S.w - Gs z) * (Gs z - H z)) * S.Tp z) volume 0 1 :=
      ii_mul_Tp S ((hG.cont_u' S).mul ((hG.contOn S).sub (hH.contOn S)))
    have e : (fun z => (S.u' (S.w - Gs z) * S.Tp z) * (Gs z - H z))
        = fun z => (S.u' (S.w - Gs z) * (Gs z - H z)) * S.Tp z := by funext z; ring
    rw [e]; exact this
  have eq : ∀ z, S.u (S.w - H z) * S.Tp z + Efun S Gs H z * S.Tp z
      = S.u (S.w - Gs z) * S.Tp z + (S.u' (S.w - Gs z) * S.Tp z) * (Gs z - H z) := by
    intro z; unfold Efun; ring
  calc Uf S H + ∫ z in (0:ℝ)..1, Efun S Gs H z * S.Tp z
      = ∫ z in (0:ℝ)..1, (S.u (S.w - H z) * S.Tp z + Efun S Gs H z * S.Tp z) :=
        (intervalIntegral.integral_add hUH hEi).symm
    _ = ∫ z in (0:ℝ)..1, (S.u (S.w - Gs z) * S.Tp z + (S.u' (S.w - Gs z) * S.Tp z) * (Gs z - H z)) := by
        refine intervalIntegral.integral_congr (fun z _ => eq z)
    _ = Uf S Gs + ∫ z in (0:ℝ)..1, (S.u' (S.w - Gs z) * S.Tp z) * (Gs z - H z) :=
        intervalIntegral.integral_add hUG hpsi
    _ ≤ Uf S Gs := by linarith


/-! ## the explicit family of Proposition B -/

/-- data of Proposition B: tangent point `a`, the arc `Gh` (defined through `u'(w-Gh)T' = λ`), start `s0`. -/
structure Fam where
  s0 : ℝ
  a : ℝ
  Gh : ℝ → ℝ
  hs0 : 0 < s0
  hs0a : s0 < a
  hab : a < S.b
  ha : S.Tp a * (1 - a) = 1 - S.T a
  Gh_ac : AbsolutelyContinuousOnInterval Gh s0 a
  Gh0 : Gh s0 = 0
  Gh_dom : ∀ z ∈ Icc s0 a, 0 < S.w - Gh z
  Gh_rel : ∀ z ∈ Icc s0 a, S.u' (S.w - Gh z) * S.Tp z = S.u' S.w * S.Tp s0
  H_le : ∀ᵐ z, z ∈ Ioo s0 a → deriv Gh z ≤ S.m z

variable {S} (F : Fam S)

noncomputable def Fam.lam : ℝ := S.u' S.w * S.Tp F.s0

open Classical in
noncomputable def Fam.g (t : ℝ) : ℝ := if F.s0 < t ∧ t ≤ F.a then deriv F.Gh t else 0

noncomputable def Fam.Gs (z : ℝ) : ℝ := ∫ t in (0:ℝ)..z, F.g t

lemma Fam.a_lt_one : F.a < 1 := lt_trans F.hab S.hb1

lemma Fam.Gh_mono {x y : ℝ} (hx : x ∈ Icc F.s0 F.a) (hy : y ∈ Icc F.s0 F.a) (hxy : x < y) :
    F.Gh x < F.Gh y := by
  have hxI : x ∈ Ioo (0:ℝ) S.b := ⟨by linarith [hx.1, F.hs0], by linarith [hx.2, F.hab]⟩
  have hyI : y ∈ Ioo (0:ℝ) S.b := ⟨by linarith [hy.1, F.hs0, hx.1], by linarith [hy.2, F.hab]⟩
  have hT : S.Tp y < S.Tp x := S.Tp_anti hxI hyI hxy
  have hxp : 0 < S.Tp x := S.Tp_pos x ⟨hxI.1, by linarith [hxI.2, S.hb1]⟩
  have hyp : 0 < S.Tp y := S.Tp_pos y ⟨hyI.1, by linarith [hyI.2, S.hb1]⟩
  have r1 := F.Gh_rel x hx
  have r2 := F.Gh_rel y hy
  have hBp : 0 < S.u' (S.w - F.Gh x) := S.u'_pos _ (F.Gh_dom x hx)
  have hlt : S.u' (S.w - F.Gh x) < S.u' (S.w - F.Gh y) := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_right hcon hyp.le]
  by_contra hcon
  push Not at hcon
  have : S.u' (S.w - F.Gh y) ≤ S.u' (S.w - F.Gh x) :=
    S.u'_anti.antitoneOn (show S.w - F.Gh x ∈ Ioi (0:ℝ) from F.Gh_dom x hx)
      (show S.w - F.Gh y ∈ Ioi (0:ℝ) from F.Gh_dom y hy) (by linarith)
  linarith

lemma Fam.deriv_nonneg_ae : ∀ᵐ z, z ∈ Ioo F.s0 F.a → 0 ≤ deriv F.Gh z := by
  filter_upwards [F.Gh_ac.ae_differentiableAt] with x hx hxm
  have hxu : x ∈ uIcc F.s0 F.a := by rw [uIcc_of_le F.hs0a.le]; exact Ioo_subset_Icc_self hxm
  have hd := (hx hxu).hasDerivAt
  have mono : MonotoneOn F.Gh (Ioo F.s0 F.a) := fun p hp q hq hpq => by
    rcases hpq.lt_or_eq with h | h
    · exact (F.Gh_mono (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hq) h).le
    · rw [h]
  have hacc : AccPt x (𝓟 (Ioo F.s0 F.a)) := by
    rw [accPt_principal_iff_nhdsWithin]
    have h : Ioo F.s0 F.a ∈ 𝓝 x := Ioo_mem_nhds hxm.1 hxm.2
    have : 𝓝[Ioo F.s0 F.a \ {x}] x = 𝓝[≠] x := by
      rw [sdiff_eq_compl_inter, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds h)]
    rw [this]; infer_instance
  exact (hd.hasDerivWithinAt (s := Ioo F.s0 F.a)).nonneg_of_monotoneOn hacc mono


lemma Fam.g_eq : F.g = Set.indicator (Ioc F.s0 F.a) (deriv F.Gh) := by
  funext t
  by_cases h : F.s0 < t ∧ t ≤ F.a
  · simp [Fam.g, h, Set.indicator_of_mem (show t ∈ Ioc F.s0 F.a from h)]
  · have : t ∉ Ioc F.s0 F.a := h
    simp [Fam.g, h, Set.indicator_of_notMem this]

lemma Fam.g_integrable : Integrable F.g volume := by
  rw [F.g_eq, integrable_indicator_iff measurableSet_Ioc]
  exact (F.Gh_ac.intervalIntegrable_deriv).1

lemma Fam.g_ii (x y : ℝ) : IntervalIntegrable F.g volume x y := F.g_integrable.intervalIntegrable

lemma Fam.Gs_lo {z : ℝ} (hz : z ∈ Icc (0:ℝ) F.s0) : F.Gs z = 0 := by
  unfold Fam.Gs
  have : ∫ t in (0:ℝ)..z, F.g t = ∫ t in (0:ℝ)..z, (0:ℝ) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hz.1] at ht
    simp only [Fam.g]
    rw [ite_eq_right (by intro h; linarith [h.1, ht.2, hz.2])]
  rw [this]; simp

lemma Fam.Gs_mid {z : ℝ} (hz : z ∈ Icc F.s0 F.a) : F.Gs z = F.Gh z := by
  unfold Fam.Gs
  rw [← intervalIntegral.integral_add_adjacent_intervals (F.g_ii 0 F.s0) (F.g_ii F.s0 z)]
  have h1 : ∫ t in (0:ℝ)..F.s0, F.g t = 0 := F.Gs_lo ⟨F.hs0.le, le_rfl⟩
  have h2 : ∫ t in F.s0..z, F.g t = ∫ t in F.s0..z, deriv F.Gh t := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun t ht => ?_))
    rw [uIoc_of_le hz.1] at ht
    simp only [Fam.g]
    rw [ite_eq_left ⟨ht.1, ht.2.trans hz.2⟩]
  have hac : AbsolutelyContinuousOnInterval F.Gh F.s0 z :=
    F.Gh_ac.mono (by rw [uIcc_of_le hz.1, uIcc_of_le F.hs0a.le]; exact Icc_subset_Icc le_rfl hz.2)
  rw [h1, h2, hac.integral_deriv_eq_sub, F.Gh0]; ring

lemma Fam.Gs_hi {z : ℝ} (hz : z ∈ Icc F.a 1) : F.Gs z = F.Gh F.a := by
  have ha : F.a ∈ Icc F.s0 F.a := ⟨F.hs0a.le, le_rfl⟩
  have h0 : F.Gs F.a = F.Gh F.a := F.Gs_mid ha
  unfold Fam.Gs at h0 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (F.g_ii 0 F.a) (F.g_ii F.a z), h0]
  have : ∫ t in F.a..z, F.g t = ∫ t in F.a..z, (0:ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun t ht => ?_))
    rw [uIoc_of_le hz.1] at ht
    simp only [Fam.g]
    rw [ite_eq_right (by intro h; linarith [h.2, ht.1])]
  rw [this]; simp


lemma Fam.Gs_adm : Adm S F.Gs := by
  refine ⟨(F.g_ii 0 1).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp), by simp [Fam.Gs], ?_⟩
  have hae : ∀ᵐ x : ℝ, x ≠ F.a := by simp [ae_iff, measure_singleton]
  filter_upwards [(F.g_ii 0 1).ae_hasDerivAt_integral, F.deriv_nonneg_ae, F.H_le, ae_ne_one, hae]
    with x hd hnn hle hne1 hnea hx
  have hxm : x ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩
  have hder : deriv F.Gs x = F.g x := (hd hxm 0 (by simp)).deriv
  rw [hder]
  by_cases h : F.s0 < x ∧ x ≤ F.a
  · have hI : x ∈ Ioo F.s0 F.a := ⟨h.1, lt_of_le_of_ne h.2 hnea⟩
    have : F.g x = deriv F.Gh x := by simp only [Fam.g]; rw [ite_eq_left h]
    rw [this]; exact ⟨hnn hI, hle hI⟩
  · have : F.g x = 0 := by simp only [Fam.g]; rw [ite_eq_right h]
    rw [this]; exact ⟨le_rfl, S.m_nonneg x ⟨hx.1, lt_of_le_of_ne hx.2 hne1⟩⟩


/-! ### the sign rule for the explicit family -/

lemma Fam.Tp_a_pos : 0 < S.Tp F.a :=
  S.Tp_pos F.a ⟨by linarith [F.hs0, F.hs0a], F.a_lt_one⟩

lemma Fam.lam_pos : 0 < F.lam :=
  mul_pos (S.u'_pos _ (by linarith [S.wM, F.Gh_dom F.s0 ⟨le_rfl, F.hs0a.le⟩, F.Gh0]))
    (S.Tp_pos F.s0 ⟨F.hs0, by linarith [F.hs0a, F.a_lt_one]⟩)

lemma Fam.phi_ii (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (phi S F.Gs F.lam) volume x y :=
  (phi_int S F.Gs_adm F.lam).mono_set (by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hy)

lemma Fam.phi_mid {t : ℝ} (ht : t ∈ Icc F.s0 F.a) : phi S F.Gs F.lam t = 0 := by
  unfold phi; rw [F.Gs_mid ht, F.Gh_rel t ht]; simp [Fam.lam]

lemma Fam.phi_hi {t : ℝ} (ht : t ∈ Icc F.a 1) :
    phi S F.Gs F.lam t = F.lam - (F.lam / S.Tp F.a) * S.Tp t := by
  unfold phi; rw [F.Gs_hi ht]
  have h := F.Gh_rel F.a ⟨F.hs0a.le, le_rfl⟩
  have : S.u' (S.w - F.Gh F.a) = F.lam / S.Tp F.a := by
    rw [eq_div_iff F.Tp_a_pos.ne']; exact h
  rw [this]

lemma Fam.Nf_hi {z : ℝ} (hz : z ∈ Icc F.a 1) :
    Nf S F.Gs F.lam z = (F.lam / S.Tp F.a) * (S.T z - (1 - S.Tp F.a * (1 - z))) := by
  have hz0 : 0 < z := by linarith [hz.1, F.hs0, F.hs0a]
  unfold Nf
  have e : ∫ t in z..1, phi S F.Gs F.lam t = ∫ t in z..1, (F.lam - (F.lam / S.Tp F.a) * S.Tp t) :=
    intervalIntegral.integral_congr (fun t ht => by
      rw [uIcc_of_le hz.2] at ht; exact F.phi_hi ⟨le_trans hz.1 ht.1, ht.2⟩)
  have hTi : IntervalIntegrable S.Tp volume z 1 :=
    (Tp_int S).mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hz.2]; exact Icc_subset_Icc hz0.le le_rfl)
  rw [e, intervalIntegral.integral_sub intervalIntegrable_const (hTi.const_mul _),
    intervalIntegral.integral_const_mul, int_Tp S hz0 hz.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have := F.Tp_a_pos.ne'
  field_simp
  ring

lemma Fam.Nf_hi_le {z : ℝ} (hz : z ∈ Icc F.a 1) : Nf S F.Gs F.lam z ≤ 0 := by
  rw [F.Nf_hi hz]
  have h1 := T_le_L S (by linarith [F.hs0, F.hs0a]) F.hab F.ha hz
  have h2 : 0 < F.lam / S.Tp F.a := div_pos F.lam_pos F.Tp_a_pos
  exact mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)

lemma Fam.Nf_a : Nf S F.Gs F.lam F.a = 0 := by
  rw [F.Nf_hi ⟨le_rfl, F.a_lt_one.le⟩]
  have : S.T F.a - (1 - S.Tp F.a * (1 - F.a)) = 0 := by linarith [F.ha]
  rw [this]; simp

lemma Fam.Nf_mid {z : ℝ} (hz : z ∈ Icc F.s0 F.a) : Nf S F.Gs F.lam z = 0 := by
  have hz0 : z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1, F.hs0], by linarith [hz.2, F.a_lt_one]⟩
  have ha : F.a ∈ Icc (0:ℝ) 1 := ⟨by linarith [F.hs0, F.hs0a], F.a_lt_one.le⟩
  have h1 : ∫ t in z..F.a, phi S F.Gs F.lam t = 0 := by
    have : ∫ t in z..F.a, phi S F.Gs F.lam t = ∫ t in z..F.a, (0:ℝ) :=
      intervalIntegral.integral_congr (fun t ht => by
        rw [uIcc_of_le hz.2] at ht; exact F.phi_mid ⟨le_trans hz.1 ht.1, ht.2⟩)
    rw [this]; simp
  unfold Nf
  rw [← intervalIntegral.integral_add_adjacent_intervals (F.phi_ii z F.a hz0 ha) (F.phi_ii F.a 1 ha ⟨zero_le_one, le_rfl⟩), h1]
  have := F.Nf_a
  unfold Nf at this
  rw [this]; simp

lemma Fam.Nf_lo {z : ℝ} (hz : z ∈ Icc (0:ℝ) F.s0) : Nf S F.Gs F.lam z ≤ 0 := by
  have hs : F.s0 ∈ Icc (0:ℝ) 1 := ⟨F.hs0.le, by linarith [F.hs0a, F.a_lt_one]⟩
  have hz0 : z ∈ Icc (0:ℝ) 1 := ⟨hz.1, by linarith [hz.2, F.hs0a, F.a_lt_one]⟩
  have hs0 : Nf S F.Gs F.lam F.s0 = 0 := F.Nf_mid ⟨le_rfl, F.hs0a.le⟩
  have hsplit : Nf S F.Gs F.lam z = ∫ t in z..F.s0, phi S F.Gs F.lam t := by
    have := intervalIntegral.integral_add_adjacent_intervals (F.phi_ii z F.s0 hz0 hs)
      (F.phi_ii F.s0 1 hs ⟨zero_le_one, le_rfl⟩)
    unfold Nf at hs0 ⊢
    linarith
  rw [hsplit]
  have h0 : 0 ≤ ∫ t in z..F.s0, -phi S F.Gs F.lam t := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hz.2 ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_zero] with t ht0 htI
    have htp : 0 < t := lt_of_le_of_ne (hz.1.trans htI.1) (Ne.symm ht0)
    have hTp : S.Tp F.s0 ≤ S.Tp t := by
      rcases htI.2.lt_or_eq with h | h
      · exact (S.Tp_anti (show t ∈ Ioo (0:ℝ) S.b from ⟨htp, by linarith [htI.2, F.hs0a, F.hab]⟩)
          (show F.s0 ∈ Ioo (0:ℝ) S.b from ⟨F.hs0, by linarith [F.hs0a, F.hab]⟩) h).le
      · rw [h]
    have hphi : phi S F.Gs F.lam t = S.u' S.w * (S.Tp F.s0 - S.Tp t) := by
      unfold phi; rw [F.Gs_lo ⟨htp.le, htI.2⟩]; simp [Fam.lam]; ring
    have hup : 0 < S.u' S.w := S.u'_pos _ (by linarith [S.wM, F.Gh_dom F.s0 ⟨le_rfl, F.hs0a.le⟩, F.Gh0])
    show 0 ≤ -phi S F.Gs F.lam t
    rw [hphi]; nlinarith [mul_nonneg hup.le (sub_nonneg.mpr hTp)]
  rw [intervalIntegral.integral_neg] at h0
  linarith

lemma Fam.N_le : ∀ z ∈ Icc (0:ℝ) 1, Nf S F.Gs F.lam z ≤ 0 := by
  intro z hz
  rcases le_total z F.s0 with h | h
  · exact F.Nf_lo ⟨hz.1, h⟩
  rcases le_total z F.a with h' | h'
  · rw [F.Nf_mid ⟨h, h'⟩]
  · exact F.Nf_hi_le ⟨h', hz.2⟩

lemma Fam.NG : ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → Nf S F.Gs F.lam z * deriv F.Gs z = 0 := by
  filter_upwards [(F.g_ii 0 1).ae_hasDerivAt_integral] with x hd hx
  have hxm : x ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩
  have hder : deriv F.Gs x = F.g x := (hd hxm 0 (by simp)).deriv
  rw [hder]
  by_cases h : F.s0 < x ∧ x ≤ F.a
  · rw [F.Nf_mid ⟨h.1.le, h.2⟩]; simp
  · have : F.g x = 0 := by simp only [Fam.g]; rw [ite_eq_right h]
    rw [this]; simp


/-! ## Proposition B -/

/-- Optimality of `G*` among all admissible `H` with `∫H ≥ Δ = ∫G*`. -/
theorem propB_optimal {H : ℝ → ℝ} (hH : Adm S H) (hI : ∫ z in (0:ℝ)..1, F.Gs z ≤ ∫ z in (0:ℝ)..1, H z) :
    Uf S H ≤ Uf S F.Gs := by
  have := suff S F.Gs_adm hH F.lam_pos.le hI F.N_le F.NG
  have h0 : 0 ≤ ∫ z in (0:ℝ)..1, Efun S F.Gs H z * S.Tp z := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_zero, ae_ne_one] with x h0 h1 hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
    exact mul_nonneg (Efun_nonneg S F.Gs_adm hH hx) (S.Tp_pos x hx').le
  linarith

/-- Uniqueness: any admissible `H` with `∫H ≥ Δ` and value `≥` that of `G*` equals `G*`. -/
theorem propB_unique {H : ℝ → ℝ} (hH : Adm S H) (hI : ∫ z in (0:ℝ)..1, F.Gs z ≤ ∫ z in (0:ℝ)..1, H z)
    (hU : Uf S F.Gs ≤ Uf S H) : ∀ z ∈ Icc (0:ℝ) 1, H z = F.Gs z := by
  have hs := suff S F.Gs_adm hH F.lam_pos.le hI F.N_le F.NG
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)), 0 ≤ Efun S F.Gs H x * S.Tp x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ne_one] with x h1 hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩
    exact mul_nonneg (Efun_nonneg S F.Gs_adm hH ⟨hx.1.le, hx.2⟩) (S.Tp_pos x hx').le
  have hint : IntervalIntegrable (fun z => Efun S F.Gs H z * S.Tp z) volume 0 1 :=
    ii_mul_Tp S (Efun_cont S F.Gs_adm hH)
  have h0 : 0 ≤ ∫ z in (0:ℝ)..1, Efun S F.Gs H z * S.Tp z := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_zero, ae_ne_one] with x h0 h1 hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
    exact mul_nonneg (Efun_nonneg S F.Gs_adm hH hx) (S.Tp_pos x hx').le
  have hz : ∫ z in (0:ℝ)..1, Efun S F.Gs H z * S.Tp z = 0 := by linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one hnn hint] at hz
  have hae : (fun z => H z - F.Gs z) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] fun _ => (0:ℝ) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hz.mono (fun x hx => hx) |> fun h => (ae_restrict_iff' measurableSet_Ioc).1 h, ae_ne_one] with x hx h1 hxI
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hxI.1, lt_of_le_of_ne hxI.2 h1⟩
    have hE : Efun S F.Gs H x = 0 := by
      have := hx hxI
      simp only [Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_right (S.Tp_pos x hx').ne'
    by_contra hne
    have := Efun_pos S F.Gs_adm hH ⟨hxI.1.le, hxI.2⟩ (fun h => hne (by simp [h]))
    linarith
  intro z hz'
  have := Measure.eqOn_Icc_of_ae_eq volume (zero_ne_one (α := ℝ)) hae
    ((hH.contOn S).sub (F.Gs_adm.contOn S)) continuousOn_const hz'
  simp only at this
  linarith


/-! ## shape: neither a deductible nor a threefold contract -/

lemma Fam.deriv_Gs_ae : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → deriv F.Gs x = F.g x := by
  filter_upwards [(F.g_ii 0 1).ae_hasDerivAt_integral] with x hd hx
  have hxm : x ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩
  exact (hd hxm 0 (by simp)).deriv

lemma Fam.no_zero_piece {x y : ℝ} (hx : x ∈ Icc F.s0 F.a) (hy : y ∈ Icc F.s0 F.a) (hxy : x < y)
    (h0 : ∀ᵐ z, z ∈ Ioc x y → deriv F.Gs z = 0) : False := by
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1, F.hs0], by linarith [hx.2, F.a_lt_one]⟩
  have hyI : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1, F.hs0, hxy], by linarith [hy.2, F.a_lt_one]⟩
  have hac : AbsolutelyContinuousOnInterval F.Gs x y :=
    F.Gs_adm.1.mono (by rw [uIcc_of_le hxy.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hxI.1 hyI.2)
  have h1 := hac.integral_deriv_eq_sub
  have h2 : ∫ t in x..y, deriv F.Gs t = ∫ t in x..y, (0:ℝ) :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [h0] with t ht ht' ; rw [uIoc_of_le hxy.le] at ht'; exact ht ht')
  rw [h2] at h1
  simp only [intervalIntegral.integral_zero] at h1
  rw [F.Gs_mid hx, F.Gs_mid hy] at h1
  have := F.Gh_mono hx hy hxy
  linarith

/-- If (H) is strict on a set of positive measure, `G*` is not of the form `G' = m·1_{(z1,z2)}`
(the form of a deductible or threefold contract: no cover only on one band). -/
theorem propB_shape (hstrict : 0 < volume {z : ℝ | z ∈ Ioo F.s0 F.a ∧ deriv F.Gh z < S.m z}) :
    ¬ ∃ z1 z2 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv F.Gs z = if z1 < z ∧ z < z2 then S.m z else 0 := by
  classical
  rintro ⟨z1, z2, h⟩
  have c1 : z1 ≤ F.s0 := by
    by_contra hc
    push Not at hc
    set p := min z1 F.a with hp
    have hsp : F.s0 < p := lt_min hc F.hs0a
    refine F.no_zero_piece (x := F.s0) (y := (F.s0 + p)/2) ⟨le_rfl, F.hs0a.le⟩
      ⟨by linarith, by linarith [min_le_right z1 F.a]⟩ (by linarith) ?_
    filter_upwards [h] with t ht htI
    have ht1 : t ∈ Ioc (0:ℝ) 1 := ⟨by linarith [htI.1, F.hs0], by linarith [htI.2, min_le_right z1 F.a, F.a_lt_one]⟩
    rw [ht ht1, ite_eq_right]
    intro hh; linarith [hh.1, htI.2, min_le_left z1 F.a]
  have c2 : F.a ≤ z2 := by
    by_contra hc
    push Not at hc
    set q := max z2 F.s0 with hq
    have hqa : q < F.a := max_lt hc F.hs0a
    refine F.no_zero_piece (x := (q + F.a)/2) (y := F.a) ⟨by linarith [le_max_right z2 F.s0], by linarith⟩
      ⟨F.hs0a.le, le_rfl⟩ (by linarith) ?_
    filter_upwards [h] with t ht htI
    have ht1 : t ∈ Ioc (0:ℝ) 1 := ⟨by linarith [htI.1, le_max_right z2 F.s0, F.hs0], by linarith [htI.2, F.a_lt_one]⟩
    rw [ht ht1, ite_eq_right]
    intro hh; linarith [hh.2, htI.1, le_max_left z2 F.s0]
  have hae : ∀ᵐ z, z ∈ Ioo F.s0 F.a → deriv F.Gh z = S.m z := by
    filter_upwards [h, F.deriv_Gs_ae] with t ht ht2 htI
    have ht1 : t ∈ Ioc (0:ℝ) 1 := ⟨by linarith [htI.1, F.hs0], by linarith [htI.2, F.a_lt_one]⟩
    have e1 := ht ht1
    have e2 := ht2 ht1
    rw [ite_eq_left ⟨by linarith [htI.1], by linarith [htI.2]⟩] at e1
    have : F.g t = deriv F.Gh t := by simp only [Fam.g]; rw [ite_eq_left ⟨htI.1, htI.2.le⟩]
    rw [e2, this] at e1
    exact e1
  have hnull : volume {z : ℝ | ¬ (z ∈ Ioo F.s0 F.a → deriv F.Gh z = S.m z)} = 0 := ae_iff.mp hae
  have hsub : {z : ℝ | z ∈ Ioo F.s0 F.a ∧ deriv F.Gh z < S.m z} ⊆
      {z : ℝ | ¬ (z ∈ Ioo F.s0 F.a → deriv F.Gh z = S.m z)} := by
    intro z hz hh
    exact (ne_of_lt hz.2) (hh hz.1)
  exact absurd (measure_mono_null hsub hnull) hstrict.ne'

/-! ## Theorem T (ii), exponential utility: the closed-form arc -/

section ThmT
variable (S : Setup)

/-- Exponential utility `u = 1 - e^{-αx}`: the arc of Proposition B is `Gh = α⁻¹ ln(T'(s0)/T')`, independent
of `w`; if `A_T ≤ α m` on `(s0,a)` (`A_T = -T''/T'`) then Proposition B applies. -/
theorem T_ii_core {α : ℝ} (hα : 0 < α) (hu' : ∀ y, S.u' y = α * Real.exp (-α * y))
    (Tpp : ℝ → ℝ) (hTpp : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt S.Tp (Tpp z) z)
    (hTppc : ContinuousOn Tpp (Ioo 0 1))
    {s0 a : ℝ} (hs0 : 0 < s0) (hs0a : s0 < a) (hab : a < S.b) (ha : S.Tp a * (1 - a) = 1 - S.T a)
    (hdom : ∀ z ∈ Icc s0 a, 0 < S.w - (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp z)))
    (hH : ∀ z ∈ Ioo s0 a, -(Tpp z) / S.Tp z ≤ α * S.m z) :
    ∃ F : Fam S, F.s0 = s0 ∧ F.a = a ∧
      (∀ z ∈ Icc s0 a, F.Gh z = (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp z))) ∧
      (∫ z in (0:ℝ)..1, F.Gs z =
        (∫ z in s0..a, (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp z)))
          + (1 - a) * ((1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp a)))) ∧
      (∀ H, Adm S H → ∫ z in (0:ℝ)..1, F.Gs z ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S F.Gs) ∧
      (∀ H, Adm S H → ∫ z in (0:ℝ)..1, F.Gs z ≤ ∫ z in (0:ℝ)..1, H z → Uf S F.Gs ≤ Uf S H →
        ∀ z ∈ Icc (0:ℝ) 1, H z = F.Gs z) := by
  set Gh : ℝ → ℝ := fun z => (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp z)) with hGh
  have hI : Icc s0 a ⊆ Ioo (0:ℝ) 1 := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2, hab, S.hb1]⟩
  have hTpos : ∀ z ∈ Icc s0 a, 0 < S.Tp z := fun z hz => S.Tp_pos z (hI hz)
  have hder : ∀ z ∈ Icc s0 a, HasDerivAt Gh (-(1/α) * (Tpp z / S.Tp z)) z := by
    intro z hz
    have h1 := (hTpp z (hI hz)).log (hTpos z hz).ne'
    have h2 := (h1.const_sub (Real.log (S.Tp s0))).const_mul (1/α)
    convert h2 using 1
    ring
  have hcd : ContinuousOn (fun z => -(1/α) * (Tpp z / S.Tp z)) (Icc s0 a) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.div (hTppc.mono hI) (S.Tp_cont.mono hI) (fun z hz => (hTpos z hz).ne'))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s0) (b := a)).exists_bound_of_continuousOn hcd
  have hlip : LipschitzOnWith C.toNNReal Gh (Icc s0 a) :=
    Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc s0 a)
      (fun x hx => (hder x hx).hasDerivWithinAt)
      (fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact le_trans (hC x hx) (Real.le_coe_toNNReal C))
  have hac : AbsolutelyContinuousOnInterval Gh s0 a := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := C.toNNReal) ?_
    rwa [uIcc_of_le hs0a.le]
  have hrel : ∀ z ∈ Icc s0 a, S.u' (S.w - Gh z) * S.Tp z = S.u' S.w * S.Tp s0 := by
    intro z hz
    have hp := hTpos z hz
    have hp0 := hTpos s0 ⟨le_rfl, hs0a.le⟩
    rw [hu', hu']
    have e : Real.exp (α * Gh z) = S.Tp s0 / S.Tp z := by
      have : α * Gh z = Real.log (S.Tp s0 / S.Tp z) := by
        rw [Real.log_div hp0.ne' hp.ne', hGh]; field_simp
      rw [this, Real.exp_log (div_pos hp0 hp)]
    have e2 : Real.exp (-α * (S.w - Gh z)) = Real.exp (-α * S.w) * Real.exp (α * Gh z) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2, e]
    field_simp
  let F : Fam S :=
    { s0 := s0, a := a, Gh := Gh, hs0 := hs0, hs0a := hs0a, hab := hab, ha := ha, Gh_ac := hac
      Gh0 := by simp [hGh]
      Gh_dom := hdom
      Gh_rel := hrel
      H_le := by
        refine Filter.Eventually.of_forall (fun z hz => ?_)
        rw [(hder z (Ioo_subset_Icc_self hz)).deriv]
        have h := hH z hz
        have hp := hTpos z (Ioo_subset_Icc_self hz)
        have : -(1/α) * (Tpp z / S.Tp z) = (-(Tpp z) / S.Tp z) / α := by field_simp
        rw [this, div_le_iff₀ hα]; linarith }
  refine ⟨F, rfl, rfl, fun z _ => rfl, ?_, fun H hH hI => propB_optimal F hH hI,
    fun H hH hI hU => propB_unique F hH hI hU⟩
  -- the budget
  have hs : F.s0 ∈ Icc (0:ℝ) 1 := ⟨hs0.le, by linarith [hs0a, F.a_lt_one]⟩
  have haI : F.a ∈ Icc (0:ℝ) 1 := ⟨by linarith, F.a_lt_one.le⟩
  have i1 : ∫ z in (0:ℝ)..s0, F.Gs z = 0 := by
    have : ∫ z in (0:ℝ)..s0, F.Gs z = ∫ z in (0:ℝ)..s0, (0:ℝ) :=
      intervalIntegral.integral_congr (fun z hz => by
        rw [uIcc_of_le hs0.le] at hz; exact F.Gs_lo hz)
    rw [this]; simp
  have hGsc : IntervalIntegrable F.Gs volume 0 1 := ii_Icc (F.Gs_adm.contOn S)
  have iiG : ∀ x y : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → IntervalIntegrable F.Gs volume x y :=
    fun x y hx hy => hGsc.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hy)
  have h1 := intervalIntegral.integral_add_adjacent_intervals (iiG 0 s0 ⟨le_rfl, zero_le_one⟩ hs) (iiG s0 1 hs ⟨zero_le_one, le_rfl⟩)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (iiG s0 a hs haI) (iiG a 1 haI ⟨zero_le_one, le_rfl⟩)
  have i2 : ∫ z in s0..a, F.Gs z = ∫ z in s0..a, Gh z :=
    intervalIntegral.integral_congr (fun z hz => by
      rw [uIcc_of_le hs0a.le] at hz; exact F.Gs_mid hz)
  have i3 : ∫ z in a..1, F.Gs z = ∫ z in a..1, Gh a :=
    intervalIntegral.integral_congr (fun z hz => by
      rw [uIcc_of_le F.a_lt_one.le] at hz; exact F.Gs_hi hz)
  rw [← h1, ← h2, i1, i2, i3]
  simp [hGh]
  ring

#print axioms T_ii_core

end ThmT

end InsB

namespace InsB

/-- The budget in the document, after distributing the integral of the constant term.
Here L is log T': working with L makes the extension to a finite endpoint explicit. -/
noncomputable def budget (α a : ℝ) (L : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((1-s)*L s - (∫ z in s..a, L z) - (1-a)*L a)/α

lemma budget_eq {α s a : ℝ} {L : ℝ → ℝ} (hi : IntervalIntegrable L volume s a) :
    budget α a L s =
      (∫ z in s..a, (1/α)*(L s - L z)) + (1-a)*((1/α)*(L s-L a)) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const]
  simp [budget, smul_eq_mul]
  ring

lemma budget_continuous {α c a : ℝ} {L : ℝ → ℝ} (hca : c ≤ a)
    (hL : ContinuousOn L (Icc c a)) : ContinuousOn (budget α a L) (Icc c a) := by
  have hi : IntervalIntegrable L volume c a := hL.intervalIntegrable_of_Icc hca
  have hj : ContinuousOn (fun s => ∫ z in a..s,L z) (Icc c a) :=
    uIcc_of_le hca ▸ intervalIntegral.continuousOn_primitive_interval' hi (right_mem_uIcc)
  have he : (fun s => ∫ z in s..a,L z) = fun s => -(∫ z in a..s,L z) := by
    funext s
    exact intervalIntegral.integral_symm (f := L) (μ := volume) a s
  have hi' : ContinuousOn (fun s => ∫ z in s..a,L z) (Icc c a) := he ▸ hj.neg
  exact ((((continuousOn_const.sub continuousOn_id).mul hL).sub hi').sub continuousOn_const).div_const _

lemma budget_strictAnti {α c a : ℝ} {L : ℝ → ℝ} (hα : 0 < α) (ha : a < 1)
    (hL : ContinuousOn L (Icc c a)) (hm : StrictAntiOn L (Icc c a)) :
    StrictAntiOn (budget α a L) (Icc c a) := by
  intro s hs t ht hst
  have i1 : IntervalIntegrable L volume s t :=
    (hL.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hst.le
  have i2 : IntervalIntegrable L volume t a :=
    (hL.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
  have bound : (∫ z in s..t,L z) ≤ (t-s)*L s := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hst.le i1 intervalIntegrable_const
    intro z hz
    exact hm.antitoneOn hs ⟨hs.1.trans hz.1,hz.2.trans ht.2⟩ hz.1
  unfold budget
  rw [div_lt_div_iff_of_pos_right hα, ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  nlinarith only [bound, mul_pos (sub_pos.mpr (ht.2.trans_lt ha)) (sub_pos.mpr (hm hs ht hst))]

@[simp] lemma budget_end (α a : ℝ) (L : ℝ → ℝ) : budget α a L a = 0 := by
  simp [budget]

/-- Every positive budget up through the endpoint budget is attained exactly once. -/
theorem budget_bijection {α c a : ℝ} {L : ℝ → ℝ} (hα : 0 < α) (hca : c < a) (ha : a < 1)
    (hL : ContinuousOn L (Icc c a)) (hm : StrictAntiOn L (Icc c a)) :
    Set.BijOn (budget α a L) (Ico c a) (Ioc 0 (budget α a L c)) := by
  have hanti := budget_strictAnti hα ha hL hm
  have hc : c ∈ Icc c a := left_mem_Icc.mpr hca.le
  have ha' : a ∈ Icc c a := right_mem_Icc.mpr hca.le
  have hmap : MapsTo (budget α a L) (Ico c a) (Ioc 0 (budget α a L c)) := by
    intro s hs
    have hs' : s ∈ Icc c a := ⟨hs.1,hs.2.le⟩
    refine ⟨?_,hanti.antitoneOn hc hs' hs.1⟩
    simpa using hanti hs' ha' hs.2
  refine ⟨hmap,hanti.injOn.mono Ico_subset_Icc_self,?_⟩
  intro Δ hΔ
  have hΔ' : Δ ∈ Icc (budget α a L a) (budget α a L c) := by simp; exact ⟨hΔ.1.le,hΔ.2⟩
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' hca.le (budget_continuous hca.le hL) hΔ'
  refine ⟨s,⟨hs.1,lt_of_le_of_ne hs.2 ?_⟩,eq⟩
  intro he
  rw [he,budget_end] at eq
  exact hΔ.1.ne' eq.symm

/-- The two inequalities from comparing alpha with the risk-aversion ratio. -/
theorem threshold_comparison {a α : ℝ} {A m : ℝ → ℝ}
    (hm : ∀ z ∈ Ioc 0 a, 0 < m z)
    (hanti : AntitoneOn (fun z => A z / m z) (Ioc 0 a)) :
    (α ≤ A a/m a → ∀ z ∈ Ioc 0 a, α*m z ≤ A z) ∧
    (∀ s ∈ Ioc 0 a, A s / m s < α → ∀ z ∈ Ioc s a, A z < α*m z) := by
  constructor
  · intro h z hz
    have ha : a ∈ Ioc 0 a := ⟨hz.1.trans_le hz.2,le_rfl⟩
    exact (le_div_iff₀ (hm z hz)).mp (h.trans (hanti hz ha hz.2))
  · intro s hs h z hz
    have hz' : z ∈ Ioc 0 a := ⟨hs.1.trans hz.1,hz.2⟩
    exact (div_lt_iff₀ (hm z hz')).mp ((hanti hs hz' hz.1.le).trans_lt h)

end InsB

#print axioms InsB.budget_bijection
#print axioms InsB.threshold_comparison
