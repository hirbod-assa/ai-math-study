/-
ins:thm:S, the "known facts" (proofs/ins.tex, paragraph "Known facts used"), part 2:
the first-order condition at an optimum, the budget equality, and the multiplier λ* ≥ 0 with the
sign rule (SR) in exactly the form `InsS.KKT.SR` consumes:
  ∀ᵐ z, z ∈ (0,1] → (N(z) < 0 → G*'(z) = 0) ∧ (0 < N(z) → G*'(z) = m(z)),
  N(z) = ∫_z^1 (λ* - u'(W_Δ - G*) T')   (`InsB.Nf S G* λ*`).
Then ins:thm:S and ins:thm:T (i) hold unconditionally (`ins_thm_S_full`, `T_i_full`).

Method.
* First variation: for admissible H with ∫H ≥ Δ and t ∈ (0,1], G_t = G* + t(H - G*) is feasible,
  concavity gives 0 ≥ U(G_t) - U(G*) ≥ t ∫ u'(W_Δ - G_t)(G* - H)T'; letting t → 0
  (dominated convergence) gives ∫ ψ (G* - H) ≤ 0, ψ = u'(W_Δ - G*)T'.
* Budget: if ∫G* > Δ, H = (Δ/∫G*)G* gives ∫ψ G* ≤ 0, but ψ ≥ u'(W_Δ)T'(b) > 0.
* Multiplier: λ* = inf L, L = {c : G*' = 0 a.e. on {N_c < 0}}, N_c = Nf S G* c, and
  N_c - N_{c'} = (c - c')(1 - z).  An exchange argument (move slope from {N_{c2} < 0} to
  {N_{c1} > 0}, c1 < c2, keeping ∫H = Δ) contradicts the first-order condition; it shows
  L ≠ ∅ (uses Δ < E X), L ⊆ [0,∞) (uses Δ > 0), λ* ∈ L, and G*' = m a.e. on {N_{λ*} > 0}.
-/
import ins_S_exist

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsSF
open InsB InsS

variable {S : Setup}

lemma int_mono01 {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (h : ∀ x ∈ Ioo (0:ℝ) 1, f x ≤ g x) :
    ∫ x in (0:ℝ)..1, f x ≤ ∫ x in (0:ℝ)..1, g x := by
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one hf hg ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_ne_zero, ae_ne_one] with x h0 h1 hx
  exact h x ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩

lemma M_nonneg : 0 ≤ S.M := by
  have := Q_mono (S := S) le_rfl zero_le_one le_rfl
  rw [Q_zero, Q_one] at this; exact this

lemma w_pos' : 0 < S.w := lt_of_le_of_lt M_nonneg S.wM

/-- convex combinations of admissible functions are admissible -/
lemma adm_comb {G H : ℝ → ℝ} (hG : Adm S G) (hH : Adm S H) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Adm S (fun z => G z + t * (H z - G z)) := by
  refine ⟨hG.1.fun_add ((hH.1.fun_sub hG.1).const_mul t), by simp [hG.2.1, hH.2.1], ?_⟩
  filter_upwards [hG.1.ae_differentiableAt, hH.1.ae_differentiableAt, hG.2.2, hH.2.2]
    with z dG dH bG bH hz
  have hz' : z ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hz
  have hd : HasDerivAt (fun z => G z + t * (H z - G z))
      (deriv G z + t * (deriv H z - deriv G z)) z :=
    (dG hz').hasDerivAt.add (((dH hz').hasDerivAt.sub (dG hz').hasDerivAt).const_mul t)
  rw [hd.deriv]
  obtain ⟨g0, gm⟩ := bG hz
  obtain ⟨h0, hm⟩ := bH hz
  constructor <;> nlinarith

lemma int_comb {G H : ℝ → ℝ} (hG : Adm S G) (hH : Adm S H) (t : ℝ) :
    ∫ z in (0:ℝ)..1, (G z + t * (H z - G z))
      = (∫ z in (0:ℝ)..1, G z) + t * ((∫ z in (0:ℝ)..1, H z) - ∫ z in (0:ℝ)..1, G z) := by
  have hGi : IntervalIntegrable G volume 0 1 := ii_Icc (hG.contOn S)
  have hHi : IntervalIntegrable H volume 0 1 := ii_Icc (hH.contOn S)
  rw [intervalIntegral.integral_add hGi ((hHi.sub hGi).const_mul t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hHi hGi]

lemma zero_adm : Adm S (fun _ => (0:ℝ)) :=
  adm_of_dom rfl fun x y hx hxy hy => ⟨by simp, by simp; linarith [Q_mono (S := S) hx hxy hy]⟩

/-! ## first-order condition -/

/-- **First variation** at an optimum: `∫ u'(W_Δ - G)(G - H) T' ≤ 0` for every feasible `H`. -/
theorem foc {Δ : ℝ} {G H : ℝ → ℝ} (hG : Adm S G) (hGΔ : Δ ≤ ∫ z in (0:ℝ)..1, G z)
    (hopt : ∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S G)
    (hH : Adm S H) (hHΔ : Δ ≤ ∫ z in (0:ℝ)..1, H z) :
    ∫ z in (0:ℝ)..1, (S.u' (S.w - G z) * (G z - H z)) * S.Tp z ≤ 0 := by
  set F : ℝ → ℝ → ℝ := fun t z =>
    (S.u' (S.w - (G z + t * (H z - G z))) * (G z - H z)) * S.Tp z with hF
  have hFi : ∀ t ∈ Icc (0:ℝ) 1, IntervalIntegrable (F t) volume 0 1 := fun t ht =>
    ii_mul_Tp S (((adm_comb hG hH ht.1 ht.2).cont_u' S).mul ((hG.contOn S).sub (hH.contOn S)))
  have step : ∀ t ∈ Ioc (0:ℝ) 1, ∫ z in (0:ℝ)..1, F t z ≤ 0 := by
    intro t ht
    have hGt := adm_comb hG hH ht.1.le ht.2
    have hIt : Δ ≤ ∫ z in (0:ℝ)..1, (G z + t * (H z - G z)) := by
      rw [int_comb hG hH t]; nlinarith [ht.1, ht.2]
    have hU := hopt _ hGt hIt
    have hpt : ∀ z ∈ Ioo (0:ℝ) 1, t * F t z ≤
        S.u (S.w - (G z + t * (H z - G z))) * S.Tp z - S.u (S.w - G z) * S.Tp z := by
      intro z hz
      have hzI : z ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hz
      have tg := (tangent S (hGt.wealth S hzI) (hG.wealth S hzI)).1
      have hT := S.Tp_pos z hz
      simp only [hF]
      have h1 : t * (S.u' (S.w - (G z + t * (H z - G z))) * (G z - H z))
          ≤ S.u (S.w - (G z + t * (H z - G z))) - S.u (S.w - G z) := by
        nlinarith
      nlinarith
    have hi1 : IntervalIntegrable (fun z => t * F t z) volume 0 1 :=
      (hFi t ⟨ht.1.le, ht.2⟩).const_mul t
    have hi2 : IntervalIntegrable (fun z => S.u (S.w - (G z + t * (H z - G z))) * S.Tp z
        - S.u (S.w - G z) * S.Tp z) volume 0 1 :=
      (Uf_int S hGt).sub (Uf_int S hG)
    have hm := int_mono01 hi1 hi2 hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (Uf_int S hGt)
      (Uf_int S hG)] at hm
    have hle : t * ∫ z in (0:ℝ)..1, F t z ≤ 0 := by
      have : Uf S (fun z => G z + t * (H z - G z)) ≤ Uf S G := hU
      unfold Uf at this; linarith
    by_contra hc
    push Not at hc
    linarith [mul_pos ht.1 hc]
  have hwM : 0 < S.w - S.M := by linarith [S.wM]
  have hlim : Tendsto (fun t => ∫ z in (0:ℝ)..1, F t z) (𝓝[>] 0)
      (𝓝 (∫ z in (0:ℝ)..1, (S.u' (S.w - G z) * (G z - H z)) * S.Tp z)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun z => (S.u' (S.w - S.M) * S.M) * S.Tp z) ?_ ?_ ((Tp_int S).const_mul _) ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact (intervalIntegrable_iff.1 (hFi t ⟨ht.1.le, ht.2⟩)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      filter_upwards [ae_ne_one] with z h1 hz
      rw [uIoc_of_le zero_le_one] at hz
      have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1, lt_of_le_of_ne hz.2 h1⟩
      have hzI : z ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hz'
      have hGt := adm_comb hG hH ht.1.le ht.2
      have hb := hGt.bounds S hzI
      have hbG := hG.bounds S hzI
      have hbH := hH.bounds S hzI
      have hT := S.Tp_pos z hz'
      have hpos : 0 < S.w - (G z + t * (H z - G z)) := by linarith [hb.2]
      have hu1 : S.u' (S.w - (G z + t * (H z - G z))) ≤ S.u' (S.w - S.M) :=
        S.u'_anti.antitoneOn (show S.w - S.M ∈ Ioi (0:ℝ) from hwM)
          (show S.w - (G z + t * (H z - G z)) ∈ Ioi (0:ℝ) from hpos) (by linarith [hb.2])
      have hu0 : 0 < S.u' (S.w - (G z + t * (H z - G z))) := S.u'_pos _ hpos
      have hd : |G z - H z| ≤ S.M := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      simp only [hF]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu0, abs_of_pos hT]
      refine mul_le_mul_of_nonneg_right ?_ hT.le
      exact mul_le_mul hu1 hd (abs_nonneg _) (S.u'_pos _ hwM).le
    · filter_upwards with z hz
      rw [uIoc_of_le zero_le_one] at hz
      have hzI : z ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hz
      have hw := hG.wealth S hzI
      have hc : ContinuousAt S.u' (S.w - G z) := S.u'_cont.continuousAt (Ioi_mem_nhds hw)
      have hlin : Continuous (fun t : ℝ => S.w - (G z + t * (H z - G z))) := by fun_prop
      have h1 : ContinuousAt (fun t : ℝ => S.u' (S.w - (G z + t * (H z - G z)))) 0 := by
        refine ContinuousAt.comp (f := fun t : ℝ => S.w - (G z + t * (H z - G z))) ?_
          hlin.continuousAt
        simpa using hc
      have h2 : ContinuousAt (fun t => F t z) 0 := by
        simp only [hF]; exact (h1.mul continuousAt_const).mul continuousAt_const
      have h3 : F 0 z = (S.u' (S.w - G z) * (G z - H z)) * S.Tp z := by simp [hF]
      rw [← h3]
      exact h2.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using step t ht)

/-! ## the budget constraint binds -/

lemma psi_lower {G : ℝ → ℝ} (hG : Adm S G) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    S.u' S.w * S.Tp S.b ≤ S.u' (S.w - G z) * S.Tp z := by
  have hzI := Ioo_subset_Icc_self hz
  have hw := hG.wealth S hzI
  have h1 : S.u' S.w ≤ S.u' (S.w - G z) :=
    S.u'_anti.antitoneOn (show S.w - G z ∈ Ioi (0:ℝ) from hw)
      (show S.w ∈ Ioi (0:ℝ) from w_pos') (by linarith [(hG.bounds S hzI).1])
  have h2 : S.Tp S.b ≤ S.Tp z := by
    rcases lt_trichotomy z S.b with h | h | h
    · exact Tp_b_le_left ⟨hz.1, h⟩
    · rw [h]
    · exact Tp_b_le_right ⟨h, hz.2⟩
  exact mul_le_mul h1 h2 (S.Tp_pos _ ⟨S.hb0, S.hb1⟩).le (S.u'_pos _ hw).le

theorem budget_eq {Δ : ℝ} (hΔ0 : 0 < Δ) {G : ℝ → ℝ} (hG : Adm S G)
    (hGΔ : Δ ≤ ∫ z in (0:ℝ)..1, G z)
    (hopt : ∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S G) :
    ∫ z in (0:ℝ)..1, G z = Δ := by
  by_contra hne
  have hlt : Δ < ∫ z in (0:ℝ)..1, G z := lt_of_le_of_ne hGΔ (Ne.symm hne)
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ z in (0:ℝ)..1, G z := ⟨_, rfl⟩
  rw [← hI] at hlt
  have hIpos : 0 < I := by linarith
  have hq : Δ / I < 1 := (div_lt_one hIpos).2 hlt
  have hq0 : 0 ≤ Δ / I := (div_pos hΔ0 hIpos).le
  set t := 1 - Δ / I with ht
  have ht0 : 0 < t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hGt := adm_comb hG (zero_adm (S := S)) ht0.le ht1
  have hIt : Δ ≤ ∫ z in (0:ℝ)..1, (G z + t * ((fun _ => (0:ℝ)) z - G z)) := by
    rw [int_comb hG (zero_adm (S := S)) t, intervalIntegral.integral_zero, ← hI]
    have : I + t * (0 - I) = Δ := by rw [ht]; field_simp; ring
    linarith
  have hf := foc hG hGΔ hopt hGt hIt
  set κ := S.u' S.w * S.Tp S.b with hκ
  have hκ0 : 0 < κ := mul_pos (S.u'_pos _ w_pos') (S.Tp_pos _ ⟨S.hb0, S.hb1⟩)
  have hlow := int_mono01 (f := fun z => (t * κ) * G z) ((ii_Icc (hG.contOn S)).const_mul _)
    (ii_mul_Tp S ((hG.cont_u' S).mul ((hG.contOn S).sub (hGt.contOn S)))) (by
      intro z hz
      have h1 := psi_lower hG hz
      have h2 := (hG.bounds S (Ioo_subset_Icc_self hz)).1
      have h3 : 0 ≤ t * G z := mul_nonneg ht0.le h2
      show (t * κ) * G z ≤ (S.u' (S.w - G z) * (G z - (G z + t * (0 - G z)))) * S.Tp z
      nlinarith)
  rw [intervalIntegral.integral_const_mul, ← hI] at hlow
  have : 0 < t * κ * I := mul_pos (mul_pos ht0 hκ0) hIpos
  have hlow' : t * κ * I ≤
      ∫ z in (0:ℝ)..1, (S.u' (S.w - G z) * (G z - (G z + t * (0 - G z)))) * S.Tp z := hlow
  linarith

/-! ## the multiplier -/

/-- an optimum with the first-order condition and a binding budget -/
structure Opt (S : Setup) where
  G : ℝ → ℝ
  Δ : ℝ
  adm : Adm S G
  Δ_pos : 0 < Δ
  Δ_lt : Δ < ∫ z in (0:ℝ)..1, Q S z
  budget : ∫ z in (0:ℝ)..1, G z = Δ
  foc : ∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z →
    ∫ z in (0:ℝ)..1, (S.u' (S.w - G z) * (G z - H z)) * S.Tp z ≤ 0

section opt
variable (O : Opt S)

lemma N_shift (c c' : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Nf S O.G c t = Nf S O.G c' t + (c - c') * (1 - t) := by
  have hi : ∀ c, IntervalIntegrable (phi S O.G c) volume t 1 := fun c =>
    (phi_int S O.adm c).mono_set
      (by rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ht.1 le_rfl)
  have : Nf S O.G c t - Nf S O.G c' t = (c - c') * (1 - t) := by
    unfold Nf
    rw [← intervalIntegral.integral_sub (hi c) (hi c')]
    have e : ∀ z, phi S O.G c z - phi S O.G c' z = c - c' := fun z => by unfold phi; ring
    simp only [e, intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

lemma N_cont (c : ℝ) : ContinuousOn (Nf S O.G c) (Icc 0 1) := by
  have := (Nf_ac S O.adm c).continuousOn; rwa [uIcc_of_le zero_le_one] at this

lemma key (c : ℝ) {H : ℝ → ℝ} (hH : Adm S H) (hI : ∫ z in (0:ℝ)..1, H z = O.Δ) :
    ∫ z in (0:ℝ)..1, Nf S O.G c z * (deriv H z - deriv O.G z) ≤ 0 := by
  rw [← ibp S O.adm hH c]
  have hf := O.foc H hH (le_of_eq hI.symm)
  have hGi : IntervalIntegrable O.G volume 0 1 := ii_Icc (O.adm.contOn S)
  have hHi : IntervalIntegrable H volume 0 1 := ii_Icc (hH.contOn S)
  have e : ∀ z, phi S O.G c z * (H z - O.G z)
      = c * (H z - O.G z) + (S.u' (S.w - O.G z) * (O.G z - H z)) * S.Tp z := by
    intro z; unfold phi; ring
  simp only [e]
  have hpsi : IntervalIntegrable (fun z => (S.u' (S.w - O.G z) * (O.G z - H z)) * S.Tp z)
      volume 0 1 := ii_mul_Tp S ((O.adm.cont_u' S).mul ((O.adm.contOn S).sub (hH.contOn S)))
  rw [intervalIntegral.integral_add ((hHi.sub hGi).const_mul c) hpsi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hHi hGi, hI, O.budget]
  simp only [sub_self, mul_zero, zero_add]
  exact hf

lemma int_diff {H : ℝ → ℝ} (hH : Adm S H) :
    (∫ z in (0:ℝ)..1, H z) - ∫ z in (0:ℝ)..1, O.G z
      = ∫ z in (0:ℝ)..1, (1 - z) * (deriv H z - deriv O.G z) := by
  have e1 := ibp S O.adm hH 1
  have e0 := ibp S O.adm hH 0
  have hGi : IntervalIntegrable O.G volume 0 1 := ii_Icc (O.adm.contOn S)
  have hHi : IntervalIntegrable H volume 0 1 := ii_Icc (hH.contOn S)
  have hD : IntervalIntegrable (fun z => deriv H z - deriv O.G z) volume 0 1 :=
    hH.1.intervalIntegrable_deriv.sub O.adm.1.intervalIntegrable_deriv
  have hNc : ∀ c, IntervalIntegrable (fun z => Nf S O.G c z * (deriv H z - deriv O.G z))
      volume 0 1 := fun c => hD.continuousOn_mul (Nf_ac S O.adm c).continuousOn
  have hPc : ∀ c, IntervalIntegrable (fun z => phi S O.G c z * (H z - O.G z)) volume 0 1 :=
    fun c => (phi_int S O.adm c).mul_continuousOn
      (by rw [uIcc_of_le zero_le_one]; exact (hH.contOn S).sub (O.adm.contOn S))
  have L : (∫ z in (0:ℝ)..1, phi S O.G 1 z * (H z - O.G z))
      - (∫ z in (0:ℝ)..1, phi S O.G 0 z * (H z - O.G z))
      = (∫ z in (0:ℝ)..1, H z) - ∫ z in (0:ℝ)..1, O.G z := by
    rw [← intervalIntegral.integral_sub (hPc 1) (hPc 0)]
    have e : ∀ z, phi S O.G 1 z * (H z - O.G z) - phi S O.G 0 z * (H z - O.G z)
        = H z - O.G z := fun z => by unfold phi; ring
    simp only [e]; rw [intervalIntegral.integral_sub hHi hGi]
  have R : (∫ z in (0:ℝ)..1, Nf S O.G 1 z * (deriv H z - deriv O.G z))
      - (∫ z in (0:ℝ)..1, Nf S O.G 0 z * (deriv H z - deriv O.G z))
      = ∫ z in (0:ℝ)..1, (1 - z) * (deriv H z - deriv O.G z) := by
    rw [← intervalIntegral.integral_sub (hNc 1) (hNc 0)]
    refine int_congr01 (fun z hz => ?_)
    rw [N_shift O 1 0 hz]; ring
  linarith

lemma g_bounds : ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → 0 ≤ deriv O.G t ∧ deriv O.G t ≤ S.m t := by
  filter_upwards [O.adm.2.2] with t ht htI using ht (Ioo_subset_Ioc_self htI)

lemma g_ii : IntervalIntegrable (deriv O.G) volume 0 1 := O.adm.1.intervalIntegrable_deriv

lemma ioc_int {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {s : Set ℝ}
    (hs : s ⊆ Ioo 0 1) : IntegrableOn f s :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hf).mono_set
    (hs.trans Ioo_subset_Ioc_self)

lemma ii_ind {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {s : Set ℝ}
    (hs : MeasurableSet s) : IntervalIntegrable (s.indicator f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at *
  exact hf.indicator hs

lemma int_ind {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Ioo (0:ℝ) 1) (F : ℝ → ℝ) :
    ∫ x in (0:ℝ)..1, s.indicator F x = ∫ x in s, F x := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_indicator hs,
    Measure.restrict_restrict hs, inter_eq_left.2 (hsub.trans Ioo_subset_Ioc_self)]

/-- the exchanged slope -/
noncomputable def pert (g m : ℝ → ℝ) (P Nn : Set ℝ) (ε1 ε2 : ℝ) (t : ℝ) : ℝ :=
  g t + ε1 * P.indicator (fun t => m t - g t) t - ε2 * Nn.indicator g t

/-- **Exchange lemma.**  For `c1 < c2` the sets `{N_{c1} > 0, G' ≠ m}` and `{N_{c2} < 0, G' ≠ 0}`
cannot both have positive measure. -/
theorem exchange {c1 c2 : ℝ} (h12 : c1 < c2)
    (hB : volume {t | t ∈ Ioo (0:ℝ) 1 ∧ 0 < Nf S O.G c1 t ∧ deriv O.G t ≠ S.m t} ≠ 0)
    (hA : volume {t | t ∈ Ioo (0:ℝ) 1 ∧ Nf S O.G c2 t < 0 ∧ deriv O.G t ≠ 0} ≠ 0) : False := by
  set P := Ioo (0:ℝ) 1 ∩ Nf S O.G c1 ⁻¹' Ioi 0 with hP
  set Nn := Ioo (0:ℝ) 1 ∩ Nf S O.G c2 ⁻¹' Iio 0 with hNn
  have hPm : MeasurableSet P :=
    (((N_cont O c1).mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi).measurableSet
  have hNm : MeasurableSet Nn :=
    (((N_cont O c2).mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Iio).measurableSet
  have hPs : P ⊆ Ioo 0 1 := inter_subset_left
  have hNs : Nn ⊆ Ioo 0 1 := inter_subset_left
  have hdisj : ∀ t, t ∈ P → t ∉ Nn := by
    intro t htP htN
    have := N_shift O c2 c1 (Ioo_subset_Icc_self htP.1)
    have h1 : 0 < Nf S O.G c1 t := htP.2
    have h2 : Nf S O.G c2 t < 0 := htN.2
    have h3 : 0 < (c2 - c1) * (1 - t) := mul_pos (by linarith) (by linarith [htP.1.2])
    linarith
  have hgi := g_ii O
  have hmg : IntervalIntegrable (fun t => (1 - t) * (S.m t - deriv O.G t)) volume 0 1 :=
    (S.m_int.sub hgi).continuousOn_mul (by fun_prop)
  have hg1 : IntervalIntegrable (fun t => (1 - t) * deriv O.G t) volume 0 1 :=
    hgi.continuousOn_mul (by fun_prop)
  obtain ⟨α, hα⟩ : ∃ α, α = ∫ t in P, (1 - t) * (S.m t - deriv O.G t) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ∫ t in Nn, (1 - t) * deriv O.G t := ⟨_, rfl⟩
  have hαpos : 0 < α := by
    have hnn : 0 ≤ᵐ[volume.restrict P] (fun t => (1 - t) * (S.m t - deriv O.G t)) := by
      rw [EventuallyLE, ae_restrict_iff' hPm]
      filter_upwards [g_bounds O] with t ht htP
      obtain ⟨h0, hm⟩ := ht (hPs htP)
      exact mul_nonneg (by linarith [(hPs htP).2]) (by linarith)
    rw [hα, setIntegral_pos_iff_support_of_nonneg_ae hnn (ioc_int hmg hPs)]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hB) (measure_mono ?_)
    rintro t ⟨htI, htN, htg⟩
    refine ⟨?_, htI, htN⟩
    rw [Function.mem_support]
    exact mul_ne_zero (sub_pos.2 htI.2).ne' (sub_ne_zero.2 (Ne.symm htg))
  have hβpos : 0 < β := by
    have hnn : 0 ≤ᵐ[volume.restrict Nn] (fun t => (1 - t) * deriv O.G t) := by
      rw [EventuallyLE, ae_restrict_iff' hNm]
      filter_upwards [g_bounds O] with t ht htN
      obtain ⟨h0, hm⟩ := ht (hNs htN)
      exact mul_nonneg (by linarith [(hNs htN).2]) h0
    rw [hβ, setIntegral_pos_iff_support_of_nonneg_ae hnn (ioc_int hg1 hNs)]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hA) (measure_mono ?_)
    rintro t ⟨htI, htN, htg⟩
    refine ⟨?_, htI, htN⟩
    rw [Function.mem_support]
    exact mul_ne_zero (sub_pos.2 htI.2).ne' htg
  set ε1 := β / (α + β) with hε1
  set ε2 := α / (α + β) with hε2
  have hab : 0 < α + β := by linarith
  have hε1p : 0 < ε1 := div_pos hβpos hab
  have hε2p : 0 < ε2 := div_pos hαpos hab
  have hε1l : ε1 ≤ 1 := (div_le_one hab).2 (by linarith)
  have hε2l : ε2 ≤ 1 := (div_le_one hab).2 (by linarith)
  have hεeq : ε1 * α - ε2 * β = 0 := by rw [hε1, hε2]; field_simp; ring
  set h := pert (deriv O.G) S.m P Nn ε1 ε2 with hh
  have hhi : IntervalIntegrable h volume 0 1 :=
    (hgi.add ((ii_ind (S.m_int.sub hgi) hPm).const_mul ε1)).sub ((ii_ind hgi hNm).const_mul ε2)
  set H := fun z => ∫ t in (0:ℝ)..z, h t with hH
  have hdH : ∀ᵐ t, t ∈ Ioc (0:ℝ) 1 → deriv H t = h t := by
    filter_upwards [hhi.ae_hasDerivAt_integral] with t hd ht
    exact (hd (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self ht) 0 (by simp)).deriv
  have hHadm : Adm S H := by
    refine ⟨hhi.absolutelyContinuousOnInterval_intervalIntegral (by simp), by simp [hH], ?_⟩
    filter_upwards [hdH, g_bounds O, ae_ne_one] with t hd hb h1 ht
    have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
    rw [hd ht]
    obtain ⟨g0, gm⟩ := hb htI
    simp only [hh, pert, Set.indicator]
    split_ifs with hp hn hn
    · exact absurd hn (hdisj t hp)
    · constructor <;> nlinarith
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  -- the budget is unchanged
  have hIH : ∫ z in (0:ℝ)..1, H z = O.Δ := by
    have hd := int_diff O hHadm
    have e1 : ∫ z in (0:ℝ)..1, (1 - z) * (deriv H z - deriv O.G z)
        = ∫ z in (0:ℝ)..1, (ε1 * P.indicator (fun t => (1 - t) * (S.m t - deriv O.G t)) z
            - ε2 * Nn.indicator (fun t => (1 - t) * deriv O.G t) z) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hdH] with z hz hzI
      rw [uIoc_of_le zero_le_one] at hzI
      rw [hz hzI]
      simp only [hh, pert, Set.indicator]
      split_ifs <;> ring
    rw [e1, intervalIntegral.integral_sub ((ii_ind hmg hPm).const_mul _) ((ii_ind hg1 hNm).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      int_ind hPm hPs, int_ind hNm hNs, ← hα, ← hβ, hεeq, O.budget] at hd
    linarith
  -- the cost strictly decreases
  set c := (c1 + c2) / 2 with hc
  have hk := key O c hHadm hIH
  have hNci : IntervalIntegrable (Nf S O.G c) volume 0 1 :=
    (N_cont O c).intervalIntegrable_of_Icc zero_le_one
  have hNmg : IntervalIntegrable (fun t => Nf S O.G c t * (S.m t - deriv O.G t)) volume 0 1 :=
    (S.m_int.sub hgi).continuousOn_mul (by rw [uIcc_of_le zero_le_one]; exact N_cont O c)
  have hNg : IntervalIntegrable (fun t => Nf S O.G c t * deriv O.G t) volume 0 1 :=
    hgi.continuousOn_mul (by rw [uIcc_of_le zero_le_one]; exact N_cont O c)
  have e2 : ∫ z in (0:ℝ)..1, Nf S O.G c z * (deriv H z - deriv O.G z)
      = ε1 * (∫ t in P, Nf S O.G c t * (S.m t - deriv O.G t))
        - ε2 * ∫ t in Nn, Nf S O.G c t * deriv O.G t := by
    have : ∫ z in (0:ℝ)..1, Nf S O.G c z * (deriv H z - deriv O.G z)
        = ∫ z in (0:ℝ)..1, (ε1 * P.indicator (fun t => Nf S O.G c t * (S.m t - deriv O.G t)) z
            - ε2 * Nn.indicator (fun t => Nf S O.G c t * deriv O.G t) z) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hdH] with z hz hzI
      rw [uIoc_of_le zero_le_one] at hzI
      rw [hz hzI]
      simp only [hh, pert, Set.indicator]
      split_ifs <;> ring
    rw [this, intervalIntegral.integral_sub ((ii_ind hNmg hPm).const_mul _)
      ((ii_ind hNg hNm).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_ind hPm hPs, int_ind hNm hNs]
  have L1 : (c - c1) * α ≤ ∫ t in P, Nf S O.G c t * (S.m t - deriv O.G t) := by
    rw [hα, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_ae_restrict ((ioc_int hmg hPs).const_mul _) (ioc_int hNmg hPs) ?_
    rw [EventuallyLE, ae_restrict_iff' hPm]
    filter_upwards [g_bounds O] with t ht htP
    obtain ⟨g0, gm⟩ := ht (hPs htP)
    have hs := N_shift O c c1 (Ioo_subset_Icc_self (hPs htP))
    have h1 : 0 < Nf S O.G c1 t := htP.2
    have h2 : 0 ≤ Nf S O.G c1 t * (S.m t - deriv O.G t) := mul_nonneg h1.le (by linarith)
    rw [hs]; nlinarith
  have L2 : ∫ t in Nn, Nf S O.G c t * deriv O.G t ≤ -((c2 - c) * β) := by
    rw [hβ, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
    refine setIntegral_mono_ae_restrict (ioc_int hNg hNs) ((ioc_int hg1 hNs).const_mul _).neg ?_
    rw [EventuallyLE, ae_restrict_iff' hNm]
    filter_upwards [g_bounds O] with t ht htN
    obtain ⟨g0, gm⟩ := ht (hNs htN)
    have hs := N_shift O c c2 (Ioo_subset_Icc_self (hNs htN))
    have h1 : Nf S O.G c2 t < 0 := htN.2
    have h2 : Nf S O.G c2 t * deriv O.G t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1.le g0
    rw [hs]; nlinarith
  rw [e2] at hk
  have hc1 : 0 < c - c1 := by rw [hc]; linarith
  have hc2 : 0 < c2 - c := by rw [hc]; linarith
  have k1 := mul_le_mul_of_nonneg_left L1 hε1p.le
  have k2 := mul_le_mul_of_nonneg_left L2 hε2p.le
  have k3 : 0 < ε1 * ((c - c1) * α) := mul_pos hε1p (mul_pos hc1 hαpos)
  have k4 : 0 < ε2 * ((c2 - c) * β) := mul_pos hε2p (mul_pos hc2 hβpos)
  linarith

/-- the set of admissible multipliers for the full-cover half of (SR) -/
def Lset : Set ℝ := {c | ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → Nf S O.G c t < 0 → deriv O.G t = 0}

lemma Lset_up {c c' : ℝ} (hc : c ∈ Lset O) (h : c ≤ c') : c' ∈ Lset O := by
  have hc' : ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → Nf S O.G c t < 0 → deriv O.G t = 0 := hc
  show ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → Nf S O.G c' t < 0 → deriv O.G t = 0
  filter_upwards [hc'] with t ht htI hN
  apply ht htI
  have := N_shift O c c' (Ioo_subset_Icc_self htI)
  have : (c - c') * (1 - t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [htI.2])
  linarith

lemma int_deriv_congr {f : ℝ → ℝ} (hf : ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → deriv O.G t = f t)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : O.G z = ∫ t in (0:ℝ)..z, f t := by
  rw [O.adm.eq_int S hz]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf, ae_ne_one] with t ht h1 htI
  rw [uIoc_of_le hz.1] at htI
  exact ht ⟨htI.1, lt_of_le_of_ne (htI.2.trans hz.2) h1⟩

lemma not_flat (h : ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → deriv O.G t = 0) : False := by
  have : ∫ z in (0:ℝ)..1, O.G z = ∫ z in (0:ℝ)..1, (0:ℝ) :=
    int_congr01 fun z hz => by rw [int_deriv_congr O h hz]; simp
  rw [O.budget, intervalIntegral.integral_zero] at this
  linarith [O.Δ_pos]

lemma not_full (h : ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → deriv O.G t = S.m t) : False := by
  have : ∫ z in (0:ℝ)..1, O.G z = ∫ z in (0:ℝ)..1, Q S z :=
    int_congr01 fun z hz => by rw [int_deriv_congr O h hz]; rfl
  rw [O.budget] at this
  linarith [O.Δ_lt]

lemma N0_nonpos {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Nf S O.G 0 t ≤ 0 := by
  have hi : IntervalIntegrable (fun z => -phi S O.G 0 z) volume t 1 :=
    ((phi_int S O.adm 0).mono_set
      (by rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ht.1 le_rfl)).neg
  have : 0 ≤ ∫ z in t..1, -phi S O.G 0 z := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht.2 ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_zero, ae_ne_one] with z h0 h1 hz
    have hz' : z ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne (ht.1.trans hz.1) (Ne.symm h0), lt_of_le_of_ne hz.2 h1⟩
    have hw := O.adm.wealth S (Ioo_subset_Icc_self hz')
    have := mul_pos (S.u'_pos _ hw) (S.Tp_pos z hz')
    simp only [Pi.zero_apply, phi]; linarith
  rw [intervalIntegral.integral_neg] at this
  unfold Nf; linarith

lemma Lset_lb {c : ℝ} (hc : c ∈ Lset O) : 0 ≤ c := by
  by_contra hneg
  push Not at hneg
  have hc' : ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → Nf S O.G c t < 0 → deriv O.G t = 0 := hc
  apply not_flat O
  filter_upwards [hc'] with t ht htI
  apply ht htI
  have h1 := N_shift O c 0 (Ioo_subset_Icc_self htI)
  have h0 := N0_nonpos O (Ioo_subset_Icc_self htI)
  have : c * (1 - t) < 0 := mul_neg_of_neg_of_pos hneg (by linarith [htI.2])
  linarith

lemma vol_of_not_ae {p : ℝ → Prop} {s : Set ℝ} (hn : ¬ ∀ᵐ t, p t) (hs : {t | ¬ p t} ⊆ s) :
    volume s ≠ 0 :=
  fun h0 => hn (ae_iff.2 (measure_mono_null hs h0))

lemma Lset_ne : (Lset O).Nonempty := by
  by_contra hne
  have hnot : ∀ c, c ∉ Lset O := fun c hc => hne ⟨c, hc⟩
  have hB0 : volume {t | t ∈ Ioo (0:ℝ) 1 ∧ deriv O.G t ≠ S.m t} ≠ 0 :=
    vol_of_not_ae (fun h => not_full O h) (fun t ht => by
      simp only [mem_ofPred_eq, not_imp] at ht; exact ht)
  have hcov : {t | t ∈ Ioo (0:ℝ) 1 ∧ deriv O.G t ≠ S.m t} ⊆
      ⋃ n : ℕ, {t | t ∈ Ioo (0:ℝ) 1 ∧ 0 < Nf S O.G (n:ℝ) t ∧ deriv O.G t ≠ S.m t} := by
    rintro t ⟨htI, htg⟩
    have h1t : 0 < 1 - t := by linarith [htI.2]
    obtain ⟨n, hn⟩ := exists_nat_gt (-(Nf S O.G 0 t) / (1 - t))
    refine mem_iUnion.2 ⟨n, htI, ?_, htg⟩
    rw [N_shift O (n:ℝ) 0 (Ioo_subset_Icc_self htI)]
    rw [div_lt_iff₀ h1t] at hn
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      volume {t | t ∈ Ioo (0:ℝ) 1 ∧ 0 < Nf S O.G (n:ℝ) t ∧ deriv O.G t ≠ S.m t} ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hB0 (measure_mono_null hcov (measure_iUnion_null_iff.2 hall))
  have hA : volume {t | t ∈ Ioo (0:ℝ) 1 ∧ Nf S O.G ((n:ℝ) + 1) t < 0 ∧ deriv O.G t ≠ 0} ≠ 0 :=
    vol_of_not_ae (p := fun t => t ∈ Ioo (0:ℝ) 1 → Nf S O.G ((n:ℝ) + 1) t < 0 → deriv O.G t = 0)
      (fun h => hnot ((n:ℝ) + 1) h) (fun t ht => by
        simp only [mem_ofPred_eq, not_imp] at ht; exact ht)
  exact exchange O (by linarith : (n:ℝ) < n + 1) hn hA

lemma Lset_bdd : BddBelow (Lset O) := ⟨0, fun _ hc => Lset_lb O hc⟩

/-- the multiplier `λ* = inf L` -/
noncomputable def lam : ℝ := sInf (Lset O)

lemma lam_nn : 0 ≤ lam O := le_csInf (Lset_ne O) (fun _ hc => Lset_lb O hc)

lemma lam_mem : ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → Nf S O.G (lam O) t < 0 → deriv O.G t = 0 := by
  have hn : ∀ n : ℕ, lam O + 1 / ((n:ℝ) + 1) ∈ Lset O := by
    intro n
    have hpos : 0 < 1 / ((n:ℝ) + 1) := by positivity
    obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt (Lset_ne O)
      (show sInf (Lset O) < lam O + 1 / ((n:ℝ) + 1) by unfold lam; linarith)
    exact Lset_up O hc hlt.le
  have hall : ∀ᵐ t, ∀ n : ℕ, (t ∈ Ioo (0:ℝ) 1 →
      Nf S O.G (lam O + 1 / ((n:ℝ) + 1)) t < 0 → deriv O.G t = 0) := ae_all_iff.2 hn
  filter_upwards [hall] with t ht htI hN
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -(Nf S O.G (lam O) t) by linarith)
  apply ht n htI
  have hs := N_shift O (lam O + 1 / ((n:ℝ) + 1)) (lam O) (Ioo_subset_Icc_self htI)
  have hpos : 0 < 1 / ((n:ℝ) + 1) := by positivity
  have : 1 / ((n:ℝ) + 1) * (1 - t) ≤ 1 / ((n:ℝ) + 1) := by nlinarith [htI.1]
  rw [hs]
  nlinarith

lemma SR_pos : ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → 0 < Nf S O.G (lam O) t → deriv O.G t = S.m t := by
  by_contra hcon
  have hB : volume {t | t ∈ Ioo (0:ℝ) 1 ∧ 0 < Nf S O.G (lam O) t ∧ deriv O.G t ≠ S.m t} ≠ 0 :=
    vol_of_not_ae hcon (fun t ht => by simp only [mem_ofPred_eq, not_imp] at ht; exact ht)
  have hcov : {t | t ∈ Ioo (0:ℝ) 1 ∧ 0 < Nf S O.G (lam O) t ∧ deriv O.G t ≠ S.m t} ⊆
      ⋃ n : ℕ, {t | t ∈ Ioo (0:ℝ) 1 ∧ 0 < Nf S O.G (lam O - 1 / ((n:ℝ) + 1)) t ∧
        deriv O.G t ≠ S.m t} := by
    rintro t ⟨htI, hN, hg⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hN
    refine mem_iUnion.2 ⟨n, htI, ?_, hg⟩
    have hs := N_shift O (lam O - 1 / ((n:ℝ) + 1)) (lam O) (Ioo_subset_Icc_self htI)
    have hpos : 0 < 1 / ((n:ℝ) + 1) := by positivity
    have : 1 / ((n:ℝ) + 1) * (1 - t) ≤ 1 / ((n:ℝ) + 1) := by nlinarith [htI.1]
    rw [hs]
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, volume {t | t ∈ Ioo (0:ℝ) 1 ∧
      0 < Nf S O.G (lam O - 1 / ((n:ℝ) + 1)) t ∧ deriv O.G t ≠ S.m t} ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hB (measure_mono_null hcov (measure_iUnion_null_iff.2 hall))
  have hd : 1 / ((n:ℝ) + 2) < 1 / ((n:ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hpos2 : 0 < 1 / ((n:ℝ) + 2) := by positivity
  have hc2 : lam O - 1 / ((n:ℝ) + 2) < sInf (Lset O) := by unfold lam; linarith
  have hnm := notMem_of_lt_csInf hc2 (Lset_bdd O)
  have hA : volume {t | t ∈ Ioo (0:ℝ) 1 ∧
      Nf S O.G (lam O - 1 / ((n:ℝ) + 2)) t < 0 ∧ deriv O.G t ≠ 0} ≠ 0 :=
    vol_of_not_ae
      (p := fun t => t ∈ Ioo (0:ℝ) 1 → Nf S O.G (lam O - 1 / ((n:ℝ) + 2)) t < 0 →
        deriv O.G t = 0)
      (fun h => hnm h) (fun t ht => by simp only [mem_ofPred_eq, not_imp] at ht; exact ht)
  exact exchange O (by linarith) hn hA

/-- the known facts, derived: an optimum with a multiplier satisfying (SR) -/
noncomputable def toKKT : KKT S where
  G := O.G
  lam := lam O
  Δ := O.Δ
  adm := O.adm
  lam_nn := lam_nn O
  Δ_pos := O.Δ_pos
  budget := O.budget
  SR := by
    filter_upwards [lam_mem O, SR_pos O, ae_ne' 1] with z h1 h2 hz1 hz
    have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1, lt_of_le_of_ne hz.2 hz1⟩
    exact ⟨h1 hzI, h2 hzI⟩

end opt

/-- **The known facts of the document, proved**: for every budget `0 < Δ < E X = ∫_0^1 F⁻¹`
there is an optimum `G*` of (eqP) and a multiplier `λ* ≥ 0` with `∫G* = Δ` and (SR). -/
theorem exists_KKT {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < ∫ z in (0:ℝ)..1, Q S z) :
    ∃ K : KKT S, K.Δ = Δ ∧ ∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S K.G := by
  obtain ⟨G, hG, hGΔ, hopt⟩ := exists_opt hΔ1.le
  have hb := budget_eq hΔ0 hG hGΔ hopt
  let O : Opt S := ⟨G, Δ, hG, hΔ0, hΔ1, hb, fun H hH hI => foc hG hGΔ hopt hH hI⟩
  exact ⟨toKKT O, rfl, hopt⟩

/-- **ins:thm:S, unconditional.**  Standing assumptions (`Setup`, `Std`), `u ∈ C²` with `u'' < 0`,
(eq4) (encoded as `M < w` in `Setup`), and a budget `0 < Δ < E X`.  The optimum `G*` exists, is
unique, has multiplier `λ* > 0`, and has the structure of Theorem S. -/
theorem ins_thm_S_full (R : Std S) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ1 : Δ < ∫ z in (0:ℝ)..1, Q S z) :
    ∃ K : KKT S, K.Δ = Δ ∧
    0 < K.lam ∧
    (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S K.G) ∧
    (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S K.G ≤ Uf S H →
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
  obtain ⟨K, hK, -⟩ := exists_KKT hΔ0 hΔ1
  subst hK
  exact ⟨K, rfl, thm_S K R⟩

/-- **ins:thm:T (i), unconditional.**  Exponential utility, `m > 0` on `(0,a]`, `A_T/m`
nonincreasing on `(0,a]`, `α ≤ α_a = A_T(a)/m(a)`: for every budget `0 < Δ < E X` (every premium)
the optimum exists, is unique, and is a deductible or a threefold contract
(`G*' = m·1_{(s0,z1)}` a.e.). -/
theorem T_i_full (R : Std S) {α : ℝ} (hα : 0 < α) (hu' : ∀ y, S.u' y = α * Real.exp (-α * y))
    (hm : ∀ z ∈ Ioc (0:ℝ) R.a, 0 < S.m z)
    (hmono : AntitoneOn (fun z => (-R.Tpp z / S.Tp z) / S.m z) (Ioc 0 R.a))
    (hαa : α ≤ (-R.Tpp R.a / S.Tp R.a) / S.m R.a)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < ∫ z in (0:ℝ)..1, Q S z) :
    ∃ K : KKT S, K.Δ = Δ ∧
    (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S K.G) ∧
    (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S K.G ≤ Uf S H →
      ∀ z ∈ Icc (0:ℝ) 1, H z = K.G z) ∧
    ∃ s0 z1 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv K.G z = if s0 < z ∧ z < z1 then S.m z else 0 := by
  obtain ⟨K, hK, -⟩ := exists_KKT hΔ0 hΔ1
  subst hK
  exact ⟨K, rfl, fun H hH hI => K_optimal K hH hI, fun H hH hI hU => K_unique K hH hI hU,
    T_i K R hα hu' hm hmono hαa⟩

end InsSF

#print axioms InsSF.exists_opt
#print axioms InsSF.foc
#print axioms InsSF.budget_eq
#print axioms InsSF.exchange
#print axioms InsSF.exists_KKT
#print axioms InsSF.ins_thm_S_full
#print axioms InsSF.T_i_full
