import amb_thm_dim_iv_tri

/-!
Claim `amb:thm:dim`, part (v), for the SAME triangle as `AmbIV` (q free, r, s pinned, bets = min_C).

Document (item (v)): if exactly one vertex is free and `v(A) = min_C p(A)`, a second element of
`J(C,v)` needs infinitely many linear pieces.

What is proved (`AmbIV.dim_v_triangle`, only propext/Classical.choice/Quot.sound):
if `I` is invariant biseparable (`IB I`), its revealed set is `C` (`Cset I = triC`), its bets are
`I(1_A) = min_C p(A)` for every event `A`, and its gradients take only finitely many values
(`FinGrad I`), then `I = minTri` (`dim_v_triangle`, and the form `dim_v_not_fin`: a second element
`I ≠ minTri` has infinitely many gradient values).

Relation to the document's wording (stated here, not formalised): finitely many linear pieces
(closed pieces covering `ℝ³`, `I` linear on each) give finitely many gradient values at the
differentiable points, so `FinGrad` is the weaker hypothesis and the Lean statement is the stronger
one.  The Lean hypothesis `FinGrad I` is: `∃` a finite set `G` containing `∇I(x)` at every point
where `I` is differentiable.

Proof (all steps in Lean): (1) `I = r·φ` on the cone `N_r` and `I = s·φ` on `N_s`, from the bets at
`1_{2}` and `1_{1}` and the mean-value inequality; (2) finitely many gradients force
`q ∈ Gset I` (q is the unique minimiser of `ptQ·p` on `C`); (3) at a point with gradient `q`,
`x` lies in the interior of `N_q` (`grad_of_r`, `grad_of_s`), Euler's identity gives `I x = q·x`;
(4) then `I φ ≤ q·φ` on all `φ` via the mean-value inequality, so `I = min_C`.
-/

set_option linter.all false
open Finset MeasureTheory Filter Topology
open Matrix
open Amb

namespace AmbIV

/-- `I` has finitely many gradient values: a finite set contains `∇I(x)` wherever `I` is differentiable -/
def FinGrad (I : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ G : Finset (Fin 3 → ℝ), ∀ x, DifferentiableAt ℝ I x → grad I x ∈ G

lemma three_le (a b c : ℝ) : (a ≤ b ∧ a ≤ c) ∨ (b ≤ a ∧ b ≤ c) ∨ (c ≤ a ∧ c ≤ b) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total a c with h2 | h2 <;>
    rcases le_total b c with h3 | h3 <;>
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

lemma minV_of_r {ν : Fin 3 → ℝ} (h1 : rv ⬝ᵥ ν ≤ qv ⬝ᵥ ν) (h2 : rv ⬝ᵥ ν ≤ sv ⬝ᵥ ν) :
    minV ν = rv ⬝ᵥ ν := by
  unfold minV
  rw [min_eq_left h2, min_eq_right h1]

lemma minV_of_s {ν : Fin 3 → ℝ} (h1 : sv ⬝ᵥ ν ≤ qv ⬝ᵥ ν) (h2 : sv ⬝ᵥ ν ≤ rv ⬝ᵥ ν) :
    minV ν = sv ⬝ᵥ ν := by
  unfold minV
  rw [min_eq_right h2, min_eq_right h1]

lemma minV_of_q {ν : Fin 3 → ℝ} (h1 : qv ⬝ᵥ ν ≤ rv ⬝ᵥ ν) (h2 : qv ⬝ᵥ ν ≤ sv ⬝ᵥ ν) :
    minV ν = qv ⬝ᵥ ν := by
  unfold minV
  exact min_eq_left (le_min h1 h2)

lemma supp_triC_neg (ν : Fin 3 → ℝ) : Amb.supp triC (-ν) = -minV ν := by
  have hG : IsGreatest ((fun p => p ⬝ᵥ (-ν)) '' triC) (-minV ν) := by
    obtain ⟨p0, hp0, hp0e⟩ := (minV_isLeast ν).1
    have hp0e' : p0 ⬝ᵥ ν = minV ν := hp0e
    refine ⟨⟨p0, hp0, ?_⟩, ?_⟩
    · show p0 ⬝ᵥ (-ν) = -minV ν
      rw [dotProduct_neg, hp0e']
    · rintro _ ⟨p, hp, rfl⟩
      have hle : minV ν ≤ p ⬝ᵥ ν := (minV_isLeast ν).2 ⟨p, hp, rfl⟩
      show p ⬝ᵥ (-ν) ≤ -minV ν
      rw [dotProduct_neg]
      linarith
  unfold Amb.supp
  exact hG.csSup_eq

/-- the mean-value inequality for `min_C`: `min_C ν ≤ I(φ+ν) - I φ` -/
lemma I_lower {I : (Fin 3 → ℝ) → ℝ} (hI : IB I) (hC : Cset I = triC) (φ ν : Fin 3 → ℝ) :
    minV ν ≤ I (φ + ν) - I φ := by
  have h := hI.mv_lower (φ + ν) φ
  have e : φ - (φ + ν) = -ν := by abel
  rw [hC, e, supp_triC_neg] at h
  linarith

lemma euler {I : (Fin 3 → ℝ) → ℝ} (hI : IB I) {x : Fin 3 → ℝ} (hd : DifferentiableAt ℝ I x) :
    fderiv ℝ I x x = I x := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x
  have h2 : HasDerivAt (fun t : ℝ => I (x + t • x)) (fderiv ℝ I x x) 0 := by
    have e : x + (0 : ℝ) • x = x := by simp
    have hd' : HasFDerivAt I (fderiv ℝ I x) (x + (0 : ℝ) • x) := by
      rw [e]; exact hd.hasFDerivAt
    have := hd'.comp_hasDerivAt (0 : ℝ) h1
    simpa [Function.comp_def] using this
  have h3 : HasDerivAt (fun t : ℝ => (1 + t) * I x) (I x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (I x)
  have h4 : (fun t : ℝ => I (x + t • x)) =ᶠ[𝓝 0] (fun t : ℝ => (1 + t) * I x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht' : |t| < 1 := by simpa [Real.dist_eq] using ht
    have hpos : 0 ≤ 1 + t := by linarith [neg_abs_le t]
    show I (x + t • x) = (1 + t) * I x
    have e : x + t • x = (1 + t) • x := by rw [add_smul, one_smul]
    rw [e, hI.hom (1 + t) hpos x]
  exact h2.unique (h3.congr_of_eventuallyEq h4)

/-- slope identity: if `I(x + tξ) = I x + tκ` for `0 < t < 1`, then `∇I(x)·ξ = κ` -/
lemma slope_eq {I : (Fin 3 → ℝ) → ℝ} {x ξ : Fin 3 → ℝ} (hd : DifferentiableAt ℝ I x) {κ : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → I (x + t • ξ) = I x + t * κ) : grad I x ⬝ᵥ ξ = κ := by
  have d := (line_deriv x ξ hd).tendsto_slope_zero_right
  have d2 : Tendsto (fun t : ℝ => t⁻¹ • ((fun s : ℝ => I (x + s • ξ)) (0 + t) -
      (fun s : ℝ => I (x + s • ξ)) 0)) (𝓝[>] 0) (𝓝 κ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    show κ = t⁻¹ • (I (x + (0 + t) • ξ) - I (x + (0 : ℝ) • ξ))
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, h t ht.1 ht.2]
    field_simp [ht.1.ne']
    ring
  exact tendsto_nhds_unique d d2

/-- `I = r·φ` on `N_r` forces the gradient at a differentiable point of `N_r` to be `r` -/
lemma grad_of_r {I : (Fin 3 → ℝ) → ℝ}
    (hR : ∀ φ, rv ⬝ᵥ φ ≤ qv ⬝ᵥ φ → rv ⬝ᵥ φ ≤ sv ⬝ᵥ φ → I φ = rv ⬝ᵥ φ)
    {x : Fin 3 → ℝ} (hd : DifferentiableAt ℝ I x) (hx1 : rv ⬝ᵥ x ≤ qv ⬝ᵥ x)
    (hx2 : rv ⬝ᵥ x ≤ sv ⬝ᵥ x) : grad I x = rv := by
  have key : ∀ φ : Fin 3 → ℝ, rv ⬝ᵥ φ ≤ qv ⬝ᵥ φ → rv ⬝ᵥ φ ≤ sv ⬝ᵥ φ →
      grad I x ⬝ᵥ (φ - x) = rv ⬝ᵥ (φ - x) := by
    intro φ h1 h2
    apply slope_eq hd
    intro t ht0 ht1
    have m1 : rv ⬝ᵥ (x + t • (φ - x)) ≤ qv ⬝ᵥ (x + t • (φ - x)) := by
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      nlinarith [mul_nonneg ht0.le (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hx1)]
    have m2 : rv ⬝ᵥ (x + t • (φ - x)) ≤ sv ⬝ᵥ (x + t • (φ - x)) := by
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      nlinarith [mul_nonneg ht0.le (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hx2)]
    rw [hR _ m1 m2, hR x hx1 hx2]
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  have h0 := key 0 (by simp) (by simp)
  simp only [zero_sub, dotProduct_neg, neg_inj] at h0
  have m1 := key ![-1, 0, 0] (by norm_num [dot3, rv, qv, sv]) (by norm_num [dot3, rv, qv, sv])
  have m2 := key ![0, -1, 0] (by norm_num [dot3, rv, qv, sv]) (by norm_num [dot3, rv, qv, sv])
  have m3 := key ![0, 0, 1] (by norm_num [dot3, rv, qv, sv]) (by norm_num [dot3, rv, qv, sv])
  rw [dotProduct_sub, dotProduct_sub] at m1 m2 m3
  have g1 : grad I x ⬝ᵥ ![-1, 0, 0] = rv ⬝ᵥ ![-1, 0, 0] := by linarith
  have g2 : grad I x ⬝ᵥ ![0, -1, 0] = rv ⬝ᵥ ![0, -1, 0] := by linarith
  have g3 : grad I x ⬝ᵥ ![0, 0, 1] = rv ⬝ᵥ ![0, 0, 1] := by linarith
  rw [dot3, dot3] at g1 g2 g3
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at *
    norm_num [rv] at g1 ⊢
    linarith
  · simp only [Fin.mk_one, Fin.isValue] at *
    norm_num [rv] at g2 ⊢
    linarith
  · simp only [Fin.isValue] at *
    norm_num [rv] at g3 ⊢
    linarith

/-- `I = s·φ` on `N_s` forces the gradient at a differentiable point of `N_s` to be `s` -/
lemma grad_of_s {I : (Fin 3 → ℝ) → ℝ}
    (hS : ∀ φ, sv ⬝ᵥ φ ≤ qv ⬝ᵥ φ → sv ⬝ᵥ φ ≤ rv ⬝ᵥ φ → I φ = sv ⬝ᵥ φ)
    {x : Fin 3 → ℝ} (hd : DifferentiableAt ℝ I x) (hx1 : sv ⬝ᵥ x ≤ qv ⬝ᵥ x)
    (hx2 : sv ⬝ᵥ x ≤ rv ⬝ᵥ x) : grad I x = sv := by
  have key : ∀ φ : Fin 3 → ℝ, sv ⬝ᵥ φ ≤ qv ⬝ᵥ φ → sv ⬝ᵥ φ ≤ rv ⬝ᵥ φ →
      grad I x ⬝ᵥ (φ - x) = sv ⬝ᵥ (φ - x) := by
    intro φ h1 h2
    apply slope_eq hd
    intro t ht0 ht1
    have m1 : sv ⬝ᵥ (x + t • (φ - x)) ≤ qv ⬝ᵥ (x + t • (φ - x)) := by
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      nlinarith [mul_nonneg ht0.le (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hx1)]
    have m2 : sv ⬝ᵥ (x + t • (φ - x)) ≤ rv ⬝ᵥ (x + t • (φ - x)) := by
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      nlinarith [mul_nonneg ht0.le (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hx2)]
    rw [hS _ m1 m2, hS x hx1 hx2]
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  have h0 := key 0 (by simp) (by simp)
  simp only [zero_sub, dotProduct_neg, neg_inj] at h0
  have m1 := key ![1, 0, 0] (by norm_num [dot3, rv, qv, sv]) (by norm_num [dot3, rv, qv, sv])
  have m2 := key ![0, 1, 0] (by norm_num [dot3, rv, qv, sv]) (by norm_num [dot3, rv, qv, sv])
  have m3 := key ![0, 0, -1] (by norm_num [dot3, rv, qv, sv]) (by norm_num [dot3, rv, qv, sv])
  rw [dotProduct_sub, dotProduct_sub] at m1 m2 m3
  have g1 : grad I x ⬝ᵥ ![1, 0, 0] = sv ⬝ᵥ ![1, 0, 0] := by linarith
  have g2 : grad I x ⬝ᵥ ![0, 1, 0] = sv ⬝ᵥ ![0, 1, 0] := by linarith
  have g3 : grad I x ⬝ᵥ ![0, 0, -1] = sv ⬝ᵥ ![0, 0, -1] := by linarith
  rw [dot3, dot3] at g1 g2 g3
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at *
    norm_num [sv] at g1 ⊢
    linarith
  · simp only [Fin.mk_one, Fin.isValue] at *
    norm_num [sv] at g2 ⊢
    linarith
  · simp only [Fin.isValue] at *
    norm_num [sv] at g3 ⊢
    linarith

/-- `I = r·φ` on the cone `N_r` (pinned vertex `r`, pinned by the event `{2}`) -/
lemma I_eq_r {I : (Fin 3 → ℝ) → ℝ} (hI : IB I) (hC : Cset I = triC)
    (hb : ∀ A : Finset (Fin 3), I (Amb.one A) = minV (Amb.one A)) :
    ∀ φ : Fin 3 → ℝ, rv ⬝ᵥ φ ≤ qv ⬝ᵥ φ → rv ⬝ᵥ φ ≤ sv ⬝ᵥ φ → I φ = rv ⬝ᵥ φ := by
  intro φ h1 h2
  have hpt : Amb.one {2} = ptR := by
    funext i; fin_cases i <;> simp [Amb.one, ptR]
  have hI_pt : I ptR = rv ⬝ᵥ ptR := by
    have := hb {2}
    rw [hpt] at this
    rw [this]
    exact minV_of_r rv_lt_qv_ptR.le rv_lt_sv_ptR.le
  have hQ0 : qv ⬝ᵥ ptR = 7 / 20 := by rw [dot3]; norm_num [ptR, qv]
  have hR0 : rv ⬝ᵥ ptR = 1 / 6 := by rw [dot3]; norm_num [ptR, rv]
  have hS0 : sv ⬝ᵥ ptR = 1 / 2 := by rw [dot3]; norm_num [ptR, sv]
  have hlow : rv ⬝ᵥ φ ≤ I φ := by
    have h := I_lower hI hC 0 φ
    rw [zero_add, hI.zero, sub_zero, minV_of_r h1 h2] at h
    exact h
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + 60 * (|qv ⬝ᵥ φ - rv ⬝ᵥ φ| + |sv ⬝ᵥ φ - rv ⬝ᵥ φ|) :=
    ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hν1 : rv ⬝ᵥ (t • ptR - φ) ≤ qv ⬝ᵥ (t • ptR - φ) := by
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hQ0, hR0]
    linarith [le_abs_self (qv ⬝ᵥ φ - rv ⬝ᵥ φ), abs_nonneg (sv ⬝ᵥ φ - rv ⬝ᵥ φ),
      abs_nonneg (qv ⬝ᵥ φ - rv ⬝ᵥ φ)]
  have hν2 : rv ⬝ᵥ (t • ptR - φ) ≤ sv ⬝ᵥ (t • ptR - φ) := by
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hS0, hR0]
    linarith [le_abs_self (sv ⬝ᵥ φ - rv ⬝ᵥ φ), abs_nonneg (qv ⬝ᵥ φ - rv ⬝ᵥ φ),
      abs_nonneg (sv ⬝ᵥ φ - rv ⬝ᵥ φ)]
  have hm := I_lower hI hC φ (t • ptR - φ)
  have e : φ + (t • ptR - φ) = t • ptR := by abel
  rw [e, hI.hom t ht0 ptR, hI_pt, minV_of_r hν1 hν2] at hm
  have hνφ : rv ⬝ᵥ (t • ptR - φ) = t * (rv ⬝ᵥ ptR) - rv ⬝ᵥ φ := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hνφ, hR0] at hm
  exact le_antisymm (by linarith) hlow

/-- `I = s·φ` on the cone `N_s` (pinned vertex `s`, pinned by the event `{1}`) -/
lemma I_eq_s {I : (Fin 3 → ℝ) → ℝ} (hI : IB I) (hC : Cset I = triC)
    (hb : ∀ A : Finset (Fin 3), I (Amb.one A) = minV (Amb.one A)) :
    ∀ φ : Fin 3 → ℝ, sv ⬝ᵥ φ ≤ qv ⬝ᵥ φ → sv ⬝ᵥ φ ≤ rv ⬝ᵥ φ → I φ = sv ⬝ᵥ φ := by
  intro φ h1 h2
  have hpt : Amb.one {1} = ptS := by
    funext i; fin_cases i <;> simp [Amb.one, ptS]
  have hI_pt : I ptS = sv ⬝ᵥ ptS := by
    have := hb {1}
    rw [hpt] at this
    rw [this]
    exact minV_of_s sv_lt_qv_ptS.le sv_lt_rv_ptS.le
  have hQ1 : qv ⬝ᵥ ptS = 1 / 4 := by rw [dot3]; norm_num [ptS, qv]
  have hR1 : rv ⬝ᵥ ptS = 1 / 3 := by rw [dot3]; norm_num [ptS, rv]
  have hS1 : sv ⬝ᵥ ptS = 1 / 6 := by rw [dot3]; norm_num [ptS, sv]
  have hlow : sv ⬝ᵥ φ ≤ I φ := by
    have h := I_lower hI hC 0 φ
    rw [zero_add, hI.zero, sub_zero, minV_of_s h1 h2] at h
    exact h
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + 12 * (|qv ⬝ᵥ φ - sv ⬝ᵥ φ| + |rv ⬝ᵥ φ - sv ⬝ᵥ φ|) :=
    ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hν1 : sv ⬝ᵥ (t • ptS - φ) ≤ qv ⬝ᵥ (t • ptS - φ) := by
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hS1, hQ1]
    linarith [le_abs_self (qv ⬝ᵥ φ - sv ⬝ᵥ φ), abs_nonneg (rv ⬝ᵥ φ - sv ⬝ᵥ φ),
      abs_nonneg (qv ⬝ᵥ φ - sv ⬝ᵥ φ)]
  have hν2 : sv ⬝ᵥ (t • ptS - φ) ≤ rv ⬝ᵥ (t • ptS - φ) := by
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hS1, hR1]
    linarith [le_abs_self (rv ⬝ᵥ φ - sv ⬝ᵥ φ), abs_nonneg (qv ⬝ᵥ φ - sv ⬝ᵥ φ),
      abs_nonneg (rv ⬝ᵥ φ - sv ⬝ᵥ φ)]
  have hm := I_lower hI hC φ (t • ptS - φ)
  have e : φ + (t • ptS - φ) = t • ptS := by abel
  rw [e, hI.hom t ht0 ptS, hI_pt, minV_of_s hν1 hν2] at hm
  have hνφ : sv ⬝ᵥ (t • ptS - φ) = t * (sv ⬝ᵥ ptS) - sv ⬝ᵥ φ := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hνφ, hS1] at hm
  exact le_antisymm (by linarith) hlow

lemma convex_ge_dot' (φ : Fin 3 → ℝ) (r : ℝ) : Convex ℝ {p : Fin 3 → ℝ | r ≤ φ ⬝ᵥ p} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have e : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- `q` is the unique minimiser of `p ↦ ptQ·p` on `C` -/
lemma uniq_q {p : Fin 3 → ℝ} (hp : p ∈ triC) (h : ptQ ⬝ᵥ p = ptQ ⬝ᵥ qv) : p = qv := by
  have hdec : triC = convexJoin ℝ {qv} (segment ℝ rv sv) := by
    unfold triC
    rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair]
  rw [hdec] at hp
  obtain ⟨a, ha, b, hb, hpb⟩ := mem_convexJoin.mp hp
  rw [Set.mem_singleton_iff] at ha
  subst ha
  obtain ⟨α, β, hα, hβ, hαβ, hp'⟩ := hpb
  obtain ⟨γ, δ, hγ, hδ, hγδ, hb'⟩ := hb
  subst hb'
  subst hp'
  have n1 : ptQ ⬝ᵥ qv = 9 := by rw [dot3]; norm_num [ptQ, qv]
  have n2 : ptQ ⬝ᵥ rv = 10 := by rw [dot3]; norm_num [ptQ, rv]
  have n3 : ptQ ⬝ᵥ sv = 10 := by rw [dot3]; norm_num [ptQ, sv]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, n1, n2, n3] at h
  have hb0 : β * (γ * 10 + δ * 10) = 10 * β := by
    have : γ * 10 + δ * 10 = 10 := by linarith
    rw [this]; ring
  have hβ0 : β = 0 := by linarith
  have hα1 : α = 1 := by linarith
  rw [hα1, hβ0]
  simp

/-- finitely many gradients force `q` to be a gradient (`q` is an extreme point of `C`) -/
lemma q_mem_Gset {I : (Fin 3 → ℝ) → ℝ} (hI : IB I) (hC : Cset I = triC) (hfin : FinGrad I) :
    qv ∈ Gset I := by
  obtain ⟨G, hG⟩ := hfin
  have hSG : Gset I ⊆ (G : Set (Fin 3 → ℝ)) := by
    rintro g ⟨ψ, hψ, rfl⟩
    exact Finset.mem_coe.mpr (hG ψ hψ)
  have hSfin : (Gset I).Finite := G.finite_toSet.subset hSG
  have hTri : triC = convexHull ℝ (Gset I) := by
    have hcl : IsClosed (convexHull ℝ (Gset I)) := (hSfin.isCompact_convexHull ℝ).isClosed
    have h1 : Cset I = closure (convexHull ℝ (Gset I)) := rfl
    rw [h1, hcl.closure_eq] at hC
    exact hC.symm
  have hq : qv ∈ convexHull ℝ (Gset I) := by rw [← hTri]; exact vq_mem
  have hne : (Gset I).Nonempty := by
    rcases Set.eq_empty_or_nonempty (Gset I) with h | h
    · rw [h, convexHull_empty] at hq
      exact absurd hq (by simp)
    · exact h
  obtain ⟨g0, hg0, hmin⟩ := Set.exists_min_image (Gset I) (fun p => ptQ ⬝ᵥ p) hSfin hne
  have hle1 : ptQ ⬝ᵥ g0 ≤ ptQ ⬝ᵥ qv := by
    have hsub : convexHull ℝ (Gset I) ⊆ {p : Fin 3 → ℝ | ptQ ⬝ᵥ g0 ≤ ptQ ⬝ᵥ p} :=
      convexHull_min (fun g hg => hmin g hg) (convex_ge_dot' ptQ _)
    exact hsub hq
  have hg0C : g0 ∈ triC := by
    have : g0 ∈ Cset I := G_sub_C hg0
    rw [hC] at this
    exact this
  have hle2 : ptQ ⬝ᵥ qv ≤ ptQ ⬝ᵥ g0 := by
    have hmem : g0 ⬝ᵥ ptQ ∈ (fun p => p ⬝ᵥ ptQ) '' triC := ⟨g0, hg0C, rfl⟩
    have h1' : minV ptQ ≤ g0 ⬝ᵥ ptQ := (minV_isLeast ptQ).2 hmem
    have h2 : minV ptQ = ptQ ⬝ᵥ qv := by
      rw [minV_of_q qv_lt_rv_ptQ.le qv_lt_sv_ptQ.le, dotProduct_comm]
    have hc : g0 ⬝ᵥ ptQ = ptQ ⬝ᵥ g0 := dotProduct_comm _ _
    rw [h2, hc] at h1'
    exact h1'
  have heq : g0 = qv := uniq_q hg0C (le_antisymm hle1 hle2)
  rw [← heq]
  exact hg0

/-- MAIN (v): a finite gradient set forces `I = min_C` -/
theorem dim_v_triangle {I : (Fin 3 → ℝ) → ℝ} (hI : IB I) (hC : Cset I = triC)
    (hb : ∀ A : Finset (Fin 3), I (Amb.one A) = minV (Amb.one A)) (hfin : FinGrad I) :
    I = minV := by
  have hR := I_eq_r hI hC hb
  have hS := I_eq_s hI hC hb
  obtain ⟨x, hxd, hxg⟩ : ∃ x, DifferentiableAt ℝ I x ∧ grad I x = qv := by
    obtain ⟨ψ, hψ, hg⟩ := q_mem_Gset hI hC hfin
    exact ⟨ψ, hψ, hg.symm⟩
  have hnr : ¬ (rv ⬝ᵥ x ≤ qv ⬝ᵥ x ∧ rv ⬝ᵥ x ≤ sv ⬝ᵥ x) := by
    rintro ⟨h1, h2⟩
    have h := grad_of_r hR hxd h1 h2
    rw [hxg] at h
    have := congrFun h 0
    norm_num [qv, rv] at this
  have hns : ¬ (sv ⬝ᵥ x ≤ qv ⬝ᵥ x ∧ sv ⬝ᵥ x ≤ rv ⬝ᵥ x) := by
    rintro ⟨h1, h2⟩
    have h := grad_of_s hS hxd h1 h2
    rw [hxg] at h
    have := congrFun h 0
    norm_num [qv, sv] at this
  have hqr : qv ⬝ᵥ x < rv ⬝ᵥ x := by
    by_contra hc0
    have hc := not_lt.mp hc0
    have hsr : sv ⬝ᵥ x < rv ⬝ᵥ x := by
      by_contra h'
      exact hnr ⟨hc, not_lt.mp h'⟩
    exact hns ⟨by linarith, hsr.le⟩
  have hqs : qv ⬝ᵥ x < sv ⬝ᵥ x := by
    by_contra hc0
    have hc := not_lt.mp hc0
    have hrs : rv ⬝ᵥ x < sv ⬝ᵥ x := by
      by_contra h'
      exact hns ⟨hc, not_lt.mp h'⟩
    exact hnr ⟨by linarith, hrs.le⟩
  have hE : I x = qv ⬝ᵥ x := by
    have h := euler hI hxd
    rw [fderiv_eq_dot, hxg] at h
    exact h.symm
  have hkey : ∀ φ : Fin 3 → ℝ, qv ⬝ᵥ φ ≤ rv ⬝ᵥ φ → qv ⬝ᵥ φ ≤ sv ⬝ᵥ φ → I φ = qv ⬝ᵥ φ := by
    intro φ h1 h2
    have hlow : qv ⬝ᵥ φ ≤ I φ := by
      have h := I_lower hI hC 0 φ
      rw [zero_add, hI.zero, sub_zero, minV_of_q h1 h2] at h
      exact h
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min ((rv - qv) ⬝ᵥ x) ((sv - qv) ⬝ᵥ x) := ⟨_, rfl⟩
    have hkr : 0 < (rv - qv) ⬝ᵥ x := by rw [sub_dotProduct]; linarith
    have hks : 0 < (sv - qv) ⬝ᵥ x := by rw [sub_dotProduct]; linarith
    have hm0 : 0 < m := by rw [hm]; exact lt_min hkr hks
    have hmr : m ≤ (rv - qv) ⬝ᵥ x := by rw [hm]; exact min_le_left _ _
    have hms : m ≤ (sv - qv) ⬝ᵥ x := by rw [hm]; exact min_le_right _ _
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (|(rv - qv) ⬝ᵥ φ| + |(sv - qv) ⬝ᵥ φ| + 1) / m := ⟨_, rfl⟩
    have htm : t * m = |(rv - qv) ⬝ᵥ φ| + |(sv - qv) ⬝ᵥ φ| + 1 := by
      rw [ht]; field_simp
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have eR : (rv - qv) ⬝ᵥ φ = rv ⬝ᵥ φ - qv ⬝ᵥ φ := sub_dotProduct _ _ _
    have eS : (sv - qv) ⬝ᵥ φ = sv ⬝ᵥ φ - qv ⬝ᵥ φ := sub_dotProduct _ _ _
    have eRx : (rv - qv) ⬝ᵥ x = rv ⬝ᵥ x - qv ⬝ᵥ x := sub_dotProduct _ _ _
    have eSx : (sv - qv) ⬝ᵥ x = sv ⬝ᵥ x - qv ⬝ᵥ x := sub_dotProduct _ _ _
    have hA : t * m ≤ t * ((rv - qv) ⬝ᵥ x) := mul_le_mul_of_nonneg_left hmr ht0
    have hB : t * m ≤ t * ((sv - qv) ⬝ᵥ x) := mul_le_mul_of_nonneg_left hms ht0
    rw [eRx, mul_sub] at hA
    rw [eSx, mul_sub] at hB
    have hDr : rv ⬝ᵥ φ - qv ⬝ᵥ φ ≤ |(rv - qv) ⬝ᵥ φ| := by rw [eR]; exact le_abs_self _
    have hDs : sv ⬝ᵥ φ - qv ⬝ᵥ φ ≤ |(sv - qv) ⬝ᵥ φ| := by rw [eS]; exact le_abs_self _
    have hν1 : qv ⬝ᵥ (t • x - φ) ≤ rv ⬝ᵥ (t • x - φ) := by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linarith [abs_nonneg ((sv - qv) ⬝ᵥ φ)]
    have hν2 : qv ⬝ᵥ (t • x - φ) ≤ sv ⬝ᵥ (t • x - φ) := by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linarith [abs_nonneg ((rv - qv) ⬝ᵥ φ)]
    have hm' := I_lower hI hC φ (t • x - φ)
    have e : φ + (t • x - φ) = t • x := by abel
    rw [e, hI.hom t ht0 x, hE, minV_of_q hν1 hν2] at hm'
    have hνq : qv ⬝ᵥ (t • x - φ) = t * (qv ⬝ᵥ x) - qv ⬝ᵥ φ := by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hνq] at hm'
    exact le_antisymm (by linarith) hlow
  funext φ
  rcases three_le (qv ⬝ᵥ φ) (rv ⬝ᵥ φ) (sv ⬝ᵥ φ) with h | h | h
  · show I φ = minV φ
    rw [hkey φ h.1 h.2, minV_of_q h.1 h.2]
  · show I φ = minV φ
    rw [hR φ h.1 h.2, minV_of_r h.1 h.2]
  · show I φ = minV φ
    rw [hS φ h.1 h.2, minV_of_s h.1 h.2]

/-- the form stated for a second element: `I ≠ min_C` forces infinitely many gradient values -/
theorem dim_v_not_fin {I : (Fin 3 → ℝ) → ℝ} (hI : IB I) (hC : Cset I = triC)
    (hb : ∀ A : Finset (Fin 3), I (Amb.one A) = minV (Amb.one A)) (hne : I ≠ minTri) :
    ¬ FinGrad I := by
  intro hfin
  apply hne
  rw [minTri_eq]
  exact dim_v_triangle hI hC hb hfin

end AmbIV

#print axioms AmbIV.dim_v_triangle
#print axioms AmbIV.dim_v_not_fin
#print axioms AmbIV.grad_of_r
#print axioms AmbIV.grad_of_s
#print axioms AmbIV.I_eq_r
#print axioms AmbIV.q_mem_Gset
#print axioms AmbIV.euler
#print axioms AmbIV.slope_eq
