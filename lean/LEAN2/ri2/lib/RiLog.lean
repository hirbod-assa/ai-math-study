/-
RiLog: library module for the ri2 check of ri:T1d (raised to FULL).

`logform_C1`: the log form from two overlapping pairs, under C^1 only (no second derivatives).
Hypotheses: H is C^1 on the open simplex (`CkOnS 1 H`), i, j, k distinct, H has the interior form (iii) for
the pair {i,j} (H = σ Φ0(γ_i/σ) + G0(σ, (γ_w)_{w≠i,j}) on the open simplex), and D_jk H = ψ(γ_j/γ_k) on the
open simplex. Conclusion: there are κ, β1, β2 with D_ij H = κ log(γ_i/γ_j) + β1 and
D_jk H = κ log(γ_j/γ_k) + β2 on the open simplex (one κ for both pairs).

This replaces Lemma riP:int (which the document proves with mollifiers, and the earlier Lean check only
under C^2). Route: Φ0 is differentiable with Φ0'(t) = D_ij H; differentiating the form (iii) along
e_j - e_k gives ψ(γ_j/γ_k) = Γ(σ, outside) + χ(t) with χ(t) = Φ0(t) - tΦ0'(t); on a slice this is the
Pexider-type equation ψ(y) = Γ~(y(x+1)) + χ~(x), whose continuous solutions have ψ = κ log + β and
χ(t) = d0 + κ log(1-t); the linear ODE Φ0 - tΦ0' = d0 + κ log(1-t) then gives Φ0' = κ log(t/(1-t)) + β1.
-/
import RiT1a

open Finset Filter Topology

noncomputable section
namespace RiLog
open LPB2 RiT1a

variable {n : ℕ}

/-- the point with coordinates `a, b, c` at `i, j, k` and `1/n` elsewhere -/
def P3 (i j k : Fin n) (a b c : ℝ) : Fin n → ℝ :=
  fun w => if w = i then a else if w = j then b else if w = k then c else 1 / (n:ℝ)

section P3
variable {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include hij hjk hik

lemma P3_i (a b c : ℝ) : P3 i j k a b c i = a := by simp [P3]
lemma P3_j (a b c : ℝ) : P3 i j k a b c j = b := by simp [P3, Ne.symm hij]
lemma P3_k (a b c : ℝ) : P3 i j k a b c k = c := by simp [P3, Ne.symm hik, Ne.symm hjk]

lemma P3_eq (a b c : ℝ) : P3 i j k a b c = fun w => 1 / (n:ℝ) + ((if w = i then a - 1 / n else 0) +
    (if w = j then b - 1 / n else 0) + (if w = k then c - 1 / n else 0)) := by
  funext w
  simp only [P3]
  by_cases hi : w = i
  · subst hi; simp [hij, hik]
  · by_cases hj : w = j
    · subst hj; simp [hi, hjk]
    · by_cases hk : w = k
      · subst hk; simp [hi, hj]
      · simp [hi, hj, hk]

lemma P3_sum (hn : 0 < n) (a b c : ℝ) : ∑ w, P3 i j k a b c w = a + b + c + 1 - 3 / n := by
  rw [P3_eq hij hjk hik]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma P3_mem (hn : 3 ≤ n) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 3 / n) : P3 i j k a b c ∈ S n := by
  have hn0 : 0 < n := by omega
  refine ⟨fun w => ?_, ?_⟩
  · simp only [P3]
    split_ifs
    · exact ha
    · exact hb
    · exact hc
    · have : (0:ℝ) < n := by exact_mod_cast hn0
      positivity
  · rw [P3_sum hij hjk hik hn0, habc]; ring

lemma P3_outside (a b c a' b' : ℝ) : outside i j (P3 i j k a b c) = outside i j (P3 i j k a' b' c) := by
  funext w
  simp only [outside, P3]
  split_ifs <;> simp_all

end P3

/-- uniqueness of a log-affine representation -/
lemma logaffine_eq {κ1 c1 κ2 c2 : ℝ} (h1 : κ1 * Real.log 1 + c1 = κ2 * Real.log 1 + c2)
    (he : κ1 * Real.log (Real.exp 1) + c1 = κ2 * Real.log (Real.exp 1) + c2) : κ1 = κ2 ∧ c1 = c2 := by
  simp only [Real.log_one, mul_zero, zero_add, Real.log_exp, mul_one] at h1 he
  constructor <;> linarith

/-- a continuous additive function on `ℝ` is linear -/
lemma additive_linear {F : ℝ → ℝ} (hc : Continuous F) (hadd : ∀ a b, F (a + b) = F a + F b) :
    ∀ x, F x = x * F 1 := by
  let f : ℝ →+ ℝ := AddMonoidHom.mk' F hadd
  have hfc : Continuous f := hc
  intro x
  have := map_real_smul f hfc x 1
  simpa [f, smul_eq_mul] using this

/-- **Log form from two overlapping pairs, under `C^1`.** -/
theorem logform_C1 (hn : 3 ≤ n) {H : (Fin n → ℝ) → ℝ} (hreg : CkOnS 1 H) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hPF : PairForm H i j (Set.Ioo 0 1) (S n))
    {ψ : ℝ → ℝ} (hψ : ∀ x ∈ S n, D H j k x = ψ (x j / x k)) :
    ∃ κ β1 β2 : ℝ, ∀ x ∈ S n, D H i j x = κ * Real.log (x i / x j) + β1 ∧
      D H j k x = κ * Real.log (x j / x k) + β2 := by
  classical
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  obtain ⟨Φ0, G0, -, hH0⟩ := hPF
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  set L : ℝ := 3 / n with hL
  have hLpos : 0 < L := by positivity
  /- Step A: `Φ0` is differentiable with derivative `D_ij H`. -/
  have stepA : ∀ x ∈ S n, HasDerivAt Φ0 (D H i j x) (x i / (x i + x j)) := by
    intro x hx
    set σ := x i + x j with hσdef
    have hσ : 0 < σ := add_pos (hx.1 i) (hx.1 j)
    set t := x i / σ with htdef
    have ht01 : t ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨div_pos (hx.1 i) hσ, (div_lt_one hσ).mpr (by linarith [hx.1 j])⟩
    have hline := hasDerivAt_line hU hSU hGd hHG hx (sum_e i j)
    rw [← D_eq_fderiv hU hSU hGd hHG i j hx] at hline
    have hg : HasDerivAt (fun τ : ℝ => τ * σ - x i) σ t := by
      simpa using ((hasDerivAt_id t).mul_const σ).sub_const (x i)
    have hg0 : t * σ - x i = 0 := by rw [htdef]; field_simp; ring
    have h1 : HasDerivAt (fun s => H (x + s • e i j)) (D H i j x) (t * σ - x i) := by
      rw [hg0]; exact hline
    have h2 := h1.comp t hg
    have h3 := (h2.div_const σ).sub_const (G0 σ (outside i j x) / σ)
    have e3 : D H i j x * σ / σ = D H i j x := by field_simp
    rw [e3] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht01.1 ht01.2] with τ hτ
    set y := x + (τ * σ - x i) • e i j with hy
    have hyi : y i = τ * σ := by simp [hy, e_i i j hij]
    have hyj : y j = (1 - τ) * σ := by simp [hy, e_j i j hij, hσdef]; ring
    have hyS : y ∈ S n := by
      refine ⟨fun w => ?_, ?_⟩
      · by_cases hi : w = i
        · subst hi; rw [hyi]; exact mul_pos hτ.1 hσ
        · by_cases hj : w = j
          · subst hj; rw [hyj]; exact mul_pos (by linarith [hτ.2]) hσ
          · simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_o hi hj, mul_zero, add_zero]
            exact hx.1 w
      · simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, sum_e, mul_zero, add_zero]
        exact hx.2
    have hH := hH0 y hyS
    have hs : y i + y j = σ := by rw [hyi, hyj]; ring
    have hr : y i / (y i + y j) = τ := by rw [hs, hyi]; field_simp
    have ho : outside i j y = outside i j x := outside_add_e i j x _
    rw [hr, hs, ho] at hH
    simp only [Function.comp]
    rw [← hy, hH]
    field_simp
    ring
  /- Step B: the derivative of the `G0`-part along `e_j - e_k`. -/
  set Γ : ℝ → (Fin n → ℝ) → ℝ := fun s o =>
    deriv (fun r : ℝ => G0 (s + r) (o - r • (Pi.single k (1:ℝ) : Fin n → ℝ))) 0 with hΓ
  set χ : ℝ → ℝ := fun t => Φ0 t - t * deriv Φ0 t with hχ
  have stepB : ∀ x ∈ S n, ψ (x j / x k) = Γ (x i + x j) (outside i j x) + χ (x i / (x i + x j)) := by
    intro x hx
    set σ := x i + x j with hσdef
    have hσ : 0 < σ := add_pos (hx.1 i) (hx.1 j)
    set t := x i / σ with htdef
    have hA := stepA x hx
    have hderivΦ : deriv Φ0 t = D H i j x := hA.deriv
    -- H along `e_j - e_k`
    have hline := hasDerivAt_line hU hSU hGd hHG hx (sum_e j k)
    rw [← D_eq_fderiv hU hSU hGd hHG j k hx, hψ x hx] at hline
    -- `(σ + r) Φ0(x_i/(σ+r))` along `r`
    have hden : HasDerivAt (fun r : ℝ => σ + r) 1 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_add σ
    have hrat : HasDerivAt (fun r : ℝ => x i / (σ + r)) (-(x i) / σ ^ 2) 0 := by
      have := (hden.inv (by simp; exact hσ.ne')).const_mul (x i)
      convert this using 1
      · funext r; simp [div_eq_mul_inv]
      · simp; ring
    have hrat0 : x i / (σ + 0) = t := by simp [htdef]
    have hA' : HasDerivAt Φ0 (D H i j x) (x i / (σ + 0)) := by rw [hrat0]; exact hA
    have hcomp := hA'.comp (0:ℝ) hrat
    have hprod := hden.mul hcomp
    have hdiff := hline.sub hprod
    have hval : ψ (x j / x k) - (1 * (Φ0 ∘ fun r => x i / (σ + r)) 0 +
        (σ + 0) * (D H i j x * (-(x i) / σ ^ 2))) = ψ (x j / x k) - χ t := by
      simp only [Function.comp, add_zero, hrat0, hχ, hderivΦ]
      rw [htdef]; field_simp; ring
    rw [hval] at hdiff
    -- the `G0`-part equals `H - (σ+r)Φ0(...)` near `0`
    have hev : (fun r : ℝ => G0 (σ + r) (outside i j x - r • (Pi.single k (1:ℝ) : Fin n → ℝ))) =ᶠ[𝓝 0]
        (fun r => H (x + r • e j k) - (σ + r) * (Φ0 ∘ fun r => x i / (σ + r)) r) := by
      filter_upwards [mem_S_line hx (e j k) (sum_e j k)] with r hr
      have hH := hH0 _ hr
      have hri : (x + r • e j k) i = x i := by simp [e_o hij hik]
      have hrj : (x + r • e j k) j = x j + r := by simp [e_i j k hjk]
      have hro : outside i j (x + r • e j k) = outside i j x - r • (Pi.single k (1:ℝ) : Fin n → ℝ) := by
        funext w
        simp only [outside, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases hw : w = i ∨ w = j
        · rw [if_pos hw, if_pos hw]
          rcases hw with rfl | rfl
          · simp [Pi.single_apply, hik]
          · simp [Pi.single_apply, hjk]
        · rw [if_neg hw, if_neg hw]
          push_neg at hw
          by_cases hwk : w = k
          · rw [hwk]; simp [e_j j k hjk]; ring
          · simp [e_o hw.2 hwk, hwk]
      rw [hri, hrj, hro] at hH
      have hs : x i + (x j + r) = σ + r := by rw [hσdef]; ring
      rw [hs] at hH
      simp only [Function.comp]
      linarith
    have hG0d := hdiff.congr_of_eventuallyEq hev
    have := hG0d.deriv
    simp only [hΓ]
    rw [this]; ring
  /- Step C: the slice and the Pexider equation. -/
  set γh : ℝ → ℝ := fun c => Γ (L - c) (outside i j (P3 i j k 0 0 c)) with hγh
  have rel : ∀ x Y : ℝ, 0 < x → 0 < Y → ψ Y = γh (L / (Y * (x + 1) + 1)) + χ (x / (x + 1)) := by
    intro x Y hx hY
    set c := L / (Y * (x + 1) + 1) with hc
    have hd : 0 < Y * (x + 1) + 1 := by positivity
    have hcpos : 0 < c := div_pos hLpos hd
    have hpt : P3 i j k (x * Y * c) (Y * c) c ∈ S n := by
      apply P3_mem hij hjk hik hn (by positivity) (by positivity) hcpos
      rw [← hL, hc]; field_simp
    have h := stepB _ hpt
    rw [P3_i hij hjk hik, P3_j hij hjk hik, P3_k hij hjk hik] at h
    have e1 : Y * c / c = Y := by field_simp
    have e2 : x * Y * c / (x * Y * c + Y * c) = x / (x + 1) := by field_simp
    have e3 : x * Y * c + Y * c = L - c := by rw [hc]; field_simp; ring
    rw [e1, e2, e3, P3_outside hij hjk hik (x * Y * c) (Y * c) c 0 0] at h
    exact h
  have key : ∀ x1 x2 Y : ℝ, 0 < x1 → 0 < x2 → 0 < Y →
      ψ (Y * (x1 + 1) / (x2 + 1)) - ψ Y = χ (x2 / (x2 + 1)) - χ (x1 / (x1 + 1)) := by
    intro x1 x2 Y h1 h2 hY
    have hY' : 0 < Y * (x1 + 1) / (x2 + 1) := by positivity
    rw [rel x2 _ h2 hY', rel x1 Y h1 hY]
    have : Y * (x1 + 1) / (x2 + 1) * (x2 + 1) = Y * (x1 + 1) := by field_simp
    rw [this]; ring
  -- continuity of `ψ` on `(0,∞)`
  have hDc : ContinuousOn (fun x => D H j k x) (S n) := by
    have hfc : ContinuousOn (fun x => fderiv ℝ G x) U := hG.continuousOn_fderiv_of_isOpen hU (by norm_num)
    have : ContinuousOn (fun x => fderiv ℝ G x (e j k)) (S n) :=
      (hfc.mono hSU).clm_apply continuousOn_const
    exact this.congr (fun x hx => D_eq_fderiv hU hSU hGd hHG j k hx)
  set Q : ℝ → Fin n → ℝ := fun y => P3 i j k (L / 3) (2 * L / 3 * (y / (1 + y))) (2 * L / 3 / (1 + y)) with hQ
  have hQS : ∀ y : ℝ, 0 < y → Q y ∈ S n := by
    intro y hy
    apply P3_mem hij hjk hik hn (by positivity) (by positivity) (by positivity)
    rw [← hL]; field_simp; ring
  have hψQ : ∀ y : ℝ, 0 < y → ψ y = D H j k (Q y) := by
    intro y hy
    rw [hψ _ (hQS y hy)]
    simp only [hQ]
    rw [P3_j hij hjk hik, P3_k hij hjk hik]
    congr 1; field_simp
  have hQc : ContinuousOn Q (Set.Ioi 0) := by
    have hc : ∀ w, ContinuousOn (fun y : ℝ => Q y w) (Set.Ioi 0) := by
      intro w
      simp only [hQ, P3]
      split_ifs
      · exact continuousOn_const
      · refine ContinuousOn.mul continuousOn_const (ContinuousOn.div continuousOn_id
          (continuousOn_const.add continuousOn_id) (fun y hy => ?_))
        have : (0:ℝ) < y := hy; linarith
      · refine ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id) (fun y hy => ?_)
        have : (0:ℝ) < y := hy; linarith
      · exact continuousOn_const
    exact continuousOn_pi.mpr hc
  have hψc : ContinuousOn ψ (Set.Ioi 0) :=
    (hDc.comp hQc (fun y hy => hQS y hy)).congr (fun y hy => hψQ y hy)
  -- additivity of `F(X) = ψ(exp X) - ψ 1`
  set F : ℝ → ℝ := fun X => ψ (Real.exp X) - ψ 1 with hF
  have hFc : Continuous F := by
    have : Continuous (fun X => ψ (Real.exp X)) :=
      hψc.comp_continuous Real.continuous_exp (fun X => Real.exp_pos X)
    exact this.sub continuous_const
  have hshift : ∀ X d : ℝ, ψ (Real.exp (X + d)) - ψ (Real.exp X) = ψ (Real.exp d) - ψ 1 := by
    intro X d
    set x2 := Real.exp |d| with hx2
    set x1 := Real.exp d * (x2 + 1) - 1 with hx1
    have hx2p : 0 < x2 := Real.exp_pos _
    have hx1p : 0 < x1 := by
      have h1 : 1 ≤ Real.exp d * x2 := by
        rw [hx2, ← Real.exp_add]; exact Real.one_le_exp (by cases abs_cases d <;> linarith)
      have h2 : 0 < Real.exp d := Real.exp_pos d
      rw [hx1]; nlinarith
    have e : ∀ Y : ℝ, Y * (x1 + 1) / (x2 + 1) = Y * Real.exp d := by
      intro Y; rw [hx1]; field_simp; ring
    have k1 := key x1 x2 (Real.exp X) hx1p hx2p (Real.exp_pos X)
    have k2 := key x1 x2 1 hx1p hx2p one_pos
    rw [e, ← Real.exp_add] at k1
    rw [e, one_mul] at k2
    rw [k1, k2]
  have hadd : ∀ a b, F (a + b) = F a + F b := by
    intro a b
    simp only [hF]
    have := hshift a b
    linarith
  have hlin := additive_linear hFc hadd
  set κ := F 1 with hκ
  have hψlog : ∀ y : ℝ, 0 < y → ψ y = κ * Real.log y + ψ 1 := by
    intro y hy
    have := hlin (Real.log y)
    simp only [hF, Real.exp_log hy] at this
    linarith
  /- χ on `(0,1)` -/
  have hχ1 : ∀ t ∈ Set.Ioo (0:ℝ) 1, χ t = (χ (1/2) + κ * Real.log 2) + κ * Real.log (1 - t) := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    set x1 := t / (1 - t) with hx1
    have hx1p : 0 < x1 := div_pos ht.1 h1t
    have k := key x1 1 1 hx1p one_pos one_pos
    have e1 : x1 / (x1 + 1) = t := by rw [hx1]; field_simp; ring
    have e2 : (1:ℝ) / (1 + 1) = 1/2 := by norm_num
    have e3 : 1 * (x1 + 1) / (1 + 1) = 1 / (2 * (1 - t)) := by rw [hx1]; field_simp; ring
    rw [e1, e2, e3, hψlog _ (by positivity)] at k
    have hl : Real.log (1 / (2 * (1 - t))) = -(Real.log 2 + Real.log (1 - t)) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1t.ne']
    rw [hl] at k
    linarith
  /- Step D: the ODE `Φ0 - tΦ0' = d0 + κ log(1-t)`. -/
  set d0 := χ (1/2) + κ * Real.log 2 with hd0
  -- a point of the open simplex with ratio `t`
  have hpt : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ x ∈ S n, x i / (x i + x j) = t := by
    intro t ht
    refine ⟨P3 i j k (t * (L / 2)) ((1 - t) * (L / 2)) (L / 2), ?_, ?_⟩
    · apply P3_mem hij hjk hik hn (mul_pos ht.1 (by positivity)) (mul_pos (by linarith [ht.2])
        (by positivity)) (by positivity)
      rw [← hL]; ring
    · rw [P3_i hij hjk hik, P3_j hij hjk hik]; field_simp; ring
  have hΦd : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt Φ0 (deriv Φ0 t) t := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := hpt t ht
    have := stepA x hx
    rw [hxt] at this
    rw [this.deriv]; exact this
  set Ψ : ℝ → ℝ := fun t => Φ0 t - κ * (t * Real.log t + (1 - t) * Real.log (1 - t)) - d0 with hΨ
  have hΨd : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt Ψ (deriv Φ0 t - κ * (Real.log t - Real.log (1 - t))) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have ha : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log t + 1) t := by
      have := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.1.ne')
      convert this using 1; field_simp [ht.1.ne']
    have hb : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - t) + 1)) t := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log h1t.ne').comp t h1
      have := h1.mul h2
      convert this using 1; field_simp [h1t.ne']; ring
    have := ((hΦd t ht).sub ((ha.add hb).const_mul κ)).sub_const d0
    convert this using 1; ring
  -- `W = Ψ/t` is constant on `(0,1)`
  have hW : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun t => Ψ t / t) 0 t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have := (hΨd t ht).div (hasDerivAt_id' t) ht.1.ne'
    have hct : Φ0 t - t * deriv Φ0 t = d0 + κ * Real.log (1 - t) := hχ1 t ht
    have hnum : (deriv Φ0 t - κ * (Real.log t - Real.log (1 - t))) * t - Ψ t * 1 = 0 := by
      simp only [hΨ]
      linear_combination (-1 : ℝ) * hct
    rw [hnum, zero_div] at this
    exact this
  have hWc : ∀ t ∈ Set.Ioo (0:ℝ) 1, Ψ t / t = Ψ (1/2) / (1/2) := by
    intro t ht
    have hhalf : (1/2 : ℝ) ∈ Set.Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases lt_trichotomy t (1/2) with hlt | heq | hgt
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun t => Ψ t / t) (fun _ => (0:ℝ)) hlt
        (fun s hs => (hW s ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hhalf.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => hW s ⟨lt_trans ht.1 hs.1, lt_trans hs.2 hhalf.2⟩)
      have hne : (1/2 : ℝ) - t ≠ 0 := by linarith
      have h' := hcd.symm
      rw [div_eq_zero_iff] at h'
      rcases h' with h | h
      · linarith
      · exact absurd h hne
    · rw [heq]
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun t => Ψ t / t) (fun _ => (0:ℝ)) hgt
        (fun s hs => (hW s ⟨lt_of_lt_of_le hhalf.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => hW s ⟨lt_trans hhalf.1 hs.1, lt_trans hs.2 ht.2⟩)
      have hne : t - 1/2 ≠ 0 := by linarith
      have h' := hcd.symm
      rw [div_eq_zero_iff] at h'
      rcases h' with h | h
      · linarith
      · exact absurd h hne
  set β1 := Ψ (1/2) / (1/2) with hβ1
  have hΨlin : ∀ t ∈ Set.Ioo (0:ℝ) 1, Ψ t = β1 * t := by
    intro t ht
    have := hWc t ht
    rw [div_eq_iff ht.1.ne'] at this
    rw [this]
  have hΦ' : ∀ t ∈ Set.Ioo (0:ℝ) 1, deriv Φ0 t = κ * (Real.log t - Real.log (1 - t)) + β1 := by
    intro t ht
    have h1 := hΨd t ht
    have h2 : HasDerivAt Ψ β1 t := by
      have hl : HasDerivAt (fun s : ℝ => β1 * s) β1 t := by simpa using (hasDerivAt_id t).const_mul β1
      refine hl.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hΨlin s hs
    have := h1.unique h2
    linarith
  /- conclusion -/
  refine ⟨κ, β1, ψ 1, fun x hx => ⟨?_, ?_⟩⟩
  · set σ := x i + x j with hσdef
    have hσ : 0 < σ := add_pos (hx.1 i) (hx.1 j)
    have ht01 : x i / σ ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨div_pos (hx.1 i) hσ, (div_lt_one hσ).mpr (by linarith [hx.1 j])⟩
    rw [← (stepA x hx).deriv, hΦ' _ ht01]
    have e1 : 1 - x i / σ = x j / σ := by
      rw [eq_div_iff hσ.ne', sub_mul, div_mul_cancel₀ _ hσ.ne', hσdef]; ring
    rw [e1, Real.log_div (hx.1 i).ne' hσ.ne', Real.log_div (hx.1 j).ne' hσ.ne',
      Real.log_div (hx.1 i).ne' (hx.1 j).ne']
    ring
  · rw [hψ x hx, hψlog _ (div_pos (hx.1 j) (hx.1 k))]

end RiLog
