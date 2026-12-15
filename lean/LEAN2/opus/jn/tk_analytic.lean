/-
eq:rdu:tk, full analytic shape of w_g(p) = p^g/(p^g+(1-p)^g)^(1/g), g = 71/100 (haiku/tk worker, 11 Dec 2026).
Imports EqBase, EqTK (wTK, wTK_strictMono, rational enclosures, n7_fails). Bracket signs G_PL, G_PU, psi_BL,
psi_BU are copied verbatim from eq_rdu_tk_brackets.lean (Part 2).

Key new facts (all Lean-checked, no box covering):
* w' = w G1, w'' = WD2 = w A^2 Gpoly(p, r) / (p^2 q^2 S^2), r = ((1-p)/p)^g (hasDerivAt_w, hasDerivAt_w1);
  so sign w'' = sign Gpoly(p, r(p)) (the K1 identity, now proved).
* Psi(p) = Gpoly(p, r(p)) / (1-p)^2 satisfies p (1-p)^3 Psi' = r (c2(p) r + c1(p)) / 500000 with c1, c2 > 0 for
  every p (negative discriminants), so Psi is strictly increasing on (0,1): exactly one sign change of w''.
* psi = 1 - w - (1-p) w' (K1's closed form, identity proved), psi' = -(1-p) w'', psi(1-) = 0.
* Envelope wbTK = w on [0,beta], tangent line on [beta,1]; IsConcEnv, unique; beta = gamma = inf betaSet.
Summary: part_i, part_ii, part_iii_iv.  (iv) is stated for n >= 1 (in Lean 1/0 = 0).
-/
import EqBase
import EqTK
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Set EqBase EqTK Filter Topology

namespace EqRduTkAnalytic

/-! ## Part 1. First and second derivative of `w_g`, and the sign function `Ψ` -/

noncomputable def S (p : ℝ) : ℝ := p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ)

/-- `G1 = (log w)'` on `(0,1)` -/
noncomputable def G1 (p : ℝ) : ℝ :=
  71/100 * p⁻¹ - (p ^ ((71/100 : ℝ) - 1) - (1 - p) ^ ((71/100 : ℝ) - 1)) / S p

/-- `w' = w * (log w)'` on `(0,1)` -/
noncomputable def w1 (p : ℝ) : ℝ := wTK p * G1 p

/-- polynomial whose sign is the sign of `w''` (same as K1's `Gpoly`) -/
noncomputable def Gpoly (p r : ℝ) : ℝ :=
  2 * p^2 * r^2 + 29/100 * p^2 * r + 71/50 * p * (1-p) * r^2 - 2 * p * (1-p) * r
    - 2059/10000 * (1-p)^2 * r^2 - 7709/5000 * (1-p)^2 * r + 3741/10000 * (1-p)^2

noncomputable def rTK (p : ℝ) : ℝ := ((1 - p) / p) ^ (71/100 : ℝ)

/-- `w''` on `(0,1)` -/
noncomputable def WD2 (p : ℝ) : ℝ :=
  wTK p * ((p ^ (71/100 : ℝ)) ^ 2 * Gpoly p (rTK p) / (p ^ 2 * (1 - p) ^ 2 * S p ^ 2))

/-- the auxiliary function: `Ψ(p) = Gpoly(p, r(p)) / (1-p)^2`, same sign as `w''` -/
noncomputable def Psi (p : ℝ) : ℝ := Gpoly p (rTK p) / (1 - p) ^ 2

lemma hasDerivAt_one_sub_rpow (c : ℝ) {p : ℝ} (hq : 1 - p ≠ 0) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ c) (-(c * (1 - p) ^ (c - 1))) p := by
  have := ((hasDerivAt_id p).const_sub 1).rpow_const (p := c) (Or.inl hq)
  convert this using 1
  all_goals first | rfl | (show _ = -1 * c * (1 - p) ^ (c - 1); ring)

lemma hasDerivAt_S {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt S (71/100 * p ^ ((71/100 : ℝ) - 1) - 71/100 * (1 - p) ^ ((71/100 : ℝ) - 1)) p := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ (71/100 : ℝ)) (71/100 * p ^ ((71/100 : ℝ) - 1)) p :=
    Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
  have h3 := hasDerivAt_one_sub_rpow (71/100 : ℝ) (p := p) (by linarith)
  show HasDerivAt (fun x : ℝ => x ^ (71/100 : ℝ) + (1 - x) ^ (71/100 : ℝ)) _ p
  convert h2.add h3 using 1

lemma S_pos' {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < S p := S_pos hp0 hp1

lemma hasDerivAt_w {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : HasDerivAt wTK (w1 p) p := by
  have hG : HasDerivAt G (G1 p) p :=
    (G_hasDeriv hp0 hp1).congr_deriv (by unfold G1 S; ring)
  have h := hG.exp
  have hev : wTK =ᶠ[𝓝 p] fun x => Real.exp (G x) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    exact wTK_eq_exp hx.1 hx.2
  unfold w1
  rw [wTK_eq_exp hp0 hp1]
  exact h.congr_of_eventuallyEq hev

lemma hasDerivAt_G1 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt G1 (71/100 * (-(p ^ 2)⁻¹) -
      ((((71/100 : ℝ) - 1) * p ^ ((71/100 : ℝ) - 1 - 1) - (-(((71/100 : ℝ) - 1) * (1 - p) ^ ((71/100 : ℝ) - 1 - 1))))
        * S p - (p ^ ((71/100 : ℝ) - 1) - (1 - p) ^ ((71/100 : ℝ) - 1)) *
        (71/100 * p ^ ((71/100 : ℝ) - 1) - 71/100 * (1 - p) ^ ((71/100 : ℝ) - 1))) / S p ^ 2) p := by
  have hinv := (hasDerivAt_inv hp0.ne').const_mul (71/100 : ℝ)
  have ha : HasDerivAt (fun x : ℝ => x ^ ((71/100 : ℝ) - 1)) (((71/100 : ℝ) - 1) * p ^ ((71/100 : ℝ) - 1 - 1)) p :=
    Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
  have hb := hasDerivAt_one_sub_rpow ((71/100 : ℝ) - 1) (p := p) (by linarith)
  have hq := (ha.sub hb).div (hasDerivAt_S hp0 hp1) (S_pos' hp0 hp1).ne'
  exact hinv.sub hq

lemma hasDerivAt_w1 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : HasDerivAt w1 (WD2 p) p := by
  have h := (hasDerivAt_w hp0 hp1).mul (hasDerivAt_G1 hp0 hp1)
  have hq : 0 < 1 - p := by linarith
  have hS := S_pos' hp0 hp1
  apply h.congr_deriv
  unfold WD2 w1 G1 Gpoly rTK
  unfold S at hS ⊢
  rw [Real.rpow_sub_one hp0.ne' ((71/100 : ℝ) - 1), Real.rpow_sub_one hq.ne' ((71/100 : ℝ) - 1),
    Real.rpow_sub_one hp0.ne' (71/100 : ℝ), Real.rpow_sub_one hq.ne' (71/100 : ℝ),
    Real.div_rpow hq.le hp0.le]
  have hA : 0 < p ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hB : 0 < (1 - p) ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hq _
  generalize p ^ (71/100 : ℝ) = A at hA hS ⊢
  generalize (1 - p) ^ (71/100 : ℝ) = B at hB hS ⊢
  generalize wTK p = w
  have hq' : (1 - p) ≠ 0 := hq.ne'
  field_simp
  ring

lemma hasDerivAt_rTK {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt rTK (-(71/100) * rTK p / (p * (1 - p))) p := by
  have hq : 0 < 1 - p := by linarith
  have hf := ((hasDerivAt_id p).const_sub 1).div (hasDerivAt_id p) hp0.ne'
  have hfp : (1 - id p) / id p ≠ 0 := by simp only [id]; positivity
  have h := hf.rpow_const (p := (71/100 : ℝ)) (Or.inl hfp)
  apply h.congr_deriv
  simp only [Pi.div_apply, id]
  unfold rTK
  rw [Real.rpow_sub_one (by positivity : (1 - p) / p ≠ 0)]
  have hR : 0 < ((1 - p) / p) ^ (71/100 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  generalize ((1 - p) / p) ^ (71/100 : ℝ) = R at hR ⊢
  field_simp
  ring

/-- the key positivity: `p (1-p)^3 Ψ' = r (c₂(p) r + c₁(p)) / 500000 > 0` -/
noncomputable def PP (p r : ℝ) : ℝ :=
  r * ((1024389 * p ^ 2 - 590578 * p + 146189) * r + (1024389 * p ^ 2 - 1384678 * p + 547339)) / 500000

lemma PP_pos (p r : ℝ) (hr : 0 < r) : 0 < PP p r := by
  unfold PP
  have h2 : 0 < 1024389 * p ^ 2 - 590578 * p + 146189 := by nlinarith [sq_nonneg (p - 3/10)]
  have h1 : 0 < 1024389 * p ^ 2 - 1384678 * p + 547339 := by nlinarith [sq_nonneg (p - 27/40)]
  positivity

lemma hasDerivAt_Psi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt Psi (PP p (rTK p) / (p * (1 - p) ^ 3)) p := by
  have hq : 0 < 1 - p := by linarith
  have hx : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id' p
  have hy := hasDerivAt_rTK hp0 hp1
  have hz : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_id' p).const_sub 1
  have T1 := ((hx.pow 2).const_mul 2).mul (hy.pow 2)
  have T2 := ((hx.pow 2).const_mul (29/100)).mul hy
  have T3 := ((hx.const_mul (71/50)).mul hz).mul (hy.pow 2)
  have T4 := ((hx.const_mul 2).mul hz).mul hy
  have T5 := ((hz.pow 2).const_mul (2059/10000)).mul (hy.pow 2)
  have T6 := ((hz.pow 2).const_mul (7709/5000)).mul hy
  have T7 := (hz.pow 2).const_mul (3741/10000)
  have h := ((((((T1.add T2).add T3).sub T4).sub T5).sub T6).add T7).div (hz.pow 2) (by show (1 - p) ^ 2 ≠ 0; positivity)
  apply h.congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  unfold PP
  have hR : 0 < rTK p := Real.rpow_pos_of_pos (by positivity) _
  generalize rTK p = R at hR ⊢
  have hq' : (1 - p) ≠ 0 := hq.ne'
  field_simp
  ring

lemma Psi_strictMono : StrictMonoOn Psi (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro x hx; exact (hasDerivAt_Psi hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_Psi hx.1 hx.2).deriv]
    have hR : 0 < rTK x := Real.rpow_pos_of_pos (div_pos (by linarith [hx.2]) hx.1) _
    have := PP_pos x (rTK x) hR
    have hq : 0 < 1 - x := by linarith [hx.2]
    exact div_pos this (mul_pos hx.1 (pow_pos hq 3))

/-! ## Part 2. Bracket signs (verbatim from K1's A_brackets / eq_rdu_tk_brackets.lean; `Gpoly`, `rTK`, `wTK`,
`A_bounds`, `wTK_upper`, `wTK_lower` are the same definitions/statements, now taken from EqTK and Part 1) -/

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

theorem brackets_order : (1:ℝ)/8 < 133382330/10^9 ∧ (133382331:ℝ)/10^9 < 1/7 ∧ (133382331:ℝ)/10^9 < 452165545/10^9 := by
  norm_num


/-! ## Part 3. The inflection point `p_i`: unique sign change of `w''`, strict concavity / convexity -/

lemma Gpoly_eq_Psi {x : ℝ} (hx1 : x < 1) : Gpoly x (rTK x) = Psi x * (1 - x) ^ 2 := by
  have hq : (1 - x) ≠ 0 := by linarith
  unfold Psi; field_simp

lemma PL_lt_PU : (90433109/200000000 : ℝ) < 226082773/500000000 := by norm_num

lemma Psi_PL : Psi (90433109/200000000) < 0 := by
  unfold Psi; exact div_neg_of_neg_of_pos G_PL (by norm_num)

lemma Psi_PU : 0 < Psi (226082773/500000000) := by
  unfold Psi; exact div_pos G_PU (by norm_num)

lemma Psi_contOn {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ContinuousOn Psi (Icc a b) := fun x hx =>
  (hasDerivAt_Psi (ha.trans_le hx.1) (hx.2.trans_lt hb)).continuousAt.continuousWithinAt

lemma exists_pI : ∃ x ∈ Ioo (90433109/200000000 : ℝ) (226082773/500000000), Psi x = 0 := by
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo PL_lt_PU.le (Psi_contOn (by norm_num) (by norm_num))
    (show (0:ℝ) ∈ Ioo (Psi (90433109/200000000)) (Psi (226082773/500000000)) from ⟨Psi_PL, Psi_PU⟩)
  exact ⟨x, hx, hx0⟩

/-- the inflection point `p_i` -/
noncomputable def pI : ℝ := Classical.choose exists_pI

lemma pI_mem : pI ∈ Ioo (90433109/200000000 : ℝ) (226082773/500000000) := (Classical.choose_spec exists_pI).1
lemma Psi_pI : Psi pI = 0 := (Classical.choose_spec exists_pI).2
lemma pI_pos : 0 < pI := lt_trans (by norm_num) pI_mem.1
lemma pI_lt_one : pI < 1 := lt_trans pI_mem.2 (by norm_num)

lemma Psi_neg {x : ℝ} (hx0 : 0 < x) (hx : x < pI) : Psi x < 0 := by
  rw [← Psi_pI]; exact Psi_strictMono ⟨hx0, hx.trans pI_lt_one⟩ ⟨pI_pos, pI_lt_one⟩ hx

lemma Psi_pos {x : ℝ} (hx : pI < x) (hx1 : x < 1) : 0 < Psi x := by
  rw [← Psi_pI]; exact Psi_strictMono ⟨pI_pos, pI_lt_one⟩ ⟨pI_pos.trans hx, hx1⟩ hx

lemma Psi_zero_unique {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (h : Psi x = 0) : x = pI :=
  Psi_strictMono.injOn ⟨hx0, hx1⟩ ⟨pI_pos, pI_lt_one⟩ (h.trans Psi_pI.symm)

lemma den_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < x ^ 2 * (1 - x) ^ 2 * S x ^ 2 := by
  have hq : 0 < 1 - x := by linarith
  have := S_pos' hx0 hx1
  positivity

lemma WD2_neg {x : ℝ} (hx0 : 0 < x) (hx : x < pI) : WD2 x < 0 := by
  have hx1 : x < 1 := hx.trans pI_lt_one
  have hq : 0 < 1 - x := by linarith
  have hG : Gpoly x (rTK x) < 0 := by
    rw [Gpoly_eq_Psi hx1]; exact mul_neg_of_neg_of_pos (Psi_neg hx0 hx) (by positivity)
  have hA : 0 < x ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hx0 _
  unfold WD2
  exact mul_neg_of_pos_of_neg (wTK_pos hx0 hx1)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hG) (den_pos hx0 hx1))

lemma WD2_pos {x : ℝ} (hx : pI < x) (hx1 : x < 1) : 0 < WD2 x := by
  have hx0 : 0 < x := pI_pos.trans hx
  have hq : 0 < 1 - x := by linarith
  have hG : 0 < Gpoly x (rTK x) := by
    rw [Gpoly_eq_Psi hx1]; exact mul_pos (Psi_pos hx hx1) (by positivity)
  have hA : 0 < x ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hx0 _
  unfold WD2
  exact mul_pos (wTK_pos hx0 hx1) (div_pos (mul_pos (by positivity) hG) (den_pos hx0 hx1))

lemma wTK_contOn : ContinuousOn wTK (Icc 0 1) := by
  have hS : ∀ x ∈ Icc (0:ℝ) 1, 0 < x ^ (71/100 : ℝ) + (1 - x) ^ (71/100 : ℝ) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, Real.zero_rpow (by norm_num), sub_zero, Real.one_rpow]; norm_num
    · have := Real.rpow_pos_of_pos h (71/100 : ℝ)
      have := Real.rpow_nonneg (sub_nonneg.2 hx.2) (71/100 : ℝ)
      linarith
  have c1 : ContinuousOn (fun x : ℝ => x ^ (71/100 : ℝ)) (Icc 0 1) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num))
  have c2 : ContinuousOn (fun x : ℝ => (1 - x) ^ (71/100 : ℝ)) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr (by norm_num))
  have c3 : ContinuousOn (fun x : ℝ => (x ^ (71/100 : ℝ) + (1 - x) ^ (71/100 : ℝ)) ^ (100/71 : ℝ)) (Icc 0 1) :=
    (c1.add c2).rpow_const (fun _ _ => Or.inr (by norm_num))
  exact c1.div c3 (fun x hx => (Real.rpow_pos_of_pos (hS x hx) _).ne')

lemma w1_strictAnti : StrictAntiOn w1 (Ioo 0 pI) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 pI)
  · intro x hx; exact (hasDerivAt_w1 hx.1 (hx.2.trans pI_lt_one)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_w1 hx.1 (hx.2.trans pI_lt_one)).deriv]
    exact WD2_neg hx.1 hx.2

lemma w1_strictMono : StrictMonoOn w1 (Ioo pI 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo pI 1)
  · intro x hx; exact (hasDerivAt_w1 (pI_pos.trans hx.1) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_w1 (pI_pos.trans hx.1) hx.2).deriv]
    exact WD2_pos hx.1 hx.2

theorem strictConcave_left : StrictConcaveOn ℝ (Icc 0 pI) wTK := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 pI)
    (wTK_contOn.mono (Icc_subset_Icc le_rfl pI_lt_one.le))
  rw [interior_Icc]
  intro a ha b hb hab
  rw [(hasDerivAt_w ha.1 (ha.2.trans pI_lt_one)).deriv, (hasDerivAt_w hb.1 (hb.2.trans pI_lt_one)).deriv]
  exact w1_strictAnti ha hb hab

theorem strictConvex_right : StrictConvexOn ℝ (Icc pI 1) wTK := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc pI 1)
    (wTK_contOn.mono (Icc_subset_Icc pI_pos.le le_rfl))
  rw [interior_Icc]
  intro a ha b hb hab
  rw [(hasDerivAt_w (pI_pos.trans ha.1) ha.2).deriv, (hasDerivAt_w (pI_pos.trans hb.1) hb.2).deriv]
  exact w1_strictMono ha hb hab

/-- uniqueness of the inflection point: any `p0` splitting `[0,1]` into a concave and a convex part is `p_i` -/
theorem inflection_unique (p0 : ℝ) (hp0 : p0 ∈ Icc (0:ℝ) 1) (hcav : ConcaveOn ℝ (Icc 0 p0) wTK)
    (hvex : ConvexOn ℝ (Icc p0 1) wTK) : p0 = pI := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := strictConcave_left.2 (show p0 ∈ Icc 0 pI from ⟨hp0.1, h.le⟩)
      (show pI ∈ Icc 0 pI from ⟨pI_pos.le, le_rfl⟩) h.ne
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    have h2 := hvex.2 (show p0 ∈ Icc p0 1 from ⟨le_rfl, hp0.2⟩)
      (show pI ∈ Icc p0 1 from ⟨h.le, pI_lt_one.le⟩)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h1 h2
    linarith
  · have h1 := strictConvex_right.2 (show pI ∈ Icc pI 1 from ⟨le_rfl, pI_lt_one.le⟩)
      (show p0 ∈ Icc pI 1 from ⟨h.le, hp0.2⟩) h.ne
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    have h2 := hcav.2 (show pI ∈ Icc 0 p0 from ⟨pI_pos.le, h.le⟩)
      (show p0 ∈ Icc 0 p0 from ⟨hp0.1, le_rfl⟩)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h1 h2
    linarith


/-! ## Part 4. `ψ = 1 - w - (1-p) w'`, the tangency point `β`, and the concave envelope -/

/-- `ψ(p) = 1 - w(p) - (1-p) w'(p)` -/
noncomputable def psiD (p : ℝ) : ℝ := 1 - wTK p - (1 - p) * w1 p

lemma deriv_wTK {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : deriv wTK p = w1 p := (hasDerivAt_w hp0 hp1).deriv

lemma hasDerivAt_psiD {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : HasDerivAt psiD (-(1 - p) * WD2 p) p := by
  have h := ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_w hp0 hp1)).sub
    (((hasDerivAt_id' p).const_sub 1).mul (hasDerivAt_w1 hp0 hp1))
  apply h.congr_deriv
  ring

/-- K1's closed form `psi = 1 - w K(p, r(p))` is `1 - w - (1-p) w'` (the identity left unchecked in K1) -/
lemma psi_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : psi p = psiD p := by
  have hq : 0 < 1 - p := by linarith
  have hS := S_pos' hp0 hp1
  unfold psi Kf psiD w1 G1 rTK
  unfold S at hS ⊢
  rw [Real.rpow_sub_one hp0.ne', Real.rpow_sub_one hq.ne', Real.div_rpow hq.le hp0.le]
  have hA : 0 < p ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hB : 0 < (1 - p) ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hq _
  generalize p ^ (71/100 : ℝ) = A at hA hS ⊢
  generalize (1 - p) ^ (71/100 : ℝ) = B at hB hS ⊢
  generalize wTK p = w
  have hq' : (1 - p) ≠ 0 := hq.ne'
  field_simp
  ring

/-- an expression for `ψ` that is continuous up to `p = 1` -/
noncomputable def psiE (p : ℝ) : ℝ :=
  1 - wTK p - wTK p * (71/100 * (1 - p) / p - (p ^ ((71/100 : ℝ) - 1) * (1 - p) - (1 - p) ^ (71/100 : ℝ)) / S p)

lemma psiE_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : psiE p = psiD p := by
  have hq : 0 < 1 - p := by linarith
  have hS := S_pos' hp0 hp1
  unfold psiE psiD w1 G1
  rw [Real.rpow_sub_one hq.ne' (71/100 : ℝ)]
  have hq' : (1 - p) ≠ 0 := hq.ne'
  field_simp

lemma psiE_one : psiE 1 = 0 := by
  unfold psiE S
  rw [wTK_one, sub_self, Real.zero_rpow (by norm_num), Real.one_rpow, Real.one_rpow]
  norm_num

lemma S_pos_Icc {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < S x := by
  unfold S
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h, Real.zero_rpow (by norm_num), sub_zero, Real.one_rpow]; norm_num
  · have := Real.rpow_pos_of_pos h (71/100 : ℝ)
    have := Real.rpow_nonneg (sub_nonneg.2 hx.2) (71/100 : ℝ)
    linarith

lemma psiE_contOn {a : ℝ} (ha : 0 < a) : ContinuousOn psiE (Icc a 1) := by
  have hw : ContinuousOn wTK (Icc a 1) := wTK_contOn.mono (Icc_subset_Icc ha.le le_rfl)
  have hne : ∀ x ∈ Icc a 1, x ≠ 0 := fun x hx => (ha.trans_le hx.1).ne'
  have cS : ContinuousOn S (Icc a 1) :=
    (continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num))).add
      ((continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr (by norm_num)))
  have cA : ContinuousOn (fun x : ℝ => x ^ ((71/100 : ℝ) - 1)) (Icc a 1) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (hne x hx))
  have cB : ContinuousOn (fun x : ℝ => (1 - x) ^ (71/100 : ℝ)) (Icc a 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr (by norm_num))
  have cq : ContinuousOn (fun x : ℝ => 1 - x) (Icc a 1) := continuousOn_const.sub continuousOn_id
  have c1 : ContinuousOn (fun x : ℝ => 71/100 * (1 - x) / x) (Icc a 1) :=
    (continuousOn_const.mul cq).div continuousOn_id hne
  have c2 : ContinuousOn (fun x : ℝ => (x ^ ((71/100 : ℝ) - 1) * (1 - x) - (1 - x) ^ (71/100 : ℝ)) / S x) (Icc a 1) :=
    ((cA.mul cq).sub cB).div cS (fun x hx => (S_pos_Icc ⟨ha.le.trans hx.1, hx.2⟩).ne')
  exact (continuousOn_const.sub hw).sub (hw.mul (c1.sub c2))

lemma psiD_pos_right {x : ℝ} (hx : pI ≤ x) (hx1 : x < 1) : 0 < psiD x := by
  have hanti : StrictAntiOn psiE (Icc pI 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc pI 1) (psiE_contOn pI_pos)
    intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := pI_pos.trans hy.1
    have hev : psiE =ᶠ[𝓝 y] psiD := by
      filter_upwards [Ioo_mem_nhds hy0 hy.2] with z hz
      exact psiE_eq hz.1 hz.2
    rw [hev.deriv_eq, (hasDerivAt_psiD hy0 hy.2).deriv]
    have h1 := WD2_pos hy.1 hy.2
    have h2 : 0 < 1 - y := by linarith [hy.2]
    nlinarith
  have := hanti ⟨hx, hx1.le⟩ ⟨pI_lt_one.le, le_rfl⟩ hx1
  rwa [psiE_one, psiE_eq (pI_pos.trans_le hx) hx1] at this

lemma psiD_strictMono_left : StrictMonoOn psiD (Ioc 0 pI) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 pI)
  · intro x hx
    exact (hasDerivAt_psiD hx.1 (hx.2.trans_lt pI_lt_one)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_psiD hx.1 (hx.2.trans pI_lt_one)).deriv]
    have h1 := WD2_neg hx.1 hx.2
    have h2 : 0 < 1 - x := by linarith [hx.2, pI_lt_one]
    nlinarith

lemma psiD_BL : psiD (13338233/100000000) < 0 := by
  rw [← psi_eq (by norm_num) (by norm_num)]; exact psi_BL

lemma psiD_BU : 0 < psiD (133382331/1000000000) := by
  rw [← psi_eq (by norm_num) (by norm_num)]; exact psi_BU

lemma exists_beta : ∃ x ∈ Ioo (13338233/100000000 : ℝ) (133382331/1000000000), psiD x = 0 := by
  have hc : ContinuousOn psiD (Icc (13338233/100000000 : ℝ) (133382331/1000000000)) := fun x hx =>
    (hasDerivAt_psiD (lt_of_lt_of_le (by norm_num) hx.1) (lt_of_le_of_lt hx.2 (by norm_num))).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by norm_num) hc
    (show (0:ℝ) ∈ Ioo (psiD (13338233/100000000)) (psiD (133382331/1000000000)) from ⟨psiD_BL, psiD_BU⟩)
  exact ⟨x, hx, hx0⟩

/-- the tangency point `β` -/
noncomputable def beta : ℝ := Classical.choose exists_beta

lemma beta_mem : beta ∈ Ioo (13338233/100000000 : ℝ) (133382331/1000000000) := (Classical.choose_spec exists_beta).1
lemma psiD_beta : psiD beta = 0 := (Classical.choose_spec exists_beta).2
lemma beta_pos : 0 < beta := lt_trans (by norm_num) beta_mem.1
lemma beta_lt_pI : beta < pI := lt_trans beta_mem.2 (lt_trans (by norm_num) pI_mem.1)
lemma beta_lt_one : beta < 1 := beta_lt_pI.trans pI_lt_one

/-- `β` is the unique zero of `ψ` in `(0,1)` -/
lemma psiD_zero_unique {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (h : psiD x = 0) : x = beta := by
  by_cases hxp : x ≤ pI
  · exact psiD_strictMono_left.injOn ⟨hx0, hxp⟩ ⟨beta_pos, beta_lt_pI.le⟩ (h.trans psiD_beta.symm)
  · have := psiD_pos_right (le_of_not_ge hxp) hx1
    linarith

lemma psiD_neg_left {x : ℝ} (hx0 : 0 < x) (hx : x < beta) : psiD x < 0 := by
  rw [← psiD_beta]; exact psiD_strictMono_left ⟨hx0, (hx.trans beta_lt_pI).le⟩ ⟨beta_pos, beta_lt_pI.le⟩ hx

lemma psiD_pos_mid {x : ℝ} (hx : beta < x) (hx1 : x < 1) : 0 < psiD x := by
  by_cases hxp : x ≤ pI
  · rw [← psiD_beta]; exact psiD_strictMono_left ⟨beta_pos, beta_lt_pI.le⟩ ⟨beta_pos.trans hx, hxp⟩ hx
  · exact psiD_pos_right (le_of_not_ge hxp) hx1

/-- `φ(t) = (1 - w(t)) / (1 - t)`, slope of the chord from `(t, w t)` to `(1,1)` -/
noncomputable def phi (t : ℝ) : ℝ := (1 - wTK t) / (1 - t)

lemma hasDerivAt_phi {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : HasDerivAt phi (psiD t / (1 - t) ^ 2) t := by
  have hq : (1 - t) ≠ 0 := by linarith
  have h := ((hasDerivAt_w ht0 ht1).const_sub 1).div ((hasDerivAt_id' t).const_sub 1) hq
  apply h.congr_deriv
  unfold psiD
  field_simp
  ring

lemma phi_strictAnti : StrictAntiOn phi (Icc 0 beta) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 beta)
  · have hw : ContinuousOn wTK (Icc 0 beta) := wTK_contOn.mono (Icc_subset_Icc le_rfl beta_lt_one.le)
    exact (continuousOn_const.sub hw).div (continuousOn_const.sub continuousOn_id)
      (fun x hx => by have h1 := hx.2; have h2 := beta_lt_one; exact ne_of_gt (show (0:ℝ) < 1 - x by linarith))
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_phi hx.1 (hx.2.trans beta_lt_one)).deriv]
    have h2 : 0 < 1 - x := by linarith [hx.2, beta_lt_one]
    exact div_neg_of_neg_of_pos (psiD_neg_left hx.1 hx.2) (by positivity)

lemma phi_strictMono : StrictMonoOn phi (Ico beta 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico beta 1)
  · intro x hx
    exact (hasDerivAt_phi (beta_pos.trans_le hx.1) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_phi (beta_pos.trans hx.1) hx.2).deriv]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    exact div_pos (psiD_pos_mid hx.1 hx.2) (by positivity)

/-- slope of the tangent at `β`: `m* = w'(β)` -/
noncomputable def mstar : ℝ := w1 beta

/-- the tangent line at `β` -/
noncomputable def ell (t : ℝ) : ℝ := 1 - mstar * (1 - t)

lemma phi_beta : phi beta = mstar := by
  have h := psiD_beta
  have hq : (1 - beta) ≠ 0 := by linarith [beta_lt_one]
  unfold psiD at h
  unfold phi mstar
  field_simp
  linarith

lemma ell_beta : ell beta = wTK beta := by
  have h := psiD_beta
  unfold psiD at h
  unfold ell mstar
  linarith

lemma ell_one : ell 1 = 1 := by unfold ell; ring

lemma hasDerivAt_ell (t : ℝ) : HasDerivAt ell mstar t := by
  have h := (((hasDerivAt_id' t).const_sub 1).const_mul mstar).const_sub 1
  apply h.congr_deriv
  ring

lemma w_lt_ell {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hne : t ≠ beta) : wTK t < ell t := by
  have hphi : mstar < phi t := by
    rw [← phi_beta]
    rcases lt_or_gt_of_ne hne with h | h
    · exact phi_strictAnti ⟨ht0, h.le⟩ ⟨beta_pos.le, le_rfl⟩ h
    · exact phi_strictMono ⟨le_rfl, beta_lt_one⟩ ⟨h.le, ht1⟩ h
  have hq : 0 < 1 - t := by linarith
  unfold phi at hphi
  rw [lt_div_iff₀ hq] at hphi
  unfold ell
  linarith

/-- the concave envelope: `w` on `[0,β]`, the tangent line on `[β,1]` -/
noncomputable def wbTK (t : ℝ) : ℝ := if t ≤ beta then wTK t else ell t

lemma wb_eq_ell {t : ℝ} (ht : beta ≤ t) : wbTK t = ell t := by
  unfold wbTK
  split_ifs with h
  · rw [le_antisymm h ht, ell_beta]
  · rfl

lemma wb_eq_w {t : ℝ} (ht : t ≤ beta) : wbTK t = wTK t := by
  unfold wbTK; rw [if_pos ht]

noncomputable def dwb (t : ℝ) : ℝ := if t ≤ beta then w1 t else mstar

lemma hasDerivAt_wb {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : HasDerivAt wbTK (dwb t) t := by
  rcases lt_trichotomy t beta with h | h | h
  · have hev : wbTK =ᶠ[𝓝 t] wTK := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact wb_eq_w (le_of_lt hy)
    rw [show dwb t = w1 t by unfold dwb; rw [if_pos h.le]]
    exact (hasDerivAt_w ht0 ht1).congr_of_eventuallyEq hev
  · rw [h, show dwb beta = mstar by unfold dwb mstar; rw [if_pos le_rfl]]
    have h1 : HasDerivWithinAt wbTK mstar (Iic beta) beta :=
      (hasDerivAt_w beta_pos beta_lt_one).hasDerivWithinAt.congr (fun y hy => wb_eq_w hy) (wb_eq_w le_rfl)
    have h2 : HasDerivWithinAt wbTK mstar (Ici beta) beta :=
      (hasDerivAt_ell beta).hasDerivWithinAt.congr (fun y hy => wb_eq_ell hy) (wb_eq_ell le_rfl)
    have h3 := h1.union h2
    rw [Iic_union_Ici] at h3
    exact hasDerivWithinAt_univ.mp h3
  · have hev : wbTK =ᶠ[𝓝 t] ell := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact wb_eq_ell (le_of_lt hy)
    rw [show dwb t = mstar by unfold dwb; rw [if_neg (not_le.2 h)]]
    exact (hasDerivAt_ell t).congr_of_eventuallyEq hev

lemma wb_contOn : ContinuousOn wbTK (Icc 0 1) := by
  have c1 : ContinuousOn wbTK (Icc 0 beta) :=
    (wTK_contOn.mono (Icc_subset_Icc le_rfl beta_lt_one.le)).congr (fun y hy => wb_eq_w hy.2)
  have hell : Continuous ell := by unfold ell; fun_prop
  have c2 : ContinuousOn wbTK (Icc beta 1) :=
    hell.continuousOn.congr (fun y hy => wb_eq_ell hy.1)
  rw [← Icc_union_Icc_eq_Icc beta_pos.le beta_lt_one.le]
  exact c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc

lemma wb_concave : ConcaveOn ℝ (Icc 0 1) wbTK := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) wb_contOn
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_wb hx.1 hx.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(hasDerivAt_wb ha.1 ha.2).deriv, (hasDerivAt_wb hb.1 hb.2).deriv]
    unfold dwb
    have hanti := w1_strictAnti.antitoneOn
    by_cases hb' : b ≤ beta
    · have ha' : a ≤ beta := hab.trans hb'
      rw [if_pos hb', if_pos ha']
      exact hanti ⟨ha.1, ha'.trans_lt beta_lt_pI⟩ ⟨hb.1, hb'.trans_lt beta_lt_pI⟩ hab
    · rw [if_neg hb']
      by_cases ha' : a ≤ beta
      · rw [if_pos ha']
        exact hanti ⟨ha.1, ha'.trans_lt beta_lt_pI⟩ ⟨beta_pos, beta_lt_pI⟩ ha'
      · rw [if_neg ha']

lemma w_le_wb {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : wTK s ≤ wbTK s := by
  by_cases h : s ≤ beta
  · rw [wb_eq_w h]
  · rw [wb_eq_ell (le_of_not_ge h)]
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1, wTK_one, ell_one]
    · exact (w_lt_ell hs.1 h1 (fun e => h (le_of_eq e))).le

lemma wb_minimal (h : ℝ → ℝ) (hc : ConcaveOn ℝ (Icc 0 1) h) (hw : ∀ s ∈ Icc (0:ℝ) 1, wTK s ≤ h s)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : wbTK s ≤ h s := by
  by_cases hsb : s ≤ beta
  · rw [wb_eq_w hsb]; exact hw s hs
  · have hbs : beta < s := lt_of_not_ge hsb
    rw [wb_eq_ell hbs.le]
    have hq : 0 < 1 - beta := by linarith [beta_lt_one]
    set a := (1 - s) / (1 - beta) with ha_def
    set b := (s - beta) / (1 - beta) with hb_def
    have ha : 0 ≤ a := div_nonneg (by linarith [hs.2]) hq.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hq.le
    have hab : a + b = 1 := by rw [ha_def, hb_def]; field_simp; ring
    have key := hc.2 (show beta ∈ Icc (0:ℝ) 1 from ⟨beta_pos.le, beta_lt_one.le⟩)
      (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩) ha hb hab
    simp only [smul_eq_mul] at key
    have hpt : a * beta + b * 1 = s := by rw [ha_def, hb_def]; field_simp; ring
    rw [hpt] at key
    have hb1 := hw beta ⟨beta_pos.le, beta_lt_one.le⟩
    have h11 := hw 1 ⟨zero_le_one, le_rfl⟩
    rw [wTK_one] at h11
    have hell : ell s = a * wTK beta + b * 1 := by
      rw [← ell_beta, ha_def, hb_def]; unfold ell; field_simp; ring
    rw [hell]
    nlinarith [mul_le_mul_of_nonneg_left hb1 ha, mul_le_mul_of_nonneg_left h11 hb]

theorem wb_isConcEnv : IsConcEnv wTK wbTK :=
  ⟨wb_concave, fun s hs => w_le_wb hs, wb_minimal⟩

/-- the concave envelope is unique on `[0,1]` -/
theorem env_unique {wb : ℝ → ℝ} (henv : IsConcEnv wTK wb) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    wb s = wbTK s :=
  le_antisymm (henv.2.2 wbTK wb_concave (fun t ht => w_le_wb ht) s hs)
    (wb_minimal wb henv.1 henv.2.1 s hs)

theorem w_lt_wb {s : ℝ} (hs : s ∈ Ioo beta 1) : wTK s < wbTK s := by
  rw [wb_eq_ell hs.1.le]
  exact w_lt_ell (beta_pos.trans hs.1).le hs.2 hs.1.ne'

theorem beta_isGreatest_gamma : IsGreatest (gammaSet wTK wbTK) beta := by
  refine ⟨⟨⟨beta_pos.le, beta_lt_one.le⟩, fun s hs => (wb_eq_w hs.2).symm⟩, ?_⟩
  intro p hp
  by_contra hlt
  push_neg at hlt
  set s := min p ((beta + 1) / 2) with hs_def
  have hs1 : beta < s := lt_min hlt (by linarith [beta_lt_one])
  have hs2 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [beta_lt_one])
  have hs3 : s ≤ p := min_le_left _ _
  have e := hp.2 s ⟨(beta_pos.trans hs1).le, hs3⟩
  have := w_lt_wb ⟨hs1, hs2⟩
  linarith

theorem beta_isLeast_betaSet : IsLeast (betaSet wbTK) beta := by
  refine ⟨⟨⟨beta_pos.le, beta_lt_one.le⟩, 1 - mstar, mstar, fun s hs => ?_⟩, ?_⟩
  · rw [wb_eq_ell hs.1]; unfold ell; ring
  · rintro p ⟨hp, a, b, hab⟩
    by_contra hlt
    push_neg at hlt
    have hpb : p ≠ beta := hlt.ne
    have h1 := strictConcave_left.2 (show p ∈ Icc 0 pI from ⟨hp.1, (hlt.trans beta_lt_pI).le⟩)
      (show beta ∈ Icc 0 pI from ⟨beta_pos.le, beta_lt_pI.le⟩) hpb
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h1
    have hm1 : p ≤ 1/2 * p + 1/2 * beta := by linarith
    have hm2 : 1/2 * p + 1/2 * beta ≤ beta := by linarith
    have e1 := hab p ⟨le_rfl, hp.2⟩
    have e2 := hab beta ⟨hlt.le, beta_lt_one.le⟩
    have e3 := hab (1/2 * p + 1/2 * beta) ⟨hm1, by linarith [beta_lt_one]⟩
    rw [wb_eq_w hlt.le] at e1
    rw [wb_eq_w le_rfl] at e2
    rw [wb_eq_w hm2] at e3
    rw [e1, e2, e3] at h1
    linarith

/-! ## Part 5. (iii) not linear near 0 (copied from eq_rdu_tk.lean) and (iv) `n ≥ 8` -/

lemma rpow_100 {x : ℝ} (hx : 0 ≤ x) : (x ^ (100:ℕ)) ^ (71/100 : ℝ) = x ^ (71:ℕ) := by
  rw [← Real.rpow_natCast x 100, ← Real.rpow_mul hx, ← Real.rpow_natCast x 71]
  norm_num

theorem not_linear (ε κ : ℝ) (hε : 0 < ε) : ¬ ∀ s ∈ Icc (0:ℝ) ε, wTK s = κ * s := by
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

/-- (iv): for the concave envelope `wb` of `w_g` and `n ≥ 1`, `w_g = wb` on `[0,1/n]` iff `n ≥ 8` -/
theorem hrdu_iff {wb : ℝ → ℝ} (henv : IsConcEnv wTK wb) (n : ℕ) (hn : 1 ≤ n) :
    (∀ s ∈ Icc (0:ℝ) (1 / (n:ℝ)), wTK s = wb s) ↔ 8 ≤ n := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn7 : (n:ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have h17 : (1:ℝ)/7 ≤ 1 / n := one_div_le_one_div_of_le (by linarith) hn7
    have := h (1/7) ⟨by norm_num, h17⟩
    have := n7_fails wb henv.1 henv.2.1
    linarith
  · intro h8 s hs
    have hn8 : (8:ℝ) ≤ n := by exact_mod_cast h8
    have hs1 : s ≤ 1/8 := hs.2.trans (one_div_le_one_div_of_le (by norm_num) hn8)
    have hsb : s ≤ beta := by linarith [beta_mem.1]
    rw [env_unique henv s ⟨hs.1, by linarith [beta_lt_one]⟩, wb_eq_w hsb]

/-! ## Summary theorems for eq:rdu:tk -/

/-- (i) -/
theorem part_i :
    StrictMonoOn wTK (Icc 0 1) ∧ StrictConcaveOn ℝ (Icc 0 pI) wTK ∧ StrictConvexOn ℝ (Icc pI 1) wTK ∧
    (452165545/1000000000 : ℝ) < pI ∧ pI < 452165546/1000000000 ∧
    (∀ p0 ∈ Icc (0:ℝ) 1, ConcaveOn ℝ (Icc 0 p0) wTK → ConvexOn ℝ (Icc p0 1) wTK → p0 = pI) ∧
    (∀ x ∈ Ioo (0:ℝ) 1, deriv wTK x = w1 x ∧ HasDerivAt w1 (WD2 x) x ∧
      (x < pI → WD2 x < 0) ∧ (pI < x → 0 < WD2 x)) := by
  refine ⟨wTK_strictMono, strictConcave_left, strictConvex_right, ?_, ?_, inflection_unique, ?_⟩
  · have := pI_mem.1; norm_num at this ⊢; linarith
  · have := pI_mem.2; norm_num at this ⊢; linarith
  · intro x hx
    exact ⟨deriv_wTK hx.1 hx.2, hasDerivAt_w1 hx.1 hx.2, fun h => WD2_neg hx.1 h, fun h => WD2_pos h hx.2⟩

/-- (ii) -/
theorem part_ii :
    (∀ p ∈ Ioo (0:ℝ) 1, 1 - wTK p - (1 - p) * deriv wTK p = 0 ↔ p = beta) ∧
    (133382330/1000000000 : ℝ) < beta ∧ beta < 133382331/1000000000 ∧
    IsConcEnv wTK wbTK ∧
    (∀ s ∈ Icc 0 beta, wbTK s = wTK s) ∧
    HasDerivAt wTK mstar beta ∧ (∀ s ∈ Icc beta 1, wbTK s = wTK beta + mstar * (s - beta)) ∧
    wTK beta + mstar * (1 - beta) = 1 ∧
    (∀ s ∈ Ioo beta 1, wTK s < wbTK s) ∧
    IsGreatest (gammaSet wTK wbTK) beta ∧ IsLeast (betaSet wbTK) beta ∧
    (∀ wb : ℝ → ℝ, IsConcEnv wTK wb → ∀ s ∈ Icc (0:ℝ) 1, wb s = wbTK s) := by
  refine ⟨?_, ?_, ?_, wb_isConcEnv, fun s hs => wb_eq_w hs.2, ?_, ?_, ?_, fun s hs => w_lt_wb hs,
    beta_isGreatest_gamma, beta_isLeast_betaSet, fun wb h => env_unique h⟩
  · intro p hp
    rw [deriv_wTK hp.1 hp.2]
    constructor
    · intro h; exact psiD_zero_unique hp.1 hp.2 h
    · intro h; rw [h]; exact psiD_beta
  · have := beta_mem.1; norm_num at this ⊢; linarith
  · have := beta_mem.2; norm_num at this ⊢; linarith
  · exact hasDerivAt_w beta_pos beta_lt_one
  · intro s hs; rw [wb_eq_ell hs.1, ← ell_beta]; unfold ell; ring
  · rw [← ell_beta]; unfold ell; ring

/-- (iii) and (iv) -/
theorem part_iii_iv :
    (∀ ε κ : ℝ, 0 < ε → ¬ ∀ s ∈ Icc (0:ℝ) ε, wTK s = κ * s) ∧
    (∀ wb : ℝ → ℝ, IsConcEnv wTK wb → ∀ n : ℕ, 1 ≤ n →
      ((∀ s ∈ Icc (0:ℝ) (1 / (n:ℝ)), wTK s = wb s) ↔ 8 ≤ n)) :=
  ⟨fun ε κ hε => not_linear ε κ hε, fun _ henv n hn => hrdu_iff henv n hn⟩


end EqRduTkAnalytic

#print axioms EqRduTkAnalytic.part_i
#print axioms EqRduTkAnalytic.part_ii
#print axioms EqRduTkAnalytic.part_iii_iv
