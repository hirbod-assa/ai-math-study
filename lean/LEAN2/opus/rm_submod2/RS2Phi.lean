import RS2Example
import RS2Constants
import RS2Lp

/-! The concrete `φ, σ, κ₁, κ₂` of `rm:submod:thm`: derivative identities (`φ ∈ C²`), the key
estimates `|σ'(y)| ≤ s₁ e^R e^y`, `|σ''(y)| ≤ s₂ e^R e^y` with `R = 3/2`, and the hypotheses
`Hyp` of Lemma rmP:submod:prop for `κ₁`, `κ₂` and `κ₁ + κ₂`, with `ε = 10⁻⁵`. -/

open Filter Set
open scoped Topology

namespace RmSubmod2

open RmSubmodEx

noncomputable def dphi (u : ℝ) : ℝ := if |u| ≤ 1 then -6 * u * (1 - u ^ 2) ^ 2 else 0
noncomputable def d2phi (u : ℝ) : ℝ := if |u| ≤ 1 then (1 - u ^ 2) * (30 * u ^ 2 - 6) else 0

/-- A function equal to `p` on `[-1,1]` and `0` outside is differentiable, provided `p` and `p'`
vanish at `±1`. -/
lemma hasDerivAt_piece {p p' : ℝ → ℝ} (hp : ∀ u, HasDerivAt p (p' u) u) (h1 : p 1 = 0)
    (hm1 : p (-1) = 0) (h1' : p' 1 = 0) (hm1' : p' (-1) = 0) (u : ℝ) :
    HasDerivAt (fun u => if |u| ≤ 1 then p u else 0) (if |u| ≤ 1 then p' u else 0) u := by
  set f := fun u => if |u| ≤ 1 then p u else 0 with hf
  rcases lt_trichotomy |u| 1 with h | h | h
  · rw [if_pos h.le]
    refine (hp u).congr_of_eventuallyEq ?_
    have : Ioo (-1 : ℝ) 1 ∈ 𝓝 u := Ioo_mem_nhds (by linarith [neg_abs_le u]) (lt_of_le_of_lt (le_abs_self u) h)
    filter_upwards [this] with v hv
    simp only [hf]; rw [if_pos (abs_le.mpr ⟨hv.1.le, hv.2.le⟩)]
  · rw [if_pos h.le]
    rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp h with hu | hu
    · subst hu
      have hL : HasDerivWithinAt f (p' 1) (Icc 0 1) 1 :=
        (hp 1).hasDerivWithinAt.congr (fun v hv => by
          simp only [hf]; rw [if_pos (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩)])
          (by simp only [hf]; rw [if_pos (by norm_num)])
      have hR : HasDerivWithinAt f (p' 1) (Ici 1) 1 := by
        rw [h1']
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr (fun v hv => ?_) ?_
        · simp only [hf]
          rcases (mem_Ici.mp hv).eq_or_lt with h' | h'
          · subst h'; rw [if_pos (by norm_num), h1]
          · rw [if_neg (by rw [abs_of_pos (by linarith)]; linarith)]
        · simp only [hf]; rw [if_pos (by norm_num), h1]
      have := hL.union hR
      rw [Icc_union_Ici_eq_Ici (by norm_num)] at this
      exact this.hasDerivAt (Ici_mem_nhds (by norm_num))
    · subst hu
      have hR : HasDerivWithinAt f (p' (-1)) (Icc (-1) 0) (-1) :=
        (hp (-1)).hasDerivWithinAt.congr (fun v hv => by
          simp only [hf]; rw [if_pos (abs_le.mpr ⟨hv.1, by linarith [hv.2]⟩)])
          (by simp only [hf]; rw [if_pos (by norm_num)])
      have hL : HasDerivWithinAt f (p' (-1)) (Iic (-1)) (-1) := by
        rw [hm1']
        refine (hasDerivWithinAt_const (-1 : ℝ) (Iic (-1)) (0 : ℝ)).congr (fun v hv => ?_) ?_
        · simp only [hf]
          rcases (mem_Iic.mp hv).eq_or_lt with h' | h'
          · subst h'; rw [if_pos (by norm_num), hm1]
          · rw [if_neg (by rw [abs_of_neg (by linarith)]; linarith)]
        · simp only [hf]; rw [if_pos (by norm_num), hm1]
      have := hL.union hR
      rw [Iic_union_Icc_eq_Iic (by norm_num)] at this
      exact this.hasDerivAt (Iic_mem_nhds (by norm_num))
  · rw [if_neg (not_le.mpr h)]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    have : {v : ℝ | 1 < |v|} ∈ 𝓝 u :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds h
    filter_upwards [this] with v hv
    simp only [hf]; rw [if_neg (not_le.mpr hv)]

lemma hd_of {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt g g' x) (hf : ∀ y, f y = g y)
    (h' : f' = g') : HasDerivAt f f' x := by
  have : f = g := funext hf
  subst this; rw [h']; exact h

lemma hasDerivAt_phi (u : ℝ) : HasDerivAt phi (dphi u) u := by
  have := hasDerivAt_piece (p := fun u => (1 - u ^ 2) ^ 3)
    (p' := fun u => -6 * u * (1 - u ^ 2) ^ 2) (fun u => by
      have := ((hasDerivAt_pow 2 u).const_sub 1).pow 3
      convert this using 1; push_cast; ring) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) u
  exact this

lemma hasDerivAt_dphi (u : ℝ) : HasDerivAt dphi (d2phi u) u := by
  have := hasDerivAt_piece (p := fun u => -6 * u * (1 - u ^ 2) ^ 2)
    (p' := fun u => (1 - u ^ 2) * (30 * u ^ 2 - 6)) (fun u => by
      have := ((hasDerivAt_id u).const_mul (-6)).mul (((hasDerivAt_pow 2 u).const_sub 1).pow 2)
      exact hd_of this (fun y => by first | rfl | simp [id])
        (by norm_num [Pi.pow_apply] <;> ring)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) u
  exact this

lemma d2phi_eq (u : ℝ) : d2phi u = max 0 (1 - u ^ 2) * (30 * u ^ 2 - 6) := by
  unfold d2phi
  split_ifs with h
  · rw [max_eq_right]; nlinarith [sq_abs u, abs_nonneg u]
  · rw [max_eq_left]; · simp
    push Not at h; nlinarith [sq_abs u, abs_nonneg u]

lemma continuous_d2phi : Continuous d2phi := by
  have : d2phi = fun u => max 0 (1 - u ^ 2) * (30 * u ^ 2 - 6) := funext d2phi_eq
  rw [this]; fun_prop

/-- `a = sup |φ'| = 96/(25√5)` -/
noncomputable def aφ : ℝ := 96 / (25 * Real.sqrt 5)

lemma aφ_nonneg : 0 ≤ aφ := by unfold aφ; positivity

lemma abs_dphi_le (u : ℝ) : |dphi u| ≤ aφ := by
  unfold dphi
  split_ifs with h
  · have := RmSubmodConst.dphi_bound u h
    rw [show -6 * u * (1 - u ^ 2) ^ 2 = -(6 * u * (1 - u ^ 2) ^ 2) by ring, abs_neg]
    exact this
  · simpa using aφ_nonneg

lemma abs_d2phi_le (u : ℝ) : |d2phi u| ≤ 6 := by
  unfold d2phi
  split_ifs with h
  · exact RmSubmodConst.d2phi_bound u h
  · norm_num

lemma dphi_of_one_lt {u : ℝ} (h : 1 < |u|) : dphi u = 0 := by
  unfold dphi; rw [if_neg (not_le.mpr h)]

lemma d2phi_of_one_lt {u : ℝ} (h : 1 < |u|) : d2phi u = 0 := by
  unfold d2phi; rw [if_neg (not_le.mpr h)]

/-! `σ` and its derivatives. -/

noncomputable def sigma1 (y : ℝ) : ℝ := 2 * dphi (2 * (y + 1))
noncomputable def sigma2 (y : ℝ) : ℝ := 4 * d2phi (2 * (y + 1))

lemma hasDerivAt_lin (y : ℝ) : HasDerivAt (fun y : ℝ => 2 * (y + 1)) 2 y := by
  simpa using ((hasDerivAt_id y).add_const 1).const_mul 2

lemma hasDerivAt_sigma (y : ℝ) : HasDerivAt sigma (sigma1 y) y := by
  have := (hasDerivAt_phi (2 * (y + 1))).comp y (hasDerivAt_lin y)
  exact hd_of this (fun _ => rfl) (by unfold sigma1; ring)

lemma hasDerivAt_sigma1 (y : ℝ) : HasDerivAt sigma1 (sigma2 y) y := by
  have := ((hasDerivAt_dphi (2 * (y + 1))).comp y (hasDerivAt_lin y)).const_mul 2
  exact hd_of this (fun _ => rfl) (by unfold sigma2; ring)

lemma continuous_sigma2 : Continuous sigma2 := by
  unfold sigma2; exact continuous_const.mul (continuous_d2phi.comp (by fun_prop))

/-- the support of `σ'`, `σ''` lies in `y ≥ -3/2`, where `1 ≤ e^{3/2} e^y` -/
lemma key_exp {y : ℝ} (h : |2 * (y + 1)| ≤ 1) : 1 ≤ Real.exp (3 / 2) * Real.exp y := by
  rw [← Real.exp_add]
  apply Real.one_le_exp
  have := (abs_le.mp h).1; linarith

lemma sigma1_bound (y : ℝ) : |sigma1 y| ≤ 2 * aφ := by
  unfold sigma1; rw [abs_mul, abs_two]; nlinarith [abs_dphi_le (2 * (y + 1))]

lemma sigma2_bound (y : ℝ) : |sigma2 y| ≤ 24 := by
  unfold sigma2; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [abs_d2phi_le (2 * (y + 1))]

lemma sigma1_boundE (y : ℝ) :
    |sigma1 y| ≤ 2 * aφ * Real.exp (3 / 2) * Real.exp y := by
  by_cases h : |2 * (y + 1)| ≤ 1
  · have := key_exp h
    have h2 := sigma1_bound y
    have : 0 ≤ 2 * aφ := by linarith [aφ_nonneg]
    nlinarith
  · unfold sigma1; rw [dphi_of_one_lt (not_le.mp h)]
    have := aφ_nonneg; simp only [mul_zero, abs_zero]; positivity

lemma sigma2_boundE (y : ℝ) :
    |sigma2 y| ≤ 24 * Real.exp (3 / 2) * Real.exp y := by
  by_cases h : |2 * (y + 1)| ≤ 1
  · have := key_exp h
    have h2 := sigma2_bound y
    nlinarith
  · unfold sigma2; rw [d2phi_of_one_lt (not_le.mp h)]
    simp only [mul_zero, abs_zero]; positivity

/-! `κ₁`, `κ₂` and their derivatives. -/

noncomputable def kap1d (s : ℝ) : ℝ := dphi (s / (2 / 10)) * 5
noncomputable def kap1dd (s : ℝ) : ℝ := d2phi (s / (2 / 10)) * 25
noncomputable def kap2d (s : ℝ) : ℝ := dphi ((s - 1 / 2) / (2 / 10)) * 5
noncomputable def kap2dd (s : ℝ) : ℝ := d2phi ((s - 1 / 2) / (2 / 10)) * 25

lemma hasDerivAt_kappa1 (s : ℝ) : HasDerivAt kappa1 (kap1d s) s := by
  have := (hasDerivAt_phi (s / (2 / 10))).comp s ((hasDerivAt_id s).div_const (2 / 10))
  exact hd_of this (fun _ => rfl) (by unfold kap1d; norm_num)

lemma hasDerivAt_kap1d (s : ℝ) : HasDerivAt kap1d (kap1dd s) s := by
  have := ((hasDerivAt_dphi (s / (2 / 10))).comp s
    ((hasDerivAt_id s).div_const (2 / 10))).mul_const 5
  exact hd_of this (fun _ => rfl) (by unfold kap1dd; norm_num; ring)

lemma hasDerivAt_kappa2 (s : ℝ) : HasDerivAt kappa2 (kap2d s) s := by
  have := (hasDerivAt_phi ((s - 1 / 2) / (2 / 10))).comp s
    (((hasDerivAt_id s).sub_const (1 / 2)).div_const (2 / 10))
  exact hd_of this (fun _ => rfl) (by unfold kap2d; norm_num)

lemma hasDerivAt_kap2d (s : ℝ) : HasDerivAt kap2d (kap2dd s) s := by
  have := ((hasDerivAt_dphi ((s - 1 / 2) / (2 / 10))).comp s
    (((hasDerivAt_id s).sub_const (1 / 2)).div_const (2 / 10))).mul_const 5
  exact hd_of this (fun _ => rfl) (by unfold kap2dd; norm_num; ring)

lemma kap1d_bound (s : ℝ) : |kap1d s| ≤ 5 * aφ := by
  unfold kap1d; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  nlinarith [abs_dphi_le (s / (2 / 10))]

lemma kap2d_bound (s : ℝ) : |kap2d s| ≤ 5 * aφ := by
  unfold kap2d; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  nlinarith [abs_dphi_le ((s - 1 / 2) / (2 / 10))]

lemma kap1dd_bound (s : ℝ) : |kap1dd s| ≤ 150 := by
  unfold kap1dd; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
  nlinarith [abs_d2phi_le (s / (2 / 10))]

lemma kap2dd_bound (s : ℝ) : |kap2dd s| ≤ 150 := by
  unfold kap2dd; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
  nlinarith [abs_d2phi_le ((s - 1 / 2) / (2 / 10))]

/-- disjoint supports: at each `s` one of the two arguments is outside `[-1,1]` -/
lemma disjoint_supp (s : ℝ) : 1 < |s / (2 / 10)| ∨ 1 < |(s - 1 / 2) / (2 / 10)| := by
  by_cases h : |s / (2 / 10)| ≤ 1
  · right; rw [abs_le] at h; rw [lt_abs]; right; linarith
  · left; exact not_le.mp h

lemma kap12d_bound (s : ℝ) : |kap1d s + kap2d s| ≤ 5 * aφ := by
  rcases disjoint_supp s with h | h
  · rw [show kap1d s = 0 by unfold kap1d; rw [dphi_of_one_lt h, zero_mul], zero_add]
    exact kap2d_bound s
  · rw [show kap2d s = 0 by unfold kap2d; rw [dphi_of_one_lt h, zero_mul], add_zero]
    exact kap1d_bound s

lemma kap12dd_bound (s : ℝ) : |kap1dd s + kap2dd s| ≤ 150 := by
  rcases disjoint_supp s with h | h
  · rw [show kap1dd s = 0 by unfold kap1dd; rw [d2phi_of_one_lt h, zero_mul], zero_add]
    exact kap2dd_bound s
  · rw [show kap2dd s = 0 by unfold kap2dd; rw [d2phi_of_one_lt h, zero_mul], add_zero]
    exact kap1dd_bound s

lemma consts :
    (1 / 100000 : ℝ) * (5 * aφ * (2 * aφ) * (Real.exp (3 / 2) + 1)) ≤ 1 ∧
    (1 / 100000 : ℝ) * (150 * (2 * aφ) ^ 2 * (Real.exp (3 / 2) + 1) ^ 2 +
      5 * aφ * (2 * 24 * Real.exp (3 / 2) + 2 * aφ + 24)) ≤ 1 := by
  have := RmSubmodConst.constants_ok
  exact ⟨this.1.le, this.2.le⟩

/-- the hypotheses of Lemma rmP:submod:prop hold for `σ`, any `κ` with the stated bounds -/
lemma hyp_of {κ κ1 κ2 : ℝ → ℝ} (hκ : ∀ s, HasDerivAt κ (κ1 s) s)
    (hκ1 : ∀ s, HasDerivAt κ1 (κ2 s) s) (hk1 : ∀ s, |κ1 s| ≤ 5 * aφ)
    (hk2 : ∀ s, |κ2 s| ≤ 150) :
    Hyp sigma sigma1 sigma2 κ κ1 κ2 (1 / 100000) (2 * aφ) 24 (5 * aφ) 150
      (Real.exp (3 / 2)) where
  hσ := hasDerivAt_sigma
  hσ1 := hasDerivAt_sigma1
  hσ2c := continuous_sigma2
  hκ := hκ
  hκ1 := hκ1
  hs1E := sigma1_boundE
  hs1 := sigma1_bound
  hs2E := sigma2_boundE
  hs2 := sigma2_bound
  hk1 := hk1
  hk2 := hk2
  hE := (Real.exp_pos _).le
  hε := by norm_num
  hC1 := consts.1
  hC2 := consts.2

lemma hyp1 : Hyp sigma sigma1 sigma2 kappa1 kap1d kap1dd (1 / 100000) (2 * aφ) 24 (5 * aφ) 150
    (Real.exp (3 / 2)) := hyp_of hasDerivAt_kappa1 hasDerivAt_kap1d kap1d_bound kap1dd_bound

lemma hyp2 : Hyp sigma sigma1 sigma2 kappa2 kap2d kap2dd (1 / 100000) (2 * aφ) 24 (5 * aφ) 150
    (Real.exp (3 / 2)) := hyp_of hasDerivAt_kappa2 hasDerivAt_kap2d kap2d_bound kap2dd_bound

lemma hyp12 : Hyp sigma sigma1 sigma2 (fun s => kappa1 s + kappa2 s) (fun s => kap1d s + kap2d s)
    (fun s => kap1dd s + kap2dd s) (1 / 100000) (2 * aφ) 24 (5 * aφ) 150
    (Real.exp (3 / 2)) :=
  hyp_of (fun s => (hasDerivAt_kappa1 s).add (hasDerivAt_kappa2 s))
    (fun s => (hasDerivAt_kap1d s).add (hasDerivAt_kap2d s)) kap12d_bound kap12dd_bound

end RmSubmod2

#print axioms RmSubmod2.hyp1
#print axioms RmSubmod2.hyp2
#print axioms RmSubmod2.hyp12
