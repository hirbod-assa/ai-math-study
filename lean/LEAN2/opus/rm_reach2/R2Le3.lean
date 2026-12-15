/-
# rm:prud:reach, first sentence: the order `≤_3` for laws

`U3` is copied verbatim from `opus/rm_prudex/rm_prud_ex_full2.lean` (`RmPrudQ.U3`, the claim's
utility class for n = 3), together with the smooth approximations `v0 ε t` of
`((x - t)_+)^2` (`RmPrudQ.v0`, `U3_v0`, `v0_bounds`, `U3_id`).

`Le3Law F G` (the claim's `F ≤_3 G` for laws): `∫ u dF ≤ ∫ u dG` for every `u` in `U3`.
`le3_fmS`: for finitely supported laws this gives the mean inequality and the stop-loss form
`Σ p_x ((x-t)_+)^2 ≤ Σ r_y ((y-t)_+)^2` for every `t`.
-/
import R2Fin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace RMReach2

open MeasureTheory

noncomputable section

/-- the utility class of rm.tex for n = 3 (copied from `RmPrudQ.U3`) -/
def U3 (u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧ Differentiable ℝ (deriv (deriv u)) ∧
    ∀ x, 0 ≤ deriv u x ∧ 0 ≤ deriv (deriv u) x ∧ 0 ≤ deriv (deriv (deriv u)) x

/-- the claim's `F ≤_3 G` for laws: `E u(X) ≤ E u(Y)` for `X ~ F`, `Y ~ G`, every `u ∈ U3` -/
def Le3Law (F G : Measure ℝ) : Prop := ∀ u : ℝ → ℝ, U3 u → ∫ x, u x ∂F ≤ ∫ x, u x ∂G

theorem U3_id : U3 (fun x : ℝ => x) := by
  have e1 : deriv (fun x : ℝ => x) = fun _ => 1 := deriv_id''
  have e2 : deriv (fun _ : ℝ => (1:ℝ)) = fun _ => 0 := deriv_const' (1:ℝ)
  have e3 : deriv (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := deriv_const' (0:ℝ)
  refine ⟨fun x => (hasDerivAt_id' x).differentiableAt, ?_, ?_, fun x => ?_⟩
  · rw [e1]; exact differentiable_const _
  · rw [e1, e2]; exact differentiable_const _
  · rw [e1, e2, e3]; norm_num

def rr (ε t x : ℝ) : ℝ := √((x - t) ^ 2 + ε ^ 2)
def v0 (ε t x : ℝ) : ℝ := ((x - t) + rr ε t x) ^ 2 / 4
def v1 (ε t x : ℝ) : ℝ := ((x - t) + rr ε t x) ^ 2 / (2 * rr ε t x)
def v2 (ε t x : ℝ) : ℝ := 1 + 3 * (x - t) / (2 * rr ε t x) - (x - t) ^ 3 / (2 * rr ε t x ^ 3)
def v3 (ε t x : ℝ) : ℝ := 3 * (rr ε t x ^ 2 - (x - t) ^ 2) ^ 2 / (2 * rr ε t x ^ 5)

variable {ε t : ℝ}

theorem rr_pos (hε : 0 < ε) (x : ℝ) : 0 < rr ε t x := Real.sqrt_pos.mpr (by positivity)

theorem rr_ge (x : ℝ) : |x - t| ≤ rr ε t x := Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])

theorem rr_le (hε : 0 ≤ ε) (x : ℝ) : rr ε t x ≤ |x - t| + ε := by
  unfold rr
  rw [show |x - t| + ε = √((|x - t| + ε) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_abs (x - t), abs_nonneg (x - t)]

theorem hasDerivAt_rr (hε : 0 < ε) (x : ℝ) : HasDerivAt (rr ε t) ((x - t) / rr ε t x) x := by
  have h1 : HasDerivAt (fun y => (y - t) ^ 2 + ε ^ 2) (2 * (x - t)) x := by
    have := (((hasDerivAt_id' x).sub_const t).fun_pow 2).add_const (ε ^ 2)
    convert this using 1
    norm_num
  have h2 := h1.sqrt (by positivity : (x - t) ^ 2 + ε ^ 2 ≠ 0)
  have hp := rr_pos (t := t) hε x
  convert h2 using 1
  · rfl
  show (x - t) / rr ε t x = 2 * (x - t) / (2 * rr ε t x)
  rw [mul_div_mul_left _ _ two_ne_zero]

theorem hasDerivAt_v0 (hε : 0 < ε) (x : ℝ) : HasDerivAt (v0 ε t) (v1 ε t x) x := by
  have hr := hasDerivAt_rr (t := t) hε x
  have hp := rr_pos (t := t) hε x
  have := ((((hasDerivAt_id' x).sub_const t).add hr).fun_pow 2).div_const 4
  convert this using 1
  · funext y; rfl
  · unfold v1
    try simp only [Pi.add_apply, Pi.div_apply, Pi.sub_apply]
    norm_num
    field_simp
    try ring

theorem hasDerivAt_v1 (hε : 0 < ε) (x : ℝ) : HasDerivAt (v1 ε t) (v2 ε t x) x := by
  have hr := hasDerivAt_rr (t := t) hε x
  have hp := rr_pos (t := t) hε x
  have := ((((hasDerivAt_id' x).sub_const t).add hr).fun_pow 2).div (hr.const_mul 2) (by positivity)
  convert this using 1
  · funext y; rfl
  · unfold v2
    try simp only [Pi.add_apply, Pi.div_apply, Pi.sub_apply]
    norm_num
    field_simp
    try ring

theorem hasDerivAt_v2 (hε : 0 < ε) (x : ℝ) : HasDerivAt (v2 ε t) (v3 ε t x) x := by
  have hr := hasDerivAt_rr (t := t) hε x
  have hp := rr_pos (t := t) hε x
  have hz := (hasDerivAt_id' x).sub_const t
  have := ((((hz.const_mul 3).div (hr.const_mul 2) (by positivity)).const_add 1).sub
    ((hz.fun_pow 3).div ((hr.fun_pow 3).const_mul 2) (by positivity)))
  convert this using 1
  · funext y; rfl
  · unfold v3
    try simp only [Pi.add_apply, Pi.div_apply, Pi.sub_apply]
    norm_num
    field_simp
    try ring

theorem v1_nonneg (hε : 0 < ε) (x : ℝ) : 0 ≤ v1 ε t x :=
  div_nonneg (sq_nonneg _) (by have := rr_pos (t := t) hε x; positivity)

theorem v2_nonneg (hε : 0 < ε) (x : ℝ) : 0 ≤ v2 ε t x := by
  have hp := rr_pos (t := t) hε x
  have hg := rr_ge (ε := ε) (t := t) x
  have e : v2 ε t x = ((x - t) + rr ε t x) ^ 2 * (2 * rr ε t x - (x - t)) / (2 * rr ε t x ^ 3) := by
    unfold v2; field_simp; ring
  rw [e]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (sq_nonneg _)
  linarith [le_abs_self (x - t)]

theorem v3_nonneg (hε : 0 < ε) (x : ℝ) : 0 ≤ v3 ε t x :=
  div_nonneg (by positivity) (by have := rr_pos (t := t) hε x; positivity)

theorem U3_v0 (hε : 0 < ε) : U3 (v0 ε t) := by
  have d0 : deriv (v0 ε t) = v1 ε t := funext fun x => (hasDerivAt_v0 hε x).deriv
  have d1 : deriv (v1 ε t) = v2 ε t := funext fun x => (hasDerivAt_v1 hε x).deriv
  have d2 : deriv (v2 ε t) = v3 ε t := funext fun x => (hasDerivAt_v2 hε x).deriv
  refine ⟨fun x => (hasDerivAt_v0 hε x).differentiableAt, ?_, ?_, fun x => ?_⟩
  · rw [d0]; exact fun x => (hasDerivAt_v1 hε x).differentiableAt
  · rw [d0, d1]; exact fun x => (hasDerivAt_v2 hε x).differentiableAt
  · rw [d0, d1, d2]; exact ⟨v1_nonneg hε x, v2_nonneg hε x, v3_nonneg hε x⟩

theorem v0_bounds (hε : 0 < ε) (x : ℝ) :
    (max (x - t) 0) ^ 2 ≤ v0 ε t x ∧ v0 ε t x ≤ (max (x - t) 0) ^ 2 + ε * (|x - t| + ε) := by
  have hge := rr_ge (ε := ε) (t := t) x
  have hle := rr_le (t := t) hε.le x
  have hv : v0 ε t x = (((x - t) + rr ε t x) / 2) ^ 2 := by unfold v0; ring
  rw [hv]
  set z := x - t
  set r := rr ε t x
  have hm0 : 0 ≤ max z 0 := le_max_right _ _
  have hmz : max z 0 ≤ |z| := max_le (le_abs_self z) (abs_nonneg z)
  have h1 : max z 0 ≤ (z + r) / 2 := by
    apply max_le <;> linarith [le_abs_self z, neg_abs_le z]
  have h2 : (z + r) / 2 ≤ max z 0 + ε / 2 := by
    rcases le_total 0 z with hz | hz
    · have := abs_of_nonneg hz; have := max_eq_left hz; linarith
    · have := abs_of_nonpos hz; have := max_eq_right hz; linarith
  refine ⟨pow_le_pow_left₀ hm0 h1 2, ?_⟩
  have hprod : ((z + r) / 2 - max z 0) * ((z + r) / 2 + max z 0) ≤ (ε / 2) * (2 * |z| + ε / 2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith [sq_nonneg ε, abs_nonneg z]


/-- **`≤_3` for finitely supported laws gives the mean inequality and the stop-loss form.** -/
theorem le3_fmS {SF SG : Finset ℝ} {pF pG : ℝ → ℝ} (hF : ∀ x ∈ SF, 0 ≤ pF x)
    (hG : ∀ y ∈ SG, 0 ≤ pG y) (h : Le3Law (fmS SF pF id) (fmS SG pG id)) :
    ∑ x ∈ SF, pF x * x ≤ ∑ y ∈ SG, pG y * y ∧
    ∀ s : ℝ, ∑ x ∈ SF, pF x * (max (x - s) 0) ^ 2 ≤ ∑ y ∈ SG, pG y * (max (y - s) 0) ^ 2 := by
  have key : ∀ u, U3 u → ∑ x ∈ SF, pF x * u x ≤ ∑ y ∈ SG, pG y * u y := by
    intro u hu
    have := h u hu
    rwa [integral_fmS SF hF, integral_fmS SG hG] at this
  refine ⟨key _ U3_id, fun s => ?_⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = ∑ y ∈ SG, pG y * (|y - s| + 1) := ⟨_, rfl⟩
  have hB : 0 ≤ B := hBdef ▸ Finset.sum_nonneg fun y hy => mul_nonneg (hG y hy) (by positivity)
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨e, hedef⟩ : ∃ e, e = min 1 (η / (B + 1)) := ⟨_, rfl⟩
  have he : 0 < e := hedef ▸ lt_min one_pos (div_pos hη (by linarith))
  have he1 : e ≤ 1 := hedef ▸ min_le_left _ _
  have heB : e * B ≤ η := by
    have h1 : e ≤ η / (B + 1) := hedef ▸ min_le_right 1 (η / (B + 1))
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  have k := key _ (U3_v0 (t := s) he)
  have i1 : ∑ x ∈ SF, pF x * (max (x - s) 0) ^ 2 ≤ ∑ x ∈ SF, pF x * v0 e s x :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (v0_bounds (t := s) he x).1 (hF x hx)
  have i2 : ∑ y ∈ SG, pG y * v0 e s y ≤ ∑ y ∈ SG, pG y * (max (y - s) 0) ^ 2 + e * B := by
    rw [hBdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    have b := (v0_bounds (t := s) he y).2
    have hp := hG y hy
    have c1 : e * (|y - s| + e) ≤ e * (|y - s| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) he.le
    have c2 := mul_le_mul_of_nonneg_left b hp
    have c3 := mul_le_mul_of_nonneg_left c1 hp
    nlinarith
  linarith

end

end RMReach2
