/-
ri:Hr (Proposition "the weights must be P(a)", APPROACH/claims/ri.tex l.146-152; proof APPROACH/proofs/ri.tex
l.369-385).

Statement in words. For r_w > 0 not all equal, H_r(γ) = Σ_w r_w γ_w log γ_w - (r·γ) log(r·γ) is a non-Shannon
UPS generator with interior optimal rule P(a|w) ∝ α(a) e^{u(a,w)/r_w}, α(a) = Σ_v r_v μ_v P(a|v) / Σ_v r_v μ_v;
so Theorem ri:T3a fails if P(a) is replaced by arbitrary state-independent weights.

Lean (imports the modules ri2/lib/RiCore (behavioural framework and first-order condition `foc_rev` of the
earlier LP-B2 checks, verbatim) and ri2/lib/RiT1a):
  * `Hr r x = Σ_w r_w (x_w log x_w) - (Σ_w r_w x_w) log(Σ_w r_w x_w)` (Real.log 0 = 0, so 0 log 0 = 0).
  * UPS generator: continuous and strictly convex on the closed simplex (`Hr_continuousOn`, `Hr_strictConvex`);
    also differentiable on the open simplex (`Hr_diff`), so it satisfies (H).
  * Non-Shannon (`Hr_not_shannon`): if r is not constant, there are NO κ, c (any sign of κ) with
    H_r = κ Σ_w γ_w log γ_w + Σ_w c_w γ_w on the closed simplex; every n ≥ 2.
  * Interior optimal rule (`Hr_rule`): in every decision problem (any finite action set Fin m, interior prior)
    and for every optimal policy whose positive-weight posteriors are interior, for all actions a and states w,
    P(a|w) = α(a) e^{u(a,w)/r_w} / Σ_b α(b) e^{u(b,w)/r_w} with α(a) = Σ_v r_v μ_v P(a|v) / Σ_v r_v μ_v.
    (Pr, Optimal, Policy as in the earlier checks: P(a|w) = μ_w^{-1} Σ_{k: act k = a} p_k γ_k(w).)
  * `Hr_weights_rule`: the consequence stated after "so": the state-w choice probabilities are a function of
    (u(·,w), α) only, i.e. property (i) of Theorem ri:T3a holds with the weights α in place of P(a), although
    H_r is not Shannon.
  * `F_Hr`: ∂_w Ĥ_r(x) = r_w log(x_w / r·x) on the open simplex (F of the framework, = ∂_w Ĥ).
Differences: none.
-/
import RiT1a

open Finset Filter Topology

noncomputable section
namespace RiHr
open LPB2 RiT1a

variable {n : ℕ}

def Hr (r : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ w, r w * (x w * Real.log (x w)) - (∑ w, r w * x w) * Real.log (∑ w, r w * x w)

lemma convex_Delta (n : ℕ) : Convex ℝ (Δ n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun w => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 w; have := hy.1 w; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2]
    linarith

/-- `r·x > 0` on the closed simplex -/
lemma rdot_pos {r : Fin n → ℝ} (hr : ∀ w, 0 < r w) {x : Fin n → ℝ} (hx : x ∈ Δ n) :
    0 < ∑ w, r w * x w := by
  have hne : ∃ w, 0 < x w := by
    by_contra h; push_neg at h
    have : ∑ w, x w ≤ 0 := Finset.sum_nonpos (fun w _ => h w)
    linarith [hx.2]
  obtain ⟨w0, hw0⟩ := hne
  have hle : r w0 * x w0 ≤ ∑ w, r w * x w :=
    Finset.single_le_sum (fun w _ => mul_nonneg (hr w).le (hx.1 w)) (Finset.mem_univ w0)
  linarith [mul_pos (hr w0) hw0]

/-- `H_r` as a sum of perspectives of `t log t` minus a linear function -/
lemma Hr_persp {r : Fin n → ℝ} (hr : ∀ w, 0 < r w) {x : Fin n → ℝ} (hx : x ∈ Δ n) :
    Hr r x = ∑ w, ((∑ v, r v * x v) * ((r w * x w / ∑ v, r v * x v) *
        Real.log (r w * x w / ∑ v, r v * x v))) - ∑ w, (r w * Real.log (r w)) * x w := by
  set R := ∑ v, r v * x v with hR
  have hRp : 0 < R := rdot_pos hr hx
  have hterm : ∀ w, R * ((r w * x w / R) * Real.log (r w * x w / R)) =
      r w * (x w * Real.log (x w)) + (r w * Real.log (r w)) * x w - r w * x w * Real.log R := by
    intro w
    rcases (hx.1 w).lt_or_eq with h | h
    · rw [Real.log_div (mul_pos (hr w) h).ne' hRp.ne', Real.log_mul (hr w).ne' h.ne']
      field_simp
      ring
    · rw [← h]; simp
  simp only [Hr, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← hR, ← Finset.sum_mul]
  ring

theorem Hr_strictConvex {r : Fin n → ℝ} (hr : ∀ w, 0 < r w) : StrictConvexOn ℝ (Δ n) (Hr r) := by
  refine ⟨convex_Delta n, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Δ n := convex_Delta n hx hy ha.le hb.le hab
  rw [Hr_persp hr hx, Hr_persp hr hy, Hr_persp hr hz]
  set Rx := ∑ v, r v * x v with hRx
  set Ry := ∑ v, r v * y v with hRy
  have hRxp : 0 < Rx := rdot_pos hr hx
  have hRyp : 0 < Ry := rdot_pos hr hy
  have hRz : ∑ v, r v * (a • x + b • y) v = a * Rx + b * Ry := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hRx, hRy, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => by ring)
  rw [hRz]
  set Rz := a * Rx + b * Ry with hRzdef
  have hRzp : 0 < Rz := by positivity
  set l := a * Rx / Rz
  set m := b * Ry / Rz
  have hl : 0 < l := by positivity
  have hm : 0 < m := by positivity
  have hlm : l + m = 1 := by
    have : l + m = (a * Rx + b * Ry) / Rz := by simp only [l, m]; ring
    rw [this, ← hRzdef, div_self hRzp.ne']
  -- per-coordinate perspective inequality
  have hp : ∀ w, 0 ≤ r w * x w / Rx := fun w => div_nonneg (mul_nonneg (hr w).le (hx.1 w)) hRxp.le
  have hq : ∀ w, 0 ≤ r w * y w / Ry := fun w => div_nonneg (mul_nonneg (hr w).le (hy.1 w)) hRyp.le
  have harg : ∀ w, r w * (a • x + b • y) w / Rz = l * (r w * x w / Rx) + m * (r w * y w / Ry) := by
    intro w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, l, m]
    field_simp
  have hle : ∀ w, Rz * ((r w * (a • x + b • y) w / Rz) * Real.log (r w * (a • x + b • y) w / Rz)) ≤
      a * (Rx * ((r w * x w / Rx) * Real.log (r w * x w / Rx))) +
      b * (Ry * ((r w * y w / Ry) * Real.log (r w * y w / Ry))) := by
    intro w
    rw [harg w]
    have := Real.convexOn_mul_log.2 (show r w * x w / Rx ∈ Set.Ici (0:ℝ) from hp w)
      (show r w * y w / Ry ∈ Set.Ici (0:ℝ) from hq w) hl.le hm.le hlm
    simp only [smul_eq_mul] at this
    have := mul_le_mul_of_nonneg_left this hRzp.le
    have e : Rz * (l * (r w * x w / Rx * Real.log (r w * x w / Rx)) +
        m * (r w * y w / Ry * Real.log (r w * y w / Ry))) =
        a * (Rx * ((r w * x w / Rx) * Real.log (r w * x w / Rx))) +
        b * (Ry * ((r w * y w / Ry) * Real.log (r w * y w / Ry))) := by
      simp only [l, m]; field_simp
    linarith
  -- a coordinate where the normalised points differ
  obtain ⟨w0, hw0⟩ : ∃ w, r w * x w / Rx ≠ r w * y w / Ry := by
    by_contra h; push_neg at h
    apply hxy
    have hprop : ∀ w, x w = (Rx / Ry) * y w := by
      intro w
      have := h w
      field_simp at this
      have hrw := (hr w).ne'
      have : r w * (x w * Ry) = r w * (Rx * y w) := by linarith
      have := mul_left_cancel₀ hrw this
      field_simp; linarith
    have hsum : Rx / Ry = 1 := by
      have := hx.2
      simp only [hprop, ← Finset.mul_sum, hy.2, mul_one] at this
      exact this
    funext w; rw [hprop w, hsum, one_mul]
  have hlt : Rz * ((r w0 * (a • x + b • y) w0 / Rz) * Real.log (r w0 * (a • x + b • y) w0 / Rz)) <
      a * (Rx * ((r w0 * x w0 / Rx) * Real.log (r w0 * x w0 / Rx))) +
      b * (Ry * ((r w0 * y w0 / Ry) * Real.log (r w0 * y w0 / Ry))) := by
    rw [harg w0]
    have := Real.strictConvexOn_mul_log.2 (show r w0 * x w0 / Rx ∈ Set.Ici (0:ℝ) from hp w0)
      (show r w0 * y w0 / Ry ∈ Set.Ici (0:ℝ) from hq w0) hw0 hl hm hlm
    simp only [smul_eq_mul] at this
    have := mul_lt_mul_of_pos_left this hRzp
    have e : Rz * (l * (r w0 * x w0 / Rx * Real.log (r w0 * x w0 / Rx)) +
        m * (r w0 * y w0 / Ry * Real.log (r w0 * y w0 / Ry))) =
        a * (Rx * ((r w0 * x w0 / Rx) * Real.log (r w0 * x w0 / Rx))) +
        b * (Ry * ((r w0 * y w0 / Ry) * Real.log (r w0 * y w0 / Ry))) := by
      simp only [l, m]; field_simp
    linarith
  have hsum : ∑ w, Rz * ((r w * (a • x + b • y) w / Rz) * Real.log (r w * (a • x + b • y) w / Rz)) <
      ∑ w, (a * (Rx * ((r w * x w / Rx) * Real.log (r w * x w / Rx))) +
        b * (Ry * ((r w * y w / Ry) * Real.log (r w * y w / Ry)))) :=
    Finset.sum_lt_sum (fun w _ => hle w) ⟨w0, Finset.mem_univ _, hlt⟩
  have hlinz : ∑ w, (r w * Real.log (r w)) * (a • x + b • y) w =
      a * ∑ w, (r w * Real.log (r w)) * x w + b * ∑ w, (r w * Real.log (r w)) * y w := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => by ring)
  rw [hlinz, smul_eq_mul, smul_eq_mul]
  have hsplit : ∑ w, (a * (Rx * ((r w * x w / Rx) * Real.log (r w * x w / Rx))) +
        b * (Ry * ((r w * y w / Ry) * Real.log (r w * y w / Ry)))) =
      a * ∑ w, (Rx * ((r w * x w / Rx) * Real.log (r w * x w / Rx))) +
        b * ∑ w, (Ry * ((r w * y w / Ry) * Real.log (r w * y w / Ry))) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  linarith

theorem Hr_continuousOn (r : Fin n → ℝ) : ContinuousOn (Hr r) (Δ n) := by
  have : Continuous (Hr r) := by
    unfold Hr
    have h1 : ∀ w : Fin n, Continuous (fun x : Fin n → ℝ => x w * Real.log (x w)) :=
      fun w => Real.continuous_mul_log.comp (continuous_apply w)
    have h2 : Continuous (fun x : Fin n → ℝ => ∑ w, r w * x w) := by fun_prop
    have h3 : Continuous (fun x : Fin n → ℝ => (∑ w, r w * x w) * Real.log (∑ w, r w * x w)) :=
      Real.continuous_mul_log.comp h2
    exact (continuous_finsetSum _ (fun w _ => (h1 w).const_mul (r w))).sub h3
  exact this.continuousOn

theorem Hr_diff {r : Fin n → ℝ} (hr : ∀ w, 0 < r w) : DiffOnS (Hr r) := by
  refine ⟨{x | ∀ w, 0 < x w} ∩ {x | 0 < ∑ w, r w * x w}, ?_, fun x hx => ⟨hx.1, rdot_pos hr (S_sub_Δ hx)⟩,
    Hr r, ?_, fun _ _ => rfl⟩
  · have : {x : Fin n → ℝ | ∀ w, 0 < x w} = ⋂ w, {x | 0 < x w} := by ext; simp
    rw [this]
    exact (isOpen_iInter_of_finite (fun w => isOpen_lt continuous_const (continuous_apply w))).inter
      (isOpen_lt continuous_const (by fun_prop))
  · intro x hx
    have hx' : ∀ w, 0 < x w := hx.1
    have h1 : ∀ w, DifferentiableAt ℝ (fun x : Fin n → ℝ => r w * (x w * Real.log (x w))) x := by
      intro w
      have ha : DifferentiableAt ℝ (fun x : Fin n → ℝ => x w) x := differentiableAt_apply w x
      exact (ha.mul (ha.log (hx' w).ne')).const_mul _
    have hR : DifferentiableAt ℝ (fun x : Fin n → ℝ => ∑ w, r w * x w) x := by fun_prop
    have hRp : 0 < ∑ w, r w * x w := hx.2
    have h2 := hR.mul (hR.log hRp.ne')
    have h3 := (DifferentiableAt.sum (u := Finset.univ) (fun w _ => h1 w)).sub h2
    have h4 : DifferentiableAt ℝ (Hr r) x := by
      convert h3 using 1
      funext y; simp only [Hr, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]
    exact h4.differentiableWithinAt


/-! ### Non-Shannon -/

/-- the edge point `s e_v + (1-s) e_w` -/
def Ed (v w : Fin n) (s : ℝ) : Fin n → ℝ := fun u => if u = v then s else if u = w then 1 - s else 0

theorem Hr_not_shannon {r : Fin n → ℝ} (hr : ∀ w, 0 < r w) {v w : Fin n} (hvw : v ≠ w)
    (hne : r v ≠ r w) :
    ¬ ∃ κ : ℝ, ∃ c : Fin n → ℝ, ∀ x ∈ Δ n, Hr r x = κ * ∑ u, x u * Real.log (x u) + ∑ u, c u * x u := by
  rintro ⟨κ, c, hS⟩
  have hEv : ∀ s, Ed v w s v = s := fun s => by simp [Ed]
  have hEw : ∀ s, Ed v w s w = 1 - s := fun s => by simp [Ed, Ne.symm hvw]
  have hEo : ∀ s u, u ≠ v ∧ u ≠ w → Ed v w s u = 0 := fun s u hu => by simp [Ed, hu.1, hu.2]
  have hsum : ∀ (f : ℝ → ℝ) (g : Fin n → ℝ → ℝ), (∀ u, g u 0 = 0) → ∀ s,
      ∑ u, g u (Ed v w s u) = g v s + g w (1 - s) := by
    intro f g hg s
    rw [Fintype.sum_eq_add v w hvw (fun u hu => by rw [hEo s u hu, hg])]
    rw [hEv, hEw]
  have hmem : ∀ s ∈ Set.Icc (0:ℝ) 1, Ed v w s ∈ Δ n := by
    intro s hs
    refine ⟨fun u => ?_, ?_⟩
    · simp only [Ed]; split_ifs
      · exact hs.1
      · linarith [hs.2]
      · exact le_refl 0
    · have := hsum id (fun _ t => t) (fun _ => rfl) s
      rw [this]; ring
  set A := r v - κ
  set B := r w - κ
  set C := r v - r w
  have hAB : B = A - C := by simp only [A, B, C]; ring
  set R : ℝ → ℝ := fun s => r v * s + r w * (1 - s) with hR
  -- the identity on the edge
  have hedge : ∀ s ∈ Set.Icc (0:ℝ) 1,
      r v * (s * Real.log s) + r w * ((1 - s) * Real.log (1 - s)) - R s * Real.log (R s) -
        (κ * (s * Real.log s + (1 - s) * Real.log (1 - s)) + (c v * s + c w * (1 - s))) = 0 := by
    intro s hs
    have h := hS _ (hmem s hs)
    simp only [Hr] at h
    rw [hsum id (fun u t => r u * (t * Real.log t)) (fun _ => by simp) s,
      hsum id (fun u t => r u * t) (fun _ => by simp) s,
      hsum id (fun _ t => t * Real.log t) (fun _ => by simp) s,
      hsum id (fun u t => c u * t) (fun _ => by simp) s] at h
    simp only [hR]; linarith
  have hRpos : ∀ s ∈ Set.Ioo (0:ℝ) 1, 0 < R s := by
    intro s hs; simp only [hR]
    have := hr v; have := hr w; nlinarith [hs.1, hs.2]
  -- first derivative
  set G1 : ℝ → ℝ := fun s => A * (Real.log s + 1) - B * (Real.log (1 - s) + 1) - C * (Real.log (R s) + 1)
    - c v + c w with hG1
  have hRd : ∀ s, HasDerivAt R C s := by
    intro s
    have := ((hasDerivAt_id' s).const_mul (r v)).add (((hasDerivAt_id' s).const_sub 1).const_mul (r w))
    convert this using 1; simp only [C]; ring
  have hxlog : ∀ s, 0 < s → HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log s + 1) s := by
    intro s hs
    have := (hasDerivAt_id' s).mul (Real.hasDerivAt_log hs.ne')
    convert this using 1; field_simp
  have hG1z : ∀ s ∈ Set.Ioo (0:ℝ) 1, G1 s = 0 := by
    intro s hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hb : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - s) + 1)) s := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub 1
      have := (hxlog (1 - s) h1s).comp s h1
      exact this.congr_deriv (by ring)
    have hc : HasDerivAt (fun t => R t * Real.log (R t)) (C * (Real.log (R s) + 1)) s := by
      have := (hxlog (R s) (hRpos s hs)).comp s (hRd s)
      exact this.congr_deriv (by ring)
    have hlin : HasDerivAt (fun t : ℝ => c v * t + c w * (1 - t)) (c v - c w) s := by
      have := ((hasDerivAt_id' s).const_mul (c v)).add (((hasDerivAt_id' s).const_sub 1).const_mul (c w))
      convert this using 1; ring
    have hg := ((((hxlog s hs.1).const_mul (r v)).add (hb.const_mul (r w))).sub hc).sub
      ((((hxlog s hs.1).add hb).const_mul κ).add hlin)
    have hg0 : HasDerivAt (fun t : ℝ => r v * (t * Real.log t) + r w * ((1 - t) * Real.log (1 - t)) -
        R t * Real.log (R t) - (κ * (t * Real.log t + (1 - t) * Real.log (1 - t)) +
        (c v * t + c w * (1 - t)))) 0 s := by
      refine (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact hedge t ⟨ht.1.le, ht.2.le⟩
    have := hg.unique hg0
    simp only [hG1, A, B]
    linarith
  -- second derivative
  have hG2z : ∀ s ∈ Set.Ioo (0:ℝ) 1, A / s + B / (1 - s) - C * C / R s = 0 := by
    intro s hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hl1 := Real.hasDerivAt_log hs.1.ne'
    have hl2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - s)⁻¹ * (-1)) s :=
      (Real.hasDerivAt_log h1s.ne').comp s (by simpa using (hasDerivAt_id s).const_sub 1)
    have hl3 : HasDerivAt (fun t => Real.log (R t)) ((R s)⁻¹ * C) s :=
      (Real.hasDerivAt_log (hRpos s hs).ne').comp s (hRd s)
    have hd := ((((hl1.add_const 1).const_mul A).sub ((hl2.add_const 1).const_mul B)).sub
      ((hl3.add_const 1).const_mul C)).sub_const (c v) |>.add_const (c w)
    have hd0 : HasDerivAt G1 0 s := by
      refine (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact hG1z t ht
    have := hd.unique hd0
    have e : A * s⁻¹ - B * ((1 - s)⁻¹ * -1) - C * ((R s)⁻¹ * C) = A / s + B / (1 - s) - C * C / R s := by
      field_simp; ring
    linarith
  -- the polynomial identity
  have hpoly : ∀ s ∈ Set.Ioo (0:ℝ) 1, A * r w + (-A * r w + A * C + B * r w - C ^ 2) * s = 0 := by
    intro s hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have h := hG2z s hs
    have hRs := hRpos s hs
    have hR' : R s = r w + C * s := by simp only [hR, C]; ring
    rw [hR'] at h hRs
    have hpos : 0 < s * (1 - s) * (r w + C * s) := mul_pos (mul_pos hs.1 h1s) hRs
    have hne : r w + C * s ≠ 0 := hRs.ne'
    have hs0 : s ≠ 0 := hs.1.ne'
    have h1s0 : 1 - s ≠ 0 := h1s.ne'
    have hkey : A * (1 - s) * (r w + C * s) + B * s * (r w + C * s) - C ^ 2 * s * (1 - s) = 0 := by
      generalize hRv : r w + C * s = Rv at h hne
      have e1 : A / s * (s * (1 - s) * Rv) = A * (1 - s) * Rv := by field_simp
      have e2 : B / (1 - s) * (s * (1 - s) * Rv) = B * s * Rv := by field_simp
      have e3 : C * C / Rv * (s * (1 - s) * Rv) = C ^ 2 * s * (1 - s) := by field_simp
      have : (A / s + B / (1 - s) - C * C / Rv) * (s * (1 - s) * Rv) = 0 := by rw [h, zero_mul]
      rw [sub_mul, add_mul, e1, e2, e3] at this
      exact this
    rw [hAB] at hkey ⊢
    linear_combination hkey
  have h1 := hpoly (1/4) ⟨by norm_num, by norm_num⟩
  have h3 := hpoly (3/4) ⟨by norm_num, by norm_num⟩
  have hp0 : A * r w = 0 := by linarith
  have hA : A = 0 := by
    rcases mul_eq_zero.mp hp0 with h | h
    · exact h
    · exact absurd h (hr w).ne'
  have hp1 : -A * r w + A * C + B * r w - C ^ 2 = 0 := by linarith
  rw [hA, hAB, hA] at hp1
  have hC : C * r v = 0 := by
    have : r v = r w + C := by simp only [C]; ring
    rw [this]; linarith
  rcases mul_eq_zero.mp hC with h | h
  · exact hne (by simp only [C] at h; linarith)
  · exact absurd h (hr v).ne'

/-! ### The interior optimal rule -/

lemma D_Hr {r : Fin n → ℝ} (hr : ∀ w, 0 < r w) {x : Fin n → ℝ} (hx : x ∈ S n) (w v : Fin n) :
    D (Hr r) w v x = r w * Real.log (x w) - r v * Real.log (x v) -
      (r w - r v) * Real.log (∑ u, r u * x u) := by
  have hRp : 0 < ∑ u, r u * x u := rdot_pos hr (S_sub_Δ hx)
  have hl : ∀ u, HasDerivAt (fun t : ℝ => (x + t • e w v) u) (e w v u) 0 := by
    intro u
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e w v u)).const_add (x u)
  have hterm : ∀ u, HasDerivAt (fun t : ℝ => r u * ((x + t • e w v) u * Real.log ((x + t • e w v) u)))
      (r u * (e w v u * (Real.log (x u) + 1))) 0 := by
    intro u
    have hpv : (x + (0:ℝ) • e w v) u = x u := by simp
    have hlog := (hl u).log (by rw [hpv]; exact (hx.1 u).ne')
    have := ((hl u).mul hlog).const_mul (r u)
    convert this using 1
    rw [hpv]; field_simp [(hx.1 u).ne'] <;> ring
  have hR : HasDerivAt (fun t : ℝ => ∑ u, r u * (x + t • e w v) u) (∑ u, r u * e w v u) 0 := by
    have := HasDerivAt.sum (u := Finset.univ) (fun u _ => (hl u).const_mul (r u))
    convert this using 1; funext t; simp [Finset.sum_apply]
  have hR0 : ∑ u, r u * (x + (0:ℝ) • e w v) u = ∑ u, r u * x u := by simp
  have hRlog := hR.log (by rw [hR0]; exact hRp.ne')
  have hRR := hR.mul hRlog
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun u _ => hterm u)
  have htot := hsum.sub hRR
  have hfun : (fun t : ℝ => Hr r (x + t • e w v)) = ((∑ u ∈ Finset.univ, fun t : ℝ =>
      r u * ((x + t • e w v) u * Real.log ((x + t • e w v) u))) -
      (fun t => ∑ u, r u * (x + t • e w v) u) * fun t => Real.log (∑ u, r u * (x + t • e w v) u)) := by
    funext t; simp [Hr, Finset.sum_apply]
  unfold D
  rw [hfun, htot.deriv, hR0]
  have e1 : ∑ u, r u * (e w v u * (Real.log (x u) + 1)) = r w * (Real.log (x w) + 1) - r v * (Real.log (x v) + 1) := by
    have := sum_mul_e (fun u => r u * (Real.log (x u) + 1)) w v
    rw [← this]; refine Finset.sum_congr rfl (fun u _ => by ring)
  have e2 : ∑ u, r u * e w v u = r w - r v := sum_mul_e r w v
  rw [e1, e2]
  field_simp
  ring

theorem F_Hr {r : Fin n → ℝ} (hr : ∀ w, 0 < r w) {x : Fin n → ℝ} (hx : x ∈ S n) (w : Fin n) :
    F (Hr r) w x = r w * Real.log (x w / ∑ u, r u * x u) := by
  have hRp : 0 < ∑ u, r u * x u := rdot_pos hr (S_sub_Δ hx)
  set R := ∑ u, r u * x u with hR
  have hs := hx.2
  unfold F
  simp only [D_Hr hr hx]
  have hsplit : ∑ v, x v * (r w * Real.log (x w) - r v * Real.log (x v) - (r w - r v) * Real.log R) =
      ∑ v, x v * (r w * Real.log (x w)) - ∑ v, x v * (r v * Real.log (x v)) -
        ∑ v, x v * ((r w - r v) * Real.log R) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have a1 : ∑ v, x v * (r w * Real.log (x w)) = r w * Real.log (x w) := by
    rw [← Finset.sum_mul, hs, one_mul]
  have a2 : ∑ v, x v * (r v * Real.log (x v)) = ∑ v, r v * (x v * Real.log (x v)) :=
    Finset.sum_congr rfl (fun v _ => by ring)
  have a3 : ∑ v, x v * ((r w - r v) * Real.log R) = r w * Real.log R - R * Real.log R := by
    have : ∀ v, x v * ((r w - r v) * Real.log R) = r w * Real.log R * x v - (r v * x v) * Real.log R := by
      intro v; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs, mul_one]
    rw [← hR]
  rw [hsplit, a1, a2, a3, Real.log_div (hx.1 w).ne' hRp.ne']
  simp only [Hr]
  rw [← hR]
  ring

/-- the weights `α(a) = Σ_v r_v μ_v P(a|v) / Σ_v r_v μ_v` -/
def alpha {m : ℕ} (r : Fin n → ℝ) (μ : Fin n → ℝ) (π : Policy n m) (a : Fin m) : ℝ :=
  (∑ v, r v * μ v * Pr μ π a v) / ∑ v, r v * μ v

lemma sum_Pr {m : ℕ} {μ : Fin n → ℝ} {π : Policy n m} (hπ : Feasible μ π) (hμ : μ ∈ S n) (w : Fin n) :
    ∑ a, Pr μ π a w = 1 := by
  simp only [Pr, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have : ∀ k : Fin π.K, (∑ a, if π.act k = a then π.p k * π.γ k w else 0) = π.p k * π.γ k w := by
    intro k; simp
  simp only [this]
  have hm := congrFun hπ.2.2.2 w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm
  rw [hm, div_self (hμ.1 w).ne']

lemma Pr_zero {m : ℕ} {μ : Fin n → ℝ} {π : Policy n m} (hπ : Feasible μ π) {a : Fin m}
    (ha : Pa π a = 0) (w : Fin n) : Pr μ π a w = 0 := by
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ (if π.act k = a then π.p k else 0) :=
    fun k _ => by split_ifs <;> simp [hπ.1 k]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp ha
  simp only [Pr]
  rw [Finset.sum_eq_zero (fun k _ => ?_), zero_div]
  split_ifs with hk
  · have := hz k (Finset.mem_univ _); simp [hk] at this; rw [this, zero_mul]
  · rfl

/-- **The interior optimal rule** of `H_r`. -/
theorem Hr_rule {r : Fin n → ℝ} (hr : ∀ w, 0 < r w) {m : ℕ} {μ : Fin n → ℝ} (hμ : μ ∈ S n)
    {u : Fin m → Fin n → ℝ} {π : Policy n m} (hopt : Optimal (Hr r) μ u π)
    (hint : ∀ k, 0 < π.p k → π.γ k ∈ S n) (a : Fin m) (w : Fin n) :
    Pr μ π a w = alpha r μ π a * Real.exp (u a w / r w) /
      ∑ b, alpha r μ π b * Real.exp (u b w / r w) := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; have := hμ.2; simp at this
    · exact h
  have hconv := Hr_strictConvex hr
  have hreg : CkOnS 1 (Hr r) := ckOnS1_of_diff hn hconv.convexOn (Hr_diff hr)
  obtain ⟨θ, hθ⟩ := foc_rev hconv hreg hμ hopt hint
  have hπ := hopt.1
  have hPa0 : ∀ b, 0 ≤ Pa π b := fun b => Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hπ.1 k])
  set Rb : Fin m → ℝ := fun b => ∑ v, r v * rev μ π b v with hRb
  set β : Fin m → ℝ := fun b => if 0 < Pa π b then Pa π b * Rb b else 0 with hβ
  set K : Fin n → ℝ := fun v => Real.exp (-θ v / r v) / μ v with hK
  -- the rule up to normalisation
  have hform : ∀ b v, Pr μ π b v = β b * Real.exp (u b v / r v) * K v := by
    intro b v
    by_cases hb : 0 < Pa π b
    · obtain ⟨hrevS, hrev⟩ := hθ b hb
      have hRbp : 0 < Rb b := rdot_pos hr (S_sub_Δ hrevS)
      have h1 := hrev v
      rw [F_Hr hr hrevS] at h1
      have hlog : Real.log (rev μ π b v / Rb b) = (u b v - θ v) / r v := by
        field_simp [(hr v).ne']; linarith
      have hrevv : rev μ π b v = Rb b * Real.exp ((u b v - θ v) / r v) := by
        have := Real.exp_log (div_pos (hrevS.1 v) hRbp)
        rw [hlog] at this
        field_simp at this ⊢; linarith
      have hPr : Pr μ π b v = Pa π b * rev μ π b v / μ v := by
        simp only [rev]; field_simp [(hμ.1 v).ne', hb.ne']
      rw [hPr, hrevv]
      simp only [hβ, if_pos hb, hK]
      have : Real.exp ((u b v - θ v) / r v) = Real.exp (u b v / r v) * Real.exp (-θ v / r v) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; field_simp
    · have hb0 : Pa π b = 0 := le_antisymm (not_lt.mp hb) (hPa0 b)
      rw [Pr_zero hπ hb0]
      simp [hβ, hb]
  -- the weights α are proportional to β
  have hrμ : 0 < ∑ v, r v * μ v := rdot_pos hr (S_sub_Δ hμ)
  have halpha : ∀ b, alpha r μ π b = β b / ∑ v, r v * μ v := by
    intro b
    simp only [alpha]
    congr 1
    by_cases hb : 0 < Pa π b
    · simp only [hβ, if_pos hb, hRb, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp only [rev]; field_simp [(hμ.1 v).ne', hb.ne']
    · have hb0 : Pa π b = 0 := le_antisymm (not_lt.mp hb) (hPa0 b)
      simp [hβ, hb, Pr_zero hπ hb0]
  -- normalisation
  have hnorm : (∑ b, β b * Real.exp (u b w / r w)) * K w = 1 := by
    rw [← sum_Pr hπ hμ w, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun b _ => (hform b w).symm)
  have hKpos : 0 < K w := div_pos (Real.exp_pos _) (hμ.1 w)
  have hden : ∑ b, β b * Real.exp (u b w / r w) ≠ 0 := by
    intro h; rw [h, zero_mul] at hnorm; exact zero_ne_one hnorm
  simp only [halpha]
  rw [hform a w]
  have e : ∑ b, β b / (∑ v, r v * μ v) * Real.exp (u b w / r w) =
      (∑ b, β b * Real.exp (u b w / r w)) / ∑ v, r v * μ v := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun b _ => by ring)
  rw [e]
  field_simp
  have h2 : β a * K w * ∑ x, β x * Real.exp (u x w / r w) = β a := by
    rw [mul_assoc, mul_comm (K w), hnorm, mul_one]
  linarith [h2]

/-- the consequence: P(·|w) is a function of (u(·,w), α) alone — property (i) of Theorem ri:T3a with the
weights α in place of P(a) — while `H_r` is not Shannon (for non-constant r). -/
theorem Hr_weights_rule {r : Fin n → ℝ} (hr : ∀ w, 0 < r w) (m : ℕ) :
    ∃ rule : Fin n → (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ,
      ∀ (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m), μ ∈ S n → Optimal (Hr r) μ u π →
        (∀ k, 0 < π.p k → π.γ k ∈ S n) →
        ∀ w a, Pr μ π a w = rule w (fun b => u b w) (alpha r μ π) a :=
  ⟨fun w uw α a => α a * Real.exp (uw a / r w) / ∑ b, α b * Real.exp (uw b / r w),
   fun μ u π hμ hopt hint w a => Hr_rule hr hμ hopt hint a w⟩

/-- **Proposition ri:Hr**, all parts together. -/
theorem Hr_prop {r : Fin n → ℝ} (hr : ∀ w, 0 < r w) {v w : Fin n} (hvw : v ≠ w) (hne : r v ≠ r w) :
    (StrictConvexOn ℝ (Δ n) (Hr r) ∧ ContinuousOn (Hr r) (Δ n) ∧ DiffOnS (Hr r)) ∧
    (¬ ∃ κ : ℝ, ∃ c : Fin n → ℝ, ∀ x ∈ Δ n, Hr r x = κ * ∑ u, x u * Real.log (x u) + ∑ u, c u * x u) ∧
    (∀ (m : ℕ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m), μ ∈ S n →
      Optimal (Hr r) μ u π → (∀ k, 0 < π.p k → π.γ k ∈ S n) → ∀ a w',
      Pr μ π a w' = alpha r μ π a * Real.exp (u a w' / r w') /
        ∑ b, alpha r μ π b * Real.exp (u b w' / r w')) :=
  ⟨⟨Hr_strictConvex hr, Hr_continuousOn r, Hr_diff hr⟩, Hr_not_shannon hr hvw hne,
   fun _ _ _ _ hμ hopt hint a w' => Hr_rule hr hμ hopt hint a w'⟩

end RiHr

#print axioms RiHr.Hr_prop
#print axioms RiHr.Hr_weights_rule
#print axioms RiHr.F_Hr

