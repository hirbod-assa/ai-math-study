/-
eq:layer:cex, part (ii), last clause: "this includes C^1 distortions that are not S-shaped".
The document's example (APPROACH/proofs/eq.tex, proof of Proposition eq:layer:cex (ii)):
  h(t) = (4/3) t²                                              on [0,1/2],
  h(t) = 1/3 + (4/3)(t - 1/2) + (1/20)(1 - cos 4π(t - 1/2))   on [1/2,1].
Document: "It is increasing and C^1, convex on [0,5/8], concave on [5/8,7/8], convex on [7/8,1]; hence
S-shaped for no t0. The function equal to h on [0,1/2] and to its tangent at 1/2 afterwards is convex
and below h, so h equals its envelope on [0,1/2]; the identity holds for every n ≥ 2."

(b) Lean objects:
* `hc` : the function above, as a function ℝ → ℝ (first formula for t ≤ 1/2, second for t > 1/2).
* `fc` : (4/3) t² for t ≤ 1/2, then the tangent line 1/3 + (4/3)(t - 1/2) (document's minorant).
* `dc` : the derivative, (8/3) t for t ≤ 1/2, 4/3 + (π/5) sin 4π(t - 1/2) for t > 1/2.
* S-shaped (claims file, Definitions: "continuous, convex on [0,t0] and concave on [t0,1] for some
  t0 ∈ [0,1]")                                                     -> `IsSShaped`.
* "h equals its convex envelope on [0,1/n]"                        -> as in LayerCexII (`convEnv`).

Proved:
* `hc_weight`     : hc ∈ H (nondecreasing on [0,1], hc 0 = 0, hc 1 = 1).
* `hc_hasDeriv`, `dc_continuous`, `hc_C1` : hc is C^1 on ℝ (ContDiff ℝ 1), with derivative dc.
* `hc_continuousOn` : hc is continuous on [0,1].
* `fc_convex`, `fc_le`, `fc_eq` : fc is convex, fc ≤ hc, fc = hc on [0,1/2].
* `hc_env`        : for every n ≥ 2, hc equals its convex envelope on [0,1/n].
* `hc_not_SShaped`: hc is not S-shaped (if t0 ≥ 7/8, convexity on [0,t0] fails at 5/8, 3/4, 7/8; if
  t0 < 7/8, concavity on [t0,1] fails at 7/8, 15/16, 1).
* `hc_identity`, `hc_identity_sInf` : the layer identity for hc, every n ≥ 2, every bounded X ≥ 0, given
  a uniform U independent of X (from LayerCexII.identity).

(c) Differences: the three shape statements "convex on [0,5/8], concave on [5/8,7/8], convex on
[7/8,1]" are not formalised; they only serve the document to show "not S-shaped", which is proved
directly. Everything the claim asserts about the example is proved.
-/
import LayerCexII
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set EqBase Real

namespace LayerCexCos

/-- second piece of the example, on all of ℝ -/
noncomputable def pc (t : ℝ) : ℝ := 1/3 + 4/3 * (t - 1/2) + 1/20 * (1 - cos (4 * π * (t - 1/2)))

/-- the example `h` -/
noncomputable def hc (t : ℝ) : ℝ := if t ≤ 1/2 then 4/3 * t ^ 2 else pc t

/-- its derivative -/
noncomputable def dc (t : ℝ) : ℝ := if t ≤ 1/2 then 8/3 * t else 4/3 + π / 5 * sin (4 * π * (t - 1/2))

/-- the convex minorant: `hc` on `[0,1/2]`, then the tangent at `1/2` -/
noncomputable def fc (t : ℝ) : ℝ := if t ≤ 1/2 then 4/3 * t ^ 2 else 1/3 + 4/3 * (t - 1/2)

/-- S-shaped, as in the claims file -/
def IsSShaped (h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Icc 0 1) ∧ ∃ t0 ∈ Icc (0:ℝ) 1, ConvexOn ℝ (Icc 0 t0) h ∧ ConcaveOn ℝ (Icc t0 1) h

lemma hc_le {t : ℝ} (h : t ≤ 1/2) : hc t = 4/3 * t ^ 2 := by unfold hc; exact if_pos h
lemma hc_gt {t : ℝ} (h : 1/2 < t) : hc t = pc t := by unfold hc; exact if_neg (not_le.2 h)
lemma dc_le {t : ℝ} (h : t ≤ 1/2) : dc t = 8/3 * t := by unfold dc; exact if_pos h
lemma dc_gt {t : ℝ} (h : 1/2 < t) : dc t = 4/3 + π / 5 * sin (4 * π * (t - 1/2)) := by
  unfold dc; exact if_neg (not_le.2 h)
lemma fc_le' {t : ℝ} (h : t ≤ 1/2) : fc t = 4/3 * t ^ 2 := by unfold fc; exact if_pos h
lemma fc_gt {t : ℝ} (h : 1/2 < t) : fc t = 1/3 + 4/3 * (t - 1/2) := by unfold fc; exact if_neg (not_le.2 h)

/-! ## Derivatives -/

lemma pc_hasDeriv (t : ℝ) : HasDerivAt pc (4/3 + π / 5 * sin (4 * π * (t - 1/2))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 4 * π * (t - 1/2)) (4 * π * 1) t :=
    ((hasDerivAt_id t).sub_const (1/2)).const_mul (4 * π)
  have h2 := ((h1.cos).const_sub 1).const_mul (1/20 : ℝ)
  have h3 := (((hasDerivAt_id t).sub_const (1/2)).const_mul (4/3 : ℝ)).const_add (1/3 : ℝ)
  have h4 := h3.add h2
  convert h4 using 1
  · funext x; simp only [pc, Pi.add_apply, id]
  · ring

lemma pc_half : pc (1/2) = 1/3 := by simp [pc]

lemma sq_hasDeriv (t : ℝ) : HasDerivAt (fun t : ℝ => 4/3 * t ^ 2) (8/3 * t) t := by
  have := ((hasDerivAt_pow 2 t).const_mul (4/3 : ℝ))
  convert this using 1; ring

theorem hc_hasDeriv (t : ℝ) : HasDerivAt hc (dc t) t := by
  rcases lt_trichotomy t (1/2) with ht | rfl | ht
  · have e : hc =ᶠ[nhds t] fun t : ℝ => 4/3 * t ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with y hy
      exact hc_le (le_of_lt (mem_Iio.1 hy))
    rw [dc_le ht.le]
    exact (sq_hasDeriv t).congr_of_eventuallyEq e
  · have hl : HasDerivWithinAt hc (8/3 * (1/2 : ℝ)) (Iic (1/2)) (1/2) :=
      (sq_hasDeriv (1/2)).hasDerivWithinAt.congr (fun y hy => hc_le (mem_Iic.1 hy)) (hc_le le_rfl)
    have hr : HasDerivWithinAt hc (8/3 * (1/2 : ℝ)) (Ici (1/2)) (1/2) := by
      have := (pc_hasDeriv (1/2)).hasDerivWithinAt (s := Ici (1/2))
      rw [show (4:ℝ)/3 + π / 5 * sin (4 * π * (1/2 - 1/2)) = 8/3 * (1/2) by simp; norm_num] at this
      have h12 : hc (1/2) = pc (1/2) := by rw [hc_le le_rfl, pc_half]; norm_num
      refine this.congr (fun y hy => ?_) h12
      rcases eq_or_lt_of_le (mem_Ici.1 hy) with h | h
      · rw [← h]; exact h12
      · exact hc_gt h
    have := hl.union hr
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    rwa [dc_le le_rfl]
  · have e : hc =ᶠ[nhds t] pc := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact hc_gt (mem_Ioi.1 hy)
    rw [dc_gt ht]
    exact (pc_hasDeriv t).congr_of_eventuallyEq e

theorem dc_continuous : Continuous dc := by
  unfold dc
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  rw [hx]
  simp; norm_num

/-- the example is `C^1` -/
theorem hc_C1 : ContDiff ℝ 1 hc := by
  have hd : deriv hc = dc := funext fun t => (hc_hasDeriv t).deriv
  rw [contDiff_one_iff_deriv, hd]
  exact ⟨fun t => (hc_hasDeriv t).differentiableAt, dc_continuous⟩

theorem hc_continuousOn : ContinuousOn hc (Icc 0 1) :=
  (hc_C1.continuous).continuousOn

/-! ## `hc ∈ H` -/

lemma pc_mono : Monotone pc := by
  refine monotone_of_hasDerivAt_nonneg pc_hasDeriv (fun t => ?_)
  have h1 := neg_one_le_sin (4 * π * (t - 1/2))
  have h2 := pi_le_four
  have h3 := pi_pos
  show (0:ℝ) ≤ 4/3 + π / 5 * sin (4 * π * (t - 1/2))
  nlinarith

theorem hc_weight : IsWeight hc where
  mono := by
    intro x hx y hy hxy
    unfold hc
    by_cases hy2 : y ≤ 1/2
    · rw [if_pos (hxy.trans hy2), if_pos hy2]; nlinarith [hx.1]
    · rw [if_neg hy2]
      by_cases hx2 : x ≤ 1/2
      · rw [if_pos hx2]
        have := pc_mono (le_of_lt (not_le.1 hy2))
        rw [pc_half] at this
        nlinarith [hx.1]
      · rw [if_neg hx2]; exact pc_mono hxy
  zero := by simp [hc]
  one := by
    have e : 4 * π * (1 - 1/2) = 2 * π := by ring
    rw [hc_gt (by norm_num), pc, e, cos_two_pi]; norm_num

/-! ## The convex minorant -/

/-- tangent-line criterion for convexity -/
lemma convexOn_of_tangent {S : Set ℝ} (hS : Convex ℝ S) {f d : ℝ → ℝ}
    (h : ∀ z ∈ S, ∀ t ∈ S, f z + d z * (t - z) ≤ f t) : ConvexOn ℝ S f := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  set z := a • x + b • y
  have hz : z ∈ S := hS hx hy ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (h z hz x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (h z hz y hy) hb
  have key : a * (f z + d z * (x - z)) + b * (f z + d z * (y - z)) = f z := by
    have hb' : b = 1 - a := by linarith
    simp only [z, smul_eq_mul]; subst hb'; ring
  simp only [smul_eq_mul]
  linarith

theorem fc_convex : ConvexOn ℝ univ fc := by
  refine convexOn_of_tangent convex_univ (d := fun z => if z ≤ 1/2 then 8/3 * z else 4/3)
    (fun z _ t _ => ?_)
  by_cases hz : z ≤ 1/2 <;> by_cases ht : t ≤ 1/2
  · rw [fc_le' hz, fc_le' ht, if_pos hz]; nlinarith [sq_nonneg (t - z)]
  · have ht' : 1/2 < t := not_le.1 ht
    rw [fc_le' hz, fc_gt ht', if_pos hz]
    nlinarith [sq_nonneg (t - z), mul_le_mul_of_nonneg_left (by linarith : (0:ℝ) ≤ t - 1/2)
      (by linarith : (0:ℝ) ≤ 1/2 - z)]
  · rw [fc_gt (not_le.1 hz), fc_le' ht, if_neg hz]; nlinarith [sq_nonneg (t - 1/2)]
  · rw [fc_gt (not_le.1 hz), fc_gt (not_le.1 ht), if_neg hz]; linarith

theorem fc_le (t : ℝ) : fc t ≤ hc t := by
  by_cases ht : t ≤ 1/2
  · rw [fc_le' ht, hc_le ht]
  · rw [fc_gt (not_le.1 ht), hc_gt (not_le.1 ht), pc]
    nlinarith [cos_le_one (4 * π * (t - 1/2))]

theorem fc_eq {t : ℝ} (ht : t ≤ 1/2) : fc t = hc t := by rw [fc_le' ht, hc_le ht]

/-- for every `n ≥ 2`, `hc` equals its convex envelope on `[0,1/n]` -/
theorem hc_env {n : ℕ} (hn : 2 ≤ n) : ∀ s ∈ Icc (0:ℝ) (1 / n), LayerCexII.convEnv hc s = hc s := by
  intro s hs
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 / (n:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
  have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  refine le_antisymm (LayerCexII.convEnv_le hc_weight hs1) ?_
  rw [← fc_eq (by linarith [hs.2] : s ≤ 1/2)]
  exact LayerCexII.le_convEnv hs1 (fc_convex.subset (subset_univ _) (convex_Icc 0 1))
    (fun x _ => fc_le x)

/-! ## Not S-shaped -/

lemma hc_58 : hc (5/8) = 11/20 := by
  have e : 4 * π * (5/8 - 1/2) = π / 2 := by ring
  rw [hc_gt (by norm_num), pc, e, cos_pi_div_two]; norm_num

lemma hc_34 : hc (3/4) = 23/30 := by
  have e : 4 * π * (3/4 - 1/2) = π := by ring
  rw [hc_gt (by norm_num), pc, e, cos_pi]; norm_num

lemma hc_78 : hc (7/8) = 53/60 := by
  have e : 4 * π * (7/8 - 1/2) = π / 2 + π := by ring
  rw [hc_gt (by norm_num), pc, e, cos_add_pi, cos_pi_div_two]; norm_num

lemma hc_1516 : hc (15/16) = 116/120 - √2 / 40 := by
  have e : 4 * π * (15/16 - 1/2) = 2 * π - π / 4 := by ring
  rw [hc_gt (by norm_num), pc, e, cos_two_pi_sub, cos_pi_div_four]; ring

lemma hc_one : hc 1 = 1 := hc_weight.one

theorem hc_not_SShaped : ¬ IsSShaped hc := by
  rintro ⟨-, t0, ht0, hcv, hcc⟩
  by_cases h : 7/8 ≤ t0
  · have k := hcv.2 (⟨by norm_num, by linarith⟩ : (5/8:ℝ) ∈ Icc 0 t0)
      (⟨by norm_num, h⟩ : (7/8:ℝ) ∈ Icc 0 t0) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at k
    rw [show (1/2:ℝ) * (5/8) + 1/2 * (7/8) = 3/4 by norm_num, hc_34, hc_58, hc_78] at k
    norm_num at k
  · have h' : t0 < 7/8 := not_le.1 h
    have k := hcc.2 (⟨h'.le, by norm_num⟩ : (7/8:ℝ) ∈ Icc t0 1)
      (⟨by linarith, le_rfl⟩ : (1:ℝ) ∈ Icc t0 1) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at k
    rw [show (1/2:ℝ) * (7/8) + 1/2 * 1 = 15/16 by norm_num, hc_1516, hc_78, hc_one] at k
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-! ## The identity for the example -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The cosine example satisfies (ii)**: for every `n ≥ 2` and bounded `X ≥ 0` (with a uniform `U`
independent of `X`), the least allocation cost is `ρ_{□^n hc}(X)`. -/
theorem hc_identity {n : ℕ} (hn : 2 ≤ n) {X U : Ω → ℝ} {M : ℝ} (hXm : Measurable X)
    (hX0 : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M) (hUm : Measurable U)
    (hind : ProbabilityTheory.IndepFun X U μ) (hU : μ.map U = volume.restrict (Ico 0 1)) :
    IsLeast (LayerCexII.costs μ n hc X) (rho μ (LayerCexII.boxn n hc) X) :=
  LayerCexII.identity hn hc_weight (hc_env hn) hXm hX0 hXM hUm hind hU

theorem hc_identity_sInf {n : ℕ} (hn : 2 ≤ n) {X U : Ω → ℝ} {M : ℝ} (hXm : Measurable X)
    (hX0 : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M) (hUm : Measurable U)
    (hind : ProbabilityTheory.IndepFun X U μ) (hU : μ.map U = volume.restrict (Ico 0 1)) :
    LayerCexII.boxRho μ n hc X = rho μ (LayerCexII.boxn n hc) X :=
  LayerCexII.identity_sInf hn hc_weight (hc_env hn) hXm hX0 hXM hUm hind hU

/-- summary: `hc` is a `C^1` member of `H`, continuous, not S-shaped, and equals its convex envelope on
`[0,1/n]` for every `n ≥ 2` -/
theorem hc_summary :
    IsWeight hc ∧ ContDiff ℝ 1 hc ∧ ContinuousOn hc (Icc 0 1) ∧ ¬ IsSShaped hc ∧
      ∀ n : ℕ, 2 ≤ n → ∀ s ∈ Icc (0:ℝ) (1 / n), LayerCexII.convEnv hc s = hc s :=
  ⟨hc_weight, hc_C1, hc_continuousOn, hc_not_SShaped, fun _ hn => hc_env hn⟩

end LayerCexCos

#print axioms LayerCexCos.hc_summary
#print axioms LayerCexCos.hc_identity
#print axioms LayerCexCos.hc_identity_sInf
