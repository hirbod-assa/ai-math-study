/-
J05-H1, role L1 (Lean checker): deterministic steps of the signed frailty theorem
(H5team/P2/P2-note.tex, Theorem 2, proof steps (i) and (ii)), 5 Dec 2026.

Lean-checked here (all hypotheses are in the statements):
* `det_step_line`   : supporting-line form.  k : ℝ → ℝ, s > 0, m ∈ ℝ with
      k x ≥ k s + m (x − s) for all x ≥ 0,   k x ≥ 1 for all x ≤ 0,
      k s − s m ≤ 1,   1 < k s.
  Then for weights θ ≥ 0 with Σθ = 1 and any y:  Σ θᵢ max(yᵢ,0) > s  ⇒  Σ θᵢ k(yᵢ) > k(s).
  (No convexity or monotonicity of k is needed beyond the supporting line.)
* `support_line_of_convex` : if k is convex on [0,∞) and s > 0, then m = k'_+(s)
      (Mathlib `derivWithin k (Ioi s) s`) gives a supporting line on [0,∞).
* `det_step_convex` : P2 Theorem 2 step (i) exactly as in the note: k convex on [0,∞),
      k ≥ 1 on (−∞,0], 1 < k(s), k(s) − s k'_+(s) ≤ 1  ⇒  the implication above.
* `perspective`     : λ k(s/λ) + 1 − λ ≥ k(s) for λ ∈ (0,1], from a supporting line with
      intercept k(s) − s m ≤ 1.
* `event_inclusion` : w > 0, w < Σθᵢ xᵢ⁺ / s  ⇒  Σθᵢ max(xᵢ/w,0) > s; with `det_step_convex`
      this gives {W < Σθᵢ Xᵢ⁺/s} ⊆ {Σθᵢ k(Xᵢ/W) > k(s)} pointwise (`frailty_event_inclusion`).
* `concave_step`    : F concave on [0,∞), xᵢ ≥ 0  ⇒  Σθᵢ F(xᵢ) ≤ F(Σθᵢ xᵢ)  (Jensen for F_W).
* `concave_step_integral` : the expectation form  Σθᵢ E F(Xᵢ⁺/s) ≤ E F(Σθᵢ Xᵢ⁺/s)
      for F measurable, concave on [0,∞), 0 ≤ F ≤ 1, on a probability space.
By hand (not Lean-checked): E F_W(Xᵢ⁺/s) = P(W < Xᵢ⁺/s) = P(Tᵢ > s) = 1/t, which uses
independence of W and X (Fubini) and the definition of k; and k convex for the t₁ copula.
-/
import Mathlib

open Finset Set MeasureTheory

noncomputable section

namespace J05Frailty

/-- Deterministic step, supporting-line form. -/
theorem det_step_line {ι : Type*} (S : Finset ι) (θ y : ι → ℝ) (k : ℝ → ℝ) (s m : ℝ)
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1)
    (hs : 0 < s)
    (hk1 : ∀ x, x ≤ 0 → 1 ≤ k x)
    (hsupp : ∀ x, 0 ≤ x → k s + m * (x - s) ≤ k x)
    (hint : k s - s * m ≤ 1) (hks : 1 < k s)
    (hy : s < ∑ i ∈ S, θ i * max (y i) 0) :
    k s < ∑ i ∈ S, θ i * k (y i) := by
  have hm : 0 < m := by
    by_contra h
    have h' : m ≤ 0 := le_of_not_gt h
    nlinarith
  -- termwise lower bound k(yᵢ) ≥ (k s − s m) + m · max(yᵢ,0)
  have hterm : ∀ i ∈ S, θ i * ((k s - s * m) + m * max (y i) 0) ≤ θ i * k (y i) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hθ i hi)
    rcases le_or_gt (y i) 0 with h | h
    · rw [max_eq_right h]; have := hk1 _ h; linarith
    · rw [max_eq_left h.le]; have := hsupp _ h.le; linarith
  have hsum2 : ∑ i ∈ S, θ i * ((k s - s * m) + m * max (y i) 0)
      = (k s - s * m) + m * ∑ i ∈ S, θ i * max (y i) 0 := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => by ring
  have := sum_le_sum hterm
  rw [hsum2] at this
  nlinarith

/-- A convex function on [0,∞) has the right derivative at s > 0 as a supporting slope. -/
theorem support_line_of_convex (k : ℝ → ℝ) (hk : ConvexOn ℝ (Ici 0) k) (s : ℝ) (hs : 0 < s) :
    ∀ x, 0 ≤ x → k s + derivWithin k (Ioi s) s * (x - s) ≤ k x := by
  intro x hx
  have hsi : s ∈ interior (Ici (0:ℝ)) := by rw [interior_Ici]; exact hs
  rcases lt_trichotomy x s with h | h | h
  · have h1 := hk.slope_le_leftDeriv_of_mem_interior (show x ∈ Ici (0:ℝ) from hx) hsi h
    have h2 := hk.leftDeriv_le_rightDeriv_of_mem_interior hsi
    have h3 : slope k x s ≤ derivWithin k (Ioi s) s := h1.trans h2
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h3
    nlinarith
  · subst h; simp
  · have h1 := hk.rightDeriv_le_slope_of_mem_interior hsi (show x ∈ Ici (0:ℝ) from hx) h
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    nlinarith

/-- P2 Theorem 2, step (i), with the note's hypotheses (k'_+ = right derivative). -/
theorem det_step_convex {ι : Type*} (S : Finset ι) (θ y : ι → ℝ) (k : ℝ → ℝ) (s : ℝ)
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1)
    (hs : 0 < s)
    (hconv : ConvexOn ℝ (Ici 0) k)
    (hk1 : ∀ x, x ≤ 0 → 1 ≤ k x) (hks : 1 < k s)
    (hint : k s - s * derivWithin k (Ioi s) s ≤ 1)
    (hy : s < ∑ i ∈ S, θ i * max (y i) 0) :
    k s < ∑ i ∈ S, θ i * k (y i) :=
  det_step_line S θ y k s _ hθ hsum hs hk1 (support_line_of_convex k hconv s hs) hint hks hy

/-- Perspective inequality from a supporting line. -/
theorem perspective (k : ℝ → ℝ) (s m l : ℝ) (hs : 0 ≤ s)
    (hsupp : ∀ x, 0 ≤ x → k s + m * (x - s) ≤ k x) (hint : k s - s * m ≤ 1)
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    k s ≤ l * k (s / l) + 1 - l := by
  have h := hsupp (s / l) (div_nonneg hs hl0.le)
  have h2 : l * (k s + m * (s / l - s)) ≤ l * k (s / l) := mul_le_mul_of_nonneg_left h hl0.le
  have hl : l * (s / l) = s := mul_div_cancel₀ s hl0.ne'
  have h3 : l * (k s + m * (s / l - s)) = l * k s + m * s * (1 - l) := by
    linear_combination m * hl
  rw [h3] at h2
  nlinarith

/-- Event inclusion, scalar part: w > 0 and w < Σθᵢxᵢ⁺/s give Σθᵢ (xᵢ/w)⁺ > s. -/
theorem event_inclusion {ι : Type*} (S : Finset ι) (θ x : ι → ℝ) (s w : ℝ)
    (hs : 0 < s) (hw : 0 < w)
    (h : w < (∑ i ∈ S, θ i * max (x i) 0) / s) :
    s < ∑ i ∈ S, θ i * max (x i / w) 0 := by
  have e : ∀ i ∈ S, θ i * max (x i / w) 0 = (θ i * max (x i) 0) / w := by
    intro i _
    rcases le_total (x i) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_right (div_nonpos_of_nonpos_of_nonneg hx hw.le)]; simp
    · rw [max_eq_left hx, max_eq_left (div_nonneg hx hw.le)]; ring
  rw [sum_congr rfl e, ← sum_div, lt_div_iff₀ hw]
  rw [lt_div_iff₀ hs] at h
  linarith

/-- {W < Σθᵢ Xᵢ⁺/s} ⊆ {Σθᵢ k(Xᵢ/W) > k(s)}, pointwise, under the hypotheses of step (i). -/
theorem frailty_event_inclusion {ι : Type*} (S : Finset ι) (θ x : ι → ℝ) (k : ℝ → ℝ) (s w : ℝ)
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1)
    (hs : 0 < s) (hw : 0 < w)
    (hconv : ConvexOn ℝ (Ici 0) k)
    (hk1 : ∀ x, x ≤ 0 → 1 ≤ k x) (hks : 1 < k s)
    (hint : k s - s * derivWithin k (Ioi s) s ≤ 1)
    (h : w < (∑ i ∈ S, θ i * max (x i) 0) / s) :
    k s < ∑ i ∈ S, θ i * k (x i / w) :=
  det_step_convex S θ (fun i => x i / w) k s hθ hsum hs hconv hk1 hks hint
    (event_inclusion S θ x s w hs hw h)

/-- Step (ii), pointwise: Jensen for a function concave on [0,∞). -/
theorem concave_step {ι : Type*} (S : Finset ι) (θ x : ι → ℝ) (F : ℝ → ℝ)
    (hF : ConcaveOn ℝ (Ici 0) F)
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1) (hx : ∀ i ∈ S, 0 ≤ x i) :
    ∑ i ∈ S, θ i * F (x i) ≤ F (∑ i ∈ S, θ i * x i) := by
  have := hF.le_map_sum hθ hsum (fun i hi => (show x i ∈ Ici (0:ℝ) from hx i hi))
  simpa [smul_eq_mul] using this

/-- Step (ii), expectation form. -/
theorem concave_step_integral {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Finset ι) (θ : ι → ℝ) (X : ι → Ω → ℝ) (F : ℝ → ℝ) (s : ℝ)
    (hs : 0 < s) (hF : ConcaveOn ℝ (Ici 0) F) (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    (hX : ∀ i, Measurable (X i))
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1) :
    ∑ i ∈ S, θ i * ∫ ω, F (max (X i ω) 0 / s) ∂P
      ≤ ∫ ω, F ((∑ i ∈ S, θ i * max (X i ω) 0) / s) ∂P := by
  have hint : ∀ g : Ω → ℝ, Measurable g → Integrable (fun ω => F (g ω)) P := by
    intro g hg
    refine Integrable.of_bound (hFm.comp hg).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]; exact hF1 _
  have hmi : ∀ i, Measurable (fun ω => max (X i ω) 0 / s) := fun i =>
    ((hX i).max measurable_const).div_const s
  have hL : ∑ i ∈ S, θ i * ∫ ω, F (max (X i ω) 0 / s) ∂P
      = ∫ ω, ∑ i ∈ S, θ i * F (max (X i ω) 0 / s) ∂P := by
    rw [integral_finsetSum _ (fun i _ => (hint _ (hmi i)).const_mul (θ i))]
    exact sum_congr rfl fun i _ => (integral_const_mul _ _).symm
  rw [hL]
  have hmS : Measurable (fun ω => (∑ i ∈ S, θ i * max (X i ω) 0) / s) :=
    (Finset.measurable_sum _ fun i _ => measurable_const.mul ((hX i).max measurable_const)).div_const s
  refine integral_mono (integrable_finsetSum _ fun i _ => (hint _ (hmi i)).const_mul (θ i))
    (hint _ hmS) fun ω => ?_
  have h := concave_step S θ (fun i => max (X i ω) 0 / s) F hF hθ hsum
    (fun i _ => div_nonneg (le_max_right _ _) hs.le)
  have e : ∑ i ∈ S, θ i * (max (X i ω) 0 / s) = (∑ i ∈ S, θ i * max (X i ω) 0) / s := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [e] at h
  exact h

end J05Frailty

#print axioms J05Frailty.det_step_line
#print axioms J05Frailty.support_line_of_convex
#print axioms J05Frailty.det_step_convex
#print axioms J05Frailty.perspective
#print axioms J05Frailty.event_inclusion
#print axioms J05Frailty.frailty_event_inclusion
#print axioms J05Frailty.concave_step
#print axioms J05Frailty.concave_step_integral
