/-
eq:layer:nec (APPROACH/claims/eq.tex, Theorem eq:layer:nec), file NecInvS (opus/nec):
"every inverse-S h satisfies (ND)", and the other hypotheses of the theorem.

Proof (proofs/eq.tex, "Every inverse-S h satisfies the hypotheses"): t0 ≥ τ, so h is convex on
[t0,1]. If h is affine on [0,t0] (slope k = h(t0)/t0 since h(0)=0) and the liminf is ≥ k, then for
every z ∈ (t0,1] the chord slope (h(z)-h(t0))/(z-t0) is ≥ every difference quotient at t0 with smaller
step, hence ≥ the liminf ≥ k; the three-slope criterion then shows h convex on [0,1], which the
definition of inverse-S excludes.
-/
import NecConc
import Mathlib.Analysis.Convex.Slope

open Set Filter
open scoped Topology

namespace LayerNec
open EqBase LayerOpus

variable {h : ℝ → ℝ}

/-- an inverse-S h satisfies the shape hypotheses of Theorem eq:layer:nec -/
theorem invS_hyps (hI : IsInvS h) :
    ContinuousOn h (Icc 0 1) ∧ (∃ τ ∈ Ioo (0:ℝ) 1, ConcaveOn ℝ (Icc 0 τ) h) ∧
      ¬ ConcaveOn ℝ (Icc 0 1) h := by
  obtain ⟨hc, ⟨τ, hτ, hcc, -⟩, hnc, -⟩ := hI
  exact ⟨hc, ⟨τ, hτ, hcc⟩, hnc⟩

/-- every inverse-S h ∈ H satisfies (ND) -/
theorem invS_ND (hw : IsWeight h) (hI : IsInvS h) : ND h := by
  obtain ⟨hc, ⟨τ, hτ, hτc, hτv⟩, hnc, hnv⟩ := hI
  obtain ⟨hτt, ht1, hcc, -⟩ := tConc_facts hc hτ hτc hnc
  unfold ND
  set t0 := tConc h with ht0
  have hpos : 0 < t0 := lt_of_lt_of_le hτ.1 hτt
  have hne : t0 ≠ 0 := hpos.ne'
  by_cases hA : IsAffineOn h (Icc 0 t0)
  swap
  · exact Or.inl hA
  refine Or.inr ⟨hA, ?_⟩
  by_contra hL
  push_neg at hL
  apply hnv
  obtain ⟨a, b, hab⟩ := hA
  have hb0 : b = 0 := by
    have := hab 0 ⟨le_rfl, hpos.le⟩
    rw [hw.zero] at this
    linarith
  set k := h t0 / t0 with hk
  have ha : a = k := by
    have := hab t0 ⟨hpos.le, le_rfl⟩
    rw [hk, this, hb0, add_zero, mul_div_cancel_right₀ _ hne]
  have hlin : ∀ z ∈ Icc 0 t0, h z = k * z := by
    intro z hz
    rw [hab z hz, hb0, ha, add_zero]
  have hcv : ConvexOn ℝ (Icc t0 1) h := hτv.subset (Icc_subset_Icc hτt le_rfl) (convex_Icc _ _)
  -- chord slopes from t0 are ≥ k
  have hslope : ∀ z, t0 < z → z ≤ 1 → k ≤ (h z - h t0) / (z - t0) := by
    intro z hz1 hz2
    have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ),
        (((h (t0 + ε) - h t0) / ε : ℝ) : EReal) ≤ (((h z - h t0) / (z - t0) : ℝ) : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < z - t0 by linarith)] with ε hε
      rw [EReal.coe_le_coe_iff]
      have := hcv.secant_mono (a := t0) (x := t0 + ε) (y := z) ⟨le_rfl, ht1.le⟩
        ⟨by linarith [hε.1], by linarith [hε.2]⟩ ⟨hz1.le, hz2⟩
        (ne_of_gt (by linarith [hε.1])) (ne_of_gt hz1) (by linarith [hε.2])
      simpa using this
    have hle := liminf_le_of_frequently_le' hev.frequently
    have := hL.trans hle
    exact EReal.coe_le_coe_iff.1 this
  have hz_ge : ∀ z, t0 ≤ z → z ≤ 1 → k * z ≤ h z := by
    intro z hz1 hz2
    rcases hz1.lt_or_eq with hz1 | hz1
    · have := hslope z hz1 hz2
      rw [le_div_iff₀ (by linarith)] at this
      have h2 := hlin t0 ⟨hpos.le, le_rfl⟩
      nlinarith
    · rw [← hz1, hlin t0 ⟨hpos.le, le_rfl⟩]
  refine convexOn_iff_slope_mono_adjacent.2 ⟨convex_Icc 0 1, ?_⟩
  intro x y z hx hz hxy hyz
  have hyx : 0 < y - x := by linarith
  have hzy : 0 < z - y := by linarith
  by_cases hzt : z ≤ t0
  · rw [hlin x ⟨hx.1, by linarith⟩, hlin y ⟨by linarith [hx.1], by linarith⟩, hlin z ⟨by linarith [hx.1], hzt⟩]
    have e1 : (k * y - k * x) / (y - x) = k := by rw [div_eq_iff hyx.ne']; ring
    have e2 : (k * z - k * y) / (z - y) = k := by rw [div_eq_iff hzy.ne']; ring
    rw [e1, e2]
  push_neg at hzt
  by_cases hxt : t0 ≤ x
  · exact hcv.slope_mono_adjacent ⟨hxt, hx.2⟩ ⟨by linarith, hz.2⟩ hxy hyz
  push_neg at hxt
  -- x < t0 < z
  have hrhs : k ≤ (h z - h y) / (z - y) := by
    by_cases hyt : y ≤ t0
    · rw [le_div_iff₀ hzy, hlin y ⟨by linarith [hx.1], hyt⟩]
      have := hz_ge z hzt.le hz.2
      linarith
    · push_neg at hyt
      have h1 := hslope y hyt (by linarith [hz.2])
      have h2 := hcv.slope_mono_adjacent ⟨le_rfl, ht1.le⟩ ⟨by linarith, hz.2⟩ hyt hyz
      linarith
  by_cases hyt : y ≤ t0
  · have hxy_eq : (h y - h x) / (y - x) = k := by
      rw [hlin x ⟨hx.1, hxt.le⟩, hlin y ⟨by linarith [hx.1], hyt⟩]
      rw [div_eq_iff hyx.ne']; ring
    rw [hxy_eq]; exact hrhs
  · push_neg at hyt
    -- slope(x,y) is an average of k and s1 = slope(t0,y) ≥ k, so ≤ s1 ≤ slope(y,z)
    set s1 := (h y - h t0) / (y - t0) with hs1
    have hyt0 : 0 < y - t0 := by linarith
    have hks1 : k ≤ s1 := hslope y hyt (by linarith [hz.2])
    have hs1z : s1 ≤ (h z - h y) / (z - y) :=
      hcv.slope_mono_adjacent ⟨le_rfl, ht1.le⟩ ⟨by linarith, hz.2⟩ hyt hyz
    have hxy' : (h y - h x) / (y - x) ≤ s1 := by
      rw [div_le_iff₀ hyx, hlin x ⟨hx.1, hxt.le⟩]
      have hhy : h y = h t0 + s1 * (y - t0) := by
        rw [hs1, div_mul_cancel₀ _ hyt0.ne']; ring
      have h2 := hlin t0 ⟨hpos.le, le_rfl⟩
      rw [hhy, h2]
      have := mul_le_mul_of_nonneg_right hks1 (by linarith : (0:ℝ) ≤ t0 - x)
      linarith
    linarith

end LayerNec
