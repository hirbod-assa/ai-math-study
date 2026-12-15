/-
J05-H1, role L1 (Lean checker): abstract steps of target T2 / P2 Theorem 1 (Jensen, t ∈ (1,2]),
5 Dec 2026.

Lean-checked here:
* `jensen_step`   : g convex on a convex set D ∋ yᵢ, θ ≥ 0, Σθ = 1  ⇒  g(Σθᵢyᵢ) ≤ Σθᵢ g(yᵢ)
                    (Mathlib `ConvexOn.map_sum_le`).
* `event_pointwise` : additionally g strictly decreasing on ℝ (g = 1/F), g c = t:
                    Σθᵢyᵢ < c  ⇒  t < Σθᵢ g(yᵢ).
* `event_inclusion` : the same as an inclusion of sets of outcomes ω (any type Ω).
* `prob_lower`    : for any measure P, P(Σθᵢ g(Yᵢ) > t) ≥ P(θᵀY < c)  (monotonicity).
* `quad_le_one`   : |R_ij| ≤ 1 (indeed R_ij ≤ 1 suffices), θ ≥ 0, Σθ = 1  ⇒  θᵀRθ ≤ 1 (σ_θ² ≤ 1).
* `cdf_scale`     : F monotone, c ≥ 0, 0 < σ ≤ 1  ⇒  F(c) ≤ F(c/σ).
* `c_nonneg`      : F strictly increasing with F 0 = 1/2 (symmetric margin), t ∈ (1,2],
                    F c = 1/t  ⇒  c ≥ 0 (the step "c = F⁻¹(1/t) ≥ 0 because t ≤ 2").
By hand (not Lean-checked): θᵀY =ᵈ σ_θ Y₁ for the elliptical family, hence P(θᵀY < c) = F(c/σ_θ);
convexity of 1/Φ and of 1/F for t_ν, ν ≥ 1; the strictness argument.
-/
import Mathlib

open Finset Set MeasureTheory

noncomputable section

namespace J05Jensen

theorem jensen_step {ι : Type*} (S : Finset ι) (θ y : ι → ℝ) (g : ℝ → ℝ) (D : Set ℝ)
    (hg : ConvexOn ℝ D g) (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1)
    (hy : ∀ i ∈ S, y i ∈ D) :
    g (∑ i ∈ S, θ i * y i) ≤ ∑ i ∈ S, θ i * g (y i) := by
  simpa [smul_eq_mul] using hg.map_sum_le hθ hsum hy

theorem event_pointwise {ι : Type*} (S : Finset ι) (θ y : ι → ℝ) (g : ℝ → ℝ) (c t : ℝ)
    (hg : ConvexOn ℝ univ g) (hanti : StrictAnti g) (hgc : g c = t)
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1)
    (hlt : ∑ i ∈ S, θ i * y i < c) :
    t < ∑ i ∈ S, θ i * g (y i) := by
  have h1 := jensen_step S θ y g univ hg hθ hsum (fun _ _ => mem_univ _)
  have h2 : g c < g (∑ i ∈ S, θ i * y i) := hanti hlt
  linarith

theorem event_inclusion {Ω ι : Type*} (S : Finset ι) (θ : ι → ℝ) (Y : ι → Ω → ℝ) (g : ℝ → ℝ)
    (c t : ℝ) (hg : ConvexOn ℝ univ g) (hanti : StrictAnti g) (hgc : g c = t)
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1) :
    {ω | ∑ i ∈ S, θ i * Y i ω < c} ⊆ {ω | t < ∑ i ∈ S, θ i * g (Y i ω)} :=
  fun ω hω => event_pointwise S θ (fun i => Y i ω) g c t hg hanti hgc hθ hsum hω

theorem prob_lower {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Finset ι)
    (θ : ι → ℝ) (Y : ι → Ω → ℝ) (g : ℝ → ℝ)
    (c t : ℝ) (hg : ConvexOn ℝ univ g) (hanti : StrictAnti g) (hgc : g c = t)
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1) :
    P {ω | ∑ i ∈ S, θ i * Y i ω < c} ≤ P {ω | t < ∑ i ∈ S, θ i * g (Y i ω)} :=
  measure_mono (event_inclusion S θ Y g c t hg hanti hgc hθ hsum)

theorem quad_le_one {ι : Type*} (S : Finset ι) (θ : ι → ℝ) (R : ι → ι → ℝ)
    (hR : ∀ i j, R i j ≤ 1) (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1) :
    ∑ i ∈ S, ∑ j ∈ S, θ i * θ j * R i j ≤ 1 := by
  calc ∑ i ∈ S, ∑ j ∈ S, θ i * θ j * R i j ≤ ∑ i ∈ S, ∑ j ∈ S, θ i * θ j := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        have := mul_nonneg (hθ i hi) (hθ j hj)
        nlinarith [hR i j]
    _ = 1 := by simp [← mul_sum, hsum]

theorem cdf_scale (F : ℝ → ℝ) (hF : Monotone F) (c σ : ℝ) (hc : 0 ≤ c) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) : F c ≤ F (c / σ) := by
  apply hF
  rw [le_div_iff₀ hσ0]
  nlinarith

theorem c_nonneg (F : ℝ → ℝ) (hF : StrictMono F) (hF0 : F 0 = 1/2) (t c : ℝ)
    (ht1 : 1 < t) (ht2 : t ≤ 2) (hc : F c = 1 / t) : 0 ≤ c := by
  by_contra h
  have h' : c < 0 := lt_of_not_ge h
  have := hF h'
  rw [hc, hF0] at this
  have : 1/2 ≤ 1/t := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  linarith

end J05Jensen

#print axioms J05Jensen.jensen_step
#print axioms J05Jensen.event_pointwise
#print axioms J05Jensen.event_inclusion
#print axioms J05Jensen.prob_lower
#print axioms J05Jensen.quad_le_one
#print axioms J05Jensen.cdf_scale
#print axioms J05Jensen.c_nonneg
