/-
`dep:gauss:thm` claims strict Pareto(1) tail dominance for Gaussian copulas
in the listed ranges. Part (iii) lists an upper bound on the first weight.

Lean uses a probability measure `μ` and reciprocal second margin `V₂`.
`hPareto` is the Pareto(1) survival identity of that margin in the document.
At weights (0,1) the Gaussian dependence cancels algebraically. The result
refutes the unqualified weight range in (iii). If the positive-weight
condition in (W) is inherited, the endpoint is already excluded.
For (i), g represents the reciprocal normal CDF; its convexity and
monotonicity are hypotheses of the Jensen event comparison. The
covariance theorem checks strict reduction of the projected variance.
Gaussian distribution identities and the certificates remain unchecked.
-/
import Mathlib

open MeasureTheory

theorem dep_gauss_zero_weight {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V₁ V₂ : Ω → ℝ)
    (hPareto : ∀ t : ℝ, 1 < t → μ {x | V₂ x > t} = ENNReal.ofReal (1 / t)) :
    ∀ t : ℝ, 1 < t →
      ¬ ENNReal.ofReal (1 / t) < μ {x | 0 * V₁ x + (1 - 0) * V₂ x > t} := by
  intro t ht
  simp [hPareto t ht]

#print axioms dep_gauss_zero_weight

open scoped BigOperators

theorem dep_gauss_jensen_event {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (Z : ι → Ω → ℝ) (θ : ι → ℝ) (g : ℝ → ℝ) (c : ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hd : StrictAnti g)
    (hθ : ∀ i, 0 ≤ θ i) (hs : ∑ i, θ i = 1) :
    μ {ω | (∑ i, θ i * Z i ω) < c} ≤ μ {ω | g c < ∑ i, θ i * g (Z i ω)} := by
  apply measure_mono
  intro ω hω
  have h := hg.map_sum_le (t := Finset.univ) (w := θ) (p := fun i => Z i ω)
    (fun i _ => hθ i) hs (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  exact (hd hω).trans_le h

theorem dep_gauss_variance_lt_one {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (R : ι → ι → ℝ) (hθ : ∀ i, 0 ≤ θ i) (hs : ∑ i, θ i = 1)
    (hR : ∀ i j, R i j ≤ 1) (i j : ι)
    (hi : 0 < θ i) (hj : 0 < θ j) (hij : R i j < 1) :
    (∑ a, ∑ b, θ a * θ b * R a b) < 1 := by
  classical
  have hm (a b : ι) : θ a * θ b * R a b ≤ θ a * θ b :=
    mul_le_of_le_one_right (mul_nonneg (hθ a) (hθ b)) (hR a b)
  have hinner : ∑ b, θ i * θ b * R i b < ∑ b, θ i * θ b := by
    exact Finset.sum_lt_sum (fun b _ => hm i b)
      ⟨j, Finset.mem_univ _, mul_lt_of_lt_one_right (mul_pos hi hj) hij⟩
  have houter : (∑ a, ∑ b, θ a * θ b * R a b) < ∑ a, ∑ b, θ a * θ b :=
    Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum (fun b _ => hm a b))
      ⟨i, Finset.mem_univ _, hinner⟩
  simpa only [← Finset.mul_sum, ← Finset.sum_mul, hs, mul_one] using houter

#print axioms dep_gauss_jensen_event
#print axioms dep_gauss_variance_lt_one
