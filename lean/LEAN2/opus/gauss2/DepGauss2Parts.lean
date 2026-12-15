/-
dep:gauss:thm (APPROACH/claims/dep.tex, label dep:gauss:thm) -- Lean status after opus/gauss2:
PARTIAL.

PROVED (axioms propext, Classical.choice, Quot.sound only; no sorry, no native_decide):
  * part (i) in full (from opus/gauss, modules copied byte-identical): `PartI`.
  * part (ii), FIRST SENTENCE in full: `PartII_tail` -- for every `ρ ∈ (0,1)` and `a ∈ (0,1)`
    there is a finite `t₀` with (W) at every level `t > t₀`, for `Z ∼ multivariateGaussian 0 (R2 ρ)`
    (Mathlib's N(0,R)), weights `w2 a = (a, 1-a)`, `Φ = cdf (gaussianReal 0 1)`.
    (Theorem `dep_gauss_ii_tail`, module DepGaussTail; no hypothesis assumes a conclusion.)

NOT PROVED: part (ii) second sentence (`PartII_region`: the region ρ ∈ (0,0.75], a ∈ [0.01,0.99]
and the point (0.9, 1/2)), part (iii) (`PartIII`), part (iv) (`PartIV`).  These rest on
interval-arithmetic certificates; see progress.txt for the measured obstacle.

Modules (build order): DepGaussPhi, DepGaussCore, DepGaussPartI, DepGaussN2,
dep_gauss_thm_parts (these five copied byte-identical from opus/gauss), DepGaussLaw2,
DepGaussTail1D, DepGaussBeta, DepGaussTail, DepGauss2Parts.
-/
import dep_gauss_thm_parts
import DepGaussTail

open MeasureTheory ProbabilityTheory Set

namespace DepGauss

/-- **dep:gauss:thm (ii), first sentence**, as the formal target `PartII_tail` of
dep_gauss_thm_parts.lean. -/
theorem partII_tail_holds : PartII_tail := by
  intro ρ a h0 h1 ha0 ha1
  obtain ⟨t₀, ht⟩ := dep_gauss_ii_tail ρ a h0 h1 ha0 ha1
  exact ⟨t₀, fun t ht₀ _ => ht t ht₀⟩

/-- **Bundle of what is proved of dep:gauss:thm** after opus/gauss2: part (i) and the first
sentence of part (ii). -/
theorem dep_gauss2_thm_parts : PartI ∧ PartII_tail := ⟨partI_holds, partII_tail_holds⟩

/-- Explicit form of (ii), first sentence: for `ρ, a ∈ (0,1)` there is `t₀` such that for every
`t > t₀`, `1/t < P(a/Φ(Z₁) + (1-a)/Φ(Z₂) > t)` with `(Z₁,Z₂) ∼ N(0, [[1,ρ],[ρ,1]])`. -/
theorem dep_gauss_ii_tail_explicit (ρ a : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (ha0 : 0 < a)
    (ha1 : a < 1) :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ < t →
      1 / t < (multivariateGaussian 0 !![1, ρ; ρ, 1]).real
        {z : EuclideanSpace ℝ (Fin 2) |
          t < a * (1 / cdf (gaussianReal 0 1) (z 0)) +
            (1 - a) * (1 / cdf (gaussianReal 0 1) (z 1))} := by
  obtain ⟨t₀, ht⟩ := dep_gauss_ii_tail ρ a h0 h1 ha0 ha1
  refine ⟨t₀, fun t htt => ?_⟩
  have h := ht t htt
  unfold WAt at h
  simpa [R2, w2, Fin.sum_univ_two] using h

end DepGauss

#print axioms DepGauss.dep_gauss2_thm_parts
#print axioms DepGauss.partII_tail_holds
#print axioms DepGauss.dep_gauss_ii_tail
#print axioms DepGauss.dep_gauss_ii_tail_explicit
#print axioms DepGauss.partI_holds
#print axioms DepGauss.dep_gauss_part_i
#print axioms DepGauss.law2_eq_map
#print axioms DepGauss.law2_lintegral
#print axioms DepGauss.O_bound
#print axioms DepGauss.T_bound
#print axioms DepGauss.J0_gt
#print axioms DepGauss.exists_delta
#print axioms DepGauss.subst1D
#print axioms DepGauss.upper1D
