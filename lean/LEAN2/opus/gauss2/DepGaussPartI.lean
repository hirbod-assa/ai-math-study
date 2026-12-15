/-
dep:gauss:thm (dep.tex, label dep:gauss:thm), Lean status: part (i) in full.

Setting (dep.tex, Section dep:gauss): `Z ∼ N(0,R)` with `R` a correlation matrix (positive
semidefinite, unit diagonal), `U_i = Φ(Z_i)`, `V_i = 1/U_i`; (W) at level `t` for weights `θ` is
`P(∑ θ_i V_i > t) > 1/t`, required for `θ_i ≥ 0`, `∑ θ_i = 1`, with two positive weights
`θ_i, θ_j > 0` having `R_ij < 1`.

Modelling: the law of `Z` is Mathlib's `multivariateGaussian 0 R` on `EuclideanSpace ℝ ι`
(any finite index type `ι`, `n = card ι`), `Φ = cdf (gaussianReal 0 1)`.  Part (i) is proved
both for that law (`dep_gauss_part_i`) and for any random vector `Z` on any probability space
with `HasLaw Z (multivariateGaussian 0 R) P` (`dep_gauss_part_i_rv`).

The bundle and the formal statements of (ii)-(iv) are in dep_gauss_thm_parts.lean.
-/
import DepGaussCore

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace DepGauss

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inequality (W) at level `t` for the law `ν` of `Z` and weights `θ`:
`P(∑ θ_i / Φ(Z_i) > t) > 1/t`. -/
def WAt (ν : Measure (EuclideanSpace ℝ ι)) (θ : ι → ℝ) (t : ℝ) : Prop :=
  1 / t < ν.real {z | t < ∑ i, θ i * (1 / cdf (gaussianReal 0 1) (z i))}

/-- Hypotheses on the weights in (W). -/
def AdmissibleWeights (R : Matrix ι ι ℝ) (θ : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧ ∃ i j, 0 < θ i ∧ 0 < θ j ∧ R i j < 1

/-- Correlation matrix: positive semidefinite with unit diagonal. -/
def IsCorrelationMatrix (R : Matrix ι ι ℝ) : Prop := R.PosSemidef ∧ ∀ i, R i i = 1

theorem part_i_measure (R : Matrix ι ι ℝ) (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1)
    (θ : ι → ℝ) (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1)
    (hpair : ∃ i j, 0 < θ i ∧ 0 < θ j ∧ R i j < 1) (t : ℝ) (ht1 : 1 < t) (ht2 : t ≤ 2) :
    ENNReal.ofReal (1 / t) <
      multivariateGaussian 0 R {z | t < ∑ i, θ i * (1 / Phi (z i))} := by
  have hB : star (CFC.sqrt R) = CFC.sqrt R :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg R)).star_eq
  have hTadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hB]
  let u : ι → EuclideanSpace ℝ ι := fun i =>
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R) (EuclideanSpace.single i 1)
  have hcoord : ∀ (x : EuclideanSpace ℝ ι) i,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R) x) i = ⟪u i, x⟫ := fun x i => by
    calc (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R) x) i
        = ⟪EuclideanSpace.single i (1 : ℝ), Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R) x⟫ := by
          rw [EuclideanSpace.inner_single_left]; simp
      _ = ⟪ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R))
            (EuclideanSpace.single i 1), x⟫ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪u i, x⟫ := by rw [hTadj]
  have huu : ∀ i j, ⟪u i, u j⟫ = R i j := fun i j => by
    simp only [u]
    rw [← ContinuousLinearMap.adjoint_inner_right, hTadj, ← ContinuousLinearMap.mul_apply,
      ← map_mul, CFC.sqrt_mul_sqrt_self R hR.nonneg, EuclideanSpace.inner_single_left]
    simp
  have hcore := core u (fun i => by rw [huu, hdiag]) θ hθ hsum
    (by obtain ⟨i, j, hi, hj, h⟩ := hpair; exact ⟨i, j, hi, hj, by rwa [huu]⟩) t ht1 ht2
  refine hcore.trans_le ?_
  rw [multivariateGaussian]
  refine le_trans (le_of_eq ?_) (Measure.le_map_apply (by fun_prop) _)
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, zero_add]
  simp_rw [hcoord]

/-- **dep:gauss:thm (i)** for the law `N(0,R)`: (W) holds for every `n`, every correlation
matrix `R`, every admissible weight vector and every `t ∈ (1,2]`. -/
theorem dep_gauss_part_i (R : Matrix ι ι ℝ) (hR : IsCorrelationMatrix R) (θ : ι → ℝ)
    (hθ : AdmissibleWeights R θ) (t : ℝ) (ht1 : 1 < t) (ht2 : t ≤ 2) :
    WAt (multivariateGaussian 0 R) θ t := by
  obtain ⟨hθ0, hsum, hpair⟩ := hθ
  have h := part_i_measure R hR.1 hR.2 θ hθ0 hsum hpair t ht1 ht2
  unfold WAt
  rw [measureReal_def]
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).1 h

omit [DecidableEq ι] in
lemma continuous_sum_V (θ : ι → ℝ) :
    Continuous (fun z : EuclideanSpace ℝ ι => ∑ i, θ i * (1 / Phi (z i))) := by
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  refine continuous_const.div (continuous_Phi.comp (by fun_prop)) fun z => (Phi_pos _).ne'

/-- **dep:gauss:thm (i)**, random-vector form: for any random vector `Z` with law `N(0,R)`
on any probability space, `P(∑ θ_i / Φ(Z_i) > t) > 1/t` for `t ∈ (1,2]`. -/
theorem dep_gauss_part_i_rv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → EuclideanSpace ℝ ι) (R : Matrix ι ι ℝ) (hZ : HasLaw Z (multivariateGaussian 0 R) P)
    (hR : IsCorrelationMatrix R) (θ : ι → ℝ) (hθ : AdmissibleWeights R θ) (t : ℝ)
    (ht1 : 1 < t) (ht2 : t ≤ 2) :
    1 / t < P.real {ω | t < ∑ i, θ i * (1 / cdf (gaussianReal 0 1) (Z ω i))} := by
  have h := dep_gauss_part_i R hR θ hθ t ht1 ht2
  unfold WAt at h
  have hA : MeasurableSet {z : EuclideanSpace ℝ ι | t < ∑ i, θ i * (1 / Phi (z i))} :=
    (isOpen_lt continuous_const (continuous_sum_V θ)).measurableSet
  have hpre : {ω | t < ∑ i, θ i * (1 / cdf (gaussianReal 0 1) (Z ω i))} =
      Z ⁻¹' {z : EuclideanSpace ℝ ι | t < ∑ i, θ i * (1 / Phi (z i))} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable hA, hZ.map_eq]
  exact h

end DepGauss

#print axioms DepGauss.dep_gauss_part_i
#print axioms DepGauss.dep_gauss_part_i_rv
