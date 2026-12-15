import dep_gauss_thm_parts

open MeasureTheory ProbabilityTheory

namespace DepGauss

/-- Rational test for a link with a certified lower probability at the right endpoint. -/
def checkTailLink (left lower : ℚ) : Bool :=
  decide (0 < left ∧ 1 < left * lower)

/-- The rational comparison and monotonicity extend the bound to the entire interval. -/
theorem checkTailLink_sound {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ν] (θ : ι → ℝ)
    (left right lower : ℚ) (ok : checkTailLink left lower = true)
    (bound : (lower : ℝ) ≤ ν.real
      {z | (right : ℝ) < ∑ i, θ i * (1 / cdf (gaussianReal 0 1) (z i))})
    (t : ℝ) (hl : (left : ℝ) ≤ t) (hr : t ≤ (right : ℝ)) :
    WAt ν θ t := by
  have hc : 0 < left ∧ 1 < left * lower := of_decide_eq_true ok
  have hlpos : (0 : ℝ) < left := by exact_mod_cast hc.1
  have hcmp : (1 : ℝ) < (left : ℝ) * (lower : ℝ) := by exact_mod_cast hc.2
  have hinv : 1 / (left : ℝ) < (lower : ℝ) := by
    rw [div_lt_iff₀ hlpos, mul_comm]
    exact hcmp
  refine (one_div_le_one_div_of_le hlpos hl).trans_lt (hinv.trans_le (bound.trans ?_))
  exact measureReal_mono (fun _ hz => hr.trans_lt hz)

lemma R3_corr : IsCorrelationMatrix R3 := by
  refine ⟨?_, fun i => by simp [R3]⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext (fun i j => by simp [R3, eq_comm]), fun x => ?_⟩
  simp [R3, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- The levels up to two in part (iv). -/
theorem dep_gauss_iv_low (t : ℝ) (ht : 1 < t) (ht₂ : t ≤ 2) :
    WAt (multivariateGaussian 0 R3) (fun _ => 1 / 3) t := by
  refine dep_gauss_part_i R3 R3_corr _ ⟨fun _ => by norm_num, ?_, 0, 1, ?_, ?_, ?_⟩ t ht ht₂
  · norm_num [Fin.sum_univ_three]
  · norm_num
  · norm_num
  · norm_num [R3]

end DepGauss

#print axioms DepGauss.checkTailLink_sound
#print axioms DepGauss.dep_gauss_iv_low
