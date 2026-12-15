/-
dep:mid:thm. A geometric mixture of uniforms on dyadic intervals obeys
midpoint dominance but violates the weighted inequality at 48. A Pareto
tail replacement preserves those properties.

tau is the document's half squared positive part, cellCDF is the
conditional uniform convolution formula, and weightedTail48 evaluates
the resulting finite sum. Tail48 is also computed from the documented
survival function in cell 5. This checks the arithmetic given those
formulas, together with the one-step midpoint inequality. The
probabilistic derivations are outside this check. The replacement tail
has an eventually constant dilation ratio of 1/2 at scale 2, which
refutes index +1 in the usual signed regular-variation convention.
-/
import Mathlib

open Filter Topology

open scoped BigOperators

namespace DepMid
set_option maxHeartbeats 1000000

def tau (x : ℚ) := (max x 0)^2 / 2

def cellCDF (j k : ℕ) : ℚ :=
  let w₁ : ℚ := 2^j / 4
  let w₂ : ℚ := 3 * 2^k / 4
  let z := 48 - w₁ - w₂
  (tau z - tau (z - w₁) - tau (z - w₂) + tau (z - w₁ - w₂)) / (w₁ * w₂)

def weightedTail48 : ℚ :=
  1 - ∑ j ∈ Finset.range 8, ∑ k ∈ Finset.range 8,
    cellCDF j k / 2^(j+k+2)

theorem exact_at_48 :
    weightedTail48 = 8903 / 393216 ∧
    1 / 2^(5+1) * (3 - 48 / 2^5 : ℚ) = 3 / 128 ∧
    weightedTail48 < 3 / 128 := by norm_num [weightedTail48, Finset.sum_range_succ, cellCDF, tau, max_def]

theorem midpoint_step {d d' correction : ℝ} (hd : 0 ≤ d)
    (hc : 0 ≤ correction) (recurrence : d' = d / 4 + correction / 2) : 0 ≤ d' := by
  linarith

theorem splice_regular_variation (G : ℝ → ℝ)
    (tail : ∀ x : ℝ, 384 ≤ x → G x = (9 / 8) / x) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun x : ℝ => G (u * x) / G x) atTop (nhds (u ^ (-1 : ℝ))) := by
  rw [Real.rpow_neg_one]
  have he : (fun x : ℝ => G (u * x) / G x) =ᶠ[atTop] (fun _ => u⁻¹) := by
    filter_upwards [eventually_ge_atTop (max 384 (384 / u))] with x hx
    have hx₀ : 384 ≤ x := (le_max_left _ _).trans hx
    have hx₁ : 384 ≤ u * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hu).mp ((le_max_right _ _).trans hx)
    rw [tail x hx₀, tail (u * x) hx₁]
    have hn : x ≠ 0 := by linarith
    field_simp
  exact tendsto_const_nhds.congr' he.symm

theorem splice_index_at_two (G : ℝ → ℝ)
    (tail : ∀ x : ℝ, 384 ≤ x → G x = (9 / 8) / x) :
    ¬ Tendsto (fun x : ℝ => G (2 * x) / G x) atTop (nhds 2) := by
  intro h
  have ht := splice_regular_variation G tail 2 (by norm_num)
  rw [Real.rpow_neg_one] at ht
  have hh := tendsto_nhds_unique ht h
  norm_num at hh

end DepMid

#print axioms DepMid.exact_at_48
#print axioms DepMid.midpoint_step
#print axioms DepMid.splice_index_at_two
#print axioms DepMid.splice_regular_variation
