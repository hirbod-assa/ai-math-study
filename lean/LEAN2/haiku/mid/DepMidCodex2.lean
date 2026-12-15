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

/-!
## Additions (wave 4, 11 Dec): the real-variable facts behind the proof of dep:mid:thm

`Gcell k x = 2^{-(k+1)} (3 - x 2^{-k})` is the document's survival function (depP:mid:G) on the cell
`[2^k, 2^{k+1})`. Checked here: the bounds `1 ≤ x G(x) ≤ 9/8`; the self-similarity `G(2x) = G(x)/2`;
the two Step 1 identities for `D(t)` given the triangle formulas for `P(X₁+X₂ ≤ s)` (density `1/4`
and `1/16` read off the cells), and their non-negativity; the splice at `384` (values and densities
agree); the Pareto-piece midpoint inequality for `t ≥ 384` given the three-event lower bound; the
comparison `G_H ≥ G`. The probabilistic steps (the triangle areas as probabilities, the doubling
recurrence as a statement about laws, the event decomposition) are NOT formalised.
Finding on the wording: `splice_regular_variation` shows `G_H(ux)/G_H(x) → u^{-1}`, i.e. index `-1`
in the signed convention that dep.tex itself uses in dep:mix:decr ("regularly varying with index -β");
"index 1" in dep:mid:thm is correct only as a tail index.
-/
namespace DepMid

/-- the document's survival function on the cell `[2^k, 2^{k+1})` -/
noncomputable def Gcell (k : ℕ) (x : ℝ) : ℝ := (1/2 : ℝ)^(k+1) * (3 - x / 2^k)

theorem xG_eq (k : ℕ) (x : ℝ) : x * Gcell k x = (x / 2^k) * (3 - x / 2^k) / 2 := by
  unfold Gcell
  have h : (0:ℝ) < 2^k := by positivity
  rw [one_div_pow, pow_succ]
  field_simp

theorem xG_bounds (y : ℝ) (h1 : 1 ≤ y) (h2 : y ≤ 2) :
    1 ≤ y * (3 - y) / 2 ∧ y * (3 - y) / 2 ≤ 9/8 := by
  constructor <;> nlinarith [sq_nonneg (y - 3/2)]

/-- `G(2x) = G(x)/2`: the cell `k+1` at `2x` against the cell `k` at `x`. -/
theorem Gcell_double (k : ℕ) (x : ℝ) : Gcell (k+1) (2*x) = Gcell k x / 2 := by
  unfold Gcell
  have h : (0:ℝ) < 2^k := by positivity
  rw [pow_succ 2 k]
  field_simp
  ring

/-- Step 1, `1 ≤ t ≤ 3/2`: with `P(X₁+X₂ ≤ 2t) = (2t-2)^2/8` and `G(t) = (3-t)/2`. -/
theorem step1_low (t : ℝ) (h1 : 1 ≤ t) (h2 : t ≤ 3/2) :
    1 - (2*t-2)^2/8 - (3-t)/2 = (t-1)*(2-t)/2 ∧ 0 ≤ (t-1)*(2-t)/2 := by
  constructor
  · ring
  · have : 0 ≤ (t-1)*(2-t) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- Step 1, `3/2 ≤ t ≤ 2`: with `P(X₁+X₂ ≤ 2t) = (2t-2)^2/8 - 3(2t-3)^2/16`. -/
theorem step1_high (t : ℝ) :
    1 - ((2*t-2)^2/8 - 3/16*(2*t-3)^2) - (3-t)/2 = 1/8 + (t-3/2)^2/4 ∧
      0 < 1/8 + (t-3/2)^2/4 := by
  constructor
  · ring
  · positivity

/-- The splice at `384 = (3/2)·2^8`: survival values and densities agree (`c = 9/8`). -/
theorem splice_join :
    Gcell 8 384 = (9/8) / 384 ∧ (1/2 : ℝ)^(8+1) / 2^8 = (9/8) / 384^2 ∧
      (1/2 : ℝ) * (1/4)^8 = (9/8) / 384^2 := by
  unfold Gcell; norm_num

/-- `G_H ≥ G` beyond the splice: `c/x ≥ G(x)` because `x G(x) ≤ 9/8`. -/
theorem splice_dominates (k : ℕ) (x : ℝ) (hx0 : 0 < x) (h1 : 2^k ≤ x) (h2 : x ≤ 2^(k+1)) :
    Gcell k x ≤ (9/8) / x := by
  have hk : (0:ℝ) < 2^k := by positivity
  have hy1 : 1 ≤ x / 2^k := (one_le_div hk).mpr h1
  have hy2 : x / 2^k ≤ 2 := by
    rw [div_le_iff₀ hk]; rw [pow_succ] at h2; linarith
  have hb := (xG_bounds _ hy1 hy2).2
  rw [← xG_eq] at hb
  rw [le_div_iff₀ hx0]; linarith

/-- For `0 ≤ x ≤ 2 < u`: `c/(u-x) - c/u ≥ c x/u^2`. -/
theorem pareto_increment (c u x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxu : x < u) :
    c * x / u^2 ≤ c / (u - x) - c / u := by
  have hu : 0 < u := lt_of_le_of_lt hx hxu
  have hux : 0 < u - x := by linarith
  have : c / (u - x) - c / u = c * x / (u * (u - x)) := by field_simp; ring
  rw [this]
  apply div_le_div_of_nonneg_left (mul_nonneg hc hx) (mul_pos hu hux)
  nlinarith

/-- Midpoint for `t ≥ 384`: the three-event lower bound exceeds `G_H(t) = c/t`. -/
theorem splice_tail_midpoint (t : ℝ) (ht : 384 ≤ t) :
    (9/8) / t < (1 - (1 - (9/8)/(2*t))^2) + 2 * ((9/8) / (2*t)^2 * (3/4)) := by
  have htp : 0 < t := by linarith
  have key : (1 - (1 - (9/8)/(2*t))^2) + 2 * ((9/8) / (2*t)^2 * (3/4)) - (9/8)/t
      = (9/8) * (3/2 - 9/8) / (2*t)^2 := by
    field_simp; ring
  have : 0 < (9/8 : ℝ) * (3/2 - 9/8) / (2*t)^2 := by positivity
  linarith

/-- The deficit at 48. -/
theorem deficit_at_48 : (3/128 : ℚ) - 8903/393216 = 313/393216 := by norm_num

end DepMid

#print axioms DepMid.xG_bounds
#print axioms DepMid.Gcell_double
#print axioms DepMid.step1_low
#print axioms DepMid.step1_high
#print axioms DepMid.splice_join
#print axioms DepMid.splice_dominates
#print axioms DepMid.pareto_increment
#print axioms DepMid.splice_tail_midpoint
