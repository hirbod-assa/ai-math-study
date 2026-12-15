/-
dep:cxmin:weak. Three copies of the displayed mixed law and of its
unimodal smoothings have no convex-order minimum.

cost is the stop-loss expectation indexed by a coupling and a level.
The finite sum with lambda is the proof's weighted stop-loss criterion.
Gaps between dual lower and primal upper bounds are hypotheses.
The second theorem checks that the first certificate's numerical
margin survives the smoothing under the document's cost transfer bound.
The first certificate's scenario tables are checked for mass, marginal
counts and cost numerators. The interpolated dual is checked directly
on the continuous cube and its trapezoid value is computed exactly. The continuous lifting and law constructions
are unchecked.
-/
import Mathlib

open scoped BigOperators

theorem dep_cxmin_certificate {Coupling : Type*} {n : ℕ}
    (cost : Coupling → Fin n → ℝ) (weight U : Fin n → ℝ) (D : ℝ)
    (nonneg : ∀ i, 0 ≤ weight i)
    (dual : ∀ c, D ≤ ∑ i, weight i * cost c i)
    (primal : ∀ i, ∃ c, cost c i ≤ U i)
    (gap : (∑ i, weight i * U i) < D) :
    ¬ ∃ c, ∀ c' i, cost c i ≤ cost c' i := by
  rintro ⟨c, hc⟩
  have hu (i : Fin n) : cost c i ≤ U i := by
    obtain ⟨c', h⟩ := primal i
    exact (hc c' i).trans h
  have bound := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hu i) (nonneg i))
  linarith [dual c]

theorem dep_cxmin_smoothing_margin (η : ℝ) (hη : η ≤ 1 / 500) :
    0 < 633 / 448000 - 2 * 3 * ((2 / 5) * (η / 4)) := by
  linarith

#print axioms dep_cxmin_certificate
#print axioms dep_cxmin_smoothing_margin

namespace DepWeakCertificate

/-- Grid labels for the three coordinates and mass in units of 1/3200. -/
structure Scenario where
  x : ℕ
  y : ℕ
  z : ℕ
  mass : ℕ

def coupling1 : List Scenario :=
  [⟨1, 7, 79, 21⟩, ⟨1, 11, 75, 72⟩, ⟨1, 13, 73, 72⟩, ⟨1, 17, 69, 15⟩,
   ⟨1, 32, 53, 72⟩, ⟨3, 5, 79, 51⟩, ⟨3, 13, 71, 36⟩, ⟨3, 15, 69, 24⟩,
   ⟨3, 19, 65, 69⟩, ⟨3, 32, 51, 72⟩, ⟨5, 5, 77, 72⟩, ⟨5, 11, 71, 36⟩,
   ⟨5, 32, 49, 21⟩, ⟨7, 13, 67, 72⟩, ⟨7, 19, 61, 30⟩, ⟨7, 21, 59, 72⟩,
   ⟨7, 32, 47, 57⟩, ⟨9, 9, 69, 33⟩, ⟨9, 15, 63, 72⟩, ⟨9, 17, 61, 42⟩,
   ⟨9, 32, 45, 72⟩, ⟨11, 11, 65, 3⟩, ⟨11, 19, 57, 66⟩, ⟨11, 32, 43, 72⟩,
   ⟨13, 32, 41, 72⟩, ⟨15, 15, 57, 6⟩, ⟨15, 17, 55, 72⟩, ⟨15, 32, 39, 72⟩,
   ⟨17, 21, 49, 51⟩, ⟨17, 32, 37, 72⟩, ⟨19, 21, 47, 15⟩, ⟨19, 32, 35, 72⟩,
   ⟨21, 32, 32, 42⟩, ⟨21, 32, 33, 72⟩, ⟨23, 31, 32, 252⟩, ⟨25, 29, 32, 252⟩,
   ⟨27, 27, 32, 126⟩, ⟨32, 32, 32, 800⟩]

def coupling2 : List Scenario :=
  [⟨1, 13, 73, 18⟩, ⟨1, 17, 71, 72⟩, ⟨1, 32, 57, 18⟩, ⟨1, 32, 59, 72⟩,
   ⟨1, 32, 61, 72⟩, ⟨3, 9, 77, 72⟩, ⟨3, 9, 79, 72⟩, ⟨3, 32, 47, 18⟩,
   ⟨3, 32, 53, 36⟩, ⟨3, 32, 57, 54⟩, ⟨5, 11, 75, 72⟩, ⟨5, 21, 63, 72⟩,
   ⟨5, 21, 65, 36⟩, ⟨5, 32, 55, 72⟩, ⟨7, 15, 69, 72⟩, ⟨7, 32, 49, 72⟩,
   ⟨7, 32, 51, 72⟩, ⟨7, 32, 53, 36⟩, ⟨9, 9, 73, 54⟩, ⟨11, 13, 65, 36⟩,
   ⟨11, 13, 67, 72⟩, ⟨11, 32, 45, 72⟩, ⟨13, 32, 43, 72⟩, ⟨13, 32, 47, 54⟩,
   ⟨15, 32, 32, 180⟩, ⟨17, 32, 32, 108⟩, ⟨17, 32, 39, 72⟩, ⟨19, 32, 32, 180⟩,
   ⟨19, 32, 41, 72⟩, ⟨21, 32, 35, 72⟩, ⟨21, 32, 37, 72⟩, ⟨23, 32, 32, 252⟩,
   ⟨25, 32, 32, 180⟩, ⟨25, 32, 33, 72⟩, ⟨27, 32, 32, 252⟩, ⟨29, 31, 32, 252⟩,
   ⟨32, 32, 32, 68⟩]

/-- Marginal mass in units of 1/9600 after symmetrization. -/
def marginal (rows : List Scenario) (k : ℕ) : ℕ :=
  (rows.map fun r => r.mass * ((if r.x = k then 1 else 0) +
    (if r.y = k then 1 else 0) + (if r.z = k then 1 else 0))).sum

def targetMarginal (k : ℕ) : ℕ :=
  if k = 32 then 3840 else if k % 2 = 0 then 0 else if k < 32 then 252 else 72

/-- Stop-loss in units of 1/(3200*80). -/
def numerator (rows : List Scenario) (threshold : ℕ) : ℕ :=
  (rows.map fun r => r.mass * (r.x + r.y + r.z - threshold)).sum

theorem primal_values :
    numerator coupling1 86 = 9002 ∧ numerator coupling2 92 = 416 ∧
    (coupling1.map Scenario.mass).sum = 3200 ∧ (coupling2.map Scenario.mass).sum = 3200 := by
  decide +kernel

theorem primal_marginals (k : Fin 81) :
    marginal coupling1 k.val = targetMarginal k.val ∧
    marginal coupling2 k.val = targetMarginal k.val := by
  revert k
  decide +kernel

/-- The piecewise affine interpolation of 1680 times the dual function,
with the argument in units of 1/80. Consecutive affine pieces meet at
19, 22, 28, 32 and 35. -/
noncomputable def dualValue (x : ℝ) : ℝ :=
  if x ≤ 19 then 12 * x - 332
  else if x ≤ 22 then -104
  else if x ≤ 28 then 12 * x - 368
  else if x ≤ 32 then 21 * x - 620
  else if x ≤ 35 then 52
  else 12 * x - 368

set_option maxHeartbeats 4000000 in
theorem continuous_dual (x y z : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 80) (hy : y ∈ Set.Icc (0 : ℝ) 80)
    (hz : z ∈ Set.Icc (0 : ℝ) 80) :
    dualValue x + dualValue y + dualValue z ≤
      12 * max (x + y + z - 86) 0 + 9 * max (x + y + z - 92) 0 := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hz0, hz1⟩ := hz
  let S := x + y + z
  let R := 12 * max (S - 86) 0 + 9 * max (S - 92) 0
  change dualValue x + dualValue y + dualValue z ≤ R
  have r₀ : 0 ≤ R := by
    dsimp [R]
    linarith [le_max_right (S - 86) 0, le_max_right (S - 92) 0]
  have r₁ : 12 * (x + y + z - 86) ≤ R := by
    dsimp [R, S]
    linarith [le_max_left (x + y + z - 86) 0, le_max_right (x + y + z - 92) 0]
  have r₂ : 12 * (x + y + z - 86) + 9 * (x + y + z - 92) ≤ R := by
    dsimp [R, S]
    linarith [le_max_left (x + y + z - 86) 0, le_max_left (x + y + z - 92) 0]
  simp only [dualValue]
  split_ifs <;> linarith

/-- Exact area of one affine piece in the scaled coordinates. -/
noncomputable def pieceArea (a b : ℝ) : ℝ :=
  (b - a) * (dualValue a + dualValue b) / 2

theorem dual_value :
    3 * ((2 / 5) * (dualValue 32 / 1680) +
      (21 / 20) * ((pieceArea 0 19 + pieceArea 19 22 +
        pieceArea 22 28 + pieceArea 28 32) / (80 * 1680)) +
      (3 / 10) * ((pieceArea 32 35 + pieceArea 35 80) / (80 * 1680))) =
      1421 / 64000 := by
  norm_num [pieceArea, dualValue]

theorem exact_certificate_gap :
    (1421 : ℚ) / 64000 - (4 / 7) * (4501 / 128000) - (3 / 7) * (13 / 8000) =
      633 / 448000 := by norm_num

end DepWeakCertificate

#print axioms DepWeakCertificate.primal_values
#print axioms DepWeakCertificate.primal_marginals
#print axioms DepWeakCertificate.continuous_dual
#print axioms DepWeakCertificate.dual_value
#print axioms DepWeakCertificate.exact_certificate_gap
