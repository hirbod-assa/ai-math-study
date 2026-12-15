import Mathlib

/-! Exact finite pieces of the H10 team's instances (arithmetic only).
The identification of each expression with the Choquet / RDU value is by hand, not in Lean. -/

namespace H10

def u1 : Fin 5 → ℤ := ![4, 3, 2, 1, 0]
def u2 : Fin 5 → ℤ := ![5, 0, 4, 2, 3]
def u3 : Fin 5 → ℤ := ![5, 0, 3, 1, 2]
def u4 : Fin 5 → ℤ := ![3, 4, 2, 1, 0]
def u0 : Fin 5 → ℤ := ![17, 7, 11, 5, 5]

/-- T3(c), instance D: the line-metric identity |Δu1|+|Δu2| = |Δu3|+|Δu4| on all pairs. -/
theorem D_metric : ∀ x y : Fin 5,
    |u1 x - u1 y| + |u2 x - u2 y| = |u3 x - u3 y| + |u4 x - u4 y| := by decide

/-- T3(c), instance D: society's utility is the sum of the individual utilities. -/
theorem D_sum : ∀ x : Fin 5, u0 x = u1 x + u2 x + u3 x + u4 x := by decide

/-- Two-state Choquet integral, capacity values a = v({1}), b = v({2}). -/
def ch2 (a b x1 x2 : ℚ) : ℚ := if x2 ≤ x1 then x2 + (x1 - x2) * a else x1 + (x2 - x1) * b

/-- T4(d), instance M2n: equal individual values, unequal social values. -/
theorem M2n :
    ch2 (1/2) (1/2) 0 1 = ch2 (1/2) (1/2) 1 0 ∧
    ch2 (1/4) (1/4) 0 1 = ch2 (1/4) (1/4) 1 0 ∧
    ch2 (1/2) (1/4) 0 1 < ch2 (1/2) (1/4) 1 0 := by
  unfold ch2; norm_num

/-- Three-state Choquet value of an act ordered s1 ≥ s2 ≥ s3, given v({1}) and v({1,2}). -/
def ch3 (v1 v12 x1 x2 x3 : ℚ) : ℚ := x3 + (x2 - x3) * v12 + (x1 - x2) * v1

/-- T4(d), instance D2: witness x = (25/12, 13/12, -11/12) (ordered s1 > s2 > s3);
    y = (0,1,0) has Choquet value v({2}). -/
theorem D2 :
    ch3 (7/24) (1/3) (25/12) (13/12) (-11/12) = 1/24 ∧
    ch3 (1/24) (2/3) (25/12) (13/12) (-11/12) = 11/24 ∧ (11/24 : ℚ) ≥ 1/3 ∧
    ch3 (1/6) (13/24) (25/12) (13/12) (-11/12) = 1/3 ∧
    ch3 (31/168) (1/2) (25/12) (13/12) (-11/12) = 15/56 ∧ (15/56 : ℚ) < 13/48 := by
  unfold ch3; norm_num

end H10
