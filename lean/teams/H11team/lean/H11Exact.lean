import Mathlib

/-! Exact arithmetic behind H11 instances. The identification of each expression with the
model quantity (index, Choquet value, LP certificate) is by hand, not in Lean. -/

namespace H11

/-- T4(a): C = conv{(1/2,1/2,0),(0,1/2,1/2),(1/2,0,1/2)}: lower envelope 0 and upper envelope 1/2
on each cell, so the insensitivity index sum u + sum l - 2 equals -1/2. -/
theorem T4a_lower : (1/2 + 1/2 + 1/2 : ℚ) + (0 + 0 + 0) - 2 = -1/2 := by norm_num

/-- T2(b): the fractional certificate (weights 1/2 on the three pairs inside {0,1,2}, 1 on {3})
covers every state exactly once and has value 103/100 > 1. -/
theorem T2b_cert :
    (1/2 + 1/2 : ℚ) = 1 ∧ (1 : ℚ) = 1 ∧
    3 * ((1/2 : ℚ) * (21/50)) + 1 * (2/5) = 103/100 ∧ (103/100 : ℚ) > 1 := by norm_num

/-- Three-state Choquet value of an act ordered x1 >= x3 >= x2, given v({1}) and v({1,3}). -/
def ch3 (v1 v13 x1 x2 x3 : ℚ) : ℚ := x2 + (x3 - x2) * v13 + (x1 - x3) * v1

/-- T3(b): v(i) = 1/6, v(ij) = 1/2, phi = (1,-1,0). CEU value -1/3. -/
theorem T3b_CEU : ch3 (1/6) (1/2) 1 (-1) 0 = -1/3 := by unfold ch3; norm_num

/-- T3(b): values of phi = (1,-1,0) at the six core vertices (permutations of (1/6,1/3,1/2)):
the smallest is -1/3 (= CEU) and the second smallest is -1/6 (= U). -/
def val (p : ℚ × ℚ × ℚ) : ℚ := p.1 - p.2.1

theorem T3b_vertices :
    val (1/6, 1/3, 1/2) = -1/6 ∧ val (1/6, 1/2, 1/3) = -1/3 ∧ val (1/3, 1/6, 1/2) = 1/6 ∧
    val (1/3, 1/2, 1/6) = -1/6 ∧ val (1/2, 1/6, 1/3) = 1/3 ∧ val (1/2, 1/3, 1/6) = 1/6 := by
  unfold val; norm_num

end H11
