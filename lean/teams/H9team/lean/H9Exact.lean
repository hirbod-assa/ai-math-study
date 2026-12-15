import Mathlib

/-- T4, example exE: 4x/3 + sqrt(x(1-x)) ≤ 3/2 reduces to this identity. -/
theorem exE_identity (x : ℚ) :
    (3/2 - 4*x/3)^2 - x*(1-x) = (10*x-9)^2/36 := by ring

/-- T2, (2,2) instance, H = x^2+(1-x)^2, tangent piece u_0 = (-1/8, 7/8). -/
theorem t2_piece0 (x : ℚ) :
    x^2 + (1-x)^2 - ((-1/8)*x + (7/8)*(1-x)) = (4*x-1)^2/8 := by ring

/-- tangent piece u_1 = (23/32, 7/32). -/
theorem t2_piece1 (x : ℚ) :
    x^2 + (1-x)^2 - ((23/32)*x + (7/32)*(1-x)) = (8*x-5)^2/32 := by ring

/-- third piece u_2 = (15/16, -9/16) lies strictly below H. -/
theorem t2_piece2 (x : ℚ) :
    0 < x^2 + (1-x)^2 - ((15/16)*x + (-9/16)*(1-x)) := by
  have h : x^2 + (1-x)^2 - ((15/16)*x + (-9/16)*(1-x)) = 2*(x-7/8)^2 + 1/32 := by ring
  rw [h]; positivity

/-- T4, example exN: N = -x^2 for action a, -(1-x)^2 shifted, for T = x^2. -/
theorem exN_a (x : ℚ) : (0:ℚ)*x + 0*(1-x) - x^2 = -x^2 := by ring
