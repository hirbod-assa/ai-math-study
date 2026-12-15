import Mathlib

/-!
# amb:prop:cert, n = 3, referee ray list (46 rays)

Rays: `R2/rays_n3.json` (copied as rays_n3_ref.json; here as rays_n3.txt), each `(x1,x2,x3,y1,y2,y3)`.
Fan (referee, R2/r2_rays.py): cells of `{x_i=x_j, x_i=0, y_i=y_j, y_i=0, z_i=z_j, z_i=0}`, z=x+y,
inside K = {x nondecreasing, y nonincreasing}. These rays are referee output; this file checks,
in Lean, for each listed ray: (a) it lies in K (`ray_k_K`), (b) the exact linear certificate
`T = sum y_i g_i + c`, `y_i >= 0`, `c >= 0` (`ray_k`).

Variables: `p1..p6` = v+ on {0},{1},{0,1},{2},{0,2},{1,2}; `q1..q6` = lam * v- on the same sets;
`lam`. Rows `g_i >= 0`: families (i-a),(i-b),(ii-a),(ii-b),(iii-a),(iii-b), capacity monotonicity,
lam >= 0. T is `V(X+Y) - V(X) - V(Y)` as an affine form in (p,q,lam) at that ray.

NOT in this file: the rows are not derived in Lean from PseudoConvex/CondIII/IsCapacity, and T is
not identified in Lean with the Choquet/PT definitions (checked numerically in Python only).
-/

/-- ref ray 0: X = (-2, -1, -1), Y = (1, 1, 0); 3 rows; slack 0. -/
theorem ray_0_K : ((-2 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (-1 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_0 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h10 : 0 ≤ (1 : ℝ) * p6 + (1 : ℝ) * q1 - (1 : ℝ)) (h47 : 0 ≤ (1 : ℝ) * p2 - (1 : ℝ) * p3 - (1 : ℝ) * p6 + (1 : ℝ)) (h62 : 0 ≤ (-1 : ℝ) * p2 - (1 : ℝ) * q5 + (1 : ℝ) * lam) :
    0 ≤ (-1 : ℝ) * p3 + (1 : ℝ) * q1 - (1 : ℝ) * q5 + (1 : ℝ) * lam := by
  linear_combination (1 : ℝ) * h10 + (1 : ℝ) * h47 + (1 : ℝ) * h62

/-- ref ray 1: X = (-1, -1, -1), Y = (0, 0, 0); 0 rows; slack 0. -/
theorem ray_1_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (-1 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_1 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 2: X = (-1, -1, -1), Y = (1, 0, 0); 1 rows; slack 0. -/
theorem ray_2_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (-1 : ℝ)) ∧ ((1 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_2 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h45 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * q6 + (1 : ℝ) * lam) :
    0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * q6 + (1 : ℝ) * lam := by
  linear_combination (1 : ℝ) * h45

/-- ref ray 3: X = (-1, -1, -1), Y = (1, 1, 0); 1 rows; slack 0. -/
theorem ray_3_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (-1 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_3 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h79 : 0 ≤ (-1 : ℝ) * p3 - (1 : ℝ) * q4 + (1 : ℝ) * lam) :
    0 ≤ (-1 : ℝ) * p3 - (1 : ℝ) * q4 + (1 : ℝ) * lam := by
  linear_combination (1 : ℝ) * h79

/-- ref ray 4: X = (-1, -1, -1), Y = (1, 1, 1); 1 rows; slack 0. -/
theorem ray_4_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (-1 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (1 : ℝ)) := by norm_num

theorem ray_4 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h40 : 0 ≤ (1 : ℝ) * lam - (1 : ℝ)) :
    0 ≤ (1 : ℝ) * lam - (1 : ℝ) := by
  linear_combination (1 : ℝ) * h40

/-- ref ray 5: X = (-1, -1, 0), Y = (0, -1, -1); 1 rows; slack 0. -/
theorem ray_5_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (0 : ℝ)) ∧ ((0 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_5 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h52 : 0 ≤ (-1 : ℝ) * q2 + (1 : ℝ) * q3 + (1 : ℝ) * q6 - (1 : ℝ) * lam) :
    0 ≤ (-1 : ℝ) * q2 + (1 : ℝ) * q3 + (1 : ℝ) * q6 - (1 : ℝ) * lam := by
  linear_combination (1 : ℝ) * h52

/-- ref ray 6: X = (-1, -1, 0), Y = (0, 0, -1); 2 rows; slack 0. -/
theorem ray_6_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (0 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_6 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h52 : 0 ≤ (-1 : ℝ) * q2 + (1 : ℝ) * q3 + (1 : ℝ) * q6 - (1 : ℝ) * lam) (h66 : 0 ≤ (1 : ℝ) * q2 + (1 : ℝ) * q4 - (1 : ℝ) * q6) :
    0 ≤ (1 : ℝ) * q3 + (1 : ℝ) * q4 - (1 : ℝ) * lam := by
  linear_combination (1 : ℝ) * h52 + (1 : ℝ) * h66

/-- ref ray 7: X = (-1, -1, 0), Y = (0, 0, 0); 0 rows; slack 0. -/
theorem ray_7_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (0 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_7 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 8: X = (-1, -1, 0), Y = (1, 0, -1); 3 rows; slack 0. -/
theorem ray_8_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (0 : ℝ)) ∧ ((1 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_8 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h45 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * q6 + (1 : ℝ) * lam) (h52 : 0 ≤ (-1 : ℝ) * q2 + (1 : ℝ) * q3 + (1 : ℝ) * q6 - (1 : ℝ) * lam) (h66 : 0 ≤ (1 : ℝ) * q2 + (1 : ℝ) * q4 - (1 : ℝ) * q6) :
    0 ≤ (-1 : ℝ) * p1 + (1 : ℝ) * q3 + (1 : ℝ) * q4 - (1 : ℝ) * q6 := by
  linear_combination (1 : ℝ) * h45 + (1 : ℝ) * h52 + (1 : ℝ) * h66

/-- ref ray 9: X = (-1, -1, 0), Y = (1, 0, 0); 2 rows; slack 0. -/
theorem ray_9_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (0 : ℝ)) ∧ ((1 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_9 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h45 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * q6 + (1 : ℝ) * lam) (h52 : 0 ≤ (-1 : ℝ) * q2 + (1 : ℝ) * q3 + (1 : ℝ) * q6 - (1 : ℝ) * lam) :
    0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * q2 + (1 : ℝ) * q3 := by
  linear_combination (1 : ℝ) * h45 + (1 : ℝ) * h52

/-- ref ray 10: X = (-1, -1, 0), Y = (1, 1, 0); 3 rows; slack 0. -/
theorem ray_10_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (0 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_10 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h20 : 0 ≤ (1 : ℝ) * p4 + (1 : ℝ) * q3 - (1 : ℝ)) (h50 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p4 + (1 : ℝ) * p5) (h64 : 0 ≤ (1 : ℝ) * p1 - (1 : ℝ) * p3 - (1 : ℝ) * p5 + (1 : ℝ)) :
    0 ≤ (-1 : ℝ) * p3 + (1 : ℝ) * q3 := by
  linear_combination (1 : ℝ) * h20 + (1 : ℝ) * h50 + (1 : ℝ) * h64

/-- ref ray 11: X = (-1, -1, 0), Y = (1, 1, 1); 1 rows; slack 0. -/
theorem ray_11_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (0 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (1 : ℝ)) := by norm_num

theorem ray_11 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h20 : 0 ≤ (1 : ℝ) * p4 + (1 : ℝ) * q3 - (1 : ℝ)) :
    0 ≤ (1 : ℝ) * p4 + (1 : ℝ) * q3 - (1 : ℝ) := by
  linear_combination (1 : ℝ) * h20

/-- ref ray 12: X = (-1, -1, 0), Y = (2, 1, 1); 2 rows; slack 0. -/
theorem ray_12_K : ((-1 : ℝ) ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ (0 : ℝ)) ∧ ((2 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (1 : ℝ)) := by norm_num

theorem ray_12 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h20 : 0 ≤ (1 : ℝ) * p4 + (1 : ℝ) * q3 - (1 : ℝ)) (h50 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p4 + (1 : ℝ) * p5) :
    0 ≤ (-1 : ℝ) * p1 + (1 : ℝ) * p5 + (1 : ℝ) * q3 - (1 : ℝ) := by
  linear_combination (1 : ℝ) * h20 + (1 : ℝ) * h50

/-- ref ray 13: X = (-1, 0, 0), Y = (0, -1, -1); 1 rows; slack 0. -/
theorem ray_13_K : ((-1 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((0 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_13 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h44 : 0 ≤ (1 : ℝ) * q1 + (1 : ℝ) * q6 - (1 : ℝ) * lam) :
    0 ≤ (1 : ℝ) * q1 + (1 : ℝ) * q6 - (1 : ℝ) * lam := by
  linear_combination (1 : ℝ) * h44

/-- ref ray 14: X = (-1, 0, 0), Y = (0, 0, -1); 1 rows; slack 0. -/
theorem ray_14_K : ((-1 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_14 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h49 : 0 ≤ (1 : ℝ) * q1 + (1 : ℝ) * q4 - (1 : ℝ) * q5) :
    0 ≤ (1 : ℝ) * q1 + (1 : ℝ) * q4 - (1 : ℝ) * q5 := by
  linear_combination (1 : ℝ) * h49

/-- ref ray 15: X = (-1, 0, 0), Y = (0, 0, 0); 0 rows; slack 0. -/
theorem ray_15_K : ((-1 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_15 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 16: X = (-1, 0, 0), Y = (1, 0, 0); 2 rows; slack 0. -/
theorem ray_16_K : ((-1 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((1 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_16 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h10 : 0 ≤ (1 : ℝ) * p6 + (1 : ℝ) * q1 - (1 : ℝ)) (h42 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p6 + (1 : ℝ)) :
    0 ≤ (-1 : ℝ) * p1 + (1 : ℝ) * q1 := by
  linear_combination (1 : ℝ) * h10 + (1 : ℝ) * h42

/-- ref ray 17: X = (-1, 0, 0), Y = (1, 1, 0); 2 rows; slack 0. -/
theorem ray_17_K : ((-1 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_17 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h10 : 0 ≤ (1 : ℝ) * p6 + (1 : ℝ) * q1 - (1 : ℝ)) (h47 : 0 ≤ (1 : ℝ) * p2 - (1 : ℝ) * p3 - (1 : ℝ) * p6 + (1 : ℝ)) :
    0 ≤ (1 : ℝ) * p2 - (1 : ℝ) * p3 + (1 : ℝ) * q1 := by
  linear_combination (1 : ℝ) * h10 + (1 : ℝ) * h47

/-- ref ray 18: X = (-1, 0, 0), Y = (1, 1, 1); 1 rows; slack 0. -/
theorem ray_18_K : ((-1 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (1 : ℝ)) := by norm_num

theorem ray_18 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h10 : 0 ≤ (1 : ℝ) * p6 + (1 : ℝ) * q1 - (1 : ℝ)) :
    0 ≤ (1 : ℝ) * p6 + (1 : ℝ) * q1 - (1 : ℝ) := by
  linear_combination (1 : ℝ) * h10

/-- ref ray 19: X = (-1, 0, 1), Y = (0, -1, -1); 2 rows; slack 0. -/
theorem ray_19_K : ((-1 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_19 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h44 : 0 ≤ (1 : ℝ) * q1 + (1 : ℝ) * q6 - (1 : ℝ) * lam) (h88 : 0 ≤ (-1 : ℝ) * p4 - (1 : ℝ) * q3 + (1 : ℝ) * lam) :
    0 ≤ (-1 : ℝ) * p4 + (1 : ℝ) * q1 - (1 : ℝ) * q3 + (1 : ℝ) * q6 := by
  linear_combination (1 : ℝ) * h44 + (1 : ℝ) * h88

/-- ref ray 20: X = (-1, 0, 1), Y = (1, 1, 0); 3 rows; slack 0. -/
theorem ray_20_K : ((-1 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_20 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h10 : 0 ≤ (1 : ℝ) * p6 + (1 : ℝ) * q1 - (1 : ℝ)) (h50 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p4 + (1 : ℝ) * p5) (h64 : 0 ≤ (1 : ℝ) * p1 - (1 : ℝ) * p3 - (1 : ℝ) * p5 + (1 : ℝ)) :
    0 ≤ (-1 : ℝ) * p3 - (1 : ℝ) * p4 + (1 : ℝ) * p6 + (1 : ℝ) * q1 := by
  linear_combination (1 : ℝ) * h10 + (1 : ℝ) * h50 + (1 : ℝ) * h64

/-- ref ray 21: X = (0, 0, 0), Y = (-1, -1, -1); 0 rows; slack 0. -/
theorem ray_21_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((-1 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_21 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 22: X = (0, 0, 0), Y = (0, -1, -1); 0 rows; slack 0. -/
theorem ray_22_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((0 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_22 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 23: X = (0, 0, 0), Y = (0, 0, -1); 0 rows; slack 0. -/
theorem ray_23_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_23 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 24: X = (0, 0, 0), Y = (1, 0, 0); 0 rows; slack 0. -/
theorem ray_24_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((1 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_24 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 25: X = (0, 0, 0), Y = (1, 1, 0); 0 rows; slack 0. -/
theorem ray_25_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_25 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 26: X = (0, 0, 0), Y = (1, 1, 1); 0 rows; slack 0. -/
theorem ray_26_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (1 : ℝ)) := by norm_num

theorem ray_26 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 27: X = (0, 0, 1), Y = (-1, -1, -1); 1 rows; slack 0. -/
theorem ray_27_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 : ℝ)) ∧ ((-1 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_27 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h88 : 0 ≤ (-1 : ℝ) * p4 - (1 : ℝ) * q3 + (1 : ℝ) * lam) :
    0 ≤ (-1 : ℝ) * p4 - (1 : ℝ) * q3 + (1 : ℝ) * lam := by
  linear_combination (1 : ℝ) * h88

/-- ref ray 28: X = (0, 0, 1), Y = (0, -1, -1); 2 rows; slack 0. -/
theorem ray_28_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_28 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h52 : 0 ≤ (-1 : ℝ) * q2 + (1 : ℝ) * q3 + (1 : ℝ) * q6 - (1 : ℝ) * lam) (h88 : 0 ≤ (-1 : ℝ) * p4 - (1 : ℝ) * q3 + (1 : ℝ) * lam) :
    0 ≤ (-1 : ℝ) * p4 - (1 : ℝ) * q2 + (1 : ℝ) * q6 := by
  linear_combination (1 : ℝ) * h52 + (1 : ℝ) * h88

/-- ref ray 29: X = (0, 0, 1), Y = (0, 0, -1); 3 rows; slack 0. -/
theorem ray_29_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_29 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h25 : 0 ≤ (1 : ℝ) * p3 + (1 : ℝ) * q4 - (1 : ℝ)) (h50 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p4 + (1 : ℝ) * p5) (h64 : 0 ≤ (1 : ℝ) * p1 - (1 : ℝ) * p3 - (1 : ℝ) * p5 + (1 : ℝ)) :
    0 ≤ (-1 : ℝ) * p4 + (1 : ℝ) * q4 := by
  linear_combination (1 : ℝ) * h25 + (1 : ℝ) * h50 + (1 : ℝ) * h64

/-- ref ray 30: X = (0, 0, 1), Y = (0, 0, 0); 0 rows; slack 0. -/
theorem ray_30_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_30 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 31: X = (0, 0, 1), Y = (1, 0, 0); 1 rows; slack 0. -/
theorem ray_31_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 : ℝ)) ∧ ((1 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_31 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h50 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p4 + (1 : ℝ) * p5) :
    0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p4 + (1 : ℝ) * p5 := by
  linear_combination (1 : ℝ) * h50

/-- ref ray 32: X = (0, 0, 1), Y = (1, 1, 0); 2 rows; slack 0. -/
theorem ray_32_K : ((0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_32 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h50 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p4 + (1 : ℝ) * p5) (h64 : 0 ≤ (1 : ℝ) * p1 - (1 : ℝ) * p3 - (1 : ℝ) * p5 + (1 : ℝ)) :
    0 ≤ (-1 : ℝ) * p3 - (1 : ℝ) * p4 + (1 : ℝ) := by
  linear_combination (1 : ℝ) * h50 + (1 : ℝ) * h64

/-- ref ray 33: X = (0, 1, 1), Y = (-1, -1, -2); 3 rows; slack 0. -/
theorem ray_33_K : ((0 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((-1 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-2 : ℝ)) := by norm_num

theorem ray_33 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h25 : 0 ≤ (1 : ℝ) * p3 + (1 : ℝ) * q4 - (1 : ℝ)) (h47 : 0 ≤ (1 : ℝ) * p2 - (1 : ℝ) * p3 - (1 : ℝ) * p6 + (1 : ℝ)) (h62 : 0 ≤ (-1 : ℝ) * p2 - (1 : ℝ) * q5 + (1 : ℝ) * lam) :
    0 ≤ (-1 : ℝ) * p6 + (1 : ℝ) * q4 - (1 : ℝ) * q5 + (1 : ℝ) * lam := by
  linear_combination (1 : ℝ) * h25 + (1 : ℝ) * h47 + (1 : ℝ) * h62

/-- ref ray 34: X = (0, 1, 1), Y = (-1, -1, -1); 1 rows; slack 0. -/
theorem ray_34_K : ((0 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((-1 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_34 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h114 : 0 ≤ (-1 : ℝ) * p6 - (1 : ℝ) * q1 + (1 : ℝ) * lam) :
    0 ≤ (-1 : ℝ) * p6 - (1 : ℝ) * q1 + (1 : ℝ) * lam := by
  linear_combination (1 : ℝ) * h114

/-- ref ray 35: X = (0, 1, 1), Y = (0, -1, -1); 2 rows; slack 0. -/
theorem ray_35_K : ((0 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_35 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h35 : 0 ≤ (1 : ℝ) * p1 + (1 : ℝ) * q6 - (1 : ℝ)) (h42 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p6 + (1 : ℝ)) :
    0 ≤ (-1 : ℝ) * p6 + (1 : ℝ) * q6 := by
  linear_combination (1 : ℝ) * h35 + (1 : ℝ) * h42

/-- ref ray 36: X = (0, 1, 1), Y = (0, 0, -1); 2 rows; slack 0. -/
theorem ray_36_K : ((0 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_36 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h25 : 0 ≤ (1 : ℝ) * p3 + (1 : ℝ) * q4 - (1 : ℝ)) (h47 : 0 ≤ (1 : ℝ) * p2 - (1 : ℝ) * p3 - (1 : ℝ) * p6 + (1 : ℝ)) :
    0 ≤ (1 : ℝ) * p2 - (1 : ℝ) * p6 + (1 : ℝ) * q4 := by
  linear_combination (1 : ℝ) * h25 + (1 : ℝ) * h47

/-- ref ray 37: X = (0, 1, 1), Y = (0, 0, 0); 0 rows; slack 0. -/
theorem ray_37_K : ((0 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_37 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 38: X = (0, 1, 1), Y = (1, 0, -1); 2 rows; slack 0. -/
theorem ray_38_K : ((0 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((1 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_38 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h25 : 0 ≤ (1 : ℝ) * p3 + (1 : ℝ) * q4 - (1 : ℝ)) (h42 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p6 + (1 : ℝ)) :
    0 ≤ (-1 : ℝ) * p1 + (1 : ℝ) * p3 - (1 : ℝ) * p6 + (1 : ℝ) * q4 := by
  linear_combination (1 : ℝ) * h25 + (1 : ℝ) * h42

/-- ref ray 39: X = (0, 1, 1), Y = (1, 0, 0); 1 rows; slack 0. -/
theorem ray_39_K : ((0 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((1 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_39 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h42 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p6 + (1 : ℝ)) :
    0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p6 + (1 : ℝ) := by
  linear_combination (1 : ℝ) * h42

/-- ref ray 40: X = (0, 1, 1), Y = (1, 1, 0); 1 rows; slack 0. -/
theorem ray_40_K : ((0 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((1 : ℝ) ≥ (1 : ℝ) ∧ (1 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_40 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h47 : 0 ≤ (1 : ℝ) * p2 - (1 : ℝ) * p3 - (1 : ℝ) * p6 + (1 : ℝ)) :
    0 ≤ (1 : ℝ) * p2 - (1 : ℝ) * p3 - (1 : ℝ) * p6 + (1 : ℝ) := by
  linear_combination (1 : ℝ) * h47

/-- ref ray 41: X = (1, 1, 1), Y = (-1, -1, -1); 1 rows; slack 0. -/
theorem ray_41_K : ((1 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((-1 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_41 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h40 : 0 ≤ (1 : ℝ) * lam - (1 : ℝ)) :
    0 ≤ (1 : ℝ) * lam - (1 : ℝ) := by
  linear_combination (1 : ℝ) * h40

/-- ref ray 42: X = (1, 1, 1), Y = (0, -1, -1); 1 rows; slack 0. -/
theorem ray_42_K : ((1 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_42 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h35 : 0 ≤ (1 : ℝ) * p1 + (1 : ℝ) * q6 - (1 : ℝ)) :
    0 ≤ (1 : ℝ) * p1 + (1 : ℝ) * q6 - (1 : ℝ) := by
  linear_combination (1 : ℝ) * h35

/-- ref ray 43: X = (1, 1, 1), Y = (0, 0, -1); 1 rows; slack 0. -/
theorem ray_43_K : ((1 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_43 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h25 : 0 ≤ (1 : ℝ) * p3 + (1 : ℝ) * q4 - (1 : ℝ)) :
    0 ≤ (1 : ℝ) * p3 + (1 : ℝ) * q4 - (1 : ℝ) := by
  linear_combination (1 : ℝ) * h25

/-- ref ray 44: X = (1, 1, 1), Y = (0, 0, 0); 0 rows; slack 0. -/
theorem ray_44_K : ((1 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≥ (0 : ℝ) ∧ (0 : ℝ) ≥ (0 : ℝ)) := by norm_num

theorem ray_44 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
     :
    0 ≤ (0 : ℝ) := by
  linear_combination 

/-- ref ray 45: X = (1, 1, 2), Y = (0, -1, -1); 2 rows; slack 0. -/
theorem ray_45_K : ((1 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (2 : ℝ)) ∧ ((0 : ℝ) ≥ (-1 : ℝ) ∧ (-1 : ℝ) ≥ (-1 : ℝ)) := by norm_num

theorem ray_45 (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)
    (h35 : 0 ≤ (1 : ℝ) * p1 + (1 : ℝ) * q6 - (1 : ℝ)) (h50 : 0 ≤ (-1 : ℝ) * p1 - (1 : ℝ) * p4 + (1 : ℝ) * p5) :
    0 ≤ (-1 : ℝ) * p4 + (1 : ℝ) * p5 + (1 : ℝ) * q6 - (1 : ℝ) := by
  linear_combination (1 : ℝ) * h35 + (1 : ℝ) * h50

#print axioms ray_0
#print axioms ray_45
