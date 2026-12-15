/-
K1 (H12 team), 7 Dec 2026.  Item B2: the dual certificate of H12/X1/g4_O1_cav3c_certificate.py.
w = cav3c = piecewise-linear through (0,0),(1/3,1/2),(1/2,13/20),(2/3,7/10),(5/6,4/5),(1,1).  n = 3, X = 1, Yaari agents.
The certificate is the finite inequality system
  (D1)  3 w(s) - (9/2) s <= 0   for all s in [0,1]      (alpha_1 = alpha_2 = 0; equality on [0,1/3])
  (D2)  5 w(s) - (9/2) s <= 1   for all s in [0,1]      (alpha_3 = 1; equality on [1/3,1/2])
  (D3)  alpha_1 + alpha_2 + alpha_3 + kappa = 0 + 0 + 1 + 9/2 = 11/2
together with the attainment data
  (D4)  lambda . z = 11/2 for z = (33/76, 33/76, 11/19); the three jackpot points also give 11/2;
  (D5)  the explicit 5-cell allocation (cells 1/4,1/4,1/3,1/12,1/12) has row sums 1, cell sum 1 and Choquet values z.
Hand step (NOT in Lean): for any allocation (Y_i) of X = 1 with survival functions S_i,
  sum_i lambda_i rho_w(Y_i) = int_0^1 sum_i lambda_i w(S_i(t)) dt <= int_0^1 sum_i (alpha_i + kappa S_i(t)) dt
                            = sum alpha_i + kappa sum_i E Y_i = 11/2,
which is the pointwise inequality `dual_pointwise` below integrated over t in [0,1].
Choquet values of the step laws in (D5) use the layer formula rho = sum (level gap) * w(survival prob) (hand formula).
-/
import Mathlib.Tactic

namespace K1B2

noncomputable def w (x : ℝ) : ℝ :=
  if x ≤ 1/3 then 3/2 * x
  else if x ≤ 1/2 then 1/2 + 9/10 * (x - 1/3)
  else if x ≤ 2/3 then 13/20 + 3/10 * (x - 1/2)
  else if x ≤ 5/6 then 7/10 + 3/5 * (x - 2/3)
  else 4/5 + 6/5 * (x - 5/6)

theorem w_nodes : w 0 = 0 ∧ w (1/3) = 1/2 ∧ w (1/2) = 13/20 ∧ w (2/3) = 7/10 ∧ w (5/6) = 4/5 ∧ w 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [w]

theorem pieces_agree :
    (3/2 : ℝ) * (1/3) = 1/2 ∧ (1/2 : ℝ) + 9/10 * (1/2 - 1/3) = 13/20 ∧
    (13/20 : ℝ) + 3/10 * (2/3 - 1/2) = 7/10 ∧ (7/10 : ℝ) + 3/5 * (5/6 - 2/3) = 4/5 ∧
    (4/5 : ℝ) + 6/5 * (1 - 5/6) = 1 := by norm_num

/-- (D1) -/
theorem D1 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : 3 * w s - 9/2 * s ≤ 0 := by
  unfold w; split_ifs <;> linarith

theorem D1_eq (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1/3) : 3 * w s - 9/2 * s = 0 := by
  unfold w; split_ifs <;> linarith

/-- (D2) -/
theorem D2 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : 5 * w s - 9/2 * s ≤ 1 := by
  unfold w; split_ifs <;> linarith

theorem D2_eq (s : ℝ) (h0 : 1/3 ≤ s) (h1 : s ≤ 1/2) : 5 * w s - 9/2 * s = 1 := by
  unfold w; split_ifs <;> linarith

/-- the maxima are attained, so alpha = (0,0,1) exactly -/
theorem alpha_attained : 3 * w 0 - 9/2 * 0 = 0 ∧ 5 * w (1/3) - 9/2 * (1/3) = 1 := by
  constructor <;> norm_num [w]

/-- (D3) and the pointwise dual inequality (integrate over t to get the bound 11/2) -/
theorem D3 : (0:ℝ) + 0 + 1 + 9/2 = 11/2 := by norm_num

theorem dual_pointwise (s1 s2 s3 : ℝ) (h1 : 0 ≤ s1 ∧ s1 ≤ 1) (h2 : 0 ≤ s2 ∧ s2 ≤ 1) (h3 : 0 ≤ s3 ∧ s3 ≤ 1) :
    3 * w s1 + 3 * w s2 + 5 * w s3 ≤ (0 + 0 + 1) + 9/2 * (s1 + s2 + s3) := by
  have a := D1 s1 h1.1 h1.2
  have b := D1 s2 h2.1 h2.2
  have c := D2 s3 h3.1 h3.2
  linarith

/-- (D4) -/
theorem D4 :
    (3:ℝ) * (33/76) + 3 * (33/76) + 5 * (11/19) = 11/2 ∧
    (3:ℝ) * w (1/6) + 3 * w (1/3) + 5 * w (1/2) = 11/2 ∧
    (3:ℝ) * w (1/3) + 3 * w (1/6) + 5 * w (1/2) = 11/2 ∧
    (3:ℝ) * w (1/3) + 3 * w (1/3) + 5 * w (1/3) = 11/2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [w]

/-- (D5) cells C1 (1/4): (1,0,0); C2 (1/4): (0,1,0); A (1/3): (0,0,1); B1 (1/12): (9/19,0,10/19); B2 (1/12): (0,9/19,10/19).
Agent 1: Y1 = 1 on C1, 9/19 on B1 => P(Y1 > t) = 1/3 on [0,9/19), 1/4 on [9/19,1).  Agent 2 symmetric.
Agent 3: Y3 = 1 on A, 10/19 on B1 ∪ B2 => P(Y3 > t) = 1/2 on [0,10/19), 1/3 on [10/19,1). -/
theorem D5 :
    (1/4 : ℝ) + 1/4 + 1/3 + 1/12 + 1/12 = 1 ∧ (9/19 : ℝ) + 10/19 = 1 ∧
    (1/4 : ℝ) + 1/12 = 1/3 ∧ (1/3 : ℝ) + 1/12 + 1/12 = 1/2 ∧
    (9/19 : ℝ) * w (1/3) + (1 - 9/19) * w (1/4) = 33/76 ∧
    (10/19 : ℝ) * w (1/2) + (1 - 10/19) * w (1/3) = 11/19 ∧
    -- means: E Y1 = E Y2 = 1/4 + (9/19)(1/12), E Y3 = 1/3 + (10/19)(1/6); they sum to 1
    ((1/4 : ℝ) + 9/19 * (1/12)) * 2 + (1/3 + 10/19 * (1/6)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [w]

end K1B2

#print axioms K1B2.D1
#print axioms K1B2.D2
#print axioms K1B2.dual_pointwise
#print axioms K1B2.D4
#print axioms K1B2.D5
#print axioms K1B2.alpha_attained
