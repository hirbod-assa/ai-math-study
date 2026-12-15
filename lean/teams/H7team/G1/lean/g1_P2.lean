/-
J07-H1, strong form: refutation (P2, 5 Dec 2026).

u : piecewise linear through (0,0),(1,1),(7,13),(8,17) on I = [0,8] (slopes 1,2,4).
h : step weighting  0 on [0,6/7), 89/119 on [6/7,23/25), 299/355 on [23/25,1), 1 at 1.
(1) h is increasing, h 0 = 0, h 1 = 1.
(2) binary WRA: every two-outcome lottery on I satisfies V_h <= u(mean); i.e. h <= phi_u.
(3) the three-outcome lottery X = 0 w.p. 2/25, 8/3 w.p. 11/175, 8 w.p. 6/7 has
    V_h(X) > u(E X), with V_h written exactly as in the frozen statement
    V(X) = sum_i [h(P(X >= x_i)) - h(P(X > x_i))] u(x_i).
So "WRA <=> h <= phi_u" fails.
-/
import Mathlib
set_option linter.unusedVariables false

noncomputable section

def u (x : ℝ) : ℝ := if x ≤ 1 then x else if x ≤ 7 then 2 * x - 1 else 4 * x - 15

def h (p : ℝ) : ℝ :=
  if p < 6 / 7 then 0 else if p < 23 / 25 then 89 / 119 else if p < 1 then 299 / 355 else 1

lemma u_mono {a b : ℝ} (hab : a ≤ b) : u a ≤ u b := by
  unfold u; split_ifs <;> linarith

lemma h_mono {p q : ℝ} (hpq : p ≤ q) : h p ≤ h q := by
  unfold h; split_ifs <;> linarith

lemma h_zero : h 0 = 0 := by unfold h; norm_num

lemma h_one : h 1 = 1 := by unfold h; norm_num

lemma h_range (p : ℝ) : 0 ≤ h p ∧ h p ≤ 1 := by
  unfold h; split_ifs <;> norm_num

/-- binary bound at level 6/7 with constant 89/119 -/
lemma levelA {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 8) :
    u y + 89 / 119 * (u x - u y) ≤ u (y + 6 / 7 * (x - y)) := by
  unfold u; split_ifs <;> linarith

/-- binary bound at level 23/25 with constant 299/355 -/
lemma levelB {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 8) :
    u y + 299 / 355 * (u x - u y) ≤ u (y + 23 / 25 * (x - y)) := by
  unfold u; split_ifs <;> linarith

/-- (2) binary weak risk aversion for (u,h) on I = [0,8] -/
theorem binary_wra (y x p : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 8)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    u y + h p * (u x - u y) ≤ u (y + p * (x - y)) := by
  have hd : 0 ≤ x - y := by linarith
  have huxy : u y ≤ u x := u_mono hyx
  unfold h
  split_ifs with h1 h2 h3
  · have : y ≤ y + p * (x - y) := by nlinarith
    have := u_mono this; linarith
  · have hle : y + 6 / 7 * (x - y) ≤ y + p * (x - y) := by nlinarith
    have := u_mono hle; have := levelA hy hyx hx; linarith
  · have hle : y + 23 / 25 * (x - y) ≤ y + p * (x - y) := by nlinarith
    have := u_mono hle; have := levelB hy hyx hx; linarith
  · have hp : p = 1 := le_antisymm hp1 (not_lt.mp h3)
    subst hp; ring_nf; linarith

/-- (3) the three-outcome violation. Values 0 < 8/3 < 8; P(X>=0)=1, P(X>0)=P(X>=8/3)=23/25,
P(X>8/3)=P(X>=8)=6/7, P(X>8)=0; E X = (11/175)(8/3) + (6/7) 8 = 3688/525. -/
theorem three_point_violation :
    (h 1 - h (23 / 25)) * u 0 + (h (23 / 25) - h (6 / 7)) * u (8 / 3)
      + (h (6 / 7) - h 0) * u 8 > u ((2 / 25) * 0 + (11 / 175) * (8 / 3) + (6 / 7) * 8) := by
  unfold h u; norm_num

/-- the gap is exactly 5092/211225 -/
theorem gap_value :
    (h 1 - h (23 / 25)) * u 0 + (h (23 / 25) - h (6 / 7)) * u (8 / 3)
      + (h (6 / 7) - h 0) * u 8 - u ((2 / 25) * 0 + (11 / 175) * (8 / 3) + (6 / 7) * 8)
      = 5092 / 211225 := by
  unfold h u; norm_num

end

#print axioms binary_wra
#print axioms three_point_violation
#print axioms gap_value
#print axioms h_mono
