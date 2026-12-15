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


/-! refA additions: properties of u not stated in P2's file, the lottery written from masses,
and the axiom audit. -/

lemma u_knots : u 0 = 0 ∧ u 1 = 1 ∧ u 7 = 13 ∧ u 8 = 17 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold u <;> norm_num

lemma u_strictMono : StrictMono u := by
  intro a b hab
  unfold u; split_ifs <;> linarith

lemma u_eq_max (x : ℝ) : u x = max (max x (2 * x - 1)) (4 * x - 15) := by
  unfold u
  simp only [max_def]
  split_ifs <;> linarith

lemma u_continuous : Continuous u := by
  have : u = fun x => max (max x (2 * x - 1)) (4 * x - 15) := funext u_eq_max
  rw [this]; fun_prop

/-- h is below every binary ratio, i.e. h ≤ φ_u on [0,1] (φ_u as an infimum over y < x in [0,8]). -/
theorem h_le_ratio (y x p : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 8) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    h p ≤ (u (y + p * (x - y)) - u y) / (u x - u y) := by
  have hpos : 0 < u x - u y := by have := u_strictMono hyx; linarith
  rw [le_div_iff₀ hpos]
  have := binary_wra y x p hy (le_of_lt hyx) hx hp0 hp1
  linarith

/-- frozen V for a three-outcome lottery x1<x2<x3 with masses q1,q2,q3 (survival convention). -/
def V3 (x1 x2 x3 q1 q2 q3 : ℝ) : ℝ :=
  (h (q1 + q2 + q3) - h (q2 + q3)) * u x1 + (h (q2 + q3) - h q3) * u x2 + (h q3 - h 0) * u x3

theorem violation_from_masses :
    let q1 : ℝ := 2 / 25; let q2 : ℝ := 11 / 175; let q3 : ℝ := 6 / 7
    q1 + q2 + q3 = 1 ∧ 0 < q1 ∧ 0 < q2 ∧ 0 < q3 ∧ (0:ℝ) < 8 / 3 ∧ (8:ℝ) / 3 < 8 ∧
    V3 0 (8 / 3) 8 q1 q2 q3 - u (q1 * 0 + q2 * (8 / 3) + q3 * 8) = 5092 / 211225 := by
  intro q1 q2 q3
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [V3, q1, q2, q3]
  unfold h u; norm_num

end

#print axioms binary_wra
#print axioms three_point_violation
#print axioms gap_value
#print axioms h_mono
#print axioms h_le_ratio
#print axioms u_strictMono
#print axioms u_continuous
#print axioms violation_from_masses
