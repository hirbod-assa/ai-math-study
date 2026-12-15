/-
refC addendum to N1/H1_weak_k3.lean (J07-H1 weak form, k = 3).
The definitions of u and h below are copied VERBATIM from N1/H1_weak_k3.lean (lines 16-28).
Adds what the N1 file does not state:
 (1) u equals the hinge form x + sum beta_i (x - kappa_i)^+ (slopes 1, 41/40, 9/8, 109/100, 6/5), hence
     Continuous u, and StrictMono u;
 (2) the violation with survival probabilities P(X >= x_i), P(X > x_i) computed INSIDE Lean as sums of
     the masses 4/5, 21/200, 11/400, 27/400 (not typed by hand), and the mean as sum p_i x_i.
-/
import Mathlib
set_option maxHeartbeats 4000000
noncomputable section

def u (x : ℝ) : ℝ :=
  if x < ((1 : ℝ) / 50) then (0 : ℝ) + (1 : ℝ) * (x - (0 : ℝ))
  else if x < ((17 : ℝ) / 125) then ((1 : ℝ) / 50) + ((41 : ℝ) / 40) * (x - ((1 : ℝ) / 50))
  else if x < ((87 : ℝ) / 200) then ((1389 : ℝ) / 10000) + ((9 : ℝ) / 8) * (x - ((17 : ℝ) / 125))
  else if x < ((3 : ℝ) / 5) then ((19011 : ℝ) / 40000) + ((109 : ℝ) / 100) * (x - ((87 : ℝ) / 200))
  else ((5241 : ℝ) / 8000) + ((6 : ℝ) / 5) * (x - ((3 : ℝ) / 5))

def h (p : ℝ) : ℝ :=
  if p < ((27 : ℝ) / 400) then 0
  else if p < ((19 : ℝ) / 200) then ((60429 : ℝ) / 1000000)
  else if p < ((1 : ℝ) / 5) then ((16979 : ℝ) / 200000)
  else if p < (1 : ℝ) then ((92459 : ℝ) / 500000)
  else 1

def uh (x : ℝ) : ℝ :=
  x + (1 / 40) * max (x - 1 / 50) 0 + (1 / 10) * max (x - 17 / 125) 0
    - (7 / 200) * max (x - 87 / 200) 0 + (11 / 100) * max (x - 3 / 5) 0

lemma u_eq_uh (x : ℝ) : u x = uh x := by
  unfold u uh
  split_ifs with h1 h2 h3 h4 <;>
  simp only [max_def] <;> split_ifs <;> linarith

theorem u_continuous : Continuous u := by
  have : u = uh := funext u_eq_uh
  rw [this]; unfold uh; fun_prop

theorem u_strictMono : StrictMono u := by
  intro a b hab
  unfold u; split_ifs <;> linarith

theorem h_monotone : Monotone h := by
  intro p r hpr
  unfold h; split_ifs <;> norm_num <;> linarith

theorem h_zero : h 0 = 0 := by unfold h; norm_num
theorem h_one : h 1 = 1 := by unfold h; norm_num

/-- frozen V for X = (0, 87/200, 83/100, 1) w.p. (4/5, 21/200, 11/400, 27/400); survival levels are
sums of masses, computed by Lean. -/
theorem violation_from_masses :
    let p1 : ℝ := 4/5; let p2 : ℝ := 21/200; let p3 : ℝ := 11/400; let p4 : ℝ := 27/400
    let x1 : ℝ := 0; let x2 : ℝ := 87/200; let x3 : ℝ := 83/100; let x4 : ℝ := 1
    p1 + p2 + p3 + p4 = 1 ∧ 0 < p1 ∧ 0 < p2 ∧ 0 < p3 ∧ 0 < p4 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < x4 ∧
    0 ≤ x1 ∧ x4 ≤ 1 ∧
    (h (p1 + p2 + p3 + p4) - h (p2 + p3 + p4)) * u x1 + (h (p2 + p3 + p4) - h (p3 + p4)) * u x2
      + (h (p3 + p4) - h p4) * u x3 + (h p4 - h 0) * u x4
      - u (p1 * x1 + p2 * x2 + p3 * x3 + p4 * x4) = 69021 / 5000000000 := by
  intro p1 p2 p3 p4 x1 x2 x3 x4
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [p1, p2, p3, p4, x1, x2, x3, x4]
  unfold h u; norm_num

end

#print axioms u_continuous
#print axioms u_strictMono
#print axioms violation_from_masses
