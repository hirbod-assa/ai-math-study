import Mathlib

/-!
# Counterexample to the strong form of J07-H1 (weak risk aversion in RDU decided by binary lotteries)

Interval I = [0, 60].  Utility u = max of four affine pieces (convex, piecewise linear):
knots 0, 5, 13, 53, 60; values 0, 100, 292, 1972, 2413; slopes 20, 24, 42, 63.
Weighting function hs (a step function, increasing, hs 0 = 0, hs 1 = 1):
  hs p = 0 for p < 1/12,  100/2413 for 1/12 ≤ p < 1/4,  146/965 for 1/4 ≤ p < 1,  1 for p ≥ 1.
Binary WRA: for all 0 ≤ y < x ≤ 60 and p ∈ [0,1],
  u y + hs p * (u x - u y) ≤ u (y + p (x - y))      (i.e. hs ≤ φ_u on [0,1]).
Three-outcome lottery X: 0 w.p. 3/4, 48 w.p. 1/6, 60 w.p. 1/12 (E X = 13).
RDU, survival convention: V(X) = Σ_i [hs(P(X ≥ x_i)) - hs(P(X > x_i))] u(x_i)
  = (hs 1 - hs (1/4)) u 0 + (hs (1/4) - hs (1/12)) u 48 + (hs (1/12) - hs 0) u 60  >  u 13.
-/

noncomputable section

def u (t : ℝ) : ℝ := max (max (20 * t) (24 * t - 20)) (max (42 * t - 254) (63 * t - 1367))

def hs (p : ℝ) : ℝ :=
  if p < 1 / 12 then 0 else if p < 1 / 4 then 100 / 2413 else if p < 1 then 146 / 965 else 1

lemma u_ge (t : ℝ) :
    20 * t ≤ u t ∧ 24 * t - 20 ≤ u t ∧ 42 * t - 254 ≤ u t ∧ 63 * t - 1367 ≤ u t := by
  unfold u
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma u_cases (t : ℝ) :
    u t = 20 * t ∨ u t = 24 * t - 20 ∨ u t = 42 * t - 254 ∨ u t = 63 * t - 1367 := by
  unfold u
  rcases max_choice (20 * t) (24 * t - 20) with h1 | h1 <;>
  rcases max_choice (42 * t - 254) (63 * t - 1367) with h2 | h2 <;>
  rw [h1, h2]
  · rcases max_choice (20 * t) (42 * t - 254) with h | h <;> rw [h] <;> tauto
  · rcases max_choice (20 * t) (63 * t - 1367) with h | h <;> rw [h] <;> tauto
  · rcases max_choice (24 * t - 20) (42 * t - 254) with h | h <;> rw [h] <;> tauto
  · rcases max_choice (24 * t - 20) (63 * t - 1367) with h | h <;> rw [h] <;> tauto

lemma u_strictMono : StrictMono u := by
  intro a b hab
  obtain ⟨b1, b2, b3, b4⟩ := u_ge b
  rcases u_cases a with h | h | h | h <;> rw [h] <;> linarith

lemma u_continuous : Continuous u := by
  unfold u
  fun_prop

/-- φ_u(1/4) ≥ 146/965 on I = [0,60]. -/
lemma bin_quarter (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 60) :
    u y + 146 / 965 * (u x - u y) ≤ u (y + 1 / 4 * (x - y)) := by
  obtain ⟨z1, z2, z3, z4⟩ := u_ge (y + 1 / 4 * (x - y))
  obtain ⟨y1, y2, y3, y4⟩ := u_ge y
  obtain ⟨x1, x2, x3, x4⟩ := u_ge x
  rcases u_cases y with hy' | hy' | hy' | hy' <;>
  rcases u_cases x with hx' | hx' | hx' | hx' <;>
  rw [hy', hx'] at * <;> linarith

/-- φ_u(1/12) ≥ 100/2413 on I = [0,60]. -/
lemma bin_twelfth (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 60) :
    u y + 100 / 2413 * (u x - u y) ≤ u (y + 1 / 12 * (x - y)) := by
  obtain ⟨z1, z2, z3, z4⟩ := u_ge (y + 1 / 12 * (x - y))
  obtain ⟨y1, y2, y3, y4⟩ := u_ge y
  obtain ⟨x1, x2, x3, x4⟩ := u_ge x
  rcases u_cases y with hy' | hy' | hy' | hy' <;>
  rcases u_cases x with hx' | hx' | hx' | hx' <;>
  rw [hy', hx'] at * <;> linarith

lemma hs_mono : Monotone hs := by
  intro a b hab
  unfold hs
  split_ifs <;> norm_num at * <;> linarith

lemma binary_wra (y x p : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 60) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    u y + hs p * (u x - u y) ≤ u (y + p * (x - y)) := by
  have hd : 0 < x - y := by linarith
  have hux : u y < u x := u_strictMono hyx
  unfold hs
  split_ifs with h1 h2 h3
  · have : u y ≤ u (y + p * (x - y)) := u_strictMono.monotone (by nlinarith)
    linarith
  · have hm : u (y + 1 / 12 * (x - y)) ≤ u (y + p * (x - y)) :=
      u_strictMono.monotone (by nlinarith)
    have := bin_twelfth y x hy hyx hx
    linarith
  · have hm : u (y + 1 / 4 * (x - y)) ≤ u (y + p * (x - y)) :=
      u_strictMono.monotone (by nlinarith)
    have := bin_quarter y x hy hyx hx
    linarith
  · have hp : p = 1 := by linarith
    subst hp
    ring_nf
    linarith

lemma rdu_violation :
    (hs 1 - hs (1 / 4)) * u 0 + (hs (1 / 4) - hs (1 / 12)) * u 48 + (hs (1 / 12) - hs 0) * u 60
      > u (3 / 4 * 0 + 1 / 6 * 48 + 1 / 12 * 60) := by
  unfold hs u
  norm_num

/-- The strong form of H1 fails: hs ≤ φ_u (binary WRA) but a three-outcome lottery violates WRA. -/
theorem H1_strong_form_counterexample :
    ∃ (U H : ℝ → ℝ), StrictMono U ∧ Continuous U ∧ Monotone H ∧ H 0 = 0 ∧ H 1 = 1 ∧
      (∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ H p ∧ H p ≤ 1) ∧
      (∀ y x p, 0 ≤ y → y < x → x ≤ 60 → 0 ≤ p → p ≤ 1 →
        U y + H p * (U x - U y) ≤ U (y + p * (x - y))) ∧
      (H 1 - H (1 / 4)) * U 0 + (H (1 / 4) - H (1 / 12)) * U 48 + (H (1 / 12) - H 0) * U 60
        > U (3 / 4 * 0 + 1 / 6 * 48 + 1 / 12 * 60) := by
  refine ⟨u, hs, u_strictMono, u_continuous, hs_mono, ?_, ?_, ?_, binary_wra, rdu_violation⟩
  · unfold hs; norm_num
  · unfold hs; norm_num
  · intro p _ _
    unfold hs
    split_ifs <;> norm_num

end

#print axioms H1_strong_form_counterexample
