import Mathlib

/-!
# Three-piece counterexample to the strong form of J07-H1

Interval I = [0, 60].  u = max(t, 3t - 36, 11t - 460): convex piecewise linear, knots 0, 18, 53, 60,
values 0, 18, 123, 200, slopes 1, 3, 11.
Weighting function hs (step, increasing, hs 0 = 0, hs 1 = 1):
  hs p = 0 for p < 33/40,  9/16 for 33/40 ≤ p < 19/20,  2337/2920 for 19/20 ≤ p < 1,  1 for p ≥ 1.
(9/16 = φ_u(33/40) and 2337/2920 = φ_u(19/20), exact by Lemma 1 of the P1 report.)
Binary WRA: for all 0 ≤ y < x ≤ 60 and p ∈ [0,1], u y + hs p * (u x - u y) ≤ u (y + p (x - y)).
Lottery X: 0 w.p. 1/20, 28 w.p. 1/8, 60 w.p. 33/40 (E X = 53); survival levels P(X ≥ 28) = 19/20, P(X ≥ 60) = 33/40.
RDU (survival convention) V(X) = (hs 1 - hs (19/20)) u 0 + (hs (19/20) - hs (33/40)) u 28 + (hs (33/40) - hs 0) u 60
  > u (E X).
-/

noncomputable section

def u3 (t : ℝ) : ℝ := max (max t (3 * t - 36)) (11 * t - 460)

def hs3 (p : ℝ) : ℝ :=
  if p < 33 / 40 then 0 else if p < 19 / 20 then 9 / 16 else if p < 1 then 2337 / 2920 else 1

lemma u3_ge (t : ℝ) : t ≤ u3 t ∧ 3 * t - 36 ≤ u3 t ∧ 11 * t - 460 ≤ u3 t := by
  unfold u3
  exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩

lemma u3_cases (t : ℝ) : u3 t = t ∨ u3 t = 3 * t - 36 ∨ u3 t = 11 * t - 460 := by
  unfold u3
  rcases max_choice t (3 * t - 36) with h1 | h1 <;> rw [h1]
  · rcases max_choice t (11 * t - 460) with h | h <;> rw [h] <;> tauto
  · rcases max_choice (3 * t - 36) (11 * t - 460) with h | h <;> rw [h] <;> tauto

lemma u3_strictMono : StrictMono u3 := by
  intro a b hab
  obtain ⟨b1, b2, b3⟩ := u3_ge b
  rcases u3_cases a with h | h | h <;> rw [h] <;> linarith

lemma u3_continuous : Continuous u3 := by
  unfold u3
  fun_prop

/-- φ_u(33/40) ≥ 9/16 on [0,60]. -/
lemma bin_a (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 60) :
    u3 y + 9 / 16 * (u3 x - u3 y) ≤ u3 (y + 33 / 40 * (x - y)) := by
  obtain ⟨z1, z2, z3⟩ := u3_ge (y + 33 / 40 * (x - y))
  obtain ⟨y1, y2, y3⟩ := u3_ge y
  obtain ⟨x1, x2, x3⟩ := u3_ge x
  rcases u3_cases y with hy' | hy' | hy' <;>
  rcases u3_cases x with hx' | hx' | hx' <;>
  rw [hy', hx'] at * <;> linarith

/-- φ_u(19/20) ≥ 2337/2920 on [0,60]. -/
lemma bin_b (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 60) :
    u3 y + 2337 / 2920 * (u3 x - u3 y) ≤ u3 (y + 19 / 20 * (x - y)) := by
  obtain ⟨z1, z2, z3⟩ := u3_ge (y + 19 / 20 * (x - y))
  obtain ⟨y1, y2, y3⟩ := u3_ge y
  obtain ⟨x1, x2, x3⟩ := u3_ge x
  rcases u3_cases y with hy' | hy' | hy' <;>
  rcases u3_cases x with hx' | hx' | hx' <;>
  rw [hy', hx'] at * <;> linarith

lemma hs3_mono : Monotone hs3 := by
  intro a b hab
  unfold hs3
  split_ifs <;> norm_num at * <;> linarith

lemma binary_wra3 (y x p : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 60) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    u3 y + hs3 p * (u3 x - u3 y) ≤ u3 (y + p * (x - y)) := by
  have hd : 0 < x - y := by linarith
  have hux : u3 y < u3 x := u3_strictMono hyx
  unfold hs3
  split_ifs with h1 h2 h3
  · have : u3 y ≤ u3 (y + p * (x - y)) := u3_strictMono.monotone (by nlinarith)
    linarith
  · have hm : u3 (y + 33 / 40 * (x - y)) ≤ u3 (y + p * (x - y)) :=
      u3_strictMono.monotone (by nlinarith)
    have := bin_a y x hy hyx hx
    linarith
  · have hm : u3 (y + 19 / 20 * (x - y)) ≤ u3 (y + p * (x - y)) :=
      u3_strictMono.monotone (by nlinarith)
    have := bin_b y x hy hyx hx
    linarith
  · have hp : p = 1 := by linarith
    subst hp
    ring_nf
    linarith

lemma rdu_violation3 :
    (hs3 1 - hs3 (19 / 20)) * u3 0 + (hs3 (19 / 20) - hs3 (33 / 40)) * u3 28
      + (hs3 (33 / 40) - hs3 0) * u3 60 > u3 (1 / 20 * 0 + 1 / 8 * 28 + 33 / 40 * 60) := by
  unfold hs3 u3
  norm_num

theorem H1_strong_form_counterexample_3pieces :
    ∃ (U H : ℝ → ℝ), StrictMono U ∧ Continuous U ∧ Monotone H ∧ H 0 = 0 ∧ H 1 = 1 ∧
      (∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ H p ∧ H p ≤ 1) ∧
      (∀ y x p, 0 ≤ y → y < x → x ≤ 60 → 0 ≤ p → p ≤ 1 →
        U y + H p * (U x - U y) ≤ U (y + p * (x - y))) ∧
      (H 1 - H (19 / 20)) * U 0 + (H (19 / 20) - H (33 / 40)) * U 28 + (H (33 / 40) - H 0) * U 60
        > U (1 / 20 * 0 + 1 / 8 * 28 + 33 / 40 * 60) := by
  refine ⟨u3, hs3, u3_strictMono, u3_continuous, hs3_mono, ?_, ?_, ?_, binary_wra3, rdu_violation3⟩
  · unfold hs3; norm_num
  · unfold hs3; norm_num
  · intro p _ _
    unfold hs3
    split_ifs <;> norm_num

end


#print axioms H1_strong_form_counterexample_3pieces
