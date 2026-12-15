/-
L1. Exact arithmetic of the two explicit counterexamples to the layer formula (LF_2) in
H4layer/H4layer-note.tex: Example `ex:shared` (lines 80-95) and Proposition `prop:hstar`(ii) (lines 228-267).

What is formalised (real arithmetic only; nothing probabilistic):

* `h` : the distortion through (0,0),(1/5,1/2),(4/5,3/5),(1,1), slopes 5/2, 1/6, 2, written by cases.
  Outside [0,1] the formula just extends the outer pieces linearly; only [0,1] is ever used.
* `g s = sInf {h x + h (s-x) : x ∈ [0,1], s-x ∈ [0,1]}` = (h □ h)(s) on [0,1] (inf-convolution, n = 2).
  Each value of g is obtained by proving `IsLeast` of that set (lower bound for every feasible x AND
  attainment at an explicit x), then `IsLeast.csInf_eq`.
* `S` : the tail function t ↦ P(X > t) of X ∈ {1,2} with P(X = 2) = 1/2, written directly as a step
  function of t (1 on t < 1, 1/2 on 1 ≤ t < 2, 0 on t ≥ 2); `rhoX d = ∫_0^2 d(S t) dt`.
  `rhoX_eq` proves rhoX d = d 1 + d (1/2) for every d : ℝ → ℝ (no hypothesis on d).
* The allocation cost: for an indicator, rho_h(1_E) = ∫_0^1 h(P(E)) dt = h(P(E)); here this is
  only stated as the number h(P(E)) + h(P(F)) (the identity rho_h(1_E) = h(P(E)) is NOT formalised).
  Comment (not formalised): 1_E + 1_F = 1_{E ∪ F} + 1_{E ∩ F}; with E ∪ F = Ω and E ∩ F = B,
  P(B) = 1/2, this is 1 + 1_B, which has the law of X.
* `hstar`, `gstar`: the same for h_⋆ (slopes 1, 1/2, 5/4 on [0,1/4],[1/4,1/2],[1/2,1]).

NOT formalised: probability spaces, events, the Choquet integral of a random variable, the identity
1_E + 1_F = X, the definition of the inf-convolution of risk measures, and any statement that the
allocation cost 71/60 (or 3/4) is the true infimum over allocations; only "this allocation costs less
than the layer value" is proved, which is all a counterexample needs.
-/
import Mathlib

open Set MeasureTheory intervalIntegral

namespace H4team.L1

/-! ### The distortion h of Example `ex:shared` -/

/-- h: piecewise linear through (0,0), (1/5,1/2), (4/5,3/5), (1,1). -/
noncomputable def h (x : ℝ) : ℝ :=
  if x ≤ 1 / 5 then 5 / 2 * x else if x ≤ 4 / 5 then 1 / 2 + (x - 1 / 5) / 6 else 3 / 5 + 2 * (x - 4 / 5)

theorem h_values : h 0 = 0 ∧ h (1 / 5) = 1 / 2 ∧ h (4 / 5) = 3 / 5 ∧ h 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [h]

/-- The three pieces and their slopes 5/2, 1/6, 2. -/
theorem h_piece1 (x : ℝ) (hx : x ≤ 1 / 5) : h x = 5 / 2 * x := by
  unfold h; split_ifs <;> linarith

theorem h_piece2 (x : ℝ) (hx1 : 1 / 5 ≤ x) (hx2 : x ≤ 4 / 5) : h x = 1 / 2 + 1 / 6 * (x - 1 / 5) := by
  unfold h; split_ifs <;> linarith

theorem h_piece3 (x : ℝ) (hx : 4 / 5 ≤ x) : h x = 3 / 5 + 2 * (x - 4 / 5) := by
  unfold h; split_ifs <;> linarith

theorem h_slopes :
    (∀ x y, x ≤ 1 / 5 → y ≤ 1 / 5 → h y - h x = 5 / 2 * (y - x)) ∧
    (∀ x y, 1 / 5 ≤ x → x ≤ 4 / 5 → 1 / 5 ≤ y → y ≤ 4 / 5 → h y - h x = 1 / 6 * (y - x)) ∧
    (∀ x y, 4 / 5 ≤ x → 4 / 5 ≤ y → h y - h x = 2 * (y - x)) := by
  refine ⟨fun x y hx hy => ?_, fun x y hx1 hx2 hy1 hy2 => ?_, fun x y hx hy => ?_⟩
  · rw [h_piece1 x hx, h_piece1 y hy]; ring
  · rw [h_piece2 x hx1 hx2, h_piece2 y hy1 hy2]; ring
  · rw [h_piece3 x hx, h_piece3 y hy]; ring

/-- Feasible values {h x + h (s-x) : x ∈ [0,1], s-x ∈ [0,1]}. -/
def feas (d : ℝ → ℝ) (s : ℝ) : Set ℝ :=
  {v | ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ s - x ∧ s - x ≤ 1 ∧ d x + d (s - x) = v}

/-- g = h □ h (inf-convolution, n = 2), as an infimum of a set of reals. -/
noncomputable def g (s : ℝ) : ℝ := sInf (feas h s)

/-! #### T1: g(1) = 1 and g(1/2) = 11/20 -/

/-- T1(a), lower bound: h(x) + h(1-x) ≥ 1 on [0,1]. -/
theorem T1a_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 1 ≤ h x + h (1 - x) := by
  unfold h; split_ifs <;> linarith

theorem T1a_attained : h 0 + h (1 - 0) = 1 := by norm_num [h]

theorem g_one_isLeast : IsLeast (feas h 1) 1 := by
  refine ⟨⟨0, by norm_num, by norm_num, by norm_num, by norm_num, T1a_attained⟩, ?_⟩
  rintro v ⟨x, hx0, hx1, -, -, rfl⟩
  exact T1a_bound x hx0 hx1

theorem T1a_g_one : g 1 = 1 := g_one_isLeast.csInf_eq

/-- T1(b), lower bound: h(x) + h(1/2-x) ≥ 11/20 on [0,1/2]. -/
theorem T1b_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 11 / 20 ≤ h x + h (1 / 2 - x) := by
  unfold h; split_ifs <;> linarith

/-- T1(b), attainment: the minimiser is x = 0 (and, by symmetry, x = 1/2). -/
theorem T1b_attained : h 0 + h (1 / 2 - 0) = 11 / 20 ∧ h (1 / 2) + h (1 / 2 - 1 / 2) = 11 / 20 := by
  constructor <;> norm_num [h]

/-- The point x = 1/5 suggested in the brief is NOT a minimiser: there the sum is 61/60 > 11/20. -/
theorem T1b_not_at_one_fifth : h (1 / 5) + h (1 / 2 - 1 / 5) = 61 / 60 ∧ (11 / 20 : ℝ) < 61 / 60 := by
  constructor <;> norm_num [h]

/-- The note's piecewise formulas for x ↦ h(x) + h(1/2 - x). -/
theorem T1b_note_formulas :
    (∀ x, 0 ≤ x → x ≤ 1 / 5 → h x + h (1 / 2 - x) = 11 / 20 + 7 / 3 * x) ∧
    (∀ x, 1 / 5 ≤ x → x ≤ 1 / 4 → h x + h (1 / 2 - x) = 61 / 60) := by
  constructor
  · intro x hx0 hx1
    rw [h_piece1 x hx1, h_piece2 (1 / 2 - x) (by linarith) (by linarith)]; ring
  · intro x hx0 hx1
    rw [h_piece2 x hx0 (by linarith), h_piece2 (1 / 2 - x) (by linarith) (by linarith)]; ring

theorem g_half_isLeast : IsLeast (feas h (1 / 2)) (11 / 20) := by
  refine ⟨⟨0, by norm_num, by norm_num, by norm_num, by norm_num, T1b_attained.1⟩, ?_⟩
  rintro v ⟨x, hx0, -, hx2, -, rfl⟩
  exact T1b_bound x hx0 (by linarith)

theorem T1b_g_half : g (1 / 2) = 11 / 20 := g_half_isLeast.csInf_eq

/-! #### T2: the layer value ρ_g(X) = g(1) + g(1/2) = 31/20 -/

/-- Tail function t ↦ P(X > t) of X ∈ {1,2}, P(X = 2) = 1/2 (given directly, not derived). -/
noncomputable def S (t : ℝ) : ℝ := if t < 1 then 1 else if t < 2 then 1 / 2 else 0

/-- ρ_d(X) = ∫_0^2 d(P(X > t)) dt for this X (X ≤ 2, so the integrand vanishes after 2 when d 0 = 0). -/
noncomputable def rhoX (d : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..2, d (S t)

theorem rhoX_eq (d : ℝ → ℝ) : rhoX d = d 1 + d (1 / 2) := by
  have e1 : EqOn (fun _ => d 1) (fun t => d (S t)) (uIoo (0 : ℝ) 1) := by
    intro t ht
    rw [uIoo_of_le (by norm_num)] at ht
    simp [S, ht.2]
  have e2 : EqOn (fun _ => d (1 / 2)) (fun t => d (S t)) (uIoo (1 : ℝ) 2) := by
    intro t ht
    rw [uIoo_of_le (by norm_num)] at ht
    simp [S, ht.2, not_lt.mpr ht.1.le]
  have i1 : IntervalIntegrable (fun t => d (S t)) volume 0 1 :=
    (intervalIntegrable_const (c := d 1)).congr_uIoo e1
  have i2 : IntervalIntegrable (fun t => d (S t)) volume 1 2 :=
    (intervalIntegrable_const (c := d (1 / 2))).congr_uIoo e2
  rw [rhoX, ← integral_add_adjacent_intervals i1 i2, ← integral_congr_uIoo e1,
    ← integral_congr_uIoo e2]
  simp; norm_num

/-- Layer value L = 1·g(1) + 1·g(1/2). -/
noncomputable def L : ℝ := 1 * g 1 + 1 * g (1 / 2)

theorem T2_layer : L = 31 / 20 ∧ rhoX g = 31 / 20 := by
  have : L = 31 / 20 := by rw [L, T1a_g_one, T1b_g_half]; norm_num
  exact ⟨this, by rw [rhoX_eq, ← this, L]; ring⟩

/-! #### T3: an allocation that costs 71/60 < 31/20 -/

/-- Cost h(P(E)) + h(P(F)) of the allocation (1_E, 1_F); ρ_h(1_E) = h(P(E)) is not formalised. -/
noncomputable def cost (pE pF : ℝ) : ℝ := h pE + h pF

/-- Brief's allocation: P(E) = 4/5, P(F) = 7/10, E ∪ F = Ω ⇒ P(E ∩ F) = 4/5 + 7/10 - 1 = 1/2. -/
theorem T3_brief :
    (4 / 5 : ℝ) + 7 / 10 - 1 = 1 / 2 ∧ cost (4 / 5) (7 / 10) = 71 / 60 ∧
    cost (4 / 5) (7 / 10) < L ∧ L - cost (4 / 5) (7 / 10) = 11 / 30 := by
  have hc : cost (4 / 5) (7 / 10) = 71 / 60 := by norm_num [cost, h]
  refine ⟨by norm_num, hc, ?_, ?_⟩ <;> rw [hc, T2_layer.1] <;> norm_num

/-- Note's allocation (ex:shared): P(E\F) = P(F\E) = 1/4, P(E ∩ F) = 1/2, so P(E) = P(F) = 3/4;
cost 2 h(3/4) = 2(1/2 + (3/4 - 1/5)/6) = 71/60. -/
theorem T3_note :
    (1 / 4 : ℝ) + 1 / 4 + 1 / 2 = 1 ∧ (1 / 4 : ℝ) + 1 / 2 = 3 / 4 ∧
    cost (3 / 4) (3 / 4) = 2 * (1 / 2 + (3 / 4 - 1 / 5) / 6) ∧ cost (3 / 4) (3 / 4) = 71 / 60 ∧
    cost (3 / 4) (3 / 4) < rhoX g ∧ rhoX g - cost (3 / 4) (3 / 4) = 11 / 30 := by
  have hc : cost (3 / 4) (3 / 4) = 71 / 60 := by norm_num [cost, h]
  refine ⟨by norm_num, by norm_num, by norm_num [cost, h], hc, ?_, ?_⟩ <;>
    rw [hc, T2_layer.2] <;> norm_num

/-! ### Proposition `prop:hstar`: the distortion h_⋆ -/

/-- h_⋆: slopes 1, 1/2, 5/4 on [0,1/4], [1/4,1/2], [1/2,1]; as in the note:
t, (t + 1/4)/2, (5t - 1)/4. -/
noncomputable def hstar (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then x else if x ≤ 1 / 2 then (x + 1 / 4) / 2 else (5 * x - 1) / 4

theorem hstar_values :
    hstar 0 = 0 ∧ hstar (1 / 4) = 1 / 4 ∧ hstar (1 / 2) = 3 / 8 ∧ hstar 1 = 1 ∧
    (3 / 8 : ℝ) + 5 / 4 * (1 - 1 / 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [hstar]

theorem hstar_slopes :
    (∀ x y, x ≤ 1 / 4 → y ≤ 1 / 4 → hstar y - hstar x = 1 * (y - x)) ∧
    (∀ x y, 1 / 4 ≤ x → x ≤ 1 / 2 → 1 / 4 ≤ y → y ≤ 1 / 2 → hstar y - hstar x = 1 / 2 * (y - x)) ∧
    (∀ x y, 1 / 2 ≤ x → 1 / 2 ≤ y → hstar y - hstar x = 5 / 4 * (y - x)) := by
  refine ⟨fun x y hx hy => ?_, fun x y hx1 hx2 hy1 hy2 => ?_, fun x y hx hy => ?_⟩ <;>
    (unfold hstar; split_ifs <;> linarith)

/-- g_⋆ = h_⋆ □ h_⋆. -/
noncomputable def gstar (s : ℝ) : ℝ := sInf (feas hstar s)

/-! #### T4 -/

/-- (Lean's linter shows the hypotheses 0 ≤ x ≤ 3/4 are not used: the bound holds for every real x.) -/
theorem T4_bound_3_4 (x : ℝ) (_hx0 : 0 ≤ x) (_hx1 : x ≤ 3 / 4) :
    5 / 8 ≤ hstar x + hstar (3 / 4 - x) := by
  unfold hstar; split_ifs <;> linarith

theorem T4_attained_3_4 :
    hstar (1 / 4) + hstar (3 / 4 - 1 / 4) = 5 / 8 ∧ hstar (1 / 2) + hstar (3 / 4 - 1 / 2) = 5 / 8 := by
  constructor <;> norm_num [hstar]

theorem gstar_3_4_isLeast : IsLeast (feas hstar (3 / 4)) (5 / 8) := by
  refine ⟨⟨1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, T4_attained_3_4.1⟩, ?_⟩
  rintro v ⟨x, hx0, -, hx2, -, rfl⟩
  exact T4_bound_3_4 x hx0 (by linarith)

theorem T4_gstar_3_4 : gstar (3 / 4) = 5 / 8 := gstar_3_4_isLeast.csInf_eq

/-- On [0,1/4] the sum h_⋆(x) + h_⋆(1/4 - x) is identically 1/4 (so ≥ 1/4, equality at every x,
in particular at x = 0 and x = 1/4). -/
theorem T4_const_1_4 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) : hstar x + hstar (1 / 4 - x) = 1 / 4 := by
  unfold hstar; split_ifs <;> linarith

theorem gstar_1_4_isLeast : IsLeast (feas hstar (1 / 4)) (1 / 4) := by
  refine ⟨⟨0, by norm_num, by norm_num, by norm_num, by norm_num, T4_const_1_4 0 le_rfl (by norm_num)⟩, ?_⟩
  rintro v ⟨x, hx0, -, hx2, -, rfl⟩
  exact (T4_const_1_4 x hx0 (by linarith)).ge

theorem T4_gstar_1_4 : gstar (1 / 4) = 1 / 4 := gstar_1_4_isLeast.csInf_eq

/-- Tail function of X = 1_D + 1_C with C ⊆ D, P(D) = 3/4, P(C) = 1/4 (given directly). -/
noncomputable def Sstar (t : ℝ) : ℝ := if t < 1 then 3 / 4 else if t < 2 then 1 / 4 else 0

noncomputable def rhoXstar (d : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..2, d (Sstar t)

theorem rhoXstar_eq (d : ℝ → ℝ) : rhoXstar d = d (3 / 4) + d (1 / 4) := by
  have e1 : EqOn (fun _ => d (3 / 4)) (fun t => d (Sstar t)) (uIoo (0 : ℝ) 1) := by
    intro t ht
    rw [uIoo_of_le (by norm_num)] at ht
    simp [Sstar, ht.2]
  have e2 : EqOn (fun _ => d (1 / 4)) (fun t => d (Sstar t)) (uIoo (1 : ℝ) 2) := by
    intro t ht
    rw [uIoo_of_le (by norm_num)] at ht
    simp [Sstar, ht.2, not_lt.mpr ht.1.le]
  have i1 : IntervalIntegrable (fun t => d (Sstar t)) volume 0 1 :=
    (intervalIntegrable_const (c := d (3 / 4))).congr_uIoo e1
  have i2 : IntervalIntegrable (fun t => d (Sstar t)) volume 1 2 :=
    (intervalIntegrable_const (c := d (1 / 4))).congr_uIoo e2
  rw [rhoXstar, ← integral_add_adjacent_intervals i1 i2, ← integral_congr_uIoo e1,
    ← integral_congr_uIoo e2]
  simp; norm_num

/-- T4 / prop:hstar(ii): layer value 7/8; allocation P(E) = P(F) = 1/2 (E ∩ F = C, E ∪ F = D:
1/2 + 1/2 = 3/4 + 1/4) costs 2 h_⋆(1/2) = 3/4 < 7/8, gap 1/8. -/
theorem T4_hstar :
    gstar (3 / 4) + gstar (1 / 4) = 7 / 8 ∧ rhoXstar gstar = 7 / 8 ∧
    (1 / 2 : ℝ) + 1 / 2 = 3 / 4 + 1 / 4 ∧
    hstar (1 / 2) + hstar (1 / 2) = 3 / 4 ∧ (3 / 4 : ℝ) < 7 / 8 ∧ (7 / 8 : ℝ) - 3 / 4 = 1 / 8 := by
  have hL : gstar (3 / 4) + gstar (1 / 4) = 7 / 8 := by
    rw [T4_gstar_3_4, T4_gstar_1_4]; norm_num
  refine ⟨hL, by rw [rhoXstar_eq, hL], by norm_num, by norm_num [hstar], by norm_num, by norm_num⟩

/-! #### T5: h_⋆(x) + h_⋆(1-x) ≥ 1 is FALSE; in fact g_⋆(1) = 3/4 (the note's (F3)) -/

/-- (The hypothesis 0 ≤ x is not used.) -/
theorem T5_bound (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 3 / 4 ≤ hstar x + hstar (1 - x) := by
  unfold hstar; split_ifs <;> linarith

theorem gstar_one_isLeast : IsLeast (feas hstar 1) (3 / 4) := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [hstar]⟩, ?_⟩
  rintro v ⟨x, hx0, hx1, -, -, rfl⟩
  exact T5_bound x hx0 hx1

theorem T5_gstar_one : gstar 1 = 3 / 4 := gstar_one_isLeast.csInf_eq

theorem T5_claim_false :
    ¬ (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 ≤ hstar x + hstar (1 - x)) ∧
    hstar (1 / 4) + hstar (1 - 1 / 4) = 15 / 16 := by
  refine ⟨fun H => ?_, by norm_num [hstar]⟩
  have := H (1 / 2) (by norm_num) (by norm_num)
  norm_num [hstar] at this

end H4team.L1
