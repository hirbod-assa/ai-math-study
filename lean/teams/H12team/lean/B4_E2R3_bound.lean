/-
K1 (H12 team), 7 Dec 2026.  Item B4: the bound behind E2 R3 (H12/E2/RESULTS_E2.txt l.17-20; H12/P2/G3G4_proofs.tex l.279-281).
w = piecewise-linear through (0,0),(1/3,9/20),(1/2,7/10),(1,1)  (slopes 27/20, 3/2, 3/5; increasing, not cavex).
Lean checks: w(s) <= (7/5) s for s in [0,1], with equality iff s = 0 or s = 1/2; and w is not concave on [0,1/2]
(so not cavex with inflection >= 1/2) -- only the bound is required by the brief.
-/
import Mathlib.Tactic

namespace K1B4

noncomputable def w (x : ℝ) : ℝ :=
  if x ≤ 1/3 then 27/20 * x
  else if x ≤ 1/2 then 9/20 + 3/2 * (x - 1/3)
  else 7/10 + 3/5 * (x - 1/2)

theorem w_nodes : w 0 = 0 ∧ w (1/3) = 9/20 ∧ w (1/2) = 7/10 ∧ w 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [w]

theorem pieces_agree : (27/20 : ℝ) * (1/3) = 9/20 ∧ (9/20 : ℝ) + 3/2 * (1/2 - 1/3) = 7/10 ∧
    (7/10 : ℝ) + 3/5 * (1 - 1/2) = 1 := by norm_num

theorem w_strictMono : StrictMono w := by
  intro x y hxy; unfold w; split_ifs <;> linarith

theorem bound (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : w s ≤ 7/5 * s := by
  unfold w; split_ifs <;> linarith

theorem bound_eq_iff (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : w s = 7/5 * s ↔ (s = 0 ∨ s = 1/2) := by
  constructor
  · intro h
    unfold w at h
    split_ifs at h with ha hb
    · left; linarith
    · right; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num [w]

/-- the slopes increase from 27/20 to 3/2 at 1/3: w is not concave on [0,1/2] -/
theorem not_concave : ¬ ConcaveOn ℝ (Set.Icc (0:ℝ) (1/2)) w := by
  intro hc
  have key := hc.2 (show (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) from ⟨le_refl _, by norm_num⟩)
    (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) (1/2) from ⟨by norm_num, le_refl _⟩)
    (show (0:ℝ) ≤ 1/3 by norm_num) (show (0:ℝ) ≤ 2/3 by norm_num) (show (1/3:ℝ) + 2/3 = 1 by norm_num)
  simp only [smul_eq_mul] at key
  norm_num [w] at key

end K1B4

#print axioms K1B4.bound
#print axioms K1B4.bound_eq_iff
#print axioms K1B4.not_concave
