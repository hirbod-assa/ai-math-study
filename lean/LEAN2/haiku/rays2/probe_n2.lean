import Mathlib

/-!
Probe for the n = 2 ray claim (S = Fin 3).

The pair `X = (1,1,0)`, `Y = (0,-1,-1)` is a 1-dimensional flat of the arrangement of
the linear forms `Phi X Y` (coordinates `(X 0, X 1, X 2, Y 0, Y 1, Y 2)`): five active
forms of rank five.  Its sum `X + Y = (1,0,-1)` has both signs, but the pair is NOT
anti-comonotone.  So the mixed-sign ray lies outside the anti-comonotone region, and
any "no mixed-sign ray" statement must be restricted to that region.
-/

namespace RaysProbe

/-- `X = (1,1,0)` on `S = Fin 3`. -/
def X : Fin 3 → ℝ := ![1, 1, 0]

/-- `Y = (0,-1,-1)` on `S = Fin 3`. -/
def Y : Fin 3 → ℝ := ![0, -1, -1]

/-- the sum `X + Y` takes both signs. -/
theorem sum_both_signs : (∃ s, 0 < X s + Y s) ∧ (∃ s, X s + Y s < 0) := by
  refine ⟨⟨0, ?_⟩, ⟨2, ?_⟩⟩ <;> norm_num [X, Y]

/-- the pair is not anti-comonotone: `(X 0 - X 2) (Y 0 - Y 2) = 1 > 0`. -/
theorem not_antiComonotone : ¬ ∀ s t : Fin 3, (X s - X t) * (Y s - Y t) ≤ 0 := by
  intro h
  have h02 := h 0 2
  norm_num [X, Y] at h02

/-- the five active equalities, evaluated at `(X,Y)` in the coordinates
`(X 0, X 1, X 2, Y 0, Y 1, Y 2)`: `X 2 = 0`, `X 0 - X 1 = 0`, `Y 0 = 0`,
`Y 1 - Y 2 = 0`, `X 1 + Y 1 = 0`. -/
theorem active_vanish :
    (0:ℝ) * 1 + 0 * 1 + 1 * 0 + 0 * 0 + 0 * (-1) + 0 * (-1) = 0 ∧
    (1:ℝ) * 1 + (-1) * 1 + 0 * 0 + 0 * 0 + 0 * (-1) + 0 * (-1) = 0 ∧
    (0:ℝ) * 1 + 0 * 1 + 0 * 0 + 1 * 0 + 0 * (-1) + 0 * (-1) = 0 ∧
    (0:ℝ) * 1 + 0 * 1 + 0 * 0 + 0 * 0 + 1 * (-1) + (-1) * (-1) = 0 ∧
    (0:ℝ) * 1 + 1 * 1 + 0 * 0 + 0 * 0 + 1 * (-1) + 0 * (-1) = 0 := by
  norm_num

/-- the five active forms have rank five in `ℝ^6`, so their common kernel is a line,
which is the ray `(X,Y)`. -/
theorem active_rank (a1 a2 a3 a4 a5 : ℝ)
    (h : a1 • ![(0:ℝ), 0, 1, 0, 0, 0] + a2 • ![(1:ℝ), -1, 0, 0, 0, 0]
        + a3 • ![(0:ℝ), 0, 0, 1, 0, 0] + a4 • ![(0:ℝ), 0, 0, 0, 1, -1]
        + a5 • ![(0:ℝ), 1, 0, 0, 1, 0] = 0) :
    a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  simp at e0 e1 e2 e3 e4 e5
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end RaysProbe

#print axioms RaysProbe.sum_both_signs
#print axioms RaysProbe.not_antiComonotone
#print axioms RaysProbe.active_vanish
#print axioms RaysProbe.active_rank
