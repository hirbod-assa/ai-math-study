import Mathlib

/-!
# The fan of the proof of `amb:thm:suff` (definitions)

Source: APPROACH/proofs/amb.tex, proof of Theorem `amb:thm:suff`, part (A) ⇒ (B):

  "Number the states so that the AC pair lies in
   K = {(X,Y) ∈ ℝ^{2n} : x_1 ≤ … ≤ x_n, y_1 ≥ … ≥ y_n} and let Z = X + Y.  Consider the linear forms
     x_i, y_i, z_i (i ∈ S),  x_{i+1} - x_i, y_i - y_{i+1} (i < n),  z_i - z_j (i < j).
   For each choice of a weak sign for each form, the set of points of K where the forms have
   these signs is a polyhedral cone, a *cell*; the cells cover K. … it suffices to show F ≥ 0 at
   every generator of an extreme ray."

Here a point is a pair `p = (X, Y)` of functions `Fin n → ℝ` (states `0, …, n-1`).
`Form n` is exactly the list of forms above, `Form.val f p` its value.  A weak sign choice is a
function `σ : Form n → Bool` (`true` : `≥ 0`, `false` : `≤ 0`), and `cell σ` is the set of points
of `K` where every form has its chosen weak sign.  `IsExtremeRay C p` is the standard notion
(`p ∈ C`, `p ≠ 0`, and whenever `a + b = p` with `a, b ∈ C`, `a` is a nonnegative multiple of `p`).
`FanRay p` : `p` generates an extreme ray of some cell.
-/

set_option linter.all false

namespace FanO

/-- a point `(X, Y)` of `ℝ^n × ℝ^n` -/
abbrev Pt (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- the linear forms of the proof (indices 0-based) -/
inductive Form (n : ℕ)
  | x (i : Fin n)
  | y (i : Fin n)
  | z (i : Fin n)
  /-- `x_{i+1} - x_i` -/
  | dx (i : ℕ) (h : i + 1 < n)
  /-- `y_i - y_{i+1}` -/
  | dy (i : ℕ) (h : i + 1 < n)
  /-- `z_i - z_j`, `i < j` -/
  | dz (i j : Fin n) (h : i < j)

/-- value of a form at `p = (X, Y)`, with `Z = X + Y` -/
def Form.val {n : ℕ} : Form n → Pt n → ℝ
  | .x i, p => p.1 i
  | .y i, p => p.2 i
  | .z i, p => p.1 i + p.2 i
  | .dx i h, p => p.1 ⟨i + 1, h⟩ - p.1 ⟨i, by omega⟩
  | .dy i h, p => p.2 ⟨i, by omega⟩ - p.2 ⟨i + 1, h⟩
  | .dz i j _, p => (p.1 i + p.2 i) - (p.1 j + p.2 j)

/-- the cone `K = {x_1 ≤ … ≤ x_n, y_1 ≥ … ≥ y_n}` -/
def inK {n : ℕ} (p : Pt n) : Prop :=
  ∀ i (h : i + 1 < n), p.1 ⟨i, by omega⟩ ≤ p.1 ⟨i + 1, h⟩ ∧ p.2 ⟨i + 1, h⟩ ≤ p.2 ⟨i, by omega⟩

/-- `true ↦ 1`, `false ↦ -1` -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- the cell of a weak sign choice `σ` -/
def cell {n : ℕ} (σ : Form n → Bool) : Set (Pt n) :=
  {p | inK p ∧ ∀ f : Form n, 0 ≤ sgn (σ f) * f.val p}

/-- `p` generates an extreme ray of the convex cone `C` -/
def IsExtremeRay {n : ℕ} (C : Set (Pt n)) (p : Pt n) : Prop :=
  p ∈ C ∧ p ≠ 0 ∧ ∀ a ∈ C, ∀ b ∈ C, a + b = p → ∃ t : ℝ, 0 ≤ t ∧ a = t • p

/-- `p` generates an extreme ray of some cell of the fan -/
def FanRay {n : ℕ} (p : Pt n) : Prop := ∃ σ : Form n → Bool, IsExtremeRay (cell σ) p

/-- kernel form of the same notion: the forms vanishing at `p` cut out the line `ℝ p` -/
def KerLine {n : ℕ} (p : Pt n) : Prop :=
  inK p ∧ p ≠ 0 ∧ ∀ d : Pt n, (∀ f : Form n, f.val p = 0 → f.val d = 0) → ∃ t : ℝ, d = t • p

end FanO
