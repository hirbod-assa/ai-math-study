/-
rdu:ev (opus/ev) -- common definitions, read off rdu.tex, Subsection "Maxmin relatedness in place of
anticomonotonicity" (Setting), and the scripts H12team/E5/t4_classes_and_grid.py and
H12team/X1/g5_t4_exhaustive.py (which define the two control classes).

An act is a map `Ω → α` (state space `Ω`, outcomes in a linear order `α`; below `Ω = Fin n`,
`α = ℤ` or `ℚ`).
  * `ω ∈ arg max X`  iff  `X ω' ≤ X ω` for every `ω'`  (`IsArgmax`), likewise `IsArgmin`.
  * `T_max = {(X,Y) : ∀ ω, ω ∈ arg max X ∪ arg max Y}`, `T_min` likewise with `arg min`.
  * AC (anticomonotonic): there are no `ω, ω'` with `X ω > X ω'` and `Y ω > Y ω'`.
  * comonotonic (control, script `is_com`): no `ω, ω'` with `X ω > X ω'` and `Y ω < Y ω'`.
  * MMR (control, script `mmr`/`is_MMR`, the 1990 source Def. 8): either every `s` is in `arg max f` or in
    `arg min g`, or every `s` is in `arg max g` or in `arg min f`.
-/
import Mathlib

namespace RduEv

variable {Ω α : Type*} [LinearOrder α]

/-- `ω ∈ arg max X`. -/
def IsArgmax (X : Ω → α) (ω : Ω) : Prop := ∀ ω', X ω' ≤ X ω

/-- `ω ∈ arg min X`. -/
def IsArgmin (X : Ω → α) (ω : Ω) : Prop := ∀ ω', X ω ≤ X ω'

/-- `(X,Y) ∈ T_max`: every state lies in `arg max X ∪ arg max Y`. -/
def Tmax (X Y : Ω → α) : Prop := ∀ ω, IsArgmax X ω ∨ IsArgmax Y ω

/-- `(X,Y) ∈ T_min`: every state lies in `arg min X ∪ arg min Y`. -/
def Tmin (X Y : Ω → α) : Prop := ∀ ω, IsArgmin X ω ∨ IsArgmin Y ω

/-- `(X,Y) ∈ T_min ∪ T_max` ("`X` and `-Y` are maxmin related"). -/
def TUnion (X Y : Ω → α) : Prop := Tmin X Y ∨ Tmax X Y

/-- anticomonotonic pairs: no `ω, ω'` with `X ω > X ω'` and `Y ω > Y ω'`. -/
def AC (X Y : Ω → α) : Prop := ¬ ∃ ω ω', X ω' < X ω ∧ Y ω' < Y ω

/-- comonotonic pairs (control class): no `ω, ω'` with `X ω > X ω'` and `Y ω < Y ω'`. -/
def Comon (X Y : Ω → α) : Prop := ¬ ∃ ω ω', X ω' < X ω ∧ Y ω < Y ω'

/-- maxmin related pairs (control class), the 1990 source Def. 8 as in the scripts. -/
def MMR (f g : Ω → α) : Prop :=
  (∀ s, IsArgmax f s ∨ IsArgmin g s) ∨ (∀ s, IsArgmax g s ∨ IsArgmin f s)

theorem Tmin_AC {X Y : Ω → α} (h : Tmin X Y) : AC X Y := by
  rintro ⟨ω, ω', h1, h2⟩
  rcases h ω with h | h
  · exact absurd (h ω') (not_le.2 h1)
  · exact absurd (h ω') (not_le.2 h2)

theorem Tmax_AC {X Y : Ω → α} (h : Tmax X Y) : AC X Y := by
  rintro ⟨ω, ω', h1, h2⟩
  rcases h ω' with h | h
  · exact absurd (h ω) (not_le.2 h1)
  · exact absurd (h ω) (not_le.2 h2)

/-- `T_max ∪ T_min ⊆ AC`, on every state space (assertion (3) of rdu:ev, for every grid). -/
theorem TUnion_AC {X Y : Ω → α} (h : TUnion X Y) : AC X Y :=
  h.elim Tmin_AC Tmax_AC

/-- maxmin related pairs are comonotonic. -/
theorem MMR_Comon {f g : Ω → α} (h : MMR f g) : Comon f g := by
  rintro ⟨s, t, h1, h2⟩
  rcases h with h | h
  · rcases h t with h | h
    · exact absurd (h s) (not_le.2 h1)
    · exact absurd (h s) (not_le.2 h2)
  · rcases h s with h | h
    · exact absurd (h t) (not_le.2 h2)
    · exact absurd (h t) (not_le.2 h1)

end RduEv
