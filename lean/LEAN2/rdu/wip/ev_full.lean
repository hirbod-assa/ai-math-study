/-
rdu wave 2.  CLAIM rdu:ev (Example, exact checks for the maxmin-relatedness classes), PARTIAL: the inclusion
checks only.
The document records (i) rank computations of the additivity system (nullity 3 for T_min, T_max, their union
and AC on three states; 7 for the controls), (ii) the inclusion T_max ∪ T_min ⊆ AC on the grids
{-2..2}^2, {-2..2}^3, {-1..2}^4 "with no exception", the numbers of AC pairs outside the union being 0, 600, 4152,
(iii) the check of the capacity characterisation of convexity on 129 / 571 / 7246 capacities.
Lean content: item (ii), exhaustively (`decide +kernel`, no native_decide): `grid2`, `grid3`, `grid4`: the number
of pairs in T_min ∪ T_max that are not AC is 0 and the number of AC pairs outside T_min ∪ T_max is 0, 600, 4152.
Items (i) (rank computation modulo 2^31-1 of linear systems with 125-729 unknowns) and (iii) are NOT
formalised.  (The general inclusion T_min ∪ T_max ⊆ AC for every state space is rdu:classes, already FULL.)
Definitions: an act on `n` states with values in a grid of `m` values is encoded by an index `i < m^n` whose
base-`m` digits are the values (the classes only use the order of the values, so the grids {-2..2} and
{-1..2} are encoded by `0..4` and `0..3`).  `isAmin`, `isAmax`, `Tmin`, `Tmax`, `AC` are the definitions of the
document on these encoded acts: omega in argmin X iff X omega <= X omega' for all omega'; (X,Y) in T_min iff
every omega is in argmin X or argmin Y; AC iff there are no omega, omega' with X omega' < X omega and Y omega' < Y omega
(the document's "X(omega) > X(omega') and Y(omega) > Y(omega')").
-/
import Mathlib

namespace EV

def val (m i k : ℕ) : ℕ := (i / m ^ k) % m

def isAmin (m n i w : ℕ) : Bool := (List.range n).all (fun v => val m i w ≤ val m i v)
def isAmax (m n i w : ℕ) : Bool := (List.range n).all (fun v => val m i v ≤ val m i w)
def Tmin (m n i j : ℕ) : Bool := (List.range n).all (fun w => isAmin m n i w || isAmin m n j w)
def Tmax (m n i j : ℕ) : Bool := (List.range n).all (fun w => isAmax m n i w || isAmax m n j w)
def AC (m n i j : ℕ) : Bool :=
  (List.range n).all (fun w => (List.range n).all (fun w' =>
    !(decide (val m i w' < val m i w) && decide (val m j w' < val m j w))))

/-- number of pairs in `T_min ∪ T_max` that are not AC. -/
def cntUnionNotAC (m n : ℕ) : ℕ :=
  ((List.range (m ^ n)).map (fun i => ((List.range (m ^ n)).filter
    (fun j => (Tmin m n i j || Tmax m n i j) && !AC m n i j)).length)).sum

/-- number of AC pairs outside `T_min ∪ T_max`. -/
def cntACNotUnion (m n : ℕ) : ℕ :=
  ((List.range (m ^ n)).map (fun i => ((List.range (m ^ n)).filter
    (fun j => AC m n i j && !(Tmin m n i j || Tmax m n i j))).length)).sum

theorem grid2 : cntUnionNotAC 5 2 = 0 ∧ cntACNotUnion 5 2 = 0 := by decide +kernel
theorem grid3 : cntUnionNotAC 5 3 = 0 ∧ cntACNotUnion 5 3 = 600 := by decide +kernel
theorem grid4 : cntUnionNotAC 4 4 = 0 ∧ cntACNotUnion 4 4 = 4152 := by decide +kernel

end EV

#print axioms EV.grid2
#print axioms EV.grid3
#print axioms EV.grid4
