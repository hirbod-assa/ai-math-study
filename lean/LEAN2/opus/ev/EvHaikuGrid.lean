-- COPY of haiku/ev2/rduev.lean (unchanged; supplementary counts 600 / 4152 of rduP:ev on encoded grids).
/-
rdu wave 2.  CLAIM rdu:ev (Example, exact checks for the maxmin-relatedness classes), PARTIAL: the inclusion
checks only.
The document records (i) rank computations of the additivity system (nullity 3 for T_min, T_max, their union
and AC on three states; 7 for the controls), (ii) the inclusion T_max ∪ T_min ⊆ AC on the grids
{-2..2}^2, {-2..2}^3, {-1..2}^4 "with no exception", the numbers of AC pairs outside the union being 0, 600, 4152,
(iii) the check of the capacity characterisation of convexity on 129 / 571 / 7246 capacities.
Lean content: item (ii), exhaustively (`decide +kernel`, no native_decide): `grid2`, `grid3`, `grid4` (the last one split into 16 chunks of 16 acts to keep memory low): the number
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
/-- the same counts for the acts with index in `[a, a+16)` (used to split the `4^4` case, 256 acts). -/
def cntACNotUnionChunk (m n a : ℕ) : ℕ :=
  ((List.range 16).map (fun d => ((List.range (m ^ n)).filter
    (fun j => AC m n (a + d) j && !(Tmin m n (a + d) j || Tmax m n (a + d) j))).length)).sum

def cntUnionNotACChunk (m n a : ℕ) : ℕ :=
  ((List.range 16).map (fun d => ((List.range (m ^ n)).filter
    (fun j => (Tmin m n (a + d) j || Tmax m n (a + d) j) && !AC m n (a + d) j)).length)).sum

theorem chunk4_0 : cntACNotUnionChunk 4 4 0 = 144 ∧ cntUnionNotACChunk 4 4 0 = 0 := by decide +kernel
theorem chunk4_1 : cntACNotUnionChunk 4 4 16 = 298 ∧ cntUnionNotACChunk 4 4 16 = 0 := by decide +kernel
theorem chunk4_2 : cntACNotUnionChunk 4 4 32 = 278 ∧ cntUnionNotACChunk 4 4 32 = 0 := by decide +kernel
theorem chunk4_3 : cntACNotUnionChunk 4 4 48 = 258 ∧ cntUnionNotACChunk 4 4 48 = 0 := by decide +kernel
theorem chunk4_4 : cntACNotUnionChunk 4 4 64 = 298 ∧ cntUnionNotACChunk 4 4 64 = 0 := by decide +kernel
theorem chunk4_5 : cntACNotUnionChunk 4 4 80 = 224 ∧ cntUnionNotACChunk 4 4 80 = 0 := by decide +kernel
theorem chunk4_6 : cntACNotUnionChunk 4 4 96 = 298 ∧ cntUnionNotACChunk 4 4 96 = 0 := by decide +kernel
theorem chunk4_7 : cntACNotUnionChunk 4 4 112 = 278 ∧ cntUnionNotACChunk 4 4 112 = 0 := by decide +kernel
theorem chunk4_8 : cntACNotUnionChunk 4 4 128 = 278 ∧ cntUnionNotACChunk 4 4 128 = 0 := by decide +kernel
theorem chunk4_9 : cntACNotUnionChunk 4 4 144 = 298 ∧ cntUnionNotACChunk 4 4 144 = 0 := by decide +kernel
theorem chunk4_10 : cntACNotUnionChunk 4 4 160 = 224 ∧ cntUnionNotACChunk 4 4 160 = 0 := by decide +kernel
theorem chunk4_11 : cntACNotUnionChunk 4 4 176 = 298 ∧ cntUnionNotACChunk 4 4 176 = 0 := by decide +kernel
theorem chunk4_12 : cntACNotUnionChunk 4 4 192 = 258 ∧ cntUnionNotACChunk 4 4 192 = 0 := by decide +kernel
theorem chunk4_13 : cntACNotUnionChunk 4 4 208 = 278 ∧ cntUnionNotACChunk 4 4 208 = 0 := by decide +kernel
theorem chunk4_14 : cntACNotUnionChunk 4 4 224 = 298 ∧ cntUnionNotACChunk 4 4 224 = 0 := by decide +kernel
theorem chunk4_15 : cntACNotUnionChunk 4 4 240 = 144 ∧ cntUnionNotACChunk 4 4 240 = 0 := by decide +kernel

/-- the `4^4` case: the 16 chunks cover the 256 acts, so the totals are `4152` and `0`. -/
theorem grid4 : ((List.range 16).map (fun c => cntACNotUnionChunk 4 4 (16 * c))).sum = 4152 ∧
    ((List.range 16).map (fun c => cntUnionNotACChunk 4 4 (16 * c))).sum = 0 := by
  simp [List.range_succ, chunk4_0, chunk4_1, chunk4_2, chunk4_3, chunk4_4, chunk4_5, chunk4_6, chunk4_7, chunk4_8, chunk4_9, chunk4_10, chunk4_11, chunk4_12, chunk4_13, chunk4_14, chunk4_15]

end EV

#print axioms EV.grid2
#print axioms EV.grid3
#print axioms EV.grid4
