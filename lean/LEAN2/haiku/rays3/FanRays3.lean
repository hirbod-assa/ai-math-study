-- Fan extreme-ray certificate for n = 3 (Lean 4 core only, integer data).
-- Checks: (1) listed rays lie in K and are primitive; (2) rank 2n-1 of vanishing
-- hyperplanes (explicit nonzero minor found by search); (3) z = x+y not mixed sign;
-- (4) finite completeness check: every rank-(2n-1) subset of the hyperplane set
-- with nonzero kernel line gives, when its K-part is nonzero, a listed ray.

set_option profiler true
set_option profiler.threshold 2000

namespace FanRays3

def dot (a b : List Int) : Int := (List.zipWith (fun x y => x * y) a b).foldl (fun s t => s + t) 0
def vadd (a b : List Int) : List Int := List.zipWith (fun x y => x + y) a b
def vsub (a b : List Int) : List Int := List.zipWith (fun x y => x - y) a b
def vneg (a : List Int) : List Int := a.map (fun x => -x)
def unitV (m k : Nat) : List Int := (List.range m).map (fun i => if i == k then (1 : Int) else 0)
def xr (n i : Nat) : List Int := unitV (2*n) i
def yr (n i : Nat) : List Int := unitV (2*n) (n+i)
def zr (n i : Nat) : List Int := vadd (xr n i) (yr n i)

-- x_i = x_j, y_i = y_j, z_i = z_j (i<j), and x_i = 0, y_i = 0, z_i = 0
def hyperplanes (n : Nat) : List (List Int) :=
  ((List.range n).flatMap (fun i => (List.range n).flatMap (fun j =>
    if i < j then [vsub (xr n i) (xr n j), vsub (yr n i) (yr n j), vsub (zr n i) (zr n j)] else [])))
  ++ ((List.range n).flatMap (fun i => [xr n i, yr n i, zr n i]))

def getc (r : List Int) (k : Nat) : Int := r.getD k 0

-- K = {x nondecreasing, y nonincreasing}
def inK (n : Nat) (r : List Int) : Bool :=
  (List.range n).all (fun i => if i + 1 < n then
    (decide (getc r i ≤ getc r (i+1)) && decide (getc r (n+i) ≥ getc r (n+i+1))) else true)

def gcdAll (r : List Int) : Nat := r.foldl (fun g a => Nat.gcd g a.natAbs) 0

def prim (v : List Int) : List Int :=
  let g : Int := (gcdAll v : Int)
  v.map (fun x => x / g)

def zOK (n : Nat) (r : List Int) : Bool :=
  let zs := (List.range n).map (fun i => getc r i + getc r (n+i))
  zs.all (fun z => decide (0 ≤ z)) || zs.all (fun z => decide (z ≤ 0))

def dropIdx : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: t => t
  | j+1, h :: t => h :: dropIdx j t

def sgnI (j : Nat) : Int := if j % 2 == 0 then 1 else -1

-- determinant by Laplace expansion along the first row; fuel = number of rows
def detF : Nat → List (List Int) → Int
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, r :: rs => (List.range r.length).foldl
      (fun acc j => let a := getc r j; if a == 0 then acc else acc + sgnI j * a * detF k (rs.map (dropIdx j))) 0

def combs {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, h :: t => (combs k t).map (fun s => h :: s) ++ combs (k+1) t

-- some k x k column minor of the k given rows (m columns) is nonzero
def hasMinor (k m : Nat) (rows : List (List Int)) : Bool :=
  (combs k (List.range m)).any (fun cols =>
    decide (detF k (rows.map (fun row => cols.map (fun c => getc row c))) ≠ 0))

-- some k-subset of V has a nonzero k x k minor, i.e. rank V >= k
def rankFull (k m : Nat) (V : List (List Int)) : Bool :=
  (combs k V).any (fun S => hasMinor k m S)

def vanishing (n : Nat) (r : List Int) : List (List Int) :=
  (hyperplanes n).filter (fun h => dot h r == 0)

def checkRay (n : Nat) (r : List Int) : Bool :=
  r.length == 2*n && inK n r && gcdAll r == 1 && zOK n r
    && rankFull (2*n-1) (2*n) (vanishing n r)

-- generalized cross product: nonzero kernel vector of a (2n-1) x 2n matrix of rank 2n-1
def cof (n : Nat) (S : List (List Int)) : List Int :=
  (List.range (2*n)).map (fun j => sgnI j * detF (2*n-1) (S.map (dropIdx j)))

-- primitive K-generators of all kernel lines of (2n-1)-subsets of the hyperplanes
def listed : List (List Int) := [[-2, -1, -1, 1, 1, 0], [-1, -1, -1, 0, 0, 0], [-1, -1, -1, 1, 0, 0], [-1, -1, -1, 1, 1, 0], [-1, -1, -1, 1, 1, 1], [-1, -1, 0, 0, -1, -1], [-1, -1, 0, 0, 0, -1], [-1, -1, 0, 0, 0, 0], [-1, -1, 0, 1, 0, -1], [-1, -1, 0, 1, 0, 0], [-1, -1, 0, 1, 1, 0], [-1, -1, 0, 1, 1, 1], [-1, -1, 0, 2, 1, 1], [-1, 0, 0, 0, -1, -1], [-1, 0, 0, 0, 0, -1], [-1, 0, 0, 0, 0, 0], [-1, 0, 0, 1, 0, 0], [-1, 0, 0, 1, 1, 0], [-1, 0, 0, 1, 1, 1], [-1, 0, 1, 0, -1, -1], [-1, 0, 1, 1, 1, 0], [0, 0, 0, -1, -1, -1], [0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, -1], [0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1], [0, 0, 1, -1, -1, -1], [0, 0, 1, 0, -1, -1], [0, 0, 1, 0, 0, -1], [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 1, 0], [0, 1, 1, -1, -1, -2], [0, 1, 1, -1, -1, -1], [0, 1, 1, 0, -1, -1], [0, 1, 1, 0, 0, -1], [0, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, -1], [0, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0], [1, 1, 1, -1, -1, -1], [1, 1, 1, 0, -1, -1], [1, 1, 1, 0, 0, -1], [1, 1, 1, 0, 0, 0], [1, 1, 2, 0, -1, -1]]

def subsetsH (n : Nat) : List (List (List Int)) := combs (2*n-1) (hyperplanes n)

-- one subset: kernel line of its cofactor vector, primitive K-part must be listed
def okS (n : Nat) (S : List (List Int)) : Bool :=
  let v := cof n S
  v.all (fun x => x == 0) ||
    (([v, vneg v].filter (fun w => inK n w)).map prim).all (fun w => listed.contains w)

theorem all_step {α : Type} (f : α → Bool) (l : List α) (k : Nat)
    (h1 : (l.take k).all f = true) (h2 : (l.drop k).all f = true) : l.all f = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]; rfl

theorem chunk_0 : ((subsetsH 3).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_1 : (((subsetsH 3).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_2 : ((((subsetsH 3).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_3 : (((((subsetsH 3).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_4 : ((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_5 : (((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_6 : ((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_7 : (((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_8 : ((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_9 : (((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_10 : ((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_11 : (((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_12 : ((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_13 : (((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_14 : ((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_15 : (((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_16 : ((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_17 : (((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_18 : ((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_19 : (((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_20 : ((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_21 : (((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_22 : ((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_23 : (((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_24 : ((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_25 : (((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_26 : ((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_27 : (((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_28 : ((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_29 : (((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_30 : ((((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_31 : (((((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_32 : ((((((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_33 : (((((((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).take 250).all (okS 3) = true := by decide +kernel

theorem chunk_34 : (((((((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).all (okS 3) = true := by decide +kernel

-- (4) completeness certificate: every (2n-1)-subset of the 18 hyperplanes with a nonzero
-- cofactor (kernel) vector yields, after taking the K-part and primitive scaling, a listed ray.
theorem complete_check : (subsetsH 3).all (okS 3) = true :=
  (all_step (okS 3) (subsetsH 3) 250 chunk_0
   (all_step (okS 3) ((subsetsH 3).drop 250) 250 chunk_1
   (all_step (okS 3) (((subsetsH 3).drop 250).drop 250) 250 chunk_2
   (all_step (okS 3) ((((subsetsH 3).drop 250).drop 250).drop 250) 250 chunk_3
   (all_step (okS 3) (((((subsetsH 3).drop 250).drop 250).drop 250).drop 250) 250 chunk_4
   (all_step (okS 3) ((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_5
   (all_step (okS 3) (((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_6
   (all_step (okS 3) ((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_7
   (all_step (okS 3) (((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_8
   (all_step (okS 3) ((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_9
   (all_step (okS 3) (((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_10
   (all_step (okS 3) ((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_11
   (all_step (okS 3) (((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_12
   (all_step (okS 3) ((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_13
   (all_step (okS 3) (((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_14
   (all_step (okS 3) ((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_15
   (all_step (okS 3) (((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_16
   (all_step (okS 3) ((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_17
   (all_step (okS 3) (((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_18
   (all_step (okS 3) ((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_19
   (all_step (okS 3) (((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_20
   (all_step (okS 3) ((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_21
   (all_step (okS 3) (((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_22
   (all_step (okS 3) ((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_23
   (all_step (okS 3) (((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_24
   (all_step (okS 3) ((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_25
   (all_step (okS 3) (((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_26
   (all_step (okS 3) ((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_27
   (all_step (okS 3) (((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_28
   (all_step (okS 3) ((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_29
   (all_step (okS 3) (((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_30
   (all_step (okS 3) ((((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_31
   (all_step (okS 3) (((((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_32
   (all_step (okS 3) ((((((((((((((((((((((((((((((((((subsetsH 3).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250).drop 250) 250 chunk_33
   chunk_34))))))))))))))))))))))))))))))))))

theorem subsets_count : (subsetsH 3).length = 8568 := by decide +kernel

theorem count_listed : listed.length = 46 := by decide +kernel

theorem listed_nodup : listed.Nodup := by decide +kernel

-- (1)-(3): in K, primitive, rank of vanishing hyperplanes = 5, z not mixed sign
theorem listed_checks : listed.all (checkRay 3) = true := by decide +kernel

end FanRays3

#print axioms FanRays3.listed_checks
#print axioms FanRays3.complete_check
#print axioms FanRays3.subsets_count
#print axioms FanRays3.count_listed
#print axioms FanRays3.listed_nodup
