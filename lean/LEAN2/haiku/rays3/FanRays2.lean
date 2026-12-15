-- Fan extreme-ray certificate for n = 2 (Lean 4 core only, integer data).
-- Checks: (1) listed rays lie in K and are primitive; (2) rank 2n-1 of vanishing
-- hyperplanes (explicit nonzero minor found by search); (3) z = x+y not mixed sign;
-- (4) finite completeness check: every rank-(2n-1) subset of the hyperplane set
-- with nonzero kernel line gives, when its K-part is nonzero, a listed ray.

namespace FanRays2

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
      (fun acc j => acc + sgnI j * getc r j * detF k (rs.map (dropIdx j))) 0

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
def candidates (n : Nat) : List (List Int) :=
  (combs (2*n-1) (hyperplanes n)).flatMap (fun S =>
    let v := cof n S
    if v.all (fun x => x == 0) then []
    else ([v, vneg v].filter (fun w => inK n w)).map prim)

def listed : List (List Int) := [[-1, -1, 0, 0], [-1, -1, 1, 0], [-1, -1, 1, 1], [-1, 0, 0, -1], [-1, 0, 0, 0], [-1, 0, 1, 0], [-1, 0, 1, 1], [0, 0, -1, -1], [0, 0, 0, -1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 1, -1, -1], [0, 1, 0, -1], [0, 1, 0, 0], [0, 1, 1, 0], [1, 1, -1, -1], [1, 1, 0, -1], [1, 1, 0, 0]]

theorem count_listed : listed.length = 18 := by decide +kernel

theorem listed_nodup : listed.Nodup := by decide +kernel

theorem listed_checks : listed.all (checkRay 2) = true := by decide +kernel

theorem listed_are_found : listed.all (fun r => (candidates 2).contains r) = true := by decide +kernel

theorem complete_check : (candidates 2).all (fun w => listed.contains w) = true := by decide +kernel

end FanRays2

#print axioms FanRays2.listed_checks
#print axioms FanRays2.complete_check
#print axioms FanRays2.count_listed
#print axioms FanRays2.listed_nodup
#print axioms FanRays2.listed_are_found
