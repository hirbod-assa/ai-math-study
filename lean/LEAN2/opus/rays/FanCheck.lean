import FanBridge

/-!
# Integer certificates for the fan (generic checker and its soundness)

Rows: a form is coded by its integer coefficient row of length `2n` (coordinates `x_0..x_{n-1},
y_0..y_{n-1}`); `ev r p` is the value of the row at the point `p`, and `ev_row` shows that the row
of a form evaluates to the form.  `allForms n` lists the forms of the proof (in a fixed order);
`rowsF n` are their rows.

A completeness certificate is a decision tree (`Tree`): at a `split f` node the proof branches on
whether form number `f` vanishes at the point; the leaves are
* `line g c cs` : the forms known to vanish cut out the line `ℝ g` (certificate `cs`), and the
  appropriately signed `g` is listed;
* `two u w i j` : two independent integer vectors on which every form not known to be nonzero
  vanishes (impossible at a `KerLine` point);
* `contraL f a d` : a form known to be nonzero is a combination of forms known to vanish;
* `contraK b a` : a nonnegative combination of the `K`-forms `x_{i+1}-x_i`, `y_i-y_{i+1}` with a
  positive weight on one known to be nonzero is a combination of forms known to vanish;
* `ext` : the subtree is checked in another file (an oracle hypothesis).
`check_sound` proves that a checked tree yields: every `KerLine` point compatible with the
branch is a positive multiple of a listed integer vector.
-/

set_option linter.all false

namespace FanO

/-! ### integer/real list arithmetic -/

/-- integer row · real vector (truncating) -/
def dq : List ℤ → List ℝ → ℝ
  | a :: as, b :: bs => (a : ℝ) * b + dq as bs
  | _, _ => 0

/-- integer row · integer vector (truncating) -/
def dz : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dz as bs
  | _, _ => 0

/-- padded sum -/
def vadd : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => (a + b) :: vadd as bs
  | [], bs => bs
  | a :: as, [] => a :: as

def smul (c : ℤ) (v : List ℤ) : List ℤ := v.map (fun x => c * x)

def negZ (v : List ℤ) : List ℤ := v.map (fun x => -x)

def vsubZ (a b : List ℤ) : List ℤ := vadd a (negZ b)

/-- integer combination of rows -/
def lc : List ℤ → List (List ℤ) → List ℤ
  | a :: as, h :: hs => vadd (smul a h) (lc as hs)
  | _, _ => []

/-- unit vector `e_k` of length `N` -/
def unitV : Nat → Nat → List ℤ
  | 0, _ => []
  | N+1, 0 => 1 :: List.replicate N 0
  | N+1, k+1 => 0 :: unitV N k

/-- all entries zero -/
def allZero : List ℤ → Bool
  | [] => true
  | a :: as => a == 0 && allZero as

/-- equality up to trailing zeros (structural on the first list) -/
def veqP : List ℤ → List ℤ → Bool
  | [], bs => allZero bs
  | a :: as, [] => a == 0 && allZero as
  | a :: as, b :: bs => a == b && veqP as bs

theorem dq_vadd (p q : List ℤ) (u : List ℝ) : dq (vadd p q) u = dq p u + dq q u := by
  induction p generalizing q u with
  | nil => cases q <;> cases u <;> simp [vadd, dq]
  | cons a as ih =>
    cases q with
    | nil => cases u <;> simp [vadd, dq]
    | cons b bs =>
      cases u with
      | nil => simp [vadd, dq]
      | cons x xs => simp only [vadd, dq, ih]; push_cast; ring

theorem dq_smul (c : ℤ) (p : List ℤ) (u : List ℝ) : dq (smul c p) u = c * dq p u := by
  induction p generalizing u with
  | nil => cases u <;> simp [smul, dq]
  | cons a as ih =>
    cases u with
    | nil => simp [smul, dq]
    | cons x xs =>
      have := ih xs
      simp only [smul, List.map_cons, dq] at this ⊢
      rw [this]; push_cast; ring

theorem dq_negZ (p : List ℤ) (u : List ℝ) : dq (negZ p) u = - dq p u := by
  have : negZ p = smul (-1) p := by simp [negZ, smul]
  rw [this, dq_smul]; push_cast; ring

theorem dq_vsubZ (p q : List ℤ) (u : List ℝ) : dq (vsubZ p q) u = dq p u - dq q u := by
  rw [vsubZ, dq_vadd, dq_negZ]; ring

theorem dq_lc (a : List ℤ) (hs : List (List ℤ)) (u : List ℝ)
    (h : ∀ v ∈ hs, dq v u = 0) : dq (lc a hs) u = 0 := by
  induction a generalizing hs with
  | nil => cases hs <;> cases u <;> simp [lc, dq]
  | cons x xs ih =>
    cases hs with
    | nil => cases u <;> simp [lc, dq]
    | cons v vs =>
      simp only [lc, dq_vadd, dq_smul]
      rw [h v (by simp), ih vs (fun w hw => h w (by simp [hw]))]; ring

theorem dq_replicate (N : Nat) (u : List ℝ) : dq (List.replicate N 0) u = 0 := by
  induction N generalizing u with
  | zero => cases u <;> simp [dq]
  | succ N ih => cases u <;> simp [List.replicate_succ, dq, ih]

theorem dq_unitV (N k : Nat) (hk : k < N) (u : List ℝ) : dq (unitV N k) u = u.getD k 0 := by
  induction N generalizing k u with
  | zero => omega
  | succ N ih =>
    cases k with
    | zero => cases u <;> simp [unitV, dq, dq_replicate]
    | succ k =>
      cases u with
      | nil => cases N <;> simp [unitV, dq]
      | cons x xs => simp [unitV, dq, ih k (by omega) xs]

theorem dq_nil (u : List ℝ) : dq [] u = 0 := by cases u <;> rfl

theorem dq_allZero (p : List ℤ) (h : allZero p = true) (u : List ℝ) : dq p u = 0 := by
  induction p generalizing u with
  | nil => exact dq_nil u
  | cons a as ih =>
    simp only [allZero, Bool.and_eq_true, beq_iff_eq] at h
    cases u with
    | nil => simp [dq]
    | cons x xs => simp only [dq, h.1, Int.cast_zero, zero_mul, zero_add]; exact ih h.2 xs

theorem dq_veqP (p q : List ℤ) (h : veqP p q = true) (u : List ℝ) : dq p u = dq q u := by
  induction p generalizing q u with
  | nil => simp only [veqP] at h; rw [dq_nil, dq_allZero q h]
  | cons a as ih =>
    cases q with
    | nil =>
      simp only [veqP, Bool.and_eq_true, beq_iff_eq] at h
      rw [dq_nil, dq_allZero (a :: as) (by simp [allZero, h.1, h.2])]
    | cons b bs =>
      simp only [veqP, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      cases u with
      | nil => simp [dq]
      | cons x xs => simp only [dq, h1, ih bs h2 xs]

theorem dq_cast (h v : List ℤ) : dq h (v.map (fun x : ℤ => (x : ℝ))) = (dz h v : ℝ) := by
  induction h generalizing v with
  | nil => cases v <;> simp [dq, dz]
  | cons a as ih => cases v <;> simp [dq, dz, ih]

theorem dq_mapmul (h : List ℤ) (r : List ℝ) (t : ℝ) :
    dq h (r.map (fun x => t * x)) = t * dq h r := by
  induction h generalizing r with
  | nil => cases r <;> simp [dq]
  | cons a as ih => cases r <;> simp [dq, ih]; ring

theorem dq_zipAdd (h : List ℤ) (r s : List ℝ) (hl : r.length = s.length) :
    dq h (List.zipWith (· + ·) r s) = dq h r + dq h s := by
  induction h generalizing r s with
  | nil => cases r <;> cases s <;> simp [dq]
  | cons a as ih =>
    cases r with
    | nil => cases s <;> simp_all [dq]
    | cons x xs =>
      cases s with
      | nil => simp at hl
      | cons y ys =>
        simp only [List.zipWith_cons_cons, dq]
        rw [ih xs ys (by simpa using hl)]; ring

theorem getD_map0 {α β : Type} (f : α → β) (a0 : α) (b0 : β) (hf : f a0 = b0)
    (l : List α) (i : Nat) : (l.map f).getD i b0 = f (l.getD i a0) := by
  induction l generalizing i with
  | nil => simp [hf]
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

theorem getD_cast (v : List ℤ) (i : Nat) :
    (v.map (fun x : ℤ => (x : ℝ))).getD i 0 = ((v.getD i 0 : ℤ) : ℝ) :=
  getD_map0 _ 0 0 (by simp) v i

/-! ### points as coordinate lists -/

variable {n : ℕ}

/-- coordinate list `(x_0, …, x_{n-1}, y_0, …, y_{n-1})` -/
def cl (p : Pt n) : List ℝ := List.ofFn p.1 ++ List.ofFn p.2

/-- value of an integer row at a point -/
def ev (r : List ℤ) (p : Pt n) : ℝ := dq r (cl p)

lemma cl_length (p : Pt n) : (cl p).length = 2 * n := by simp [cl]; ring

lemma cl_getD_x (p : Pt n) (i : Fin n) : (cl p).getD i 0 = p.1 i := by
  unfold cl
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_ofFn]; omega), List.getElem_append_left (by simp)]
  simp

lemma cl_getD_y (p : Pt n) (i : Fin n) : (cl p).getD (n + i) 0 = p.2 i := by
  unfold cl
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_ofFn]; omega), List.getElem_append_right (by simp)]
  simp

lemma cl_add (a b : Pt n) : cl (a + b) = List.zipWith (· + ·) (cl a) (cl b) := by
  apply List.ext_getElem
  · simp [cl_length]
  · intro k h1 h2
    simp only [List.getElem_zipWith]
    unfold cl at *
    by_cases hk : k < n
    · rw [List.getElem_append_left (by simpa using hk), List.getElem_append_left (by simpa using hk),
        List.getElem_append_left (by simpa using hk)]
      simp
    · simp at h1
      rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simp

lemma cl_smul (t : ℝ) (a : Pt n) : cl (t • a) = (cl a).map (fun x => t * x) := by
  simp [cl, List.map_ofFn, Function.comp_def]; rfl

lemma ev_add (r : List ℤ) (a b : Pt n) : ev r (a + b) = ev r a + ev r b := by
  unfold ev; rw [cl_add, dq_zipAdd _ _ _ (by simp [cl_length])]

lemma ev_smul (r : List ℤ) (t : ℝ) (a : Pt n) : ev r (t • a) = t * ev r a := by
  unfold ev; rw [cl_smul, dq_mapmul]

/-- the point of an integer vector `(x_0..x_{n-1}, y_0..y_{n-1})` -/
def ofZ (n : ℕ) (g : List ℤ) : Pt n :=
  (fun i => ((g.getD i 0 : ℤ) : ℝ), fun i => ((g.getD (n + i) 0 : ℤ) : ℝ))

lemma cl_ofZ (g : List ℤ) (hg : g.length = 2 * n) : cl (ofZ n g) = g.map (fun x : ℤ => (x : ℝ)) := by
  apply List.ext_getElem
  · simp [cl_length, hg]
  · intro k h1 h2
    have e : ∀ k, k < (cl (ofZ n g)).length → (cl (ofZ n g))[k]! = (cl (ofZ n g)).getD k 0 := by
      intro k hk; simp [List.getD_eq_getElem _ _ hk, hk]
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, getD_cast]
    rw [cl_length] at h1
    by_cases hk : k < n
    · have := cl_getD_x (ofZ n g) ⟨k, hk⟩
      simp only at this; rw [this]; rfl
    · have := cl_getD_y (ofZ n g) ⟨k - n, by omega⟩
      simp only at this
      rw [show n + (k - n) = k by omega] at this
      rw [this]; simp [ofZ, show n + (k - n) = k by omega]

lemma ev_ofZ (r g : List ℤ) (hg : g.length = 2 * n) : ev r (ofZ n g) = (dz r g : ℝ) := by
  unfold ev; rw [cl_ofZ g hg, dq_cast]

lemma ev_unitV (k : ℕ) (hk : k < 2 * n) (p : Pt n) : ev (unitV (2 * n) k) p = (cl p).getD k 0 :=
  dq_unitV _ _ hk _

/-! ### rows of the forms -/

/-- the integer row of a form -/
def Form.row : Form n → List ℤ
  | .x i => unitV (2 * n) i
  | .y i => unitV (2 * n) (n + i)
  | .z i => vadd (unitV (2 * n) i) (unitV (2 * n) (n + i))
  | .dx i _ => vsubZ (unitV (2 * n) (i + 1)) (unitV (2 * n) i)
  | .dy i _ => vsubZ (unitV (2 * n) (n + i)) (unitV (2 * n) (n + i + 1))
  | .dz i j _ => vsubZ (vadd (unitV (2 * n) i) (unitV (2 * n) (n + i)))
      (vadd (unitV (2 * n) j) (unitV (2 * n) (n + j)))

lemma ev_row (f : Form n) (p : Pt n) : ev f.row p = f.val p := by
  have ux : ∀ i : Fin n, ev (unitV (2 * n) i) p = p.1 i := fun i => by
    rw [ev_unitV _ (by omega), cl_getD_x]
  have uy : ∀ i : Fin n, ev (unitV (2 * n) (n + i)) p = p.2 i := fun i => by
    rw [ev_unitV _ (by omega), cl_getD_y]
  cases f with
  | x i => exact ux i
  | y i => exact uy i
  | z i => simp only [Form.row, Form.val, ev, dq_vadd]; rw [← ev, ← ev, ux, uy]
  | dx i h =>
    simp only [Form.row, Form.val, ev, dq_vsubZ]; rw [← ev, ← ev]
    have a := ux ⟨i + 1, h⟩; have b := ux ⟨i, by omega⟩
    simp only at a b; rw [a, b]
  | dy i h =>
    simp only [Form.row, Form.val, ev, dq_vsubZ]; rw [← ev, ← ev]
    have a := uy ⟨i + 1, h⟩; have b := uy ⟨i, by omega⟩
    simp only at a b; rw [← add_assoc] at a; rw [a, b]
  | dz i j _ =>
    simp only [Form.row, Form.val, ev, dq_vsubZ, dq_vadd]; rw [← ev, ← ev, ← ev, ← ev, ux, uy, ux, uy]

/-- the forms of the proof, in a fixed order:
`x_i`, `y_i`, `z_i`, `x_{i+1}-x_i`, `y_i-y_{i+1}`, `z_i-z_j` (`i<j`, lexicographic) -/
def allForms (n : ℕ) : List (Form n) :=
  (List.finRange n).map Form.x ++ (List.finRange n).map Form.y ++ (List.finRange n).map Form.z ++
  (List.finRange (n - 1)).map (fun i => Form.dx i.val (by omega)) ++
  (List.finRange (n - 1)).map (fun i => Form.dy i.val (by omega)) ++
  (List.finRange n).flatMap (fun i => (List.finRange n).filterMap
    (fun j => if h : i < j then some (Form.dz i j h) else none))

lemma mem_allForms (f : Form n) : f ∈ allForms n := by
  cases f with
  | x i => simp [allForms]
  | y i => simp [allForms]
  | z i => simp [allForms]
  | dx i h => simp only [allForms, List.mem_append, List.mem_map, List.mem_finRange, true_and]
              left; left; right; exact ⟨⟨i, by omega⟩, rfl⟩
  | dy i h => simp only [allForms, List.mem_append, List.mem_map, List.mem_finRange, true_and]
              left; right; exact ⟨⟨i, by omega⟩, rfl⟩
  | dz i j h => simp only [allForms, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
                  List.mem_filterMap]
                right; exact ⟨i, j, by simp [h]⟩

/-- `K`-forms -/
def Form.isK : Form n → Bool
  | .dx _ _ => true
  | .dy _ _ => true
  | _ => false

lemma Form.isK_nonneg (f : Form n) (hf : f.isK = true) (p : Pt n) (hK : inK p) : 0 ≤ f.val p := by
  rw [inK_iff] at hK
  cases f with
  | dx i h => exact (hK i h).1
  | dy i h => exact (hK i h).2
  | _ => simp [Form.isK] at hf

/-- the rows of all forms -/
def rowsF (n : ℕ) : List (List ℤ) := (allForms n).map Form.row
/-- the `K`-flags of all forms -/
def kflags (n : ℕ) : List Bool := (allForms n).map Form.isK

/-! ### the checker -/

/-- `K` membership of an integer vector -/
def inKZ (n : ℕ) (v : List ℤ) : Bool :=
  (List.range n).all (fun i => !(decide (i + 1 < n)) ||
    (decide (v.getD i 0 ≤ v.getD (i+1) 0) && decide (v.getD (n+i+1) 0 ≤ v.getD (n+i) 0)))

lemma inKZ_iff (v : List ℤ) : inKZ n v = true ↔ inK (ofZ n v) := by
  unfold inKZ inK ofZ
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h i hi
    rcases h i (by omega) with h1 | ⟨h1, h2⟩
    · exact absurd hi h1
    · simp only [Fin.val_mk, (by omega : n + (i + 1) = n + i + 1)]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · intro h i _
    by_cases hi : i + 1 < n
    · right
      have := h i hi
      simp only [Fin.val_mk, (by omega : n + (i + 1) = n + i + 1)] at this
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    · left; exact hi

/-- a decision tree with certificates -/
inductive Tree
  | split (f : ℕ) (z nz : Tree)
  | line (g : List ℤ) (c : ℕ) (cs : List (List ℤ × ℤ))
  | two (u w : List ℤ) (i j : ℕ)
  | contraL (f : ℕ) (a : List ℤ) (d : ℤ)
  | contraK (b : List (ℕ × ℤ)) (a : List ℤ)
  | ext

/-- every row not flagged in `N1` vanishes at `u` and `w` -/
def twoOK (N1 : List ℕ) (u w : List ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | k, r :: rs => (N1.contains k || (dz r u == 0 && dz r w == 0)) && twoOK N1 u w (k + 1) rs

/-- weighted sum of rows given by index -/
def lcIdx (H : List (List ℤ)) : List (ℕ × ℤ) → List ℤ
  | [] => []
  | (k, c) :: bs => vadd (smul c (H.getD k [])) (lcIdx H bs)

def lineOK (N : ℕ) (R : List (List ℤ)) (g : List ℤ) (c : ℕ) (cs : List (List ℤ × ℤ)) : Bool :=
  (List.range N).all (fun k => match cs[k]? with
    | some (a, d) => d != 0 && veqP (lc a R)
        (smul d (vsubZ (smul (g.getD c 0) (unitV N k)) (smul (g.getD k 0) (unitV N c))))
    | none => false)

def check (n : ℕ) (H : List (List ℤ)) (KF : List Bool) (listed : List (List ℤ))
    (oracle : List (List ℕ × List ℕ)) : List ℕ → List ℕ → Tree → Bool
  | T1, N1, .split f z nz => check n H KF listed oracle (f :: T1) N1 z &&
      check n H KF listed oracle T1 (f :: N1) nz
  | T1, _, .line g c cs => g.length == 2 * n && decide (c < 2 * n) && g.getD c 0 != 0 &&
      lineOK (2 * n) (T1.map (fun i => H.getD i [])) g c cs &&
      (!inKZ n g || listed.contains g) && (!inKZ n (negZ g) || listed.contains (negZ g))
  | _, N1, .two u w i j => u.length == 2 * n && w.length == 2 * n && twoOK N1 u w 0 H &&
      (u.getD i 0 * w.getD j 0 - u.getD j 0 * w.getD i 0 != 0)
  | T1, N1, .contraL f a d => N1.contains f && d != 0 &&
      veqP (lc a (T1.map (fun i => H.getD i []))) (smul d (H.getD f []))
  | T1, N1, .contraK b a => b.all (fun q => decide (0 ≤ q.2) && KF.getD q.1 false) &&
      b.any (fun q => decide (0 < q.2) && N1.contains q.1) &&
      veqP (lcIdx H b) (lc a (T1.map (fun i => H.getD i [])))
  | T1, N1, .ext => oracle.contains (T1, N1)

/-- the property certified for a branch `(T1, N1)` -/
def Good (n : ℕ) (listed : List (List ℤ)) (T1 N1 : List ℕ) : Prop :=
  ∀ p : Pt n, KerLine p → (∀ i ∈ T1, ev ((rowsF n).getD i []) p = 0) →
    (∀ i ∈ N1, ev ((rowsF n).getD i []) p ≠ 0) →
    ∃ g ∈ listed, ∃ c : ℝ, 0 < c ∧ p = c • ofZ n g

lemma rowsF_getD_form (i : ℕ) (hi : i < (allForms n).length) (p : Pt n) :
    ev ((rowsF n).getD i []) p = ((allForms n)[i]).val p := by
  unfold rowsF
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [ev_row]

lemma rowsF_getD_out (i : ℕ) (hi : ¬ i < (allForms n).length) : (rowsF n).getD i [] = [] := by
  unfold rowsF
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

lemma ev_nil (p : Pt n) : ev [] p = 0 := by unfold ev; exact dq_nil _

lemma twoOK_sound (N1 : List ℕ) (u w : List ℤ) : ∀ (H : List (List ℤ)) (k0 : ℕ),
    twoOK N1 u w k0 H = true → ∀ k, k < H.length → ¬ (k0 + k) ∈ N1 →
      dz (H.getD k []) u = 0 ∧ dz (H.getD k []) w = 0 := by
  intro H
  induction H with
  | nil => intro _ _ k hk; simp at hk
  | cons r rs ih =>
    intro k0 h k hk hN
    simp only [twoOK, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero =>
      simp only [List.getD_cons_zero]
      rcases h1 with h1 | h1
      · exact absurd (by simpa using h1) hN
      · exact h1
    | succ k =>
      simp only [List.getD_cons_succ]
      exact ih (k0 + 1) h2 k (by simpa using hk) (by rwa [show k0 + 1 + k = k0 + (k + 1) by ring])

lemma ev_lcIdx (H : List (List ℤ)) (p : Pt n) : ∀ b : List (ℕ × ℤ),
    ev (lcIdx H b) p = (b.map (fun q => (q.2 : ℝ) * ev (H.getD q.1 []) p)).sum := by
  intro b
  induction b with
  | nil => simp [lcIdx, ev_nil]
  | cons q bs ih =>
    obtain ⟨k, c⟩ := q
    simp only [lcIdx, ev, dq_vadd, dq_smul, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

lemma sum_pos_of (l : List (ℕ × ℤ)) (F : ℕ → ℝ) (hnn : ∀ q ∈ l, 0 ≤ (q.2 : ℝ) * F q.1)
    (hpos : ∃ q ∈ l, 0 < (q.2 : ℝ) * F q.1) : 0 < (l.map (fun q => (q.2 : ℝ) * F q.1)).sum := by
  induction l with
  | nil => obtain ⟨q, hq, _⟩ := hpos; simp at hq
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h0 := hnn a (by simp)
    have hrest : 0 ≤ (as.map (fun q => (q.2 : ℝ) * F q.1)).sum :=
      List.sum_nonneg (by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        exact hnn q (by simp [hq]))
    obtain ⟨q, hq, hq'⟩ := hpos
    rcases List.mem_cons.1 hq with h | h
    · subst h; linarith
    · have := ih (fun q hq => hnn q (by simp [hq])) ⟨q, h, hq'⟩; linarith

lemma cl_eq_zero {p : Pt n} (h : ∀ k < 2 * n, (cl p).getD k 0 = 0) : p = 0 := by
  ext i
  · rw [← cl_getD_x]; exact h i (by omega)
  · rw [← cl_getD_y]; exact h (n + i) (by omega)

lemma eq_smul_ofZ {p : Pt n} (g : List ℤ) (s : ℝ)
    (h : ∀ k < 2 * n, (cl p).getD k 0 = s * (g.getD k 0 : ℝ)) : p = s • ofZ n g := by
  ext i
  · rw [← cl_getD_x, h i (by omega)]; simp [ofZ]
  · rw [← cl_getD_y, h (n + i) (by omega)]; simp [ofZ]

lemma ofZ_negZ (g : List ℤ) : ofZ n (negZ g) = -ofZ n g := by
  ext i
  · simp only [ofZ, negZ, Prod.fst_neg, Pi.neg_apply]
    rw [getD_map0 (fun x : ℤ => -x) 0 0 (by simp)]; push_cast; ring
  · simp only [ofZ, negZ, Prod.snd_neg, Pi.neg_apply]
    rw [getD_map0 (fun x : ℤ => -x) 0 0 (by simp)]; push_cast; ring

lemma inK_smul {p : Pt n} (hp : inK p) {t : ℝ} (ht : 0 ≤ t) : inK (t • p) := by
  rw [inK_iff] at hp ⊢
  intro i h
  rw [val_smul, val_smul]
  exact ⟨mul_nonneg ht (hp i h).1, mul_nonneg ht (hp i h).2⟩

theorem check_sound (n : ℕ) (H : List (List ℤ)) (KF : List Bool) (listed : List (List ℤ))
    (oracle : List (List ℕ × List ℕ)) (hH : H = rowsF n) (hKF : KF = kflags n)
    (horacle : ∀ q ∈ oracle, Good n listed q.1 q.2) :
    ∀ (t : Tree) (T1 N1 : List ℕ), check n H KF listed oracle T1 N1 t = true → Good n listed T1 N1 := by
  subst hH hKF
  intro t
  induction t with
  | split f z nz ihz ihnz =>
    intro T1 N1 hc p hp hT hN
    simp only [check, Bool.and_eq_true] at hc
    by_cases hf : ev ((rowsF n).getD f []) p = 0
    · exact ihz (f :: T1) N1 hc.1 p hp (by
        intro i hi; rcases List.mem_cons.1 hi with h | h
        · subst h; exact hf
        · exact hT i h) hN
    · exact ihnz T1 (f :: N1) hc.2 p hp hT (by
        intro i hi; rcases List.mem_cons.1 hi with h | h
        · subst h; exact hf
        · exact hN i h)
  | line g c cs =>
    intro T1 N1 hc p hp hT hN
    simp only [check, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
      Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
    obtain ⟨⟨⟨⟨⟨hgl, hcN⟩, hgc⟩, hline⟩, hpos⟩, hneg⟩ := hc
    obtain ⟨hK, hp0, -⟩ := hp
    -- g_c x_k = g_k x_c
    have key : ∀ k < 2 * n, ((g.getD c 0 : ℤ) : ℝ) * (cl p).getD k 0 =
        ((g.getD k 0 : ℤ) : ℝ) * (cl p).getD c 0 := by
      intro k hk
      have := List.all_eq_true.1 hline k (List.mem_range.2 hk)
      cases hck : cs[k]? with
      | none => rw [hck] at this; simp at this
      | some q =>
        obtain ⟨a, d⟩ := q
        rw [hck] at this
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
        obtain ⟨hd, he⟩ := this
        have e1 := dq_veqP _ _ he (cl p)
        rw [dq_lc _ _ _ (by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
          exact hT i hi)] at e1
        rw [dq_smul, dq_vsubZ, dq_smul, dq_smul, dq_unitV _ _ hk, dq_unitV _ _ hcN] at e1
        have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
        have := (mul_eq_zero.1 e1.symm).resolve_left hd'
        linarith
    have hgc' : ((g.getD c 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hgc
    have hxc : (cl p).getD c 0 ≠ 0 := by
      intro h0
      apply hp0
      apply cl_eq_zero
      intro k hk
      have := key k hk
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hgc'
    set s := (cl p).getD c 0 / ((g.getD c 0 : ℤ) : ℝ) with hs
    have hs0 : s ≠ 0 := div_ne_zero hxc hgc'
    have hpg : p = s • ofZ n g := by
      apply eq_smul_ofZ
      intro k hk
      rw [hs]; field_simp; linarith [key k hk]
    rcases lt_or_gt_of_ne hs0 with hneg' | hpos'
    · -- s < 0 : -g ∈ K
      have hK' : inKZ n (negZ g) = true := by
        rw [inKZ_iff, ofZ_negZ]
        have : -ofZ n g = (-s)⁻¹ • p := by
          rw [hpg, smul_smul]
          have : (-s)⁻¹ * s = -1 := by field_simp
          rw [this]; simp
        rw [this]; exact inK_smul hK (inv_nonneg.2 (by linarith))
      rcases hneg with h1 | h1
      · rw [hK'] at h1; exact absurd h1 (by decide)
      · refine ⟨negZ g, h1, -s, by linarith, ?_⟩
        rw [ofZ_negZ, hpg]; simp
    · have hK' : inKZ n g = true := by
        rw [inKZ_iff]
        have : ofZ n g = s⁻¹ • p := by
          rw [hpg, smul_smul, inv_mul_cancel₀ hs0, one_smul]
        rw [this]; exact inK_smul hK (inv_nonneg.2 hpos'.le)
      rcases hpos with h1 | h1
      · rw [hK'] at h1; exact absurd h1 (by decide)
      · exact ⟨g, h1, s, hpos', hpg⟩
  | two u w i j =>
    intro T1 N1 hc p hp hT hN
    simp only [check, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨hul, hwl⟩, hok⟩, hmin⟩ := hc
    obtain ⟨hK, hp0, hker⟩ := hp
    exfalso
    have van : ∀ v : List ℤ, v.length = 2 * n →
        (∀ k, k < (rowsF n).length → ¬ k ∈ N1 → dz ((rowsF n).getD k []) v = 0) →
        ∃ t : ℝ, ofZ n v = t • p := by
      intro v hvl hv
      apply hker
      intro f hf
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_allForms f)
      rw [← rowsF_getD_form k hk, ev_ofZ _ _ hvl]
      have hkN : ¬ k ∈ N1 := by
        intro hkN; exact hN k hkN (by rw [rowsF_getD_form k hk]; exact hf)
      rw [hv k (by simpa [rowsF] using hk) hkN]; simp
    obtain ⟨t1, h1⟩ := van u hul (fun k hk hkN => (twoOK_sound N1 u w _ 0 hok k hk (by simpa using hkN)).1)
    obtain ⟨t2, h2⟩ := van w hwl (fun k hk hkN => (twoOK_sound N1 u w _ 0 hok k hk (by simpa using hkN)).2)
    apply hmin
    have cu : ∀ k < 2 * n, ((u.getD k 0 : ℤ) : ℝ) = t1 * (cl p).getD k 0 := by
      intro k hk
      rw [← getD_cast, ← cl_ofZ u hul, h1, cl_smul, getD_map0 _ 0 0 (by simp)]
    have cw : ∀ k < 2 * n, ((w.getD k 0 : ℤ) : ℝ) = t2 * (cl p).getD k 0 := by
      intro k hk
      rw [← getD_cast, ← cl_ofZ w hwl, h2, cl_smul, getD_map0 _ 0 0 (by simp)]
    have gu : ∀ k, ¬ k < 2 * n → u.getD k 0 = 0 := by
      intro k hk; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have gw : ∀ k, ¬ k < 2 * n → w.getD k 0 = 0 := by
      intro k hk; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have : ((u.getD i 0 * w.getD j 0 - u.getD j 0 * w.getD i 0 : ℤ) : ℝ) = 0 := by
      push_cast
      by_cases hi : i < 2 * n
      · by_cases hj : j < 2 * n
        · rw [cu i hi, cu j hj, cw i hi, cw j hj]; ring
        · rw [gu j hj, gw j hj]; simp
      · rw [gu i hi, gw i hi]; simp
    exact_mod_cast this
  | contraL f a d =>
    intro T1 N1 hc p hp hT hN
    simp only [check, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hc
    obtain ⟨⟨hf, hd⟩, he⟩ := hc
    exfalso
    have e1 := dq_veqP _ _ he (cl p)
    rw [dq_lc _ _ _ (by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
      exact hT i hi), dq_smul] at e1
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    exact hN f hf ((mul_eq_zero.1 e1.symm).resolve_left hd')
  | contraK b a =>
    intro T1 N1 hc p hp hT hN
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
      List.contains_iff_mem] at hc
    obtain ⟨⟨hb, ⟨q0, hq0, hq0pos, hq0N⟩⟩, he⟩ := hc
    exfalso
    have e1 := dq_veqP _ _ he (cl p)
    rw [dq_lc _ _ _ (by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
      exact hT i hi)] at e1
    have e2 : ev (lcIdx (rowsF n) b) p = 0 := e1
    rw [ev_lcIdx] at e2
    -- each K-row is nonnegative at p
    have Knn : ∀ k, (kflags n).getD k false = true → 0 ≤ ev ((rowsF n).getD k []) p := by
      intro k hk
      by_cases hkl : k < (allForms n).length
      · rw [rowsF_getD_form k hkl]
        have : ((allForms n)[k]).isK = true := by
          unfold kflags at hk
          rw [List.getD_eq_getElem _ _ (by simpa using hkl)] at hk
          simpa using hk
        exact Form.isK_nonneg _ this p hp.1
      · rw [rowsF_getD_out k hkl, ev_nil]
    have := sum_pos_of b (fun k => ev ((rowsF n).getD k []) p)
      (fun q hq => mul_nonneg (by exact_mod_cast (hb q hq).1) (Knn q.1 (hb q hq).2))
      ⟨q0, hq0, by
        have h1 : 0 < ((q0.2 : ℤ) : ℝ) := by exact_mod_cast hq0pos
        have h2 := Knn q0.1 (hb q0 hq0).2
        have h3 := hN q0.1 hq0N
        exact mul_pos h1 (lt_of_le_of_ne h2 (Ne.symm h3))⟩
    linarith
  | ext =>
    intro T1 N1 hc
    simp only [check, List.contains_iff_mem] at hc
    exact horacle _ hc

/-- completeness from a checked tree at the root -/
theorem complete_of_check (n : ℕ) (H : List (List ℤ)) (KF : List Bool) (listed : List (List ℤ))
    (oracle : List (List ℕ × List ℕ)) (hH : H = rowsF n) (hKF : KF = kflags n)
    (horacle : ∀ q ∈ oracle, Good n listed q.1 q.2) (t : Tree)
    (hc : check n H KF listed oracle [] [] t = true) :
    ∀ p : Pt n, FanRay p → ∃ g ∈ listed, ∃ c : ℝ, 0 < c ∧ p = c • ofZ n g := by
  intro p hp
  exact check_sound n H KF listed oracle hH hKF horacle t [] [] hc p (fanRay_kerLine hp)
    (by simp) (by simp)

end FanO
