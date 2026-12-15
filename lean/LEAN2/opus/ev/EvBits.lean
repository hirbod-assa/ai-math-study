/-
rdu:ev (opus/ev) -- events of `Fin n` as bitmasks (used by the kernel computations of assertion (2)).
`setOf n m` is the event with bitmask `m`; `bm p` is the bitmask of a Boolean predicate on `Fin n`.
-/
import EvDefs

namespace RduEv

open Finset

/-- the event with bitmask `m`. -/
def setOf (n m : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => m.testBit i.val = true)

theorem mem_setOf {n m : ℕ} {i : Fin n} : i ∈ setOf n m ↔ m.testBit i.val = true := by
  simp [setOf]

/-- bitmask of a list-indexed predicate. -/
def bmL {n : ℕ} (p : Fin n → Bool) : List (Fin n) → ℕ
  | [] => 0
  | v :: l => if p v then bmL p l ||| (1 <<< v.val) else bmL p l

/-- bitmask of a Boolean predicate on `Fin n`. -/
def bm {n : ℕ} (p : Fin n → Bool) : ℕ := bmL p (List.finRange n)

theorem testBit_bmL {n : ℕ} (p : Fin n → Bool) (l : List (Fin n)) (j : ℕ) :
    (bmL p l).testBit j = true ↔ ∃ v ∈ l, p v = true ∧ v.val = j := by
  induction l with
  | nil => simp [bmL]
  | cons v l ih =>
    unfold bmL
    by_cases hv : p v = true
    · rw [if_pos hv, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih]
      simp only [decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (⟨w, hw, h1, h2⟩ | h)
        · exact ⟨w, Or.inr hw, h1, h2⟩
        · exact ⟨v, Or.inl rfl, hv, h⟩
      · rintro ⟨w, hw | hw, h1, h2⟩
        · subst hw; exact Or.inr h2
        · exact Or.inl ⟨w, hw, h1, h2⟩
    · rw [if_neg hv, ih]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, Or.inr hw, h1, h2⟩
      · rintro ⟨w, hw | hw, h1, h2⟩
        · subst hw; exact absurd h1 hv
        · exact ⟨w, hw, h1, h2⟩

theorem testBit_bm {n : ℕ} (p : Fin n → Bool) (j : ℕ) :
    (bm p).testBit j = true ↔ ∃ v : Fin n, p v = true ∧ v.val = j := by
  simp [bm, testBit_bmL]

theorem setOf_bm {n : ℕ} (p : Fin n → Bool) : setOf n (bm p) = Finset.univ.filter (fun v => p v = true) := by
  ext i
  simp only [mem_setOf, testBit_bm, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, h1, h2⟩; rwa [Fin.ext h2] at h1
  · intro h; exact ⟨i, h, rfl⟩

theorem bmL_lt {n : ℕ} (p : Fin n → Bool) (l : List (Fin n)) : bmL p l < 2 ^ n := by
  induction l with
  | nil => simp [bmL]
  | cons v l ih =>
    simp only [bmL]
    split_ifs
    · apply Nat.or_lt_two_pow ih
      rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) v.2
    · exact ih

theorem bm_lt {n : ℕ} (p : Fin n → Bool) : bm p < 2 ^ n := bmL_lt p _

theorem setOf_or (n a b : ℕ) : setOf n (a ||| b) = setOf n a ∪ setOf n b := by
  ext i; simp [mem_setOf, Nat.testBit_or]

theorem setOf_and (n a b : ℕ) : setOf n (a &&& b) = setOf n a ∩ setOf n b := by
  ext i; simp [mem_setOf, Nat.testBit_and]

theorem setOf_zero (n : ℕ) : setOf n 0 = ∅ := by
  ext i; simp [mem_setOf]

theorem setOf_full (n : ℕ) : setOf n (2 ^ n - 1) = Finset.univ := by
  ext i; simp [mem_setOf, Nat.testBit_two_pow_sub_one, i.2]

theorem setOf_xor (n a : ℕ) (v : Fin n) (h : a.testBit v.val = true) :
    setOf n (a ^^^ (1 <<< v.val)) = (setOf n a).erase v := by
  ext i
  simp only [mem_setOf, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, Finset.mem_erase]
  by_cases hi : i = v
  · subst hi; simp [h]
  · have : (v.val = i.val) = False := by
      apply propext; constructor
      · intro e; exact hi (Fin.ext e.symm)
      · intro e; exact e.elim
    simp [this, hi]

theorem setOf_sub (n a b : ℕ) (h : a &&& b = a) : setOf n a ⊆ setOf n b := by
  intro i hi
  rw [mem_setOf] at hi ⊢
  have := congrArg (fun x => x.testBit i.val) h
  simp only [Nat.testBit_and, hi, Bool.true_and] at this
  exact this

theorem disjoint_setOf (n a b : ℕ) (h : a &&& b = 0) : Disjoint (setOf n a) (setOf n b) := by
  rw [Finset.disjoint_left]
  intro i ha hb
  rw [mem_setOf] at ha hb
  have := congrArg (fun x => x.testBit i.val) h
  simp [Nat.testBit_and, ha, hb] at this

/-- every event is the event of a bitmask `< 2^n`. -/
theorem exists_mask {n : ℕ} (A : Finset (Fin n)) : ∃ m < 2 ^ n, setOf n m = A := by
  refine ⟨bm (fun v => decide (v ∈ A)), bm_lt _, ?_⟩
  rw [setOf_bm]; ext i; simp

/-- the mask of a sub-event: `A ⊆ B` gives `mask A &&& mask B = mask A` on masks below `2^n`. -/
theorem setOf_injOn {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : setOf n a = setOf n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrArg (fun S => (⟨i, hi⟩ : Fin n) ∈ S) h
    simp only [mem_setOf, eq_iff_iff] at this
    cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · push_neg at hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hi))]

end RduEv
