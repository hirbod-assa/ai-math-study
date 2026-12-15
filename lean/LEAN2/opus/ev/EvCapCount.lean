/-
rdu:ev (opus/ev), assertion (2): the numbers of grid capacities.

`capSet n G` is the Finset of capacities on `Fin n` (`W ∅ = 0`, `W Ω = 1`, monotone) all of whose values
lie in `G`; it is a subset of the (finite) set of all maps `Finset (Fin n) → G`.
  * `(capSet 3 {0, 1/2, 1}).card = 129`        (t4_ceu_convexity.py, `capacities([0,1/2,1])`)
  * `(capSet 3 {0, 1/3, 2/3, 1}).card = 571`   (g5_t4_exhaustive.py C 3 0/1,1/3,2/3,1/1)
  * `(capSet 4 {0, 1/2, 1}).card = 7246`       (g5_partC4_fast.py, `capacities(4, [0,1/2,1])`)
Method: capacities with values in `{j/d}` correspond bijectively to digit lists `c` of length `2^n`
(`W A = c[mask A] / d`); the valid lists are enumerated explicitly (for four states through the split of
`Fin 4`-events by the last state into two monotone three-state halves), and the kernel counts them.
-/
import EvChoq

namespace RduEv

open Finset

/-- the capacities on `Fin n` with values in `G`. -/
noncomputable def capSet (n : ℕ) (G : Finset ℚ) : Finset (Finset (Fin n) → ℚ) := by
  classical exact (Fintype.piFinset fun _ : Finset (Fin n) => G).filter IsCapacity

theorem mem_capSet {n : ℕ} {G : Finset ℚ} {W : Finset (Fin n) → ℚ} :
    W ∈ capSet n G ↔ (∀ A, W A ∈ G) ∧ IsCapacity W := by
  classical
  simp [capSet, Fintype.mem_piFinset]

/-- the value grid `{0, 1/d, ..., 1}`. -/
def gridG (d : ℕ) : Finset ℚ := (Finset.range (d + 1)).image (fun j : ℕ => (j : ℚ) / d)

/-! ### masks of events -/

def maskOf {n : ℕ} (A : Finset (Fin n)) : ℕ := bm (fun v => decide (v ∈ A))

theorem setOf_maskOf {n : ℕ} (A : Finset (Fin n)) : setOf n (maskOf A) = A := by
  rw [maskOf, setOf_bm]; ext i; simp

theorem maskOf_lt {n : ℕ} (A : Finset (Fin n)) : maskOf A < 2 ^ n := bm_lt _

theorem maskOf_setOf {n m : ℕ} (hm : m < 2 ^ n) : maskOf (setOf n m) = m :=
  setOf_injOn (maskOf_lt _) hm (setOf_maskOf _)

theorem maskOf_empty {n : ℕ} : maskOf (∅ : Finset (Fin n)) = 0 := by
  rw [← setOf_zero n, maskOf_setOf (Nat.two_pow_pos n)]

theorem maskOf_univ {n : ℕ} : maskOf (Finset.univ : Finset (Fin n)) = 2 ^ n - 1 := by
  rw [← setOf_full n, maskOf_setOf (by have := Nat.two_pow_pos n; omega)]

theorem maskOf_and {n : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) : maskOf A &&& maskOf B = maskOf A := by
  apply setOf_injOn (lt_of_le_of_lt Nat.and_le_left (maskOf_lt A)) (maskOf_lt A)
  rw [setOf_and, setOf_maskOf, setOf_maskOf, Finset.inter_eq_left.2 h]

/-! ### digit lists -/

def monoB (n : ℕ) (c : List ℕ) : Bool :=
  (List.range (2 ^ n)).all (fun a => (List.range (2 ^ n)).all (fun b =>
    !(decide (a &&& b = a)) || decide (c.getD a 0 ≤ c.getD b 0)))

theorem monoB_iff (n : ℕ) (c : List ℕ) : monoB n c = true ↔
    ∀ a < 2 ^ n, ∀ b < 2 ^ n, a &&& b = a → c.getD a 0 ≤ c.getD b 0 := by
  simp only [monoB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h a ha b hb hab; exact (h a ha b hb).resolve_left (not_not.2 hab)
  · intro h a ha b hb
    by_cases hab : a &&& b = a
    · exact Or.inr (h a ha b hb hab)
    · exact Or.inl hab

def validB (n d : ℕ) (c : List ℕ) : Bool :=
  decide (c.length = 2 ^ n) && c.all (fun x => decide (x ≤ d)) && decide (c.getD 0 0 = 0) &&
    decide (c.getD (2 ^ n - 1) 0 = d) && monoB n c

def decodeW (n d : ℕ) (c : List ℕ) : Finset (Fin n) → ℚ := fun A => (c.getD (maskOf A) 0 : ℚ) / d

theorem getD_le (c : List ℕ) (d : ℕ) (h : ∀ x ∈ c, x ≤ d) (m : ℕ) : c.getD m 0 ≤ d := by
  by_cases hm : m < c.length
  · rw [List.getD_eq_getElem _ _ hm]; exact h _ (List.getElem_mem hm)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem decodeW_mem (n d : ℕ) (hd : 0 < d) (c : List ℕ) (hc : validB n d c = true) :
    decodeW n d c ∈ capSet n (gridG d) := by
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨_, hall⟩, h0⟩, h1⟩, hmono⟩ := hc
  rw [monoB_iff] at hmono
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mem_capSet]
  refine ⟨fun A => ?_, ?_, ?_, fun A B hAB => ?_⟩
  · simp only [decodeW, gridG, Finset.mem_image, Finset.mem_range]
    exact ⟨_, Nat.lt_succ_of_le (getD_le c d hall _), rfl⟩
  · show (c.getD (maskOf (∅ : Finset (Fin n))) 0 : ℚ) / d = 0
    rw [maskOf_empty, h0]; simp
  · show (c.getD (maskOf (Finset.univ : Finset (Fin n))) 0 : ℚ) / d = 1
    rw [maskOf_univ, h1]; exact div_self hd'
  · simp only [decodeW]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hmono _ (maskOf_lt A) _ (maskOf_lt B) (maskOf_and hAB)

theorem decodeW_inj (n d : ℕ) (hd : 0 < d) (c c' : List ℕ) (hc : validB n d c = true)
    (hc' : validB n d c' = true) (h : decodeW n d c = decodeW n d c') : c = c' := by
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hc hc'
  have hl : c.length = c'.length := by rw [hc.1.1.1.1, hc'.1.1.1.1]
  apply List.ext_getElem hl
  intro m hm hm'
  have hm2 : m < 2 ^ n := by rw [← hc.1.1.1.1]; exact hm
  have := congrFun h (setOf n m)
  simp only [decodeW, maskOf_setOf hm2] at this
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_left_inj' hd'] at this
  have e : c.getD m 0 = c'.getD m 0 := by exact_mod_cast this
  rwa [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ hm'] at e

/-- the digit of a grid value. -/
noncomputable def digitOf (d : ℕ) (q : ℚ) : ℕ := ⌊q * d⌋₊

theorem digitOf_grid (d : ℕ) (hd : 0 < d) (q : ℚ) (hq : q ∈ gridG d) :
    digitOf d q ≤ d ∧ (digitOf d q : ℚ) / d = q := by
  simp only [gridG, Finset.mem_image, Finset.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have : digitOf d ((j : ℚ) / d) = j := by
    simp only [digitOf, div_mul_cancel₀ _ hd', Nat.floor_natCast]
  rw [this]; exact ⟨by omega, rfl⟩

theorem decodeW_surj (n d : ℕ) (hd : 0 < d) (W : Finset (Fin n) → ℚ) (hW : W ∈ capSet n (gridG d)) :
    ∃ c, validB n d c = true ∧ decodeW n d c = W := by
  rw [mem_capSet] at hW
  obtain ⟨hG, h0, h1, hmono⟩ := hW
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  set c := (List.range (2 ^ n)).map (fun m => digitOf d (W (setOf n m))) with hcdef
  have hget : ∀ m < 2 ^ n, c.getD m 0 = digitOf d (W (setOf n m)) := by
    intro m hm; simp [c, List.getD_eq_getElem?_getD, hm]
  refine ⟨c, ?_, ?_⟩
  · simp only [validB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨by simp [c], ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro x hx
      simp only [c, List.mem_map] at hx
      obtain ⟨m, _, rfl⟩ := hx
      exact (digitOf_grid d hd _ (hG _)).1
    · rw [hget 0 (Nat.two_pow_pos n), setOf_zero, h0]; simp [digitOf]
    · rw [hget _ (by have := Nat.two_pow_pos n; omega), setOf_full, h1]; simp [digitOf]
    · rw [monoB_iff]
      intro a ha b hb hab
      rw [hget a ha, hget b hb]
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right (hmono _ _ (setOf_sub n a b hab)) (by positivity))
  · funext A
    simp only [decodeW, hget _ (maskOf_lt A), setOf_maskOf]
    exact (digitOf_grid d hd _ (hG A)).2

/-- generic count: an explicit duplicate-free list of exactly the valid digit lists counts the capacities. -/
theorem card_capSet (n d : ℕ) (hd : 0 < d) (L : List (List ℕ)) (hL : ∀ c, c ∈ L ↔ validB n d c = true)
    (hnd : L.Nodup) : (capSet n (gridG d)).card = L.length := by
  classical
  have e : capSet n (gridG d) = L.toFinset.image (decodeW n d) := by
    ext W
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · intro hW
      obtain ⟨c, hc, rfl⟩ := decodeW_surj n d hd W hW
      exact ⟨c, (hL c).2 hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact decodeW_mem n d hd c ((hL c).1 hc)
  rw [e, Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnd]
  intro c hc c' hc' h
  simp only [Finset.mem_coe, List.mem_toFinset] at hc hc'
  exact decodeW_inj n d hd c c' ((hL c).1 hc) ((hL c').1 hc') h

/-! ### all lists of a given length with entries `≤ d` -/

def allLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, d => (List.range (d + 1)).flatMap (fun x => (allLists k d).map (fun l => x :: l))

theorem mem_allLists : ∀ (k d : ℕ) (l : List ℕ), l ∈ allLists k d ↔ l.length = k ∧ ∀ x ∈ l, x ≤ d
  | 0, d, l => by
    simp only [allLists, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | k + 1, d, l => by
    simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, l', hl', rfl⟩
      obtain ⟨h1, h2⟩ := (mem_allLists k d l').1 hl'
      refine ⟨by simp [h1], ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · exact h2 y hy
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons x l' =>
        refine ⟨x, Nat.lt_succ_of_le (h2 x List.mem_cons_self), l', ?_, rfl⟩
        exact (mem_allLists k d l').2 ⟨by simpa using h1, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩

theorem nodup_allLists : ∀ (k d : ℕ), (allLists k d).Nodup
  | 0, d => by simp [allLists]
  | k + 1, d => by
    simp only [allLists]
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => (nodup_allLists k d).map (fun a b h => List.cons_injective h), ?_⟩
    refine List.Pairwise.imp ?_ (List.nodup_range)
    intro x y hxy
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro l h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨l1, _, rfl⟩ := h1
    obtain ⟨l2, _, h⟩ := h2
    exact hxy (List.cons_eq_cons.1 h).1.symm

end RduEv
