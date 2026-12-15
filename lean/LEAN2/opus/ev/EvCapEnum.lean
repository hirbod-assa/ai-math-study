/-
rdu:ev (opus/ev), assertion (2): the counts 129, 571 (three states) and 7246 (four states).
The explicit enumerations `L3 d` and `L4 d` contain exactly the valid digit lists, without repetition;
their lengths are computed by the kernel.
-/
import EvCapCount

namespace RduEv

open Finset

theorem list8 (c : List ℕ) (h : c.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 : ℕ, c = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, c⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem list16 (c : List ℕ) (h : c.length = 16) :
    ∃ lo hi : List ℕ, lo.length = 8 ∧ hi.length = 8 ∧ c = lo ++ hi :=
  ⟨c.take 8, c.drop 8, by simp [h], by simp [h], (List.take_append_drop 8 c).symm⟩

/-! ### three states -/

def L3 (d : ℕ) : List (List ℕ) := ((allLists 6 d).map (fun i => 0 :: (i ++ [d]))).filter (validB 3 d)

theorem mem_L3 (d : ℕ) (c : List ℕ) : c ∈ L3 d ↔ validB 3 d c = true := by
  simp only [L3, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    have h' := h
    simp only [validB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
    obtain ⟨⟨⟨⟨hlen, hall⟩, h0⟩, h7⟩, _⟩ := h'
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list8 c (by simpa using hlen)
    simp only [List.getD_cons_zero] at h0
    have h7' : a7 = d := by simpa using h7
    subst h0; subst h7'
    refine ⟨[a1, a2, a3, a4, a5, a6], ?_, rfl⟩
    rw [mem_allLists]
    refine ⟨rfl, fun x hx => hall x ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto

theorem nodup_L3 (d : ℕ) : (L3 d).Nodup := by
  apply List.Nodup.filter
  apply (nodup_allLists 6 d).map
  intro i j h
  have := List.cons_injective h
  exact List.append_cancel_right this

/-! ### four states: split by the last state -/

def leB (lo hi : List ℕ) : Bool := (List.range 8).all (fun m => decide (lo.getD m 0 ≤ hi.getD m 0))

theorem bitF1 : ∀ a < 8, ∀ b < 8, a &&& b = a → (a + 8) &&& (b + 8) = a + 8 := by decide +kernel
theorem bitF2 : ∀ m < 8, m &&& (m + 8) = m := by decide +kernel
theorem bitF3 : ∀ a < 16, ∀ b < 16, a &&& b = a → 8 ≤ a → 8 ≤ b := by decide +kernel
theorem bitF4 : ∀ a < 16, ∀ b < 16, a &&& b = a → a < 8 → 8 ≤ b → a &&& (b - 8) = a := by decide +kernel
theorem bitF5 : ∀ a < 16, ∀ b < 16, a &&& b = a → 8 ≤ a → (a - 8) &&& (b - 8) = a - 8 := by
  decide +kernel

theorem monoB4_split (lo hi : List ℕ) (hlo : lo.length = 8) :
    monoB 4 (lo ++ hi) = true ↔ monoB 3 lo = true ∧ monoB 3 hi = true ∧ leB lo hi = true := by
  have gL : ∀ m < 8, (lo ++ hi).getD m 0 = lo.getD m 0 := fun m hm =>
    List.getD_append _ _ _ _ (by omega)
  have gR : ∀ m, 8 ≤ m → (lo ++ hi).getD m 0 = hi.getD (m - 8) 0 := fun m hm => by
    rw [List.getD_append_right _ _ _ _ (by omega), hlo]
  rw [monoB_iff, monoB_iff, monoB_iff]
  simp only [leB, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    show (2 : ℕ) ^ 4 = 16 from rfl, show (2 : ℕ) ^ 3 = 8 from rfl]
  constructor
  · intro h
    refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, fun m hm => ?_⟩
    · have := h a (by omega) b (by omega) hab
      rwa [gL a ha, gL b hb] at this
    · have := h (a + 8) (by omega) (b + 8) (by omega) (bitF1 a ha b hb hab)
      rwa [gR _ (by omega), gR _ (by omega), show a + 8 - 8 = a by omega,
        show b + 8 - 8 = b by omega] at this
    · have := h m (by omega) (m + 8) (by omega) (bitF2 m hm)
      rwa [gL m hm, gR _ (by omega), show m + 8 - 8 = m by omega] at this
  · rintro ⟨h1, h2, h3⟩ a ha b hb hab
    by_cases ha8 : a < 8
    · rw [gL a ha8]
      by_cases hb8 : b < 8
      · rw [gL b hb8]; exact h1 a ha8 b hb8 hab
      · push_neg at hb8
        rw [gR b hb8]
        exact le_trans (h1 a ha8 (b - 8) (by omega) (bitF4 a ha b hb hab ha8 hb8)) (h3 (b - 8) (by omega))
    · push_neg at ha8
      have hb8 := bitF3 a ha b hb hab ha8
      rw [gR a ha8, gR b hb8]
      exact h2 (a - 8) (by omega) (b - 8) (by omega) (bitF5 a ha b hb hab ha8)

def Lo (d : ℕ) : List (List ℕ) := ((allLists 7 d).map (fun i => 0 :: i)).filter (monoB 3)

def Hi (d : ℕ) : List (List ℕ) := ((allLists 7 d).map (fun i => i ++ [d])).filter (monoB 3)

def L4 (d : ℕ) : List (List ℕ) :=
  (Lo d).flatMap (fun lo => ((Hi d).filter (fun hi => leB lo hi)).map (fun hi => lo ++ hi))

theorem mem_Lo (d : ℕ) (lo : List ℕ) : lo ∈ Lo d → lo.length = 8 := by
  simp only [Lo, List.mem_filter, List.mem_map]
  rintro ⟨⟨i, hi, rfl⟩, _⟩
  simp [((mem_allLists 7 d i).1 hi).1]

theorem mem_L4 (d : ℕ) (c : List ℕ) : c ∈ L4 d ↔ validB 4 d c = true := by
  simp only [L4, Lo, Hi, List.mem_flatMap, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨lo, ⟨⟨i, hi, rfl⟩, hmlo⟩, hh, ⟨⟨⟨j, hj, rfl⟩, hmhi⟩, hle⟩, rfl⟩
    obtain ⟨hil, hid⟩ := (mem_allLists 7 d i).1 hi
    obtain ⟨hjl, hjd⟩ := (mem_allLists 7 d j).1 hj
    simp only [validB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [hil, hjl]
    · intro x hx
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | hx | hx | rfl
      · omega
      · exact hid x hx
      · exact hjd x hx
      · exact le_refl _
    · simp
    · rw [show (2 : ℕ) ^ 4 - 1 = (0 :: i).length + 7 by simp [hil],
        List.getD_append_right _ _ _ _ (by omega), show (0 :: i).length + 7 - (0 :: i).length = j.length by
          simp [hjl]]
      simp
    · exact (monoB4_split _ _ (by simp [hil])).2 ⟨hmlo, hmhi, hle⟩
  · intro h
    have h' := h
    simp only [validB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
    obtain ⟨⟨⟨⟨hlen, hall⟩, h0⟩, h15⟩, hmono⟩ := h'
    obtain ⟨lo, hi, hlo, hhi, rfl⟩ := list16 c (by simpa using hlen)
    obtain ⟨m1, m2, m3⟩ := (monoB4_split lo hi hlo).1 hmono
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list8 lo hlo
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hi hhi
    have e0 : a0 = 0 := by simpa using h0
    have e7 : b7 = d := by simpa using h15
    subst e0; subst e7
    have hallA : ∀ x ∈ [a1, a2, a3, a4, a5, a6, a7], x ≤ b7 := fun x hx =>
      hall x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))
    have hallB : ∀ x ∈ [b0, b1, b2, b3, b4, b5, b6], x ≤ b7 := fun x hx =>
      hall x (List.mem_append_right _ (List.mem_append_left [b7] hx : x ∈ [b0, b1, b2, b3, b4, b5, b6, b7]))
    refine ⟨[0, a1, a2, a3, a4, a5, a6, a7], ⟨⟨[a1, a2, a3, a4, a5, a6, a7], ?_, rfl⟩, m1⟩, ?_⟩
    · rw [mem_allLists]
      exact ⟨rfl, hallA⟩
    · refine ⟨[b0, b1, b2, b3, b4, b5, b6, b7], ⟨⟨⟨[b0, b1, b2, b3, b4, b5, b6], ?_, rfl⟩, m2⟩, m3⟩, rfl⟩
      rw [mem_allLists]
      exact ⟨rfl, hallB⟩

theorem nodup_L4 (d : ℕ) : (L4 d).Nodup := by
  have hLo : (Lo d).Nodup := by
    apply List.Nodup.filter
    exact (nodup_allLists 7 d).map (fun i j h => List.cons_injective h)
  have hHi : (Hi d).Nodup := by
    apply List.Nodup.filter
    exact (nodup_allLists 7 d).map (fun i j h => List.append_cancel_right h)
  rw [L4, List.nodup_flatMap]
  refine ⟨fun lo _ => (hHi.filter _).map (fun a b h => List.append_cancel_left h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hLo
  intro lo lo' hlo hlo' hne
  show List.Disjoint _ _
  rw [List.disjoint_left]
  intro c h1 h2
  simp only [List.mem_map] at h1 h2
  obtain ⟨hi, _, rfl⟩ := h1
  obtain ⟨hi', _, h⟩ := h2
  have l1 := mem_Lo d lo hlo
  have l2 := mem_Lo d lo' hlo'
  exact hne (List.append_inj h (by rw [l1, l2])).1.symm

/-! ### the counts -/

theorem gridG_two : gridG 2 = ({0, 1 / 2, 1} : Finset ℚ) := by
  ext q
  simp only [gridG, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    interval_cases j <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩

theorem gridG_three : gridG 3 = ({0, 1 / 3, 2 / 3, 1} : Finset ℚ) := by
  ext q
  simp only [gridG, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    interval_cases j <;> norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩

theorem len_L3_2 : (L3 2).length = 129 := by decide +kernel
theorem len_L3_3 : (L3 3).length = 571 := by decide +kernel
theorem len_L4_2 : (L4 2).length = 7246 := by decide +kernel

/-- **129** capacities on three states with values in `{0, 1/2, 1}`. -/
theorem count129 : (capSet 3 ({0, 1 / 2, 1} : Finset ℚ)).card = 129 := by
  rw [← gridG_two, card_capSet 3 2 (by norm_num) (L3 2) (mem_L3 2) (nodup_L3 2), len_L3_2]

/-- **571** capacities on three states with values in `{0, 1/3, 2/3, 1}`. -/
theorem count571 : (capSet 3 ({0, 1 / 3, 2 / 3, 1} : Finset ℚ)).card = 571 := by
  rw [← gridG_three, card_capSet 3 3 (by norm_num) (L3 3) (mem_L3 3) (nodup_L3 3), len_L3_3]

/-- **7246** capacities on four states with values in `{0, 1/2, 1}`. -/
theorem count7246 : (capSet 4 ({0, 1 / 2, 1} : Finset ℚ)).card = 7246 := by
  rw [← gridG_two, card_capSet 4 2 (by norm_num) (L4 2) (mem_L4 2) (nodup_L4 2), len_L4_2]

end RduEv

#print axioms RduEv.count129
#print axioms RduEv.count571
#print axioms RduEv.count7246
