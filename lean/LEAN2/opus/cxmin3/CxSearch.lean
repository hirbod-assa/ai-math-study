import CxMainAB
import CxMainC

namespace CxMin3

/-- the increasing enumeration of a literal finset (kernel-friendly; `Finset.sort` is not) -/
lemma sort_lit (l : List ℕ) (hp : l.Pairwise (· < ·)) (s : Finset ℕ) (hs : s = l.toFinset) :
    s.sort (· ≤ ·) = l := by
  subst hs; exact (List.toFinset_sort (· ≤ ·) hp.nodup).2 (hp.imp le_of_lt)

lemma keep_lit (l : List ℕ) (hp : l.Pairwise (· < ·)) (s : Finset ℕ) (hs : s = l.toFinset) :
    keepC (s.sort (· ≤ ·)) = keepC l := by rw [sort_lit l hp s hs]

/-- At most four atoms give no failures in the searched family. -/
theorem cxmin_iii_no_small_failures (k : ℕ) (hk : k ≤ 4) :
    failSet k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  rintro s ⟨⟨h0, hb, hc, _⟩, hfail⟩
  exact hfail (cxmin_iii_a s h0 hb (by simpa only [hc] using hk))

/-- The two representatives attaining the least largest atom over all searched failures. -/
theorem cxmin_iii_smallest_max :
    (⋃ k ∈ Set.Icc (1 : ℕ) 7, failSet k) ∩ {s | ∀ x ∈ s, x ≤ 12} =
      ({({0,1,4,5,7,12} : Finset ℕ), {0,3,4,7,9,12}} : Set (Finset ℕ)) := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Icc, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨k, hk, ⟨h0, _, hc, hkeep⟩, hfail⟩, hb⟩
    have hs : s ∈ B12 := by
      by_contra hn
      exact hfail ((cxmin_iii_b12 s h0 hb (by simpa only [hc] using hk.2)).2 hn)
    simp only [B12, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact False.elim (by rw [keep_lit [0,3,5,8,9,12] (by decide) ({0,3,5,8,9,12} : Finset ℕ) (by decide)] at hkeep; revert hkeep; decide)
    · exact False.elim (by rw [keep_lit [0,5,7,8,11,12] (by decide) ({0,5,7,8,11,12} : Finset ℕ) (by decide)] at hkeep; revert hkeep; decide)
  · intro hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · refine ⟨⟨6, by decide, ⟨by decide, by decide, by decide, (by rw [keep_lit [0,1,4,5,7,12] (by decide) ({0,1,4,5,7,12} : Finset ℕ) (by decide)]; decide)⟩, ?_⟩, by decide⟩
      exact fun h => (cxmin_iii_b12 _ (by decide) (by decide) (by decide)).1 h (by decide)
    · refine ⟨⟨6, by decide, ⟨by decide, by decide, by decide, (by rw [keep_lit [0,3,4,7,9,12] (by decide) ({0,3,4,7,9,12} : Finset ℕ) (by decide)]; decide)⟩, ?_⟩, by decide⟩
      exact fun h => (cxmin_iii_b12 _ (by decide) (by decide) (by decide)).1 h (by decide)

/-- Five atoms first fail at largest atom 13. -/
theorem cxmin_iii_smallest_five :
    failSet 5 ∩ {s | ∀ x ∈ s, x ≤ 13} =
      ({({0,1,5,7,13} : Finset ℕ), {0,1,6,9,13}} : Set (Finset ℕ)) := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨⟨h0, _, hk, hkeep⟩, hfail⟩, hb⟩
    have hs : s ∈ B13 := by
      by_contra hn
      exact hfail ((cxmin_iii_b13 s h0 hb hk).2 hn)
    simp only [B13, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact False.elim (by rw [keep_lit [0,4,7,12,13] (by decide) ({0,4,7,12,13} : Finset ℕ) (by decide)] at hkeep; revert hkeep; decide)
    · exact False.elim (by rw [keep_lit [0,6,8,12,13] (by decide) ({0,6,8,12,13} : Finset ℕ) (by decide)] at hkeep; revert hkeep; decide)
  · intro hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · refine ⟨⟨⟨by decide, by decide, by decide, (by rw [keep_lit [0,1,5,7,13] (by decide) ({0,1,5,7,13} : Finset ℕ) (by decide)]; decide)⟩, ?_⟩, by decide⟩
      exact fun h => (cxmin_iii_b13 _ (by decide) (by decide) (by decide)).1 h (by decide)
    · refine ⟨⟨⟨by decide, by decide, by decide, (by rw [keep_lit [0,1,6,9,13] (by decide) ({0,1,6,9,13} : Finset ℕ) (by decide)]; decide)⟩, ?_⟩, by decide⟩
      exact fun h => (cxmin_iii_b13 _ (by decide) (by decide) (by decide)).1 h (by decide)

theorem cxmin_iii_failure_counts :
    (failSet 5).ncard = 52 ∧ (failSet 6).ncard = 158 ∧ (failSet 7).ncard = 623 ∧
    (failSet 5).ncard + (failSet 6).ncard + (failSet 7).ncard = 833 := by
  obtain ⟨_, _, _, h5, h6, h7, _⟩ := cxmin_iii_c
  exact ⟨h5, h6, h7, by rw [h5, h6, h7]⟩

end CxMin3

#print axioms CxMin3.cxmin_iii_no_small_failures
#print axioms CxMin3.cxmin_iii_smallest_max
#print axioms CxMin3.cxmin_iii_smallest_five
#print axioms CxMin3.cxmin_iii_failure_counts
