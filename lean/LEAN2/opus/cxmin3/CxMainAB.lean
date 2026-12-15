/-
CxMainAB (opus/cxmin3): dep:cxmin:rest (iii), parts (a) and (b), for finite sets.

Law: `unifS s` = the uniform law on the finite set s ⊆ ℕ; n = 3 equal margins.
(a) every s with 0 ∈ s ⊆ {0,...,20} and |s| ≤ 4 has a cx-minimum (no gcd or reflection
    reduction: all 1351 sets, which contain the 64 + 530 laws of the search);
(b) among all s with 0 ∈ s ⊆ {0,...,12} and |s| ≤ 7, exactly four have no cx-minimum:
    {0,1,4,5,7,12}, {0,3,4,7,9,12} and their reflections {0,5,7,8,11,12}, {0,3,5,8,9,12};
    in particular every s ⊆ {0,...,11} (|s| ≤ 7) has a cx-minimum, so the smallest largest
    atom among failures (k ≤ 7) is 12;
    among all s with 0 ∈ s ⊆ {0,...,13} and |s| = 5, exactly four have no cx-minimum:
    {0,1,5,7,13}, {0,1,6,9,13} and their reflections {0,6,8,12,13}, {0,4,7,12,13}.
-/
import CxFamA
import CxFamB
import CxBridge

open MeasureTheory
namespace CxMin3
open CxRest CxMin

/-- dep:cxmin:rest (iii)(a): no failure with at most four atoms in [0,20]. -/
theorem cxmin_iii_a (s : Finset ℕ) (h0 : 0 ∈ s) (hb : ∀ x ∈ s, x ≤ 20) (hk : s.card ≤ 4) :
    ∃ π, IsCxMinimum (fun _ : Fin 3 => unifS s) π := by
  have h1 : 1 ≤ s.card := Finset.card_pos.2 ⟨0, h0⟩
  rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 by omega) with h | h | h | h
  · exact (fam_finset (H := 20) (k := 1) fam_20_1 s h0 hb h).2 (by simp [FAILS_20_1])
  · exact (fam_finset (H := 20) (k := 2) fam_20_2 s h0 hb h).2 (by simp [FAILS_20_2])
  · exact (fam_finset (H := 20) (k := 3) fam_20_3 s h0 hb h).2 (by simp [FAILS_20_3])
  · exact (fam_finset (H := 20) (k := 4) fam_20_4 s h0 hb h).2 (by simp [FAILS_20_4])

/-- the four failures with largest atom 12 -/
def B12 : Finset (Finset ℕ) := {{0,1,4,5,7,12}, {0,3,4,7,9,12}, {0,3,5,8,9,12}, {0,5,7,8,11,12}}

/-- the four failures with five atoms and largest atom 13 -/
def B13 : Finset (Finset ℕ) := {{0,1,5,7,13}, {0,1,6,9,13}, {0,4,7,12,13}, {0,6,8,12,13}}

lemma fails12_6 : (FAILS_12_6.map List.toFinset).toFinset = B12 := by decide
lemma fails13_5 : (FAILS_13_5.map List.toFinset).toFinset = B13 := by decide
lemma sorted_of_pw {L : List (List ℕ)} (h : ∀ f ∈ L, f.Pairwise (· < ·)) :
    ∀ f ∈ L, f.toFinset.sort (· ≤ ·) = f := fun f hf =>
  (List.toFinset_sort (· ≤ ·) (h f hf).nodup).2 ((h f hf).imp le_of_lt)
lemma sorted12_6 : ∀ f ∈ FAILS_12_6, f.toFinset.sort (· ≤ ·) = f := sorted_of_pw (by decide)
lemma sorted13_5 : ∀ f ∈ FAILS_13_5, f.toFinset.sort (· ≤ ·) = f := sorted_of_pw (by decide)
lemma card_B12 : ∀ t ∈ B12, t.card = 6 := by decide

lemma not_mem_B12 {s : Finset ℕ} (h : s.card ≠ 6) : s ∉ B12 := fun hs => h (card_B12 s hs)

/-- dep:cxmin:rest (iii)(b), largest atom at most 12 (all k ≤ 7). -/
theorem cxmin_iii_b12 (s : Finset ℕ) (h0 : 0 ∈ s) (hb : ∀ x ∈ s, x ≤ 12) (hk : s.card ≤ 7) :
    (∃ π, IsCxMinimum (fun _ : Fin 3 => unifS s) π) ↔ s ∉ B12 := by
  have h1 : 1 ≤ s.card := Finset.card_pos.2 ⟨0, h0⟩
  rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 ∨ s.card = 6 ∨
    s.card = 7 by omega) with h | h | h | h | h | h | h
  · rw [fam_finset (H := 12) (k := 1) fam_12_1 s h0 hb h]
    simp [FAILS_12_1, not_mem_B12 (by omega : s.card ≠ 6)]
  · rw [fam_finset (H := 12) (k := 2) fam_12_2 s h0 hb h]
    simp [FAILS_12_2, not_mem_B12 (by omega : s.card ≠ 6)]
  · rw [fam_finset (H := 12) (k := 3) fam_12_3 s h0 hb h]
    simp [FAILS_12_3, not_mem_B12 (by omega : s.card ≠ 6)]
  · rw [fam_finset (H := 12) (k := 4) fam_12_4 s h0 hb h]
    simp [FAILS_12_4, not_mem_B12 (by omega : s.card ≠ 6)]
  · rw [fam_finset (H := 12) (k := 5) fam_12_5 s h0 hb h]
    simp [FAILS_12_5, not_mem_B12 (by omega : s.card ≠ 6)]
  · rw [fam_finset (H := 12) (k := 6) fam_12_6 s h0 hb h, sort_mem_iff _ sorted12_6,
      ← List.mem_toFinset, fails12_6]
  · rw [fam_finset (H := 12) (k := 7) fam_12_7 s h0 hb h]
    simp [FAILS_12_7, not_mem_B12 (by omega : s.card ≠ 6)]

/-- every set in [0,11] with at most seven atoms has a cx-minimum -/
theorem cxmin_iii_b11 (s : Finset ℕ) (h0 : 0 ∈ s) (hb : ∀ x ∈ s, x ≤ 11) (hk : s.card ≤ 7) :
    ∃ π, IsCxMinimum (fun _ : Fin 3 => unifS s) π := by
  refine (cxmin_iii_b12 s h0 (fun x hx => (hb x hx).trans (by norm_num)) hk).2 ?_
  intro hs
  have : (12 : ℕ) ∈ s := by
    simp only [B12, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  have := hb 12 this
  omega

/-- dep:cxmin:rest (iii)(b), five atoms, largest atom at most 13. -/
theorem cxmin_iii_b13 (s : Finset ℕ) (h0 : 0 ∈ s) (hb : ∀ x ∈ s, x ≤ 13) (hk : s.card = 5) :
    (∃ π, IsCxMinimum (fun _ : Fin 3 => unifS s) π) ↔ s ∉ B13 := by
  rw [fam_finset (H := 13) (k := 5) fam_13_5 s h0 hb hk, sort_mem_iff _ sorted13_5,
    ← List.mem_toFinset, fails13_5]

end CxMin3

#print axioms CxMin3.cxmin_iii_a
#print axioms CxMin3.cxmin_iii_b12
#print axioms CxMin3.cxmin_iii_b11
#print axioms CxMin3.cxmin_iii_b13
