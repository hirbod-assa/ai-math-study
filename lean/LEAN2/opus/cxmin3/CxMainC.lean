/-
CxMainC (opus/cxmin3): dep:cxmin:rest (iii), part (c): the exact counts for k = 5, 6, 7.

The family of the search (proof text, Section depP:cxmin:sec:search): uniform laws on k
distinct integers 0 = x_1 < ... < x_k ≤ 20 with gcd 1, one law per reflection pair
x ↦ x_k - x.  Representative of a pair: the lexicographically smaller increasing list
(`canon`); gcd of the atoms: `gcdL`.  `famSet k` is this family as a set of finite sets.

Proved: |famSet 5| = 2325, |famSet 6| = 7732, |famSet 7| = 19329, and the laws of famSet k
without a cx-minimum are exactly the sets of the explicit lists FAILS_20_k, of sizes
52, 158, 623 (total 833).
-/
import CxFamC
import CxBridge
import CxFamilyCount
import Mathlib.Data.List.Chain

open MeasureTheory
namespace CxMin3
open CxRest CxMin

/-- the reduced family: 0 ∈ s ⊆ {0..20}, |s| = k, gcd 1, reflection representative -/
def famSet (k : ℕ) : Set (Finset ℕ) :=
  {s | 0 ∈ s ∧ (∀ x ∈ s, x ≤ 20) ∧ s.card = k ∧ keepC (s.sort (· ≤ ·)) = true}

/-- the laws of the family without a cx-minimum -/
def failSet (k : ℕ) : Set (Finset ℕ) :=
  {s | s ∈ famSet k ∧ ¬ ∃ π, IsCxMinimum (fun _ : Fin 3 => unifS s) π}

theorem incl_nodup : ∀ (r lo hi : ℕ), (incl lo hi r).Nodup
  | 0, _, _ => by simp [incl]
  | r + 1, lo, hi => by
    simp only [incl]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (incl_nodup r (a + 1) hi).map fun x y h => List.cons_injective h, ?_⟩
    refine (List.nodup_range').pairwise_of_forall_ne fun a _ b _ hab => ?_
    rw [Function.onFun, List.disjoint_left]
    intro l h1 h2
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨y, _, hy⟩ := List.mem_map.1 h2
    exact hab (List.cons_eq_cons.1 hy).1.symm

/-- the family as an explicit list of increasing lists -/
def famL (k : ℕ) : List (List ℕ) := ((incl 1 20 (k - 1)).map (0 :: ·)).filter keepC

lemma famL_sorted (k : ℕ) : ∀ f ∈ famL k, f.toFinset.sort (· ≤ ·) = f := by
  intro f hf
  obtain ⟨hf1, _⟩ := List.mem_filter.1 hf
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf1
  obtain ⟨p, b, _⟩ := incl_sound _ _ _ x hx
  have hp : (0 :: x).Pairwise (· < ·) :=
    List.pairwise_cons.2 ⟨fun y hy => by have := (b y hy).1; omega, p⟩
  exact (List.toFinset_sort (· ≤ ·) hp.nodup).2 (hp.imp le_of_lt)

lemma famL_nodup (k : ℕ) : (famL k).Nodup :=
  ((incl_nodup _ _ _).map fun _ _ h => List.cons_injective h).filter _

theorem famSet_eq (k : ℕ) (hk : 1 ≤ k) :
    famSet k = ↑((famL k).map List.toFinset).toFinset := by
  ext s
  simp only [famSet, Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
  constructor
  · rintro ⟨h0, hb, hc, hkeep⟩
    obtain ⟨rest, hs, hr⟩ := sort_cover s h0 20 hb
    rw [hc] at hr
    rw [← sort_mem_iff _ (famL_sorted k), hs]
    exact List.mem_filter.2 ⟨List.mem_map.2 ⟨rest, hr, rfl⟩, by rw [← hs]; exact hkeep⟩
  · intro h
    rw [← sort_mem_iff _ (famL_sorted k)] at h
    obtain ⟨hf1, hkeep⟩ := List.mem_filter.1 h
    obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hf1
    obtain ⟨_, b, len⟩ := incl_sound _ _ _ x hx
    have hmem : ∀ y, y ∈ s ↔ y ∈ 0 :: x := fun y => by
      rw [← Finset.mem_sort (r := (· ≤ ·)), ← hxs]
    refine ⟨(hmem 0).2 List.mem_cons_self, fun y hy => ?_, ?_, hkeep⟩
    · rcases List.mem_cons.1 ((hmem y).1 hy) with rfl | hy
      · omega
      · exact (b y hy).2
    · rw [← Finset.length_sort (r := (· ≤ ·)), ← hxs]; simp [len]; omega

/-- The family sizes from the search. -/
theorem famSet_card : (famSet 5).ncard = 2325 ∧ (famSet 6).ncard = 7732 ∧
    (famSet 7).ncard = 19329 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [famSet_eq _ (by norm_num), Set.ncard_coe_finset,
      card_map_toFinset _ (famL_sorted _) (famL_nodup _)]
    exact famCount_5
  · rw [famSet_eq _ (by norm_num), Set.ncard_coe_finset,
      card_map_toFinset _ (famL_sorted _) (famL_nodup _)]
    exact famCount_6
  · rw [famSet_eq _ (by norm_num), Set.ncard_coe_finset,
      card_map_toFinset _ (famL_sorted _) (famL_nodup _)]
    exact famCount_7

/-- failures: the generic step -/
theorem failSet_eq {k : ℕ} (hk : 1 ≤ k) {FAILS : List (List ℕ)}
    (hfam : ∀ x ∈ incl 1 20 (k - 1), keepC (0 :: x) = true →
      ((∃ π, IsCxMinimum (F3 (0 :: x)) π) ↔ 0 :: x ∉ FAILS))
    (hsub : ∀ f ∈ FAILS, f ∈ famL k) :
    failSet k = ↑((FAILS.map List.toFinset).toFinset) := by
  have hsorted : ∀ f ∈ FAILS, f.toFinset.sort (· ≤ ·) = f := fun f hf => famL_sorted k f (hsub f hf)
  ext s
  simp only [failSet, Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
  rw [← sort_mem_iff _ hsorted]
  constructor
  · rintro ⟨⟨h0, hb, hc, hkeep⟩, hno⟩
    by_contra hn
    exact hno ((fam_finset_red hfam s h0 hb hc hkeep).2 hn)
  · intro h
    have hs : s ∈ famSet k := by
      rw [famSet_eq k hk]
      simp only [Finset.mem_coe, List.mem_toFinset]
      rw [← sort_mem_iff _ (famL_sorted k)]
      exact hsub _ h
    obtain ⟨h0, hb, hc, hkeep⟩ := hs
    exact ⟨⟨h0, hb, hc, hkeep⟩, fun he => (fam_finset_red hfam s h0 hb hc hkeep).1 he h⟩

/-- a cheap membership test for famL -/
def goodF (k : ℕ) : List ℕ → Bool
  | 0 :: x => decide (x.Pairwise (· < ·)) && x.all (fun y => decide (1 ≤ y ∧ y ≤ 20)) &&
      (x.length == k - 1) && keepC (0 :: x)
  | _ => false

lemma mem_famL_of_good {k : ℕ} {f : List ℕ} (h : goodF k f = true) : f ∈ famL k := by
  rcases f with _ | ⟨a, x⟩
  · simp [goodF] at h
  rcases a with _ | a
  · simp only [goodF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hp, hb⟩, hl⟩, hk⟩ := h
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨x, ?_, rfl⟩, hk⟩
    rw [← hl]
    exact incl_complete x 1 20 hp hb
  · simp [goodF] at h

lemma fails_good : (FAILS_20_5.all (goodF 5) && FAILS_20_6.all (goodF 6) &&
    FAILS_20_7.all (goodF 7)) = true := by
  decide +kernel

lemma fails_sub : (∀ f ∈ FAILS_20_5, f ∈ famL 5) ∧ (∀ f ∈ FAILS_20_6, f ∈ famL 6) ∧
    (∀ f ∈ FAILS_20_7, f ∈ famL 7) := by
  have h := fails_good
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun f hf => mem_famL_of_good (h.1.1 f hf), fun f hf => mem_famL_of_good (h.1.2 f hf),
    fun f hf => mem_famL_of_good (h.2 f hf)⟩

lemma fails_len : FAILS_20_5.length = 52 ∧ FAILS_20_6.length = 158 ∧ FAILS_20_7.length = 623 := by
  decide +kernel

private def atomCode (l : List ℕ) : ℕ := l.foldl (fun n x => 21 * n + x) 0

private lemma nodup_of_code_chain {l : List (List ℕ)}
    (h : (l.map atomCode).IsChain (· < ·)) : l.Nodup :=
  (List.isChain_iff_pairwise.mp h).nodup.of_map _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma fails_nodup : FAILS_20_5.Nodup ∧ FAILS_20_6.Nodup ∧ FAILS_20_7.Nodup :=
  ⟨nodup_of_code_chain (by decide +kernel), nodup_of_code_chain (by decide +kernel),
    nodup_of_code_chain (by decide +kernel)⟩

/-- dep:cxmin:rest (iii)(c): in the family of the search, exactly 52, 158 and 623 laws
(k = 5, 6, 7; 833 in all) have no cx-minimum, namely those listed in FAILS_20_k. -/
theorem cxmin_iii_c :
    failSet 5 = ↑((FAILS_20_5.map List.toFinset).toFinset) ∧
    failSet 6 = ↑((FAILS_20_6.map List.toFinset).toFinset) ∧
    failSet 7 = ↑((FAILS_20_7.map List.toFinset).toFinset) ∧
    (failSet 5).ncard = 52 ∧ (failSet 6).ncard = 158 ∧ (failSet 7).ncard = 623 ∧
    (famSet 5).ncard = 2325 ∧ (famSet 6).ncard = 7732 ∧ (famSet 7).ncard = 19329 := by
  have e5 := failSet_eq (k := 5) (by norm_num) fam_20_5 fails_sub.1
  have e6 := failSet_eq (k := 6) (by norm_num) fam_20_6 fails_sub.2.1
  have e7 := failSet_eq (k := 7) (by norm_num) fam_20_7 fails_sub.2.2
  have s5 : ∀ f ∈ FAILS_20_5, f.toFinset.sort (· ≤ ·) = f :=
    fun f hf => famL_sorted 5 f (fails_sub.1 f hf)
  have s6 : ∀ f ∈ FAILS_20_6, f.toFinset.sort (· ≤ ·) = f :=
    fun f hf => famL_sorted 6 f (fails_sub.2.1 f hf)
  have s7 : ∀ f ∈ FAILS_20_7, f.toFinset.sort (· ≤ ·) = f :=
    fun f hf => famL_sorted 7 f (fails_sub.2.2 f hf)
  refine ⟨e5, e6, e7, ?_, ?_, ?_, famSet_card⟩
  · rw [e5, Set.ncard_coe_finset, card_map_toFinset _ s5 fails_nodup.1, fails_len.1]
  · rw [e6, Set.ncard_coe_finset, card_map_toFinset _ s6 fails_nodup.2.1, fails_len.2.1]
  · rw [e7, Set.ncard_coe_finset, card_map_toFinset _ s7 fails_nodup.2.2, fails_len.2.2]

end CxMin3

#print axioms CxMin3.cxmin_iii_c
