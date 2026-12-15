/-
eq:layer:main, file LayerChain (opus/layer): the event constructions for part (ii).

* `chain_least`, `chain_greatest` : a finite totally ordered family of events has a least and a
  greatest member.
* `rho_chain`  : Lemma eqP:tools:aff (b) in the form used: for a totally ordered family (E_m),
  ρ_w(Σ_m 1_{E_m}) = Σ_m w(P(E_m)) (comonotone additivity of nested indicators).
* `refine_chain` : on an atomless space, a member T of a finite chain can be split: for 0 ≤ t ≤ P(T)
  there is G ⊆ T with P(G) = t comparable with every member of the chain (this replaces the document's
  "increasing family G(t)" at the finitely many values needed).
* `realise`    : Lemma eqP:layer:real (levels L_0 ⊇ L_1 ⊇ ... ⊇ L_K = ∅, targets u_m + ℓ_m = P(L_m),
  ℓ nonincreasing, u nondecreasing up to M and nonincreasing after): there are E_m ⊆ L_m with
  P(E_m) = u_m, {E_m} totally ordered and E_m ∩ L_{m'} ⊆ E_{m'} for m < m' (so F_m = L_m \ E_m is
  a decreasing chain).
* `alloc_of_splits` : the allocation X1 = Σ_m 1_{E_m}, X2 = Σ_m 1_{F_m} of an integer Z ≤ K with
  cost Σ_m [w(u_m) + w(ℓ_m)] (proof of Theorem eq:layer:main (ii), first paragraph).
Atomless = `EqAtomless.Atomless μ` (every event of positive probability has a sub-event of strictly
smaller positive probability).
-/
import LayerPeel
import EqAtomless

open MeasureTheory Set EqBase EqLayerRoundA
open Classical

namespace LayerOpus

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the family `C` is totally ordered by inclusion on the index set `s` -/
def IsChainOn (s : Finset ℕ) (C : ℕ → Set Ω) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, C i ⊆ C j ∨ C j ⊆ C i

lemma IsChainOn.mono {s s' : Finset ℕ} {C : ℕ → Set Ω} (hc : IsChainOn s C) (h : s' ⊆ s) :
    IsChainOn s' C := fun i hi j hj => hc i (h hi) j (h hj)

lemma chain_least {s : Finset ℕ} {C : ℕ → Set Ω} (hc : IsChainOn s C) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, C i ⊆ C j := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨b, hb, hbmin⟩ := ih (hc.mono (Finset.subset_insert a s)) hse
      rcases hc a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) with hab | hba
      · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact subset_rfl
        · exact hab.trans (hbmin j hj)
      · refine ⟨b, Finset.mem_insert_of_mem hb, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hba
        · exact hbmin j hj
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      exact ⟨a, by simp, fun j hj => by simp at hj; subst hj; exact subset_rfl⟩

lemma chain_greatest {s : Finset ℕ} {C : ℕ → Set Ω} (hc : IsChainOn s C) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, C j ⊆ C i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨b, hb, hbmax⟩ := ih (hc.mono (Finset.subset_insert a s)) hse
      rcases hc a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) with hab | hba
      · refine ⟨b, Finset.mem_insert_of_mem hb, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hab
        · exact hbmax j hj
      · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact subset_rfl
        · exact (hbmax j hj).trans hba
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      exact ⟨a, by simp, fun j hj => by simp at hj; subst hj; exact subset_rfl⟩

/-! ## Counting variables and the cost of a chain -/

/-- `Σ_{i∈s} 1_{C i}(ω)` -/
noncomputable def cnt (s : Finset ℕ) (C : ℕ → Set Ω) (ω : Ω) : ℕ :=
  ∑ i ∈ s, if ω ∈ C i then 1 else 0

lemma cnt_le (s : Finset ℕ) (C : ℕ → Set Ω) (ω : Ω) : cnt s C ω ≤ s.card := by
  unfold cnt
  calc ∑ i ∈ s, (if ω ∈ C i then 1 else 0) ≤ ∑ _i ∈ s, 1 :=
        Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = s.card := by simp

lemma cnt_erase {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (C : ℕ → Set Ω) (ω : Ω) :
    cnt s C ω = cnt (s.erase i) C ω + (if ω ∈ C i then 1 else 0) := by
  unfold cnt
  rw [Finset.sum_erase_add _ _ hi]

lemma cnt_all {s : Finset ℕ} {C : ℕ → Set Ω} {ω : Ω} (h : ∀ j ∈ s, ω ∈ C j) :
    cnt s C ω = s.card := by
  unfold cnt
  rw [Finset.sum_congr rfl (fun j hj => if_pos (h j hj))]
  simp

lemma cnt_real (s : Finset ℕ) (C : ℕ → Set Ω) :
    (fun ω => (cnt s C ω : ℝ)) = fun ω => ∑ i ∈ s, (C i).indicator (fun _ => (1:ℝ)) ω := by
  funext ω
  unfold cnt
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : ω ∈ C i
  · simp [h]
  · simp [h]

lemma cnt_measurable (s : Finset ℕ) {C : ℕ → Set Ω} (hm : ∀ i ∈ s, MeasurableSet (C i)) :
    Measurable (fun ω => (cnt s C ω : ℝ)) := by
  rw [cnt_real]
  exact Finset.measurable_sum s (fun i hi => measurable_const.indicator (hm i hi))

/-- **Nested indicators**: for a totally ordered family, `ρ_w(Σ 1_{E_i}) = Σ w(P(E_i))`. -/
theorem rho_chain {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℝ → ℝ}
    (hm : MonotoneOn w (Icc 0 1)) (hw0 : w 0 = 0) (s : Finset ℕ) (C : ℕ → Set Ω)
    (hc : IsChainOn s C) :
    rho μ w (fun ω => (cnt s C ω : ℝ)) = ∑ i ∈ s, w (μ.real (C i)) := by
  rw [rho_nat hm hw0 (L := s.card) (fun ω => cnt_le s C ω)]
  -- induction on the cardinality
  have key : ∀ n (s : Finset ℕ), s.card = n → IsChainOn s C →
      ∑ k ∈ Finset.range n, w (μ.real {ω | k < cnt s C ω}) = ∑ i ∈ s, w (μ.real (C i)) := by
    intro n
    induction n with
    | zero =>
      intro s hs _
      rw [Finset.card_eq_zero] at hs
      subst hs; simp
    | succ n ih =>
      intro s hs hc
      have hne : s.Nonempty := by rw [← Finset.card_pos, hs]; omega
      obtain ⟨i0, hi0, hmin⟩ := chain_least hc hne
      have hcard : (s.erase i0).card = n := by rw [Finset.card_erase_of_mem hi0, hs]; omega
      have hall : ∀ ω ∈ C i0, cnt (s.erase i0) C ω = n := fun ω hω => by
        rw [cnt_all (fun j hj => hmin j (Finset.mem_of_mem_erase hj) hω), hcard]
      have e1 : ∀ k ∈ Finset.range n, μ.real {ω | k < cnt s C ω} =
          μ.real {ω | k < cnt (s.erase i0) C ω} := by
        intro k hk
        rw [Finset.mem_range] at hk
        congr 1; ext ω
        simp only [mem_ofPred_eq]
        rw [cnt_erase hi0 C ω]
        by_cases hω : ω ∈ C i0
        · rw [if_pos hω, hall ω hω]; omega
        · rw [if_neg hω]; omega
      have e2 : {ω | n < cnt s C ω} = C i0 := by
        ext ω
        simp only [mem_ofPred_eq]
        rw [cnt_erase hi0 C ω]
        by_cases hω : ω ∈ C i0
        · rw [if_pos hω, hall ω hω]; simp [hω]
        · rw [if_neg hω]
          have := cnt_le (s.erase i0) C ω
          rw [hcard] at this
          simp only [hω, iff_false]; omega
      rw [Finset.sum_range_succ, Finset.sum_congr rfl (fun k hk => by rw [e1 k hk]), e2,
        ih (s.erase i0) hcard (hc.mono (Finset.erase_subset i0 s)), Finset.sum_erase_add _ _ hi0]
  exact key s.card s rfl hc

/-! ## Splitting a member of a chain on an atomless space -/

theorem refine_chain {μ : Measure Ω} [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    {s : Finset ℕ} {C : ℕ → Set Ω} (hc : IsChainOn s C) (hm : ∀ i ∈ s, MeasurableSet (C i))
    {i0 : ℕ} (hi0 : i0 ∈ s) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ μ.real (C i0)) :
    ∃ G ⊆ C i0, MeasurableSet G ∧ μ.real G = t ∧ ∀ i ∈ s, G ⊆ C i ∨ C i ⊆ G := by
  set sA := s.filter (fun i => C i ⊆ C i0 ∧ μ.real (C i) ≤ t)
  set sB := s.filter (fun i => C i ⊆ C i0 ∧ t < μ.real (C i))
  -- the lower set
  obtain ⟨lo, hlo1, hlo2, hlo3, hlo4, hlo5⟩ : ∃ lo : Set Ω, MeasurableSet lo ∧ lo ⊆ C i0 ∧
      μ.real lo ≤ t ∧ (∀ i ∈ sA, C i ⊆ lo) ∧ (∀ i ∈ sB, lo ⊆ C i) := by
    by_cases hA : sA.Nonempty
    · obtain ⟨i1, hi1, hmax⟩ := chain_greatest (hc.mono (Finset.filter_subset _ s)) hA
      have hi1' := Finset.mem_filter.1 hi1
      refine ⟨C i1, hm i1 hi1'.1, hi1'.2.1, hi1'.2.2, hmax, fun i hi => ?_⟩
      have hi' := Finset.mem_filter.1 hi
      rcases hc i1 hi1'.1 i hi'.1 with h | h
      · exact h
      · have := measureReal_mono (μ := μ) h
        linarith [hi'.2.2, hi1'.2.2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      refine ⟨∅, MeasurableSet.empty, empty_subset _, by simp [ht0], fun i hi => by simp [hA] at hi,
        fun i _ => empty_subset _⟩
  -- the upper set
  obtain ⟨hi, hhi1, hhi2, hhi3, hhi4, hhi5⟩ : ∃ hi : Set Ω, MeasurableSet hi ∧ hi ⊆ C i0 ∧
      t ≤ μ.real hi ∧ (∀ i ∈ sB, hi ⊆ C i) ∧ lo ⊆ hi := by
    by_cases hB : sB.Nonempty
    · obtain ⟨i1, hi1, hmin⟩ := chain_least (hc.mono (Finset.filter_subset _ s)) hB
      have hi1' := Finset.mem_filter.1 hi1
      exact ⟨C i1, hm i1 hi1'.1, hi1'.2.1, hi1'.2.2.le, hmin, hlo5 i1 hi1⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      exact ⟨C i0, hm i0 hi0, subset_rfl, ht1, fun i hi => by simp [hB] at hi, hlo2⟩
  -- the middle piece
  have hdiff : μ.real (hi \ lo) = μ.real hi - μ.real lo := measureReal_sdiff hhi5 hlo1
  obtain ⟨D, hDsub, hDm, hDr⟩ := EqAtomless.divide μ ha (hhi1.diff hlo1)
    (r := t - μ.real lo) (by linarith) (by rw [hdiff]; linarith)
  have hdisj : Disjoint lo D := by
    rw [Set.disjoint_left]; intro ω h1 h2; exact (hDsub h2).2 h1
  refine ⟨lo ∪ D, union_subset hlo2 (fun ω h => hhi2 (hDsub h).1), hlo1.union hDm, ?_, ?_⟩
  · rw [measureReal_union hdisj hDm, hDr]; ring
  · intro i his
    rcases hc i his i0 hi0 with hsub | hsub
    · by_cases hle : μ.real (C i) ≤ t
      · exact Or.inr ((hlo4 i (Finset.mem_filter.2 ⟨his, hsub, hle⟩)).trans subset_union_left)
      · push Not at hle
        refine Or.inl (union_subset ((hhi5.trans (hhi4 i (Finset.mem_filter.2 ⟨his, hsub, hle⟩))))
          (fun ω h => hhi4 i (Finset.mem_filter.2 ⟨his, hsub, hle⟩) (hDsub h).1))
    · exact Or.inl ((union_subset hlo2 (fun ω h => hhi2 (hDsub h).1)).trans hsub)

/-! ## Lemma eqP:layer:real -/

section realise
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- the invariant of the downward construction, for the indices `n ≤ m ≤ K` -/
def RInv (μ : Measure Ω) (K M : ℕ) (Lv : ℕ → Set Ω) (u : ℕ → ℝ) (n : ℕ) (E : ℕ → Set Ω) : Prop :=
  (∀ m, n ≤ m → m ≤ K → MeasurableSet (E m) ∧ E m ⊆ Lv m ∧ μ.real (E m) = u m) ∧
  (∀ m m', n ≤ m → m ≤ K → n ≤ m' → m' ≤ K → E m ⊆ E m' ∨ E m' ⊆ E m) ∧
  (∀ m m', n ≤ m → m < m' → m' ≤ K → E m ∩ Lv m' ⊆ E m') ∧
  (∀ m m', n ≤ m → m ≤ m' → m' ≤ M → E m ⊆ E m') ∧
  (∀ m m', n ≤ m → M ≤ m → m ≤ m' → m' ≤ K → E m' ⊆ E m)

theorem realise (ha : EqAtomless.Atomless μ) {K : ℕ} {Lv : ℕ → Set Ω}
    (hLm : ∀ m, MeasurableSet (Lv m)) (hLa : ∀ m, Lv (m + 1) ⊆ Lv m) (hLK : Lv K = ∅)
    {u l : ℕ → ℝ} (hu0 : ∀ m, 0 ≤ u m) (hl0 : ∀ m, 0 ≤ l m)
    (hsum : ∀ m, u m + l m = μ.real (Lv m)) (hla : ∀ m < K, l (m + 1) ≤ l m)
    {M : ℕ} (hMK : M ≤ K) (hinc : ∀ m < M, u m ≤ u (m + 1))
    (hdec : ∀ m, M ≤ m → m < K → u (m + 1) ≤ u m) :
    ∃ E : ℕ → Set Ω, (∀ m ≤ K, MeasurableSet (E m) ∧ E m ⊆ Lv m ∧ μ.real (E m) = u m) ∧
      (∀ m ≤ K, ∀ m' ≤ K, E m ⊆ E m' ∨ E m' ⊆ E m) ∧
      (∀ m m', m < m' → m' ≤ K → E m ∩ Lv m' ⊆ E m') := by
  have hanti : Antitone Lv := antitone_nat_of_succ_le hLa
  have huK : u K = 0 := by
    have := hsum K; rw [hLK, measureReal_empty] at this; linarith [hu0 K, hl0 K]
  -- base
  have base : RInv μ K M Lv u K (fun _ => ∅) := by
    refine ⟨fun m hm hmK => ?_, fun _ _ _ _ _ _ => Or.inl (empty_subset _),
      fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => empty_subset _, fun _ _ _ _ _ _ => empty_subset _⟩
    have : m = K := le_antisymm hmK hm
    subst this
    exact ⟨MeasurableSet.empty, empty_subset _, by simp [huK]⟩
  -- one step down
  have step : ∀ n < K, ∀ E, RInv μ K M Lv u (n + 1) E → ∃ E', RInv μ K M Lv u n E' := by
    intro n hnK E hE
    obtain ⟨I1, I2, I3, I4, I5⟩ := hE
    obtain ⟨hEm, hEsub, hEr⟩ := I1 (n + 1) le_rfl hnK
    by_cases hnM : M ≤ n
    · -- upper part: E_n = E_{n+1} ∪ D, D ⊆ L_n \ L_{n+1}
      have hd : μ.real (Lv n \ Lv (n + 1)) = μ.real (Lv n) - μ.real (Lv (n + 1)) :=
        measureReal_sdiff (hLa n) (hLm (n + 1))
      obtain ⟨D, hDsub, hDm, hDr⟩ := EqAtomless.divide μ ha ((hLm n).diff (hLm (n + 1)))
        (r := u n - u (n + 1)) (by linarith [hdec n hnM hnK])
        (by rw [hd, ← hsum n, ← hsum (n + 1)]; linarith [hla n hnK])
      set S := E (n + 1) ∪ D
      have hSsub : S ⊆ Lv n := union_subset (hEsub.trans (hLa n)) (fun ω h => (hDsub h).1)
      have hdisj : Disjoint (E (n + 1)) D := by
        rw [Set.disjoint_left]; intro ω h1 h2; exact (hDsub h2).2 (hEsub h1)
      have hSr : μ.real S = u n := by
        rw [measureReal_union hdisj hDm, hDr, hEr]; ring
      -- every later E_{m'} lies in E_{n+1} ⊆ S
      have hlater : ∀ m', n + 1 ≤ m' → m' ≤ K → E m' ⊆ S := fun m' h1 h2 =>
        (I5 (n + 1) m' le_rfl (by omega) h1 h2).trans subset_union_left
      refine ⟨fun m => if m = n then S else E m, ?_, ?_, ?_, ?_, ?_⟩
      · intro m hm hmK
        by_cases e : m = n
        · subst e; simp only [if_pos rfl]; exact ⟨hEm.union hDm, hSsub, hSr⟩
        · simp only [if_neg e]; exact I1 m (by omega) hmK
      · intro m m' hm hmK hm' hm'K
        by_cases e : m = n <;> by_cases e' : m' = n <;> simp only [e, e', if_true, if_false]
        · exact Or.inl subset_rfl
        · exact Or.inr (hlater m' (by omega) hm'K)
        · exact Or.inl (hlater m (by omega) hmK)
        · exact I2 m m' (by omega) hmK (by omega) hm'K
      · intro m m' hm hmm' hm'K
        have e' : m' ≠ n := by omega
        simp only [if_neg e']
        by_cases e : m = n
        · subst e; simp only [if_pos rfl]
          intro ω ⟨hωS, hωL⟩
          rcases hωS with hω | hω
          · rcases (show m' = m + 1 ∨ m + 1 < m' by omega) with h | h
            · rw [h]; exact hω
            · exact I3 (m + 1) m' le_rfl h hm'K ⟨hω, hωL⟩
          · exact absurd (hanti (show m + 1 ≤ m' by omega) hωL) (hDsub hω).2
        · simp only [if_neg e]; exact I3 m m' (by omega) hmm' hm'K
      · intro m m' hm hmm' hm'M
        by_cases e : m = n
        · have : m' = n := by omega
          subst e; subst this; simp
        · have e' : m' ≠ n := by omega
          simp only [if_neg e, if_neg e']; exact I4 m m' (by omega) hmm' hm'M
      · intro m m' hm hMm hmm' hm'K
        by_cases e : m = n
        · subst e
          by_cases e' : m' = m
          · subst e'; simp
          · simp only [if_neg e', if_pos rfl]; exact hlater m' (by omega) hm'K
        · have e' : m' ≠ n := by omega
          simp only [if_neg e, if_neg e']; exact I5 m m' (by omega) hMm hmm' hm'K
    · -- lower part: E_n ⊆ E_{n+1}, comparable with the chain
      push Not at hnM
      have hchain : IsChainOn (Finset.Icc (n + 1) K) E := fun i hi j hj => by
        rw [Finset.mem_Icc] at hi hj; exact I2 i j hi.1 hi.2 hj.1 hj.2
      obtain ⟨G, hGsub, hGm, hGr, hGc⟩ := refine_chain ha hchain
        (fun i hi => (I1 i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).1)
        (Finset.mem_Icc.2 ⟨le_rfl, hnK⟩) (hu0 n) (by rw [hEr]; exact hinc n hnM)
      have hGE : ∀ m', n + 1 ≤ m' → m' ≤ M → G ⊆ E m' := fun m' h1 h2 =>
        hGsub.trans (I4 (n + 1) m' le_rfl h1 h2)
      refine ⟨fun m => if m = n then G else E m, ?_, ?_, ?_, ?_, ?_⟩
      · intro m hm hmK
        by_cases e : m = n
        · subst e; simp only [if_pos rfl]
          exact ⟨hGm, hGsub.trans (hEsub.trans (hLa m)), hGr⟩
        · simp only [if_neg e]; exact I1 m (by omega) hmK
      · intro m m' hm hmK hm' hm'K
        by_cases e : m = n <;> by_cases e' : m' = n <;> simp only [e, e', if_true, if_false]
        · exact Or.inl subset_rfl
        · exact hGc m' (Finset.mem_Icc.2 ⟨by omega, hm'K⟩)
        · exact (hGc m (Finset.mem_Icc.2 ⟨by omega, hmK⟩)).symm
        · exact I2 m m' (by omega) hmK (by omega) hm'K
      · intro m m' hm hmm' hm'K
        have e' : m' ≠ n := by omega
        simp only [if_neg e']
        by_cases e : m = n
        · subst e; simp only [if_pos rfl]
          by_cases hm'M : m' ≤ M
          · exact inter_subset_left.trans (hGE m' (by omega) hm'M)
          · push Not at hm'M
            intro ω ⟨hωG, hωL⟩
            exact I3 M m' (by omega) hm'M hm'K ⟨hGE M (by omega) le_rfl hωG, hωL⟩
        · simp only [if_neg e]; exact I3 m m' (by omega) hmm' hm'K
      · intro m m' hm hmm' hm'M
        by_cases e : m = n
        · subst e
          by_cases e' : m' = m
          · subst e'; simp
          · simp only [if_neg e', if_pos rfl]; exact hGE m' (by omega) hm'M
        · have e' : m' ≠ n := by omega
          simp only [if_neg e, if_neg e']; exact I4 m m' (by omega) hmm' hm'M
      · intro m m' hm hMm hmm' hm'K
        have e : m ≠ n := by omega
        have e' : m' ≠ n := by omega
        simp only [if_neg e, if_neg e']; exact I5 m m' (by omega) hMm hmm' hm'K
  -- iterate
  have iter : ∀ j ≤ K, ∃ E, RInv μ K M Lv u (K - j) E := by
    intro j
    induction j with
    | zero => intro _; exact ⟨_, by simpa using base⟩
    | succ j ih =>
      intro hj
      obtain ⟨E, hE⟩ := ih (by omega)
      have e : K - j = (K - (j + 1)) + 1 := by omega
      rw [e] at hE
      exact step (K - (j + 1)) (by omega) E hE
  obtain ⟨E, I1, I2, I3, -, -⟩ := iter K le_rfl
  rw [Nat.sub_self] at I1 I2 I3
  exact ⟨E, fun m hm => I1 m (Nat.zero_le m) hm,
    fun m hm m' hm' => I2 m m' (Nat.zero_le m) hm (Nat.zero_le m') hm',
    fun m m' h1 h2 => I3 m m' (Nat.zero_le m) h1 h2⟩

lemma sum_lt_eq_min (z : ℕ) : ∀ K : ℕ, ∑ m ∈ Finset.range K, (if m < z then 1 else 0) = min z K := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

/-- **The allocation of an integer `Z ≤ K` built from the splits `(u_m, ℓ_m)` of `P(Z > m)`.** -/
theorem alloc_of_splits (ha : EqAtomless.Atomless μ) {K : ℕ} {Z : Ω → ℕ} (hZm : Measurable Z)
    (hZK : ∀ ω, Z ω ≤ K) {w : ℝ → ℝ} (hm : MonotoneOn w (Icc 0 1)) (hw0 : w 0 = 0)
    {u l : ℕ → ℝ} (hu0 : ∀ m, 0 ≤ u m) (hl0 : ∀ m, 0 ≤ l m)
    (hsum : ∀ m, u m + l m = μ.real {ω | m < Z ω}) (hla : ∀ m < K, l (m + 1) ≤ l m)
    {M : ℕ} (hMK : M ≤ K) (hinc : ∀ m < M, u m ≤ u (m + 1))
    (hdec : ∀ m, M ≤ m → m < K → u (m + 1) ≤ u m) :
    ∃ A1 A2 : Ω → ℝ, Measurable A1 ∧ Measurable A2 ∧ (∀ ω, 0 ≤ A1 ω) ∧ (∀ ω, 0 ≤ A2 ω) ∧
      (∀ ω, A1 ω + A2 ω = Z ω) ∧ (∀ ω, A1 ω ≤ K) ∧ (∀ ω, A2 ω ≤ K) ∧
      rho μ w A1 + rho μ w A2 = ∑ m ∈ Finset.range K, (w (u m) + w (l m)) := by
  set Lv : ℕ → Set Ω := fun m => {ω | m < Z ω}
  have hLm : ∀ m, MeasurableSet (Lv m) := fun m => hZm (measurableSet_Ioi (a := m))
  have hLa : ∀ m, Lv (m + 1) ⊆ Lv m := fun m ω (h : m + 1 < Z ω) => (show m < Z ω by omega)
  have hLK : Lv K = ∅ := by
    ext ω; simp only [Lv, mem_ofPred_eq, mem_empty_iff_false, iff_false]; have := hZK ω; omega
  obtain ⟨E, hE1, hE2, hE3⟩ := realise ha hLm hLa hLK hu0 hl0 hsum hla hMK hinc hdec
  set F : ℕ → Set Ω := fun m => Lv m \ E m
  have hEc : IsChainOn (Finset.range K) E := fun i hi j hj =>
    hE2 i (by simp at hi; omega) j (by simp at hj; omega)
  have hFsub : ∀ m m', m ≤ m' → m' ≤ K → F m' ⊆ F m := by
    intro m m' hmm' hm'K ω ⟨hωL, hωE⟩
    rcases hmm'.eq_or_lt with e | hlt
    · subst e; exact ⟨hωL, hωE⟩
    · refine ⟨(antitone_nat_of_succ_le hLa) hmm' hωL, fun hωE' => hωE (hE3 m m' hlt hm'K ⟨hωE', hωL⟩)⟩
  have hFc : IsChainOn (Finset.range K) F := by
    intro i hi j hj
    rcases le_total i j with h | h
    · exact Or.inr (hFsub i j h (by simp at hj; omega))
    · exact Or.inl (hFsub j i h (by simp at hi; omega))
  have hEm : ∀ m ∈ Finset.range K, MeasurableSet (E m) := fun m hm =>
    (hE1 m (by simp at hm; omega)).1
  have hFm : ∀ m ∈ Finset.range K, MeasurableSet (F m) := fun m hm =>
    (hLm m).diff (hEm m hm)
  refine ⟨fun ω => (cnt (Finset.range K) E ω : ℝ), fun ω => (cnt (Finset.range K) F ω : ℝ),
    cnt_measurable _ hEm, cnt_measurable _ hFm, fun ω => Nat.cast_nonneg _,
    fun ω => Nat.cast_nonneg _, fun ω => ?_, fun ω => ?_, fun ω => ?_, ?_⟩
  · have : cnt (Finset.range K) E ω + cnt (Finset.range K) F ω = Z ω := by
      unfold cnt
      rw [← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl (fun m hm => ?_))
        ((sum_lt_eq_min (Z ω) K).trans (min_eq_left (hZK ω)))
      have hsub : E m ⊆ Lv m := (hE1 m (by simp at hm; omega)).2.1
      by_cases h1 : ω ∈ E m
      · have h2 : m < Z ω := hsub h1
        have h3 : ω ∉ F m := fun h => h.2 h1
        simp [h1, h2, h3]
      · by_cases h2 : m < Z ω
        · have : ω ∈ F m := ⟨h2, h1⟩
          simp [h1, this, h2]
        · have : ω ∉ F m := fun h => h2 h.1
          simp [h1, this, h2]
    show ((cnt (Finset.range K) E ω : ℕ) : ℝ) + (cnt (Finset.range K) F ω : ℝ) = (Z ω : ℝ)
    exact_mod_cast this
  · show ((cnt (Finset.range K) E ω : ℕ) : ℝ) ≤ K
    exact_mod_cast (cnt_le (Finset.range K) E ω).trans (Finset.card_range K).le
  · show ((cnt (Finset.range K) F ω : ℕ) : ℝ) ≤ K
    exact_mod_cast (cnt_le (Finset.range K) F ω).trans (Finset.card_range K).le
  · rw [rho_chain hm hw0 _ E hEc, rho_chain hm hw0 _ F hFc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    obtain ⟨hEm', hsub, hr⟩ := hE1 m (by simp at hm; omega)
    have hF : μ.real (F m) = l m := by
      rw [measureReal_sdiff hsub hEm', hr]
      have := hsum m; simp only [Lv] at this ⊢; linarith
    rw [hr, hF]

end realise

end LayerOpus
