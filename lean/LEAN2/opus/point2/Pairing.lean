/-
dep:point:thm (opus/point2), module 4: pairing of finitely many atoms
(the "atomic pairing" of Lemma depP:point:lemD, finite case, done as an induction:
pair a positive atom with a negative atom, split the larger one by the cumulative map,
solve the two-valued piece by the rotation, glue with the solution for the rest).

`Fam L f l u`: a finite family of (Borel set, value) pairs with pairwise disjoint sets of positive
measure inside `[0,1)`, `f = value` on each set, values in `[l,u]`, and `∑ Leb(set)·value = 0`.
`sol_fam`: such a family has a solution on the union of its sets with `G ∈ [l,u]`.
-/
import PointSol
import CumMap
import Rotation

open MeasureTheory Set Filter
open scoped BigOperators

namespace DepPoint

/-- A finite family of (Borel set, value) pairs describing an atomic step function. -/
structure Fam (L : Finset (Set ℝ × ℝ)) (f : ℝ → ℝ) (l u : ℝ) : Prop where
  meas : ∀ q ∈ L, MeasurableSet q.1
  sub : ∀ q ∈ L, q.1 ⊆ Ico 0 1
  pos : ∀ q ∈ L, 0 < (volume q.1).toReal
  disj : (L : Set (Set ℝ × ℝ)).PairwiseDisjoint Prod.fst
  val : ∀ q ∈ L, ∀ x ∈ q.1, f x = q.2
  bnd : ∀ q ∈ L, q.2 ∈ Icc l u
  sum : ∑ q ∈ L, (volume q.1).toReal * q.2 = 0

variable {f : ℝ → ℝ} {l u : ℝ}

theorem Fam.measurableSet_biUnion {L : Finset (Set ℝ × ℝ)} (hF : Fam L f l u) :
    MeasurableSet (⋃ q ∈ L, q.1) :=
  Finset.measurableSet_biUnion L hF.meas

/-- The base case: all values zero. -/
theorem Fam.sol_of_zero {L : Finset (Set ℝ × ℝ)} (hF : Fam L f l u) (hl : l ≤ 0) (hu : 0 ≤ u)
    (h0 : ∀ q ∈ L, q.2 = 0) : Sol (volume.restrict (⋃ q ∈ L, q.1)) f l u := by
  apply sol_zero _ hl hu
  rw [ae_restrict_iff' hF.measurableSet_biUnion]
  refine Eventually.of_forall fun x hx => ?_
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨q, hq, hxq⟩ := hx
  rw [hF.val q hq x hxq, h0 q hq]

/-- If some value is nonzero, there is a positive and a negative atom. -/
theorem Fam.exists_pos_neg {L : Finset (Set ℝ × ℝ)} (hF : Fam L f l u)
    {q₀ : Set ℝ × ℝ} (hq₀ : q₀ ∈ L) (hne : q₀.2 ≠ 0) :
    (∃ P ∈ L, 0 < P.2) ∧ (∃ N ∈ L, N.2 < 0) := by
  constructor
  · by_contra h
    push_neg at h
    have hterms : ∀ q ∈ L, (volume q.1).toReal * q.2 ≤ 0 := fun q hq => by
      have := mul_le_mul_of_nonneg_left (h q hq) (ENNReal.toReal_nonneg : 0 ≤ (volume q.1).toReal)
      simpa using this
    have := (Finset.sum_eq_zero_iff_of_nonpos hterms).1 hF.sum q₀ hq₀
    exact hne ((mul_eq_zero.1 this).resolve_left (hF.pos q₀ hq₀).ne')
  · by_contra h
    push_neg at h
    have hterms : ∀ q ∈ L, 0 ≤ (volume q.1).toReal * q.2 := fun q hq =>
      mul_nonneg ENNReal.toReal_nonneg (h q hq)
    have := (Finset.sum_eq_zero_iff_of_nonneg hterms).1 hF.sum q₀ hq₀
    exact hne ((mul_eq_zero.1 this).resolve_left (hF.pos q₀ hq₀).ne')

/-- Volume of the two parts of a split. -/
theorem volume_split_parts {B : Set ℝ} (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) {t : ℝ}
    (ht0 : 0 ≤ t) (htb : t ≤ (volume B).toReal) :
    (volume (B ∩ cum B ⁻¹' Iio t)).toReal = t ∧
      (volume (B \ (B ∩ cum B ⁻¹' Iio t))).toReal = (volume B).toReal - t := by
  have h1 := volume_split hBm hB ht0 htb
  have hm : MeasurableSet (B ∩ cum B ⁻¹' Iio t) :=
    hBm.inter ((cum_measurable hBm hB) measurableSet_Iio)
  refine ⟨by rw [h1, ENNReal.toReal_ofReal ht0], ?_⟩
  have hfin : volume (B ∩ cum B ⁻¹' Iio t) ≠ ⊤ := by
    rw [h1]; exact ENNReal.ofReal_ne_top
  have hle : ENNReal.ofReal t ≤ volume B := by
    rw [← ENNReal.ofReal_toReal (volB_ne_top hB)]
    exact ENNReal.ofReal_le_ofReal htb
  rw [measure_diff inter_subset_left hm.nullMeasurableSet hfin, h1,
    ENNReal.toReal_sub_of_le hle (volB_ne_top hB), ENNReal.toReal_ofReal ht0]

/-- The pairing step and the induction. -/
theorem sol_fam (hl : l ≤ 0) (hu : 0 ≤ u) :
    ∀ (n : ℕ) (L : Finset (Set ℝ × ℝ)), L.card = n → Fam L f l u →
      Sol (volume.restrict (⋃ q ∈ L, q.1)) f l u := by
  classical
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih L hcard hF
  by_cases h0 : ∀ q ∈ L, q.2 = 0
  · exact hF.sol_of_zero hl hu h0
  push_neg at h0
  obtain ⟨q₀, hq₀, hq₀ne⟩ := h0
  obtain ⟨⟨P, hP, hPpos⟩, ⟨N, hN, hNneg⟩⟩ := hF.exists_pos_neg hq₀ hq₀ne
  obtain ⟨B, α⟩ := P
  obtain ⟨C, β⟩ := N
  have hPpos : 0 < α := hPpos
  have hNneg : β < 0 := hNneg
  have hPN : (B, α) ≠ (C, β) := by
    intro h; rw [Prod.mk.injEq] at h; linarith [h.2]
  have hBm : MeasurableSet B := hF.meas _ hP
  have hCm : MeasurableSet C := hF.meas _ hN
  have hB : B ⊆ Ico 0 1 := hF.sub _ hP
  have hC : C ⊆ Ico 0 1 := hF.sub _ hN
  have hBC : Disjoint B C := hF.disj hP hN hPN
  set p := (volume B).toReal with hpdef
  set c := (volume C).toReal with hcdef
  have hp : 0 < p := hF.pos _ hP
  have hc : 0 < c := hF.pos _ hN
  -- the amounts to pair
  set tB := min p (-β * c / α) with htBdef
  set tC := min c (α * p / (-β)) with htCdef
  have hβ : 0 < -β := by linarith
  have hβne : β ≠ 0 := by linarith
  have hαne : α ≠ 0 := hPpos.ne'
  have htB0 : 0 < tB := lt_min hp (div_pos (mul_pos hβ hc) hPpos)
  have htC0 : 0 < tC := lt_min hc (div_pos (mul_pos hPpos hp) hβ)
  have htBp : tB ≤ p := min_le_left _ _
  have htCc : tC ≤ c := min_le_left _ _
  have hcase : (tB = p ∧ tC = α * p / (-β)) ∨ (tB = -β * c / α ∧ tC = c) := by
    rcases le_or_lt' p (-β * c / α) with h | h
    · have h' : α * p / (-β) ≤ c := by
        rw [div_le_iff₀ hβ]
        rw [le_div_iff₀ hPpos] at h
        linarith [mul_comm p α, mul_comm c (-β)]
      exact Or.inl ⟨min_eq_left h, min_eq_right h'⟩
    · have h' : c ≤ α * p / (-β) := by
        rw [le_div_iff₀ hβ]
        rw [div_lt_iff₀ hPpos] at h
        linarith [mul_comm p α, mul_comm c (-β)]
      exact Or.inr ⟨min_eq_right h.le, min_eq_left h'⟩
  have hbal : α * tB + β * tC = 0 := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      field_simp
      ring
    · rw [h1, h2]
      field_simp
      ring
  have hone : tB = p ∨ tC = c := by
    rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  -- the split pieces
  set B₁ := B ∩ cum B ⁻¹' Iio tB with hB₁def
  set B₂ := B \ B₁ with hB₂def
  set C₁ := C ∩ cum C ⁻¹' Iio tC with hC₁def
  set C₂ := C \ C₁ with hC₂def
  have hB₁m : MeasurableSet B₁ := hBm.inter ((cum_measurable hBm hB) measurableSet_Iio)
  have hC₁m : MeasurableSet C₁ := hCm.inter ((cum_measurable hCm hC) measurableSet_Iio)
  have hB₂m : MeasurableSet B₂ := hBm.diff hB₁m
  have hC₂m : MeasurableSet C₂ := hCm.diff hC₁m
  obtain ⟨hvB₁, hvB₂⟩ := volume_split_parts hBm hB htB0.le htBp
  obtain ⟨hvC₁, hvC₂⟩ := volume_split_parts hCm hC htC0.le htCc
  have hvB₁ : (volume B₁).toReal = tB := hvB₁
  have hvB₂ : (volume B₂).toReal = p - tB := hvB₂
  have hvC₁ : (volume C₁).toReal = tC := hvC₁
  have hvC₂ : (volume C₂).toReal = c - tC := hvC₂
  have hB₁B : B₁ ⊆ B := inter_subset_left
  have hB₂B : B₂ ⊆ B := diff_subset
  have hC₁C : C₁ ⊆ C := inter_subset_left
  have hC₂C : C₂ ⊆ C := diff_subset
  -- the two-valued piece
  have hαβ : β ≤ α := by linarith
  have hpiece : Sol (volume.restrict (B₁ ∪ C₁)) f l u := by
    refine (sol_two_valued hB₁m hC₁m (hB₁B.trans hB) (hC₁C.trans hC)
      (hBC.mono hB₁B hC₁C) (by rw [hvB₁]; exact htB0) (by rw [hvC₁]; exact htC0) hαβ
      (by rw [hvB₁, hvC₁]; exact hbal) (fun x hx => hF.val (B, α) hP x (hB₁B hx))
      (fun x hx => hF.val (C, β) hN x (hC₁C hx))).mono (hF.bnd (C, β) hN).1 (hF.bnd (B, α) hP).2
  -- the remaining family
  set R := (L.erase (B, α)).erase (C, β) with hRdef
  set S := insert (B₂, α) (insert (C₂, β) R) with hSdef
  set L' := S.filter (fun q => 0 < (volume q.1).toReal) with hL'def
  have hNR : (C, β) ∈ L.erase (B, α) := Finset.mem_erase.2 ⟨hPN.symm, hN⟩
  have hR_sub : ∀ q ∈ R, q ∈ L := fun q hq =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
  have hR_neP : ∀ q ∈ R, q ≠ (B, α) := fun q hq =>
    (Finset.mem_erase.1 (Finset.mem_of_mem_erase hq)).1
  have hR_neN : ∀ q ∈ R, q ≠ (C, β) := fun q hq => (Finset.mem_erase.1 hq).1
  have hR_disjB : ∀ q ∈ R, Disjoint B q.1 := fun q hq =>
    hF.disj hP (hR_sub q hq) (hR_neP q hq).symm
  have hR_disjC : ∀ q ∈ R, Disjoint C q.1 := fun q hq =>
    hF.disj hN (hR_sub q hq) (hR_neN q hq).symm
  -- a subset of `B` (resp. `C`) of smaller measure is not a member of `L`
  have hnotmem : ∀ (D : Set ℝ) (y : ℝ) (Bo : Set ℝ) (hBo : Bo ∈ (L : Set (Set ℝ × ℝ)).image
      Prod.fst), D ⊆ Bo → (volume D).toReal < (volume Bo).toReal → (D, y) ∉ L := by
    intro D y Bo hBo hDBo hlt hmem
    obtain ⟨qo, hqo, hqoeq⟩ := hBo
    have hne : (D, y) ≠ qo := by
      intro h
      have hDB : D = Bo := by rw [← hqoeq, ← h]
      rw [hDB] at hlt
      exact lt_irrefl _ hlt
    have hdisj : Disjoint D qo.1 := hF.disj hmem hqo hne
    rw [hqoeq] at hdisj
    have hdd : Disjoint D D := hdisj.mono_right hDBo
    have hDe : D = ∅ :=
      Set.subset_empty_iff.1 (fun x hx => (Set.disjoint_left.1 hdd hx hx).elim)
    have hDpos : 0 < (volume D).toReal := hF.pos _ hmem
    rw [hDe] at hDpos
    simp at hDpos
  have hBo : B ∈ (L : Set (Set ℝ × ℝ)).image Prod.fst := ⟨(B, α), hP, rfl⟩
  have hCo : C ∈ (L : Set (Set ℝ × ℝ)).image Prod.fst := ⟨(C, β), hN, rfl⟩
  have hB₂notL : (B₂, α) ∉ L := hnotmem B₂ α B hBo hB₂B (by rw [hvB₂]; linarith [hpdef])
  have hC₂notL : (C₂, β) ∉ L := hnotmem C₂ β C hCo hC₂C (by rw [hvC₂]; linarith [hcdef])
  have hB₂C₂ : (B₂, α) ≠ (C₂, β) := by
    intro h; rw [Prod.mk.injEq] at h; linarith [h.2]
  have hB₂notR : (B₂, α) ∉ R := fun h => hB₂notL (hR_sub _ h)
  have hC₂notR : (C₂, β) ∉ R := fun h => hC₂notL (hR_sub _ h)
  have hB₂notS' : (B₂, α) ∉ insert (C₂, β) R := by
    rw [Finset.mem_insert, not_or]; exact ⟨hB₂C₂, hB₂notR⟩
  -- members of S
  have hS_mem : ∀ q ∈ S, q = (B₂, α) ∨ q = (C₂, β) ∨ q ∈ R := by
    intro q hq
    rw [hSdef, Finset.mem_insert, Finset.mem_insert] at hq
    exact hq
  have hL'_sub : ∀ q ∈ L', q ∈ S := fun q hq => (Finset.mem_filter.1 hq).1
  -- Fam L'
  have hF' : Fam L' f l u := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases hS_mem q (hL'_sub q hq) with rfl | rfl | hq
      · exact hB₂m
      · exact hC₂m
      · exact hF.meas q (hR_sub q hq)
    · intro q hq
      rcases hS_mem q (hL'_sub q hq) with rfl | rfl | hq
      · exact hB₂B.trans hB
      · exact hC₂C.trans hC
      · exact hF.sub q (hR_sub q hq)
    · intro q hq
      exact (Finset.mem_filter.1 hq).2
    · intro q hq q' hq' hne
      have hq1 := hS_mem q (hL'_sub q hq)
      have hq2 := hS_mem q' (hL'_sub q' hq')
      rcases hq1 with rfl | rfl | hq1 <;> rcases hq2 with rfl | rfl | hq2
      · exact absurd rfl hne
      · exact hBC.mono hB₂B hC₂C
      · exact (hR_disjB q' hq2).mono_left hB₂B
      · exact (hBC.mono hB₂B hC₂C).symm
      · exact absurd rfl hne
      · exact (hR_disjC q' hq2).mono_left hC₂C
      · exact ((hR_disjB q hq1).mono_left hB₂B).symm
      · exact ((hR_disjC q hq1).mono_left hC₂C).symm
      · exact hF.disj (hR_sub q hq1) (hR_sub q' hq2) hne
    · intro q hq x hx
      rcases hS_mem q (hL'_sub q hq) with rfl | rfl | hq
      · exact hF.val (B, α) hP x (hB₂B hx)
      · exact hF.val (C, β) hN x (hC₂C hx)
      · exact hF.val q (hR_sub q hq) x hx
    · intro q hq
      rcases hS_mem q (hL'_sub q hq) with rfl | rfl | hq
      · exact hF.bnd (B, α) hP
      · exact hF.bnd (C, β) hN
      · exact hF.bnd q (hR_sub q hq)
    · -- the sum
      have hsumS : ∑ q ∈ L', (volume q.1).toReal * q.2 = ∑ q ∈ S, (volume q.1).toReal * q.2 := by
        apply Finset.sum_filter_of_ne
        intro q _ hq
        rcases (ENNReal.toReal_nonneg : 0 ≤ (volume q.1).toReal).lt_or_eq with h | h
        · exact h
        · exfalso; apply hq; rw [← h, zero_mul]
      have hsumL : ∑ q ∈ L, (volume q.1).toReal * q.2 =
          p * α + (c * β + ∑ q ∈ R, (volume q.1).toReal * q.2) := by
        rw [← Finset.add_sum_erase L _ hP, ← Finset.add_sum_erase _ _ hNR]
      rw [hsumS, hSdef, Finset.sum_insert hB₂notS', Finset.sum_insert hC₂notR]
      show (volume B₂).toReal * α + ((volume C₂).toReal * β +
        ∑ q ∈ R, (volume q.1).toReal * q.2) = 0
      rw [hvB₂, hvC₂]
      have := hF.sum
      rw [hsumL] at this
      linear_combination this - hbal
  -- card L' < n
  have hcardR : R.card = n - 2 := by
    have h1 := Finset.card_erase_of_mem hNR
    have h2 := Finset.card_erase_of_mem hP
    rw [hRdef]
    omega
  have hcardS : S.card ≤ n := by
    rw [hSdef, Finset.card_insert_of_notMem hB₂notS', Finset.card_insert_of_notMem hC₂notR,
      hcardR]
    have : 2 ≤ n := by
      rw [← hcard]
      exact Finset.one_lt_card.2 ⟨(B, α), hP, (C, β), hN, hPN⟩
    omega
  have hcardL' : L'.card < n := by
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) hcardS
    rw [hL'def, Finset.filter_ssubset]
    rcases hone with h | h
    · refine ⟨(B₂, α), Finset.mem_insert_self _ _, ?_⟩
      show ¬ 0 < (volume B₂).toReal
      rw [hvB₂, h, sub_self]
      exact lt_irrefl 0
    · refine ⟨(C₂, β), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
      show ¬ 0 < (volume C₂).toReal
      rw [hvC₂, h, sub_self]
      exact lt_irrefl 0
  have hrest := ih L'.card hcardL' L' rfl hF'
  -- disjointness of the piece from the rest
  have hdisj : Disjoint (B₁ ∪ C₁) (⋃ q ∈ L', q.1) := by
    rw [Set.disjoint_iUnion₂_right]
    intro q hq
    rcases hS_mem q (hL'_sub q hq) with rfl | rfl | hq
    · show Disjoint (B₁ ∪ C₁) B₂
      rw [Set.disjoint_union_left]
      exact ⟨Set.disjoint_sdiff_right, (hBC.mono hB₂B hC₁C).symm⟩
    · show Disjoint (B₁ ∪ C₁) C₂
      rw [Set.disjoint_union_left]
      exact ⟨hBC.mono hB₁B hC₂C, Set.disjoint_sdiff_right⟩
    · rw [Set.disjoint_union_left]
      exact ⟨(hR_disjB q hq).mono_left hB₁B, (hR_disjC q hq).mono_left hC₁C⟩
  have hglue := hpiece.glue (hB₁m.union hC₁m) hF'.measurableSet_biUnion hdisj hrest
  -- the union of L is a.e. the piece plus the union of L'
  refine hglue.restrict_congr ?_
  have hunionL : (⋃ q ∈ L, q.1) = (B ∪ C) ∪ ⋃ q ∈ R, q.1 := by
    ext x
    simp only [mem_iUnion, exists_prop, mem_union]
    constructor
    · rintro ⟨q, hq, hx⟩
      by_cases h1 : q = (B, α)
      · subst h1; exact Or.inl (Or.inl hx)
      by_cases h2 : q = (C, β)
      · subst h2; exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨q, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hq⟩⟩, hx⟩
    · rintro ((hx | hx) | ⟨q, hq, hx⟩)
      · exact ⟨(B, α), hP, hx⟩
      · exact ⟨(C, β), hN, hx⟩
      · exact ⟨q, hR_sub q hq, hx⟩
  have hunionS : (⋃ q ∈ S, q.1) = (B₂ ∪ C₂) ∪ ⋃ q ∈ R, q.1 := by
    ext x
    simp only [mem_iUnion, exists_prop, mem_union]
    constructor
    · rintro ⟨q, hq, hx⟩
      rcases hS_mem q hq with rfl | rfl | hq
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨q, hq, hx⟩
    · rintro ((hx | hx) | ⟨q, hq, hx⟩)
      · exact ⟨(B₂, α), Finset.mem_insert_self _ _, hx⟩
      · exact ⟨(C₂, β), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hx⟩
      · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq), hx⟩
  have hBsplit : B₁ ∪ B₂ = B := Set.union_diff_cancel hB₁B
  have hCsplit : C₁ ∪ C₂ = C := Set.union_diff_cancel hC₁C
  have hL'S : (⋃ q ∈ L', q.1) ⊆ ⋃ q ∈ S, q.1 := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨q, hq, hx⟩ := hx
    exact ⟨q, hL'_sub q hq, hx⟩
  have hSnull : volume ((⋃ q ∈ S, q.1) \ ⋃ q ∈ L', q.1) = 0 := by
    apply measure_mono_null (t := ⋃ q ∈ S.filter (fun q => ¬ 0 < (volume q.1).toReal), q.1)
    · intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      simp only [mem_iUnion, exists_prop] at hx1 hx2 ⊢
      obtain ⟨q, hq, hxq⟩ := hx1
      refine ⟨q, Finset.mem_filter.2 ⟨hq, fun hpos => hx2 ⟨q, Finset.mem_filter.2 ⟨hq, hpos⟩, hxq⟩⟩,
        hxq⟩
    · rw [← Finset.set_biUnion_coe, measure_biUnion_null_iff (Finset.countable_toSet _)]
      intro q hq
      have hq : q ∈ S.filter (fun q => ¬ 0 < (volume q.1).toReal) := hq
      have h := (Finset.mem_filter.1 hq).2
      have hfin : volume q.1 ≠ ⊤ := by
        rcases hS_mem q (Finset.mem_filter.1 hq).1 with rfl | rfl | hq'
        · exact volB_ne_top (hB₂B.trans hB)
        · exact volB_ne_top (hC₂C.trans hC)
        · exact volB_ne_top (hF.sub q (hR_sub q hq'))
      rw [not_lt] at h
      have := le_antisymm h ENNReal.toReal_nonneg
      rwa [ENNReal.toReal_eq_zero_iff, or_iff_left hfin] at this
  rw [ae_eq_set]
  constructor
  · -- (piece ∪ ⋃ L') \ ⋃ L = ∅
    have : (B₁ ∪ C₁ ∪ ⋃ q ∈ L', q.1) \ (⋃ q ∈ L, q.1) = ∅ := by
      rw [diff_eq_empty, hunionL]
      refine union_subset (union_subset ?_ ?_) ?_
      · exact hB₁B.trans (subset_union_left.trans subset_union_left)
      · exact hC₁C.trans (subset_union_right.trans subset_union_left)
      · refine hL'S.trans ?_
        rw [hunionS]
        refine union_subset (union_subset ?_ ?_) subset_union_right
        · exact hB₂B.trans (subset_union_left.trans subset_union_left)
        · exact hC₂C.trans (subset_union_right.trans subset_union_left)
    rw [this, measure_empty]
  · -- ⋃ L \ (piece ∪ ⋃ L') is null
    apply measure_mono_null _ hSnull
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [hunionL] at hx1
    refine ⟨?_, fun h => hx2 (Or.inr h)⟩
    rw [hunionS]
    rcases hx1 with (hx1 | hx1) | hx1
    · rw [← hBsplit] at hx1
      rcases hx1 with hx1 | hx1
      · exact absurd (Or.inl (Or.inl hx1)) hx2
      · exact Or.inl (Or.inl hx1)
    · rw [← hCsplit] at hx1
      rcases hx1 with hx1 | hx1
      · exact absurd (Or.inl (Or.inr hx1)) hx2
      · exact Or.inl (Or.inr hx1)
    · exact Or.inr hx1

end DepPoint
