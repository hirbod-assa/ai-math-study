/-
dep:point:thm (opus/point2), module 9: from the ε-range version to the sharp range
(Lemma depP:point:lemP2, the partition lemma, and the proof of Lemma depP:point:thmB).

`sol_no_top`: on a Borel piece `A ⊆ [0,1)` with `l ≤ f ≤ u`, `l < 0 < u`, `∫_A f = 0` and
`Leb(A ∩ {f = u}) = 0`, the hypothesis `EpsRange` gives a solution with `G ∈ [l,u]`:
`A` is cut (mod 0) into `Ω_j = {x_j < f ≤ x_{j+1}} ∪ (negative part between two levels of the
weighted cumulative function)`, `x_j = u (1 - 2^{-j})`, each with `∫ f = 0` and `f ≤ x_{j+1} < u`,
plus `{f = 0}`; on `Ω_j` the ε-range solution with `ε_j = (u - x_{j+1})/2` is shifted by `ε_j`.

`sharp_of_eps`: Theorem dep:point:thm (i) on the model, for every bounded measurable `f`
with `∫ f = 0` and every a.e. bounds `l ≤ f ≤ u`, CONDITIONAL on `EpsRange`.
-/
import PointSol
import CumMap
import Rotation
import Pairing
import Main
import Countable
import Level
import Piece

open MeasureTheory Set Filter Function
open scoped BigOperators

namespace DepPoint

/-- If `a 0 < y ≤ a n` for some `n`, then `a j < y ≤ a (j+1)` for some `j`. -/
theorem exists_block_Ioc (a : ℕ → ℝ) {y : ℝ} (h0 : a 0 < y) (hn : ∃ n, y ≤ a n) :
    ∃ j, a j < y ∧ y ≤ a (j + 1) := by
  classical
  have hpos : 0 < Nat.find hn := by
    by_contra hz
    have hz' : Nat.find hn = 0 := Nat.eq_zero_of_not_pos hz
    have h := Nat.find_spec hn
    rw [hz'] at h
    linarith
  refine ⟨Nat.find hn - 1, ?_, ?_⟩
  · exact not_le.1 (Nat.find_min hn (Nat.sub_lt hpos Nat.one_pos))
  · have h := Nat.find_spec hn
    rw [Nat.sub_add_cancel hpos]
    exact h

/-- If `a 0 ≤ y < a n` for some `n`, then `a j ≤ y < a (j+1)` for some `j`. -/
theorem exists_block_Ico (a : ℕ → ℝ) {y : ℝ} (h0 : a 0 ≤ y) (hn : ∃ n, y < a n) :
    ∃ j, a j ≤ y ∧ y < a (j + 1) := by
  classical
  have hpos : 0 < Nat.find hn := by
    by_contra hz
    have hz' : Nat.find hn = 0 := Nat.eq_zero_of_not_pos hz
    have h := Nat.find_spec hn
    rw [hz'] at h
    linarith
  refine ⟨Nat.find hn - 1, ?_, ?_⟩
  · exact not_lt.1 (Nat.find_min hn (Nat.sub_lt hpos Nat.one_pos))
  · have h := Nat.find_spec hn
    rw [Nat.sub_add_cancel hpos]
    exact h

theorem block_disj_Ioc {a : ℕ → ℝ} (ha : Monotone a) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Ioc (a i) (a (i + 1))) (Ioc (a j) (a (j + 1))) := by
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := ha (Nat.succ_le_of_lt h)
    linarith
  · have := ha (Nat.succ_le_of_lt h)
    linarith

theorem block_disj_Ico {a : ℕ → ℝ} (ha : Monotone a) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Ico (a i) (a (i + 1))) (Ico (a j) (a (j + 1))) := by
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := ha (Nat.succ_le_of_lt h)
    linarith
  · have := ha (Nat.succ_le_of_lt h)
    linarith

/-- The amounts to pair between a positive atom (value `α`, mass `p`) and a negative atom
(value `β`, mass `c`). -/
theorem pair_amounts {α β p c : ℝ} (hα : 0 < α) (hβ : β < 0) (hp : 0 ≤ p) (hc : 0 ≤ c) :
    ∃ tB tC : ℝ, 0 ≤ tB ∧ tB ≤ p ∧ 0 ≤ tC ∧ tC ≤ c ∧ α * tB + β * tC = 0 ∧
      (tB = p ∨ tC = c) := by
  have hβ' : 0 < -β := by linarith
  have hβne : β ≠ 0 := by linarith
  have hαne : α ≠ 0 := hα.ne'
  rcases le_or_lt' p (-β * c / α) with h | h
  · have h' : α * p / (-β) ≤ c := by
      rw [div_le_iff₀ hβ']
      rw [le_div_iff₀ hα] at h
      linarith [mul_comm p α, mul_comm c (-β)]
    refine ⟨p, α * p / (-β), hp, le_rfl, div_nonneg (mul_nonneg hα.le hp) hβ'.le, h', ?_,
      Or.inl rfl⟩
    field_simp
    ring
  · refine ⟨-β * c / α, c, div_nonneg (mul_nonneg hβ'.le hc) hα.le, h.le, hc, le_rfl, ?_,
      Or.inr rfl⟩
    field_simp
    ring

/-- The partition lemma and the shift: a piece without mass at the top value `u`. -/
theorem sol_no_top (H : EpsRange) {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Ico 0 1)
    {f : ℝ → ℝ} (hf : Measurable f) {l u : ℝ} (hl : l < 0) (hu : 0 < u)
    (hfb : ∀ x ∈ A, f x ∈ Icc l u) (htop : volume (A ∩ f ⁻¹' {u}) = 0)
    (hint : ∫ x in A, f x = 0) : Sol (volume.restrict A) f l u := by
  classical
  have hIntOn : ∀ {B : Set ℝ}, MeasurableSet B → B ⊆ A → IntegrableOn f B volume := by
    intro B hBm hBA
    refine Measure.integrableOn_of_bounded (M := max |l| |u|) (volB_ne_top (hBA.trans hA))
      hf.aestronglyMeasurable ?_
    rw [ae_restrict_iff' hBm]
    refine Eventually.of_forall fun x hx => ?_
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (hfb x (hBA hx)).1 (hfb x (hBA hx)).2
  -- the levels x_j = u (1 - 2^{-j})
  set xs : ℕ → ℝ := fun j => u * (1 - (1 / 2 : ℝ) ^ j) with hxsdef
  have hxs0 : xs 0 = 0 := by simp [hxsdef]
  have hxsmono : Monotone xs := by
    intro i j hij
    have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    show u * (1 - (1 / 2 : ℝ) ^ i) ≤ u * (1 - (1 / 2 : ℝ) ^ j)
    exact mul_le_mul_of_nonneg_left (by linarith) hu.le
  have hxslt : ∀ j, xs j < u := by
    intro j
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    show u * (1 - (1 / 2 : ℝ) ^ j) < u
    nlinarith
  have hxsnn : ∀ j, 0 ≤ xs j := fun j => by rw [← hxs0]; exact hxsmono (Nat.zero_le j)
  -- positive blocks
  set Ap : ℕ → Set ℝ := fun j => A ∩ f ⁻¹' Ioc (xs j) (xs (j + 1)) with hApdef
  have hApm : ∀ j, MeasurableSet (Ap j) := fun j => hAm.inter (hf measurableSet_Ioc)
  have hApA : ∀ j, Ap j ⊆ A := fun j => inter_subset_left
  have hApdisj : Pairwise (Disjoint on Ap) := by
    intro i j hij
    show Disjoint (Ap i) (Ap j)
    have hd := block_disj_Ioc hxsmono hij
    exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 hd hx.2 hx'.2
  -- negative part with the weight g = -f
  set E : Set ℝ := A ∩ f ⁻¹' Iio 0 with hEdef
  set g : ℝ → ℝ := fun x => -f x with hgdef
  have hEm : MeasurableSet E := hAm.inter (hf measurableSet_Iio)
  have hEA : E ⊆ A := inter_subset_left
  have hEneg : ∀ x ∈ E, f x < 0 := fun x hx => hx.2
  have hW : WSet E g (-l) :=
    ⟨hEm, hEA.trans hA, hf.neg,
      fun x hx => by show 0 ≤ -f x; linarith [hEneg x hx],
      fun x hx => by show -f x ≤ -l; linarith [(hfb x (hEA hx)).1],
      by linarith⟩
  have hgpos : ∀ x ∈ E, 0 < g x := fun x hx => by show 0 < -f x; linarith [hEneg x hx]
  set W := ∫ t in E, g t with hWdef
  set w : ℕ → ℝ := fun j => ∫ x in Ap j, f x with hwdef
  have hw0 : ∀ j, 0 ≤ w j := fun j =>
    setIntegral_nonneg (hApm j) (fun x hx => by
      have h1 : xs j < f x := hx.2.1
      linarith [hxsnn j])
  -- the union of the positive blocks
  have hUnionAp : (⋃ j, Ap j) = A ∩ f ⁻¹' Ioo 0 u := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hxA, hx1, hx2⟩ := mem_iUnion.1 hx
      exact ⟨hxA, lt_of_le_of_lt (hxsnn j) hx1, lt_of_le_of_lt hx2 (hxslt _)⟩
    · rintro ⟨hxA, hx0, hxu⟩
      have hx0' : 0 < f x := hx0
      have hxu' : f x < u := hxu
      have hn : ∃ n, f x ≤ xs n := by
        have hδ : 0 < 1 - f x / u := by
          rw [sub_pos, div_lt_one hu]; exact hxu'
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
        refine ⟨n, ?_⟩
        show f x ≤ u * (1 - (1 / 2 : ℝ) ^ n)
        have h1 : f x / u ≤ 1 - (1 / 2 : ℝ) ^ n := by linarith
        rw [div_le_iff₀ hu] at h1
        linarith [mul_comm u (1 - (1 / 2 : ℝ) ^ n)]
      obtain ⟨j, hj1, hj2⟩ := exists_block_Ioc xs (by rw [hxs0]; exact hx0') hn
      exact mem_iUnion.2 ⟨j, hxA, hj1, hj2⟩
  -- total positive mass = W
  have hsum0 : HasSum w (∫ x in ⋃ j, Ap j, f x) :=
    hasSum_integral_iUnion hApm hApdisj
      (hIntOn (MeasurableSet.iUnion hApm) (iUnion_subset hApA))
  have hWeq : ∫ x in ⋃ j, Ap j, f x = W := by
    have hP : MeasurableSet (f ⁻¹' Ioi 0) := hf measurableSet_Ioi
    have hNn : MeasurableSet (f ⁻¹' Iio 0) := hf measurableSet_Iio
    have h1 : (∫ x in A ∩ f ⁻¹' Ioi 0, f x) + (∫ x in A \ f ⁻¹' Ioi 0, f x) = ∫ x in A, f x :=
      integral_inter_add_sdiff hP (hIntOn hAm le_rfl)
    have h2 : (∫ x in (A \ f ⁻¹' Ioi 0) ∩ f ⁻¹' Iio 0, f x) +
        (∫ x in (A \ f ⁻¹' Ioi 0) \ f ⁻¹' Iio 0, f x) = ∫ x in A \ f ⁻¹' Ioi 0, f x :=
      integral_inter_add_sdiff hNn (hIntOn (hAm.diff hP) diff_subset)
    have h3 : ∫ x in (A \ f ⁻¹' Ioi 0) \ f ⁻¹' Iio 0, f x = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      rintro x ⟨⟨_, hx1⟩, hx2⟩
      have hx1' : ¬ 0 < f x := hx1
      have hx2' : ¬ f x < 0 := hx2
      exact le_antisymm (not_lt.1 hx1') (not_lt.1 hx2')
    have h4 : (A \ f ⁻¹' Ioi 0) ∩ f ⁻¹' Iio 0 = E := by
      ext x
      constructor
      · rintro ⟨⟨hxA, _⟩, hx⟩; exact ⟨hxA, hx⟩
      · rintro ⟨hxA, hx⟩
        have hx' : f x < 0 := hx
        exact ⟨⟨hxA, fun hpos => by
          have hpos' : 0 < f x := hpos
          linarith⟩, hx⟩
    have h5 : ∫ x in A ∩ f ⁻¹' Ioi 0, f x = ∫ x in ⋃ j, Ap j, f x := by
      apply setIntegral_congr_set
      rw [hUnionAp, ae_eq_set]
      constructor
      · apply measure_mono_null _ htop
        rintro x ⟨⟨hxA, hx0⟩, hx2⟩
        refine ⟨hxA, ?_⟩
        show f x = u
        by_contra hne
        exact hx2 ⟨hxA, hx0, lt_of_le_of_ne (hfb x hxA).2 hne⟩
      · have he : (A ∩ f ⁻¹' Ioo 0 u) \ (A ∩ f ⁻¹' Ioi 0) = ∅ := by
          rw [diff_eq_empty]
          rintro x ⟨hxA, hx0, _⟩
          exact ⟨hxA, hx0⟩
        rw [he, measure_empty]
    have h6 : W = -∫ x in E, f x := by
      have : ∫ t in E, g t = -∫ x in E, f x := integral_neg _
      rw [hWdef, this]
    rw [h4, h3] at h2
    rw [← h5, h6]
    linarith
  have hsum : HasSum w W := by rw [← hWeq]; exact hsum0
  -- partial sums
  set V : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, w i with hVdef
  have hV0 : V 0 = 0 := by simp [hVdef]
  have hVsucc : ∀ j, V (j + 1) = V j + w j := fun j => Finset.sum_range_succ w j
  have hVmono : Monotone V :=
    monotone_nat_of_le_succ fun j => by rw [hVsucc j]; linarith [hw0 j]
  have hVW : ∀ j, V j ≤ W := fun j => sum_le_hasSum _ (fun i _ => hw0 i) hsum
  have hVnn : ∀ j, 0 ≤ V j := fun j => by rw [← hV0]; exact hVmono (Nat.zero_le j)
  -- negative blocks
  set F : ℝ → ℝ := lev E g with hFdef
  have hFm : Measurable F := hW.lev_measurable
  set An : ℕ → Set ℝ := fun j => E ∩ F ⁻¹' Ico (V j) (V (j + 1)) with hAndef
  have hAnm : ∀ j, MeasurableSet (An j) := fun j => hEm.inter (hFm measurableSet_Ico)
  have hAnE : ∀ j, An j ⊆ E := fun j => inter_subset_left
  have hAnint : ∀ j, ∫ x in An j, f x = -w j := by
    intro j
    have h1 : ∫ x in An j, g x = V (j + 1) - V j :=
      hW.level_Ico (hVnn j) (hVmono (Nat.le_succ j)) (hVW (j + 1))
    have h2 : ∫ x in An j, g x = -∫ x in An j, f x := integral_neg _
    have h3 := hVsucc j
    linarith
  have hAndisj : Pairwise (Disjoint on An) := by
    intro i j hij
    show Disjoint (An i) (An j)
    have hd := block_disj_Ico hVmono hij
    exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 hd hx.2 hx'.2
  have hApAn : ∀ i j, Disjoint (Ap i) (An j) := by
    intro i j
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : xs i < f x := hx.2.1
    have h2 : f x < 0 := hEneg x (hAnE j hx')
    linarith [hxsnn i]
  -- the pieces Ω_j
  set Om : ℕ → Set ℝ := fun j => Ap j ∪ An j with hOmdef
  have hOmm : ∀ j, MeasurableSet (Om j) := fun j => (hApm j).union (hAnm j)
  have hOmA : ∀ j, Om j ⊆ A := fun j => union_subset (hApA j) ((hAnE j).trans hEA)
  have hOmdisj : Pairwise (Disjoint on Om) := by
    intro i j hij
    show Disjoint (Ap i ∪ An i) (Ap j ∪ An j)
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hApdisj hij, hApAn i j⟩, ⟨(hApAn j i).symm, hAndisj hij⟩⟩
  have hOmint : ∀ j, ∫ x in Om j, f x = 0 := by
    intro j
    have h1 : ∫ x in Ap j ∪ An j, f x = (∫ x in Ap j, f x) + (∫ x in An j, f x) :=
      setIntegral_union (hApAn j j) (hAnm j) (hIntOn (hApm j) (hApA j))
        (hIntOn (hAnm j) ((hAnE j).trans hEA))
    have h2 := hAnint j
    have h3 : ∫ x in Ap j, f x = w j := rfl
    show ∫ x in Ap j ∪ An j, f x = 0
    linarith
  have hOmsol : ∀ j, Sol (volume.restrict (Om j)) f l u := by
    intro j
    by_cases hpos : 0 < (volume (Om j)).toReal
    · have hε : 0 < (u - xs (j + 1)) / 2 := by linarith [hxslt (j + 1)]
      have hb : ∀ x ∈ Om j, f x ∈ Icc l (xs (j + 1)) := by
        rintro x (hx | hx)
        · exact ⟨(hfb x (hApA j hx)).1, hx.2.2⟩
        · have h2 : f x < 0 := hEneg x (hAnE j hx)
          exact ⟨(hfb x (hEA (hAnE j hx))).1, by linarith [hxsnn (j + 1)]⟩
      have h1 := (eps_piece H (hOmm j) ((hOmA j).trans hA) hpos hf hb (hOmint j) hε).shift
        ((u - xs (j + 1)) / 2)
      exact h1.mono (by linarith) (by linarith)
    · have h0 : volume (Om j) = 0 := by
        have hfin := volB_ne_top ((hOmA j).trans hA)
        have hz := le_antisymm (not_lt.1 hpos) ENNReal.toReal_nonneg
        rwa [ENNReal.toReal_eq_zero_iff, or_iff_left hfin] at hz
      exact sol_of_null h0 hl.le hu.le
  have hglue := Sol.glue_iUnion hOmm hOmdisj hl.le hu.le hOmsol
  -- the zero set
  set Z : Set ℝ := A ∩ f ⁻¹' {0} with hZdef
  have hZm : MeasurableSet Z := hAm.inter (hf (measurableSet_singleton 0))
  have hZ0 : ∀ x ∈ Z, f x = 0 := fun x hx => hx.2
  have hZsol : Sol (volume.restrict Z) f l u := by
    apply sol_zero _ hl.le hu.le
    rw [ae_restrict_iff' hZm]
    exact Eventually.of_forall hZ0
  have hdisjZ : Disjoint (⋃ j, Om j) Z := by
    rw [Set.disjoint_iUnion_left]
    intro j
    rw [Set.disjoint_left]
    rintro x (hx | hx) hxZ
    · have h1 : xs j < f x := hx.2.1
      linarith [hxsnn j, hZ0 x hxZ]
    · have h2 : f x < 0 := hEneg x (hAnE j hx)
      linarith [hZ0 x hxZ]
  have hall := hglue.glue (MeasurableSet.iUnion hOmm) hZm hdisjZ hZsol
  refine hall.restrict_congr ?_
  rw [ae_eq_set]
  constructor
  · have he : ((⋃ j, Om j) ∪ Z) \ A = ∅ := by
      rw [diff_eq_empty]
      exact union_subset (iUnion_subset hOmA) inter_subset_left
    rw [he, measure_empty]
  · apply measure_mono_null (t := (A ∩ f ⁻¹' {u}) ∪ (E ∩ F ⁻¹' Ici W))
    · rintro x ⟨hxA, hxn⟩
      have hnotOm : ∀ j, x ∉ Om j := fun j hj => hxn (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
      have hnotZ : x ∉ Z := fun hz => hxn (Or.inr hz)
      rcases lt_trichotomy (f x) 0 with hneg | hzero | hpos
      · right
        have hxE : x ∈ E := ⟨hxA, hneg⟩
        refine ⟨hxE, ?_⟩
        show W ≤ F x
        by_contra hlt
        have hlt' : F x < W := not_le.1 hlt
        have hn : ∃ n, F x < V n :=
          (hsum.tendsto_sum_nat.eventually (lt_mem_nhds hlt')).exists
        obtain ⟨j, hj1, hj2⟩ :=
          exists_block_Ico V (by rw [hV0]; exact hW.lev_nonneg x) hn
        exact hnotOm j (Or.inr ⟨hxE, hj1, hj2⟩)
      · exact (hnotZ ⟨hxA, hzero⟩).elim
      · left
        refine ⟨hxA, ?_⟩
        show f x = u
        by_contra hne
        have hxu : f x < u := lt_of_le_of_ne (hfb x hxA).2 hne
        have hmem : x ∈ ⋃ j, Ap j := by rw [hUnionAp]; exact ⟨hxA, hpos, hxu⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
        exact hnotOm j (Or.inl hj)
    · exact measure_union_null htop (hW.top_null hgpos)

/-- Theorem dep:point:thm (i) on the model `([0,1), Leb)`, for every bounded measurable `f`
with `∫ f = 0` and a.e. bounds `l ≤ f ≤ u`: sharp range `G ∈ [l,u]`.
CONDITIONAL on `EpsRange` (Lemma depP:point:thmA). -/
theorem sharp_of_eps (H : EpsRange) {f : ℝ → ℝ} (hf : Measurable f) {l u : ℝ}
    (hfb : ∀ᵐ x ∂μ₀, f x ∈ Icc l u) (hint : ∫ x, f x ∂μ₀ = 0) : Sol μ₀ f l u := by
  classical
  have hlu : l ≤ u := by
    obtain ⟨x, hx⟩ := hfb.exists
    exact hx.1.trans hx.2
  -- replace f by its truncation, which is in [l,u] everywhere
  set f' : ℝ → ℝ := fun x => max l (min (f x) u) with hf'def
  have hf'm : Measurable f' := measurable_const.max (hf.min measurable_const)
  have hff' : f =ᵐ[μ₀] f' := by
    filter_upwards [hfb] with x hx
    show f x = max l (min (f x) u)
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hf'b : ∀ x, f' x ∈ Icc l u := fun x =>
    ⟨le_max_left _ _, max_le hlu (min_le_right _ _)⟩
  have hint' : ∫ x, f' x ∂μ₀ = 0 := by rw [← integral_congr_ae hff']; exact hint
  suffices h : Sol μ₀ f' l u from h.congr_ae hff'.symm
  have hfi : Integrable f' μ₀ := by
    refine Integrable.mono' (integrable_const (max |l| |u|)) hf'm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (hf'b x).1 (hf'b x).2
  have hl : l ≤ 0 := by
    have h1 := integral_mono_ae (integrable_const l) hfi
      (Eventually.of_forall fun x => (hf'b x).1)
    rwa [integral_const, probReal_univ, one_smul, hint'] at h1
  have hu : 0 ≤ u := by
    have h1 := integral_mono_ae hfi (integrable_const u)
      (Eventually.of_forall fun x => (hf'b x).2)
    rwa [integral_const, probReal_univ, one_smul, hint'] at h1
  -- degenerate cases: l = 0 or u = 0, then f' = 0 a.e.
  rcases hl.eq_or_lt with hl0 | hl0
  · have hnn : 0 ≤ᵐ[μ₀] f' := Eventually.of_forall fun x => by
      show (0:ℝ) ≤ f' x
      have := (hf'b x).1
      linarith
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hfi).1 hint'
    exact sol_zero (h0.mono fun x hx => hx) hl hu
  rcases hu.eq_or_lt with hu0 | hu0
  · have hnn : 0 ≤ᵐ[μ₀] fun x => -f' x := Eventually.of_forall fun x => by
      show (0:ℝ) ≤ -f' x
      have := (hf'b x).2
      linarith
    have hin : ∫ x, -f' x ∂μ₀ = 0 := by rw [integral_neg, hint', neg_zero]
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hfi.neg).1 hin
    refine sol_zero (h0.mono fun x hx => ?_) hl hu
    have hx' : -f' x = 0 := hx
    linarith
  -- main case l < 0 < u: pair the atoms at u and l
  set U : Set ℝ := Ico 0 1 ∩ f' ⁻¹' {u} with hUdef
  set Lo : Set ℝ := Ico 0 1 ∩ f' ⁻¹' {l} with hLodef
  have hUm : MeasurableSet U := measurableSet_Ico.inter (hf'm (measurableSet_singleton u))
  have hLm : MeasurableSet Lo := measurableSet_Ico.inter (hf'm (measurableSet_singleton l))
  have hU01 : U ⊆ Ico 0 1 := inter_subset_left
  have hL01 : Lo ⊆ Ico 0 1 := inter_subset_left
  have hUval : ∀ x ∈ U, f' x = u := fun x hx => hx.2
  have hLval : ∀ x ∈ Lo, f' x = l := fun x hx => hx.2
  obtain ⟨tU, tL, htU0, htUp, htL0, htLq, hbal, hone⟩ :=
    pair_amounts hu0 hl0 (ENNReal.toReal_nonneg : 0 ≤ (volume U).toReal)
      (ENNReal.toReal_nonneg : 0 ≤ (volume Lo).toReal)
  set U₁ := U ∩ cum U ⁻¹' Iio tU with hU₁def
  set L₁ := Lo ∩ cum Lo ⁻¹' Iio tL with hL₁def
  have hU₁m : MeasurableSet U₁ := hUm.inter ((cum_measurable hUm hU01) measurableSet_Iio)
  have hL₁m : MeasurableSet L₁ := hLm.inter ((cum_measurable hLm hL01) measurableSet_Iio)
  obtain ⟨hvU₁', hvU₂'⟩ := volume_split_parts hUm hU01 htU0 htUp
  obtain ⟨hvL₁', hvL₂'⟩ := volume_split_parts hLm hL01 htL0 htLq
  have hvU₁ : (volume U₁).toReal = tU := hvU₁'
  have hvL₁ : (volume L₁).toReal = tL := hvL₁'
  have hvU₂ : (volume (U \ U₁)).toReal = (volume U).toReal - tU := hvU₂'
  have hvL₂ : (volume (Lo \ L₁)).toReal = (volume Lo).toReal - tL := hvL₂'
  have hU₁U : U₁ ⊆ U := inter_subset_left
  have hL₁L : L₁ ⊆ Lo := inter_subset_left
  have hUL : Disjoint U Lo := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 := hUval x hx
    have h2 := hLval x hx'
    linarith
  have hU₁L₁ : Disjoint U₁ L₁ := Disjoint.mono hU₁U hL₁L hUL
  set D := U₁ ∪ L₁ with hDdef
  have hDm : MeasurableSet D := hU₁m.union hL₁m
  have hD01 : D ⊆ Ico 0 1 := union_subset (hU₁U.trans hU01) (hL₁L.trans hL01)
  set A := Ico (0:ℝ) 1 \ D with hAdef
  have hAm : MeasurableSet A := measurableSet_Ico.diff hDm
  have hA01 : A ⊆ Ico 0 1 := diff_subset
  -- the two-valued piece D
  have hDsol : Sol (volume.restrict D) f' l u := by
    by_cases htpos : 0 < tU
    · have htLpos : 0 < tL := by
        by_contra hneg
        have h1 : tL = 0 := le_antisymm (not_lt.1 hneg) htL0
        rw [h1, mul_zero, add_zero] at hbal
        have := mul_pos hu0 htpos
        linarith
      exact sol_two_valued hU₁m hL₁m (hU₁U.trans hU01) (hL₁L.trans hL01) hU₁L₁
        (by rw [hvU₁]; exact htpos) (by rw [hvL₁]; exact htLpos) hlu
        (by rw [hvU₁, hvL₁]; exact hbal) (fun x hx => hUval x (hU₁U hx))
        (fun x hx => hLval x (hL₁L hx))
    · have htU : tU = 0 := le_antisymm (not_lt.1 htpos) htU0
      have htL : tL = 0 := by
        rw [htU, mul_zero, zero_add] at hbal
        exact (mul_eq_zero.1 hbal).resolve_left hl0.ne
      have h0 : volume D = 0 := by
        apply measure_union_null
        · have h1 := hvU₁
          rw [htU, ENNReal.toReal_eq_zero_iff,
            or_iff_left (volB_ne_top (hU₁U.trans hU01))] at h1
          exact h1
        · have h1 := hvL₁
          rw [htL, ENNReal.toReal_eq_zero_iff,
            or_iff_left (volB_ne_top (hL₁L.trans hL01))] at h1
          exact h1
      exact sol_of_null h0 hl hu
  -- the integral of f' over the rest A vanishes
  have hfiOn : IntegrableOn f' (Ico 0 1) volume := hfi
  have hDint : ∫ x in D, f' x = u * tU + l * tL := by
    have e1 : ∫ x in U₁, f' x = u * tU := by
      have hEq : EqOn f' (fun _ => u) U₁ := fun x hx => hUval x (hU₁U hx)
      rw [setIntegral_congr_fun hU₁m hEq, setIntegral_const, smul_eq_mul, measureReal_def,
        hvU₁, mul_comm]
    have e2 : ∫ x in L₁, f' x = l * tL := by
      have hEq : EqOn f' (fun _ => l) L₁ := fun x hx => hLval x (hL₁L hx)
      rw [setIntegral_congr_fun hL₁m hEq, setIntegral_const, smul_eq_mul, measureReal_def,
        hvL₁, mul_comm]
    show ∫ x in U₁ ∪ L₁, f' x = u * tU + l * tL
    rw [setIntegral_union hU₁L₁ hL₁m (hfiOn.mono_set (hU₁U.trans hU01))
      (hfiOn.mono_set (hL₁L.trans hL01)), e1, e2]
  have hAint : ∫ x in A, f' x = 0 := by
    have h1 : ∫ x in Ico (0:ℝ) 1 \ D, f' x =
        (∫ x in Ico (0:ℝ) 1, f' x) - (∫ x in D, f' x) :=
      setIntegral_sdiff hDm hfiOn hD01
    have h2 : ∫ x in Ico (0:ℝ) 1, f' x = 0 := hint'
    show ∫ x in Ico (0:ℝ) 1 \ D, f' x = 0
    rw [h1, h2, hDint, hbal, sub_zero]
  -- the rest: no mass at u, or no mass at l
  have hAsol : Sol (volume.restrict A) f' l u := by
    rcases hone with h | h
    · have htop : volume (A ∩ f' ⁻¹' {u}) = 0 := by
        apply measure_mono_null (t := U \ U₁)
        · rintro x ⟨⟨hx01, hxD⟩, hxu⟩
          exact ⟨⟨hx01, hxu⟩, fun hx1 => hxD (Or.inl hx1)⟩
        · have h1 := hvU₂
          rw [h, sub_self, ENNReal.toReal_eq_zero_iff,
            or_iff_left (volB_ne_top (diff_subset.trans hU01))] at h1
          exact h1
      exact sol_no_top H hAm hA01 hf'm hl0 hu0 (fun x _ => hf'b x) htop hAint
    · have hbot : volume (A ∩ f' ⁻¹' {l}) = 0 := by
        apply measure_mono_null (t := Lo \ L₁)
        · rintro x ⟨⟨hx01, hxD⟩, hxl⟩
          exact ⟨⟨hx01, hxl⟩, fun hx1 => hxD (Or.inr hx1)⟩
        · have h1 := hvL₂
          rw [h, sub_self, ENNReal.toReal_eq_zero_iff,
            or_iff_left (volB_ne_top (diff_subset.trans hL01))] at h1
          exact h1
      have hneg : Sol (volume.restrict A) (fun x => -f' x) (-u) (-l) := by
        refine sol_no_top H hAm hA01 hf'm.neg (by linarith) (by linarith)
          (fun x _ => ⟨neg_le_neg (hf'b x).2, neg_le_neg (hf'b x).1⟩) ?_ ?_
        · have hsub : A ∩ (fun x => -f' x) ⁻¹' {-l} ⊆ A ∩ f' ⁻¹' {l} := by
            rintro x ⟨hxA, hx⟩
            have hx' : -f' x = -l := hx
            exact ⟨hxA, neg_injective hx'⟩
          exact measure_mono_null hsub hbot
        · have hi : ∫ x in A, -f' x = 0 := by rw [integral_neg, hAint, neg_zero]
          exact hi
      have h2 := hneg.neg
      exact (h2.mono (neg_neg l).ge (neg_neg u).le).congr_ae
        (Eventually.of_forall fun x => neg_neg (f' x))
  have hdisj : Disjoint D A := Set.disjoint_sdiff_right
  have hglue := hDsol.glue hDm hAm hdisj hAsol
  have hDA : D ∪ A = Ico 0 1 := Set.union_diff_cancel hD01
  rw [hDA] at hglue
  exact hglue

/-- The same with the sharp range `[essinf f, esssup f]` as in the claim. CONDITIONAL on
`EpsRange`. -/
theorem sharp_of_eps_ess (H : EpsRange) {f : ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∃ C : ℝ, ∀ᵐ x ∂μ₀, |f x| ≤ C) (hint : ∫ x, f x ∂μ₀ = 0) :
    Sol μ₀ f (essInf f μ₀) (essSup f μ₀) := by
  obtain ⟨C, hC⟩ := hbdd
  have hb1 : IsBoundedUnder (· ≤ ·) (ae μ₀) f :=
    ⟨C, Filter.eventually_map.2 (hC.mono fun x hx => (le_abs_self _).trans hx)⟩
  have hb2 : IsBoundedUnder (· ≥ ·) (ae μ₀) f :=
    ⟨-C, Filter.eventually_map.2 (hC.mono fun x hx => by
      show -C ≤ f x
      have := neg_abs_le (f x)
      linarith)⟩
  refine sharp_of_eps H hf ?_ hint
  filter_upwards [ae_le_essSup hb1, ae_essInf_le hb2] with x h1 h2
  exact ⟨h2, h1⟩

/-- Theorem dep:point:thm (i) on an abstract standard atomless probability space `(Ω, P)`
(a measurable equivalence `e : Ω ≃ᵐ ℝ` carrying `P` to `μ₀ = Leb|[0,1)`), for every bounded
measurable `g` with `∫ g dP = 0`: an invertible measure-preserving `S` and a measurable
`G : Ω → [essinf g, esssup g]` with `g = G - G ∘ S` a.e.  CONDITIONAL on `EpsRange`. -/
theorem standard_sharp_of_eps (H : EpsRange) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω ≃ᵐ ℝ) (he : MeasurePreserving e P μ₀)
    {g : Ω → ℝ} (hg : Measurable g) (hbdd : ∃ C : ℝ, ∀ᵐ x ∂P, |g x| ≤ C)
    (hint : ∫ x, g x ∂P = 0) :
    ∃ S T : Ω → Ω, ∃ G : Ω → ℝ, Measurable S ∧ Measurable T ∧ Measurable G ∧
      MeasurePreserving S P P ∧ (∀ᵐ x ∂P, T (S x) = x) ∧ (∀ᵐ x ∂P, S (T x) = x) ∧
      (∀ x, G x ∈ Icc (essInf g P) (essSup g P)) ∧ (∀ᵐ x ∂P, g x = G x - G (S x)) := by
  obtain ⟨C, hC⟩ := hbdd
  have hb1 : IsBoundedUnder (· ≤ ·) (ae P) g :=
    ⟨C, Filter.eventually_map.2 (hC.mono fun x hx => (le_abs_self _).trans hx)⟩
  have hb2 : IsBoundedUnder (· ≥ ·) (ae P) g :=
    ⟨-C, Filter.eventually_map.2 (hC.mono fun x hx => by
      show -C ≤ g x
      have := neg_abs_le (g x)
      linarith)⟩
  have hlu : ∀ᵐ x ∂P, g x ∈ Icc (essInf g P) (essSup g P) := by
    filter_upwards [ae_le_essSup hb1, ae_essInf_le hb2] with x h1 h2
    exact ⟨h2, h1⟩
  have hes : MeasurePreserving e.symm μ₀ P := he.symm e
  set ft : ℝ → ℝ := fun y => g (e.symm y) with hftdef
  have hftm : Measurable ft := hg.comp e.symm.measurable
  have hftlu : ∀ᵐ y ∂μ₀, ft y ∈ Icc (essInf g P) (essSup g P) :=
    hes.quasiMeasurePreserving.ae hlu
  have hftint : ∫ y, ft y ∂μ₀ = 0 := by
    rw [← he.integral_comp' ft, ← hint]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [hftdef]
  have hsol := sharp_of_eps H hftm hftlu hftint
  refine hsol.conj he e.symm.measurable (Eventually.of_forall fun x => e.symm_apply_apply x)
    (Eventually.of_forall fun y => e.apply_symm_apply y) (Eventually.of_forall fun x => ?_)
  simp [hftdef]

end DepPoint
