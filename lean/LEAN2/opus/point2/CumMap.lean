/-
dep:point:thm (opus/point2), module 2: the cumulative map (Lemma depP:point:lemV(c) and
Lemma depP:point:lemcum, with an explicit inverse instead of the Lusin–Souslin theorem (F2)).

For a Borel set `B ⊆ [0,1)` with `b = Leb(B)`:
* `cum B x = Leb(B ∩ (-∞,x))` is 1-Lipschitz, monotone, measurable;
* `cinv B s` (a monotone, hence measurable, right inverse);
* `map (cum B) (Leb|B) = Leb|[0,b)` (the cumulative map carries `Leb|B` to `Leb|[0,b)`);
* `cinv B (cum B x) = x` and `cum B x < b` for `Leb|B`-a.e. `x`
  (so `cum B` is a mod-0 isomorphism of `(B, Leb)` onto `([0,b), Leb)`);
* splitting: `Leb(B ∩ {cum B < t}) = t` for `0 ≤ t ≤ b`.
-/
import Mathlib
import PointSol


open MeasureTheory Set Filter

namespace DepPoint

/-- The cumulative map of a Borel set: `x ↦ Leb(B ∩ (-∞, x))`. -/
noncomputable def cum (B : Set ℝ) (x : ℝ) : ℝ := (volume (B ∩ Iio x)).toReal

/-- A monotone right inverse of the cumulative map on `[0, Leb B)`. -/
noncomputable def cinv (B : Set ℝ) (s : ℝ) : ℝ :=
  if s < 0 then 0 else if (volume B).toReal ≤ s then 1 else sInf {x | s < cum B x}

variable {B : Set ℝ}

theorem volB_ne_top (hB : B ⊆ Ico 0 1) : volume B ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono hB)
  simp

theorem volBI_ne_top (hB : B ⊆ Ico 0 1) (x : ℝ) : volume (B ∩ Iio x) ≠ ⊤ :=
  ne_top_of_le_ne_top (volB_ne_top hB) (measure_mono inter_subset_left)

theorem cum_nonneg (B : Set ℝ) (x : ℝ) : 0 ≤ cum B x := ENNReal.toReal_nonneg

theorem cum_mono (hB : B ⊆ Ico 0 1) : Monotone (cum B) := by
  intro x y hxy
  unfold cum
  exact ENNReal.toReal_mono (volBI_ne_top hB y)
    (measure_mono (inter_subset_inter_right _ (Iio_subset_Iio hxy)))

theorem cum_sub (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) {x y : ℝ} (hxy : x ≤ y) :
    cum B y - cum B x = (volume (B ∩ Ico x y)).toReal := by
  have hU : B ∩ Iio y = (B ∩ Iio x) ∪ (B ∩ Ico x y) := by
    ext z; simp only [mem_inter_iff, mem_Iio, mem_union, mem_Ico]
    constructor
    · rintro ⟨hz, hzy⟩
      by_cases h : z < x
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, not_lt.1 h, hzy⟩
    · rintro (⟨hz, hzx⟩ | ⟨hz, _, hzy⟩)
      · exact ⟨hz, lt_of_lt_of_le hzx hxy⟩
      · exact ⟨hz, hzy⟩
  have hD : Disjoint (B ∩ Iio x) (B ∩ Ico x y) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hzx⟩ ⟨_, hxz, _⟩
    exact absurd hzx (not_lt.2 hxz)
  have hfin : volume (B ∩ Ico x y) ≠ ⊤ :=
    ne_top_of_le_ne_top (volB_ne_top hB) (measure_mono inter_subset_left)
  unfold cum
  rw [hU, measure_union hD (hBm.inter measurableSet_Ico),
    ENNReal.toReal_add (volBI_ne_top hB x) hfin]
  ring

theorem cum_le_add (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) {x y : ℝ} (hxy : x ≤ y) :
    cum B y ≤ cum B x + (y - x) := by
  have h1 := cum_sub hBm hB hxy
  have h2 : (volume (B ∩ Ico x y)).toReal ≤ y - x := by
    have : volume (B ∩ Ico x y) ≤ volume (Ico x y) := measure_mono inter_subset_right
    rw [Real.volume_Ico] at this
    calc (volume (B ∩ Ico x y)).toReal ≤ (ENNReal.ofReal (y - x)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      _ = y - x := ENNReal.toReal_ofReal (by linarith)
  linarith

theorem cum_lipschitz (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) : LipschitzWith 1 (cum B) := by
  apply LipschitzWith.of_le_add
  intro x y
  rcases le_or_lt' x y with hxy | hxy
  · exact (cum_mono hB hxy).trans (le_add_of_nonneg_right dist_nonneg)
  · have := cum_le_add hBm hB hxy.le
    rw [Real.dist_eq, abs_of_pos (by linarith : 0 < x - y)]
    linarith

theorem cum_continuous (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) : Continuous (cum B) :=
  (cum_lipschitz hBm hB).continuous

theorem cum_measurable (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) : Measurable (cum B) :=
  (cum_continuous hBm hB).measurable

theorem cum_of_nonpos (hB : B ⊆ Ico 0 1) {x : ℝ} (hx : x ≤ 0) : cum B x = 0 := by
  have : B ∩ Iio x = ∅ := by
    ext z; simp only [mem_inter_iff, mem_Iio, mem_empty_iff_false, iff_false, not_and]
    intro hz; exact not_lt.2 (le_trans hx (hB hz).1)
  unfold cum; rw [this]; simp

theorem cum_of_one_le (hB : B ⊆ Ico 0 1) {x : ℝ} (hx : 1 ≤ x) : cum B x = (volume B).toReal := by
  have : B ∩ Iio x = B := by
    ext z; simp only [mem_inter_iff, mem_Iio, and_iff_left_iff_imp]
    intro hz; exact lt_of_lt_of_le (hB hz).2 hx
  unfold cum; rw [this]

theorem cum_le (hB : B ⊆ Ico 0 1) (x : ℝ) : cum B x ≤ (volume B).toReal := by
  unfold cum
  exact ENNReal.toReal_mono (volB_ne_top hB) (measure_mono inter_subset_left)

/-- The set `{x | s < cum B x}` for `0 ≤ s < Leb B`: nonempty, bounded below by `0`. -/
theorem U_nonempty (hB : B ⊆ Ico 0 1) {s : ℝ} (hs : s < (volume B).toReal) :
    ({x | s < cum B x} : Set ℝ).Nonempty :=
  ⟨1, by simp only [mem_setOf_eq]; rw [cum_of_one_le hB le_rfl]; exact hs⟩

theorem U_zero_le (hB : B ⊆ Ico 0 1) {s : ℝ} (hs : 0 ≤ s) {x : ℝ} (hx : x ∈ {x | s < cum B x}) :
    0 ≤ x := by
  simp only [mem_setOf_eq] at hx
  by_contra h
  push_neg at h
  rw [cum_of_nonpos hB h.le] at hx
  exact absurd hx (not_lt.2 hs)

theorem U_bddBelow (hB : B ⊆ Ico 0 1) {s : ℝ} (hs : 0 ≤ s) :
    BddBelow ({x | s < cum B x} : Set ℝ) :=
  ⟨0, fun x hx => U_zero_le hB hs hx⟩

theorem one_mem_U (hB : B ⊆ Ico 0 1) {s : ℝ} (hs : s < (volume B).toReal) :
    (1 : ℝ) ∈ {x | s < cum B x} := by
  simp only [mem_setOf_eq]; rw [cum_of_one_le hB le_rfl]; exact hs

theorem cinv_eq {s : ℝ} (hs : 0 ≤ s) (hs' : s < (volume B).toReal) :
    cinv B s = sInf {x | s < cum B x} := by
  unfold cinv
  rw [if_neg (not_lt.2 hs), if_neg (not_le.2 hs')]

theorem cinv_nonneg (hB : B ⊆ Ico 0 1) (s : ℝ) : 0 ≤ cinv B s := by
  unfold cinv
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · push_neg at h1 h2
    exact le_csInf (U_nonempty hB h2) (fun x hx => U_zero_le hB h1 hx)

theorem cinv_le_one (hB : B ⊆ Ico 0 1) (s : ℝ) : cinv B s ≤ 1 := by
  unfold cinv
  split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · push_neg at h1 h2
    exact csInf_le (U_bddBelow hB h1) (one_mem_U hB h2)

theorem cinv_mono (hB : B ⊆ Ico 0 1) : Monotone (cinv B) := by
  intro s s' hss'
  by_cases h1 : s < 0
  · have e0 : cinv B s = 0 := by unfold cinv; rw [if_pos h1]
    rw [e0]
    exact cinv_nonneg hB s'
  have h1' : ¬ s' < 0 := not_lt.2 ((not_lt.1 h1).trans hss')
  by_cases h2 : (volume B).toReal ≤ s
  · have h2' : (volume B).toReal ≤ s' := h2.trans hss'
    have e1 : cinv B s = 1 := by unfold cinv; rw [if_neg h1, if_pos h2]
    have e2 : cinv B s' = 1 := by unfold cinv; rw [if_neg h1', if_pos h2']
    exact le_of_eq (e1.trans e2.symm)
  by_cases h3 : (volume B).toReal ≤ s'
  · have e2 : cinv B s' = 1 := by unfold cinv; rw [if_neg h1', if_pos h3]
    rw [e2]
    exact cinv_le_one hB s
  · push_neg at h1 h2 h3
    rw [cinv_eq h1 h2, cinv_eq (h1.trans hss') h3]
    exact csInf_le_csInf (U_bddBelow hB h1) (U_nonempty hB h3)
      (fun x hx => lt_of_le_of_lt hss' hx)

theorem cinv_measurable (hB : B ⊆ Ico 0 1) : Measurable (cinv B) :=
  (cinv_mono hB).measurable

/-- `cum B (cinv B s) = s` on `[0, Leb B)`. -/
theorem cum_cinv (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s < (volume B).toReal) : cum B (cinv B s) = s := by
  rw [cinv_eq hs hs']
  set c := sInf {x | s < cum B x} with hc
  have hne := U_nonempty hB hs'
  have hbdd := U_bddBelow hB hs
  apply le_antisymm
  · by_contra h
    push_neg at h
    set δ := (cum B c - s) / 2 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    have h1 : cum B c ≤ cum B (c - δ) + δ := by
      have := cum_le_add hBm hB (show c - δ ≤ c by linarith)
      linarith
    have hmem : c - δ ∈ {x | s < cum B x} := by
      simp only [mem_setOf_eq]; linarith
    have := csInf_le hbdd hmem
    rw [← hc] at this
    linarith
  · by_contra h
    push_neg at h
    set δ := (s - cum B c) / 2 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    have hlb : c + δ ≤ sInf {x | s < cum B x} := by
      apply le_csInf hne
      intro x hx
      simp only [mem_setOf_eq] at hx
      by_contra hxc
      push_neg at hxc
      have h1 : cum B x ≤ cum B (c + δ) := cum_mono hB hxc.le
      have h2 : cum B (c + δ) ≤ cum B c + δ := by
        have := cum_le_add hBm hB (show c ≤ c + δ by linarith)
        linarith
      linarith
    rw [← hc] at hlb
    linarith

theorem cum_preimage_Iic (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s < (volume B).toReal) : cum B ⁻¹' Iic s = Iic (cinv B s) := by
  ext x
  simp only [mem_preimage, mem_Iic]
  constructor
  · intro hx
    by_contra h
    push_neg at h
    rw [cinv_eq hs hs'] at h
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt (U_nonempty hB hs') h
    simp only [mem_setOf_eq] at ha
    have := cum_mono hB hax.le
    linarith
  · intro hx
    calc cum B x ≤ cum B (cinv B s) := cum_mono hB hx
      _ = s := cum_cinv hBm hB hs hs'

theorem volume_inter_Iic_eq_Iio (hB : B ⊆ Ico 0 1) (c : ℝ) :
    volume (B ∩ Iic c) = volume (B ∩ Iio c) := by
  apply le_antisymm
  · calc volume (B ∩ Iic c) ≤ volume ((B ∩ Iio c) ∪ {c}) := by
          apply measure_mono
          rintro z ⟨hz, hzc⟩
          rcases lt_or_eq_of_le (mem_Iic.1 hzc) with h | h
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr (by simp [h])
      _ ≤ volume (B ∩ Iio c) + volume {c} := measure_union_le _ _
      _ = volume (B ∩ Iio c) := by simp
  · exact measure_mono (inter_subset_inter_right _ Iio_subset_Iic_self)

/-- The cumulative map carries `Leb|B` to `Leb|[0, Leb B)`. -/
theorem map_cum (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) :
    Measure.map (cum B) (volume.restrict B) = volume.restrict (Ico 0 (volume B).toReal) := by
  haveI : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volB_ne_top hB).lt_top⟩
  set b := (volume B).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  apply Measure.ext_of_Iic
  intro s
  rw [Measure.map_apply (cum_measurable hBm hB) measurableSet_Iic,
    Measure.restrict_apply ((cum_measurable hBm hB) measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_le' s 0 with hs | hs
  · have e1 : cum B ⁻¹' Iic s ∩ B = ∅ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
        not_and]
      intro hx; exact absurd (lt_of_le_of_lt (cum_nonneg B x) (lt_of_le_of_lt hx hs)) (lt_irrefl _)
    have e2 : Iic s ∩ Ico 0 b = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_empty_iff_false, iff_false, not_and]
      intro hx hx' _; linarith
    rw [e1, e2]
  rcases lt_or_le' s b with hs' | hs'
  · rw [cum_preimage_Iic hBm hB hs hs']
    have e2 : Iic s ∩ Ico 0 b = Icc 0 s := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_le_of_lt h2 hs'⟩
    rw [e2, Real.volume_Icc, sub_zero, inter_comm, volume_inter_Iic_eq_Iio hB]
    have h := cum_cinv hBm hB hs hs'
    unfold cum at h
    conv_rhs => rw [← h]
    rw [ENNReal.ofReal_toReal (volBI_ne_top hB _)]
  · have e1 : cum B ⁻¹' Iic s ∩ B = B := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, and_iff_right_iff_imp]
      intro _; exact (cum_le hB x).trans hs'
    have e2 : Iic s ∩ Ico 0 b = Ico 0 b := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ico, and_iff_right_iff_imp]
      rintro ⟨_, h2⟩; exact h2.le.trans hs'
    rw [e1, e2, Real.volume_Ico, sub_zero, hb, ENNReal.ofReal_toReal (volB_ne_top hB)]

/-- Preimages of countable sets under the cumulative map are null in `B`. -/
theorem volume_cum_preimage_countable (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) {E : Set ℝ}
    (hE : E.Countable) : volume (cum B ⁻¹' E ∩ B) = 0 := by
  rw [← Measure.restrict_apply ((cum_measurable hBm hB) hE.measurableSet),
    ← Measure.map_apply (cum_measurable hBm hB) hE.measurableSet, map_cum hBm hB,
    Measure.restrict_apply hE.measurableSet]
  exact measure_mono_null inter_subset_left (hE.measure_zero volume)

/-- `cum B` is a mod-0 isomorphism: a.e. on `B`, `cum B x < Leb B` and `cinv B (cum B x) = x`. -/
theorem ae_cinv_cum (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) :
    ∀ᵐ x ∂volume.restrict B, cum B x < (volume B).toReal ∧ cinv B (cum B x) = x := by
  set b := (volume B).toReal with hb
  set E : Set ℝ := {b} ∪ cum B '' range ((↑) : ℚ → ℝ) with hE
  have hEc : E.Countable := (countable_singleton b).union ((countable_range _).image _)
  have hE0 := volume_cum_preimage_countable hBm hB hEc
  rw [ae_restrict_iff' hBm]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with x hx hxB
  have hxE : cum B x ∉ E := fun h => hx ⟨h, hxB⟩
  have hne : cum B x ≠ b := fun h => hxE (Or.inl (by simp [h]))
  have hlt : cum B x < b := lt_of_le_of_ne (cum_le hB x) hne
  refine ⟨hlt, ?_⟩
  have hs0 : 0 ≤ cum B x := cum_nonneg B x
  rw [cinv_eq hs0 hlt]
  apply le_antisymm
  · by_contra h
    push_neg at h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hqU : (q : ℝ) ∉ {y | cum B x < cum B y} := by
      intro hq
      have := csInf_le (U_bddBelow hB hs0) hq
      linarith
    simp only [mem_setOf_eq, not_lt] at hqU
    have h2 : cum B x ≤ cum B q := cum_mono hB hq1.le
    have h3 : cum B q = cum B x := le_antisymm hqU h2
    exact hxE (Or.inr ⟨q, ⟨q, rfl⟩, h3⟩)
  · apply le_csInf (U_nonempty hB hlt)
    intro y hy
    simp only [mem_setOf_eq] at hy
    by_contra h
    push_neg at h
    have := cum_mono hB h.le
    linarith

/-- Splitting: `Leb(B ∩ {cum B < t}) = t` for `0 ≤ t ≤ Leb B`. -/
theorem volume_split (hBm : MeasurableSet B) (hB : B ⊆ Ico 0 1) {t : ℝ} (ht0 : 0 ≤ t)
    (htb : t ≤ (volume B).toReal) : volume (B ∩ cum B ⁻¹' Iio t) = ENNReal.ofReal t := by
  rw [inter_comm, ← Measure.restrict_apply ((cum_measurable hBm hB) measurableSet_Iio),
    ← Measure.map_apply (cum_measurable hBm hB) measurableSet_Iio, map_cum hBm hB,
    Measure.restrict_apply measurableSet_Iio]
  have e : Iio t ∩ Ico 0 (volume B).toReal = Ico 0 t := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_lt_of_le h2 htb⟩
  rw [e, Real.volume_Ico, sub_zero]

end DepPoint
