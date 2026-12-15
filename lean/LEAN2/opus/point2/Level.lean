/-
dep:point:thm (opus/point2), module 7: weighted cumulative function and its level sets
(the function `γ` in the proof of the partition lemma depP:point:lemP2).

For a Borel `E ⊆ [0,1)` and a measurable `g` with `0 ≤ g ≤ K` on `E`:
`lev E g x = ∫_{E ∩ (-∞,x)} g` is monotone and `K`-Lipschitz, and for `0 ≤ a ≤ b ≤ ∫_E g`
  `∫_{E ∩ {a ≤ lev < b}} g = b - a`;
if `g > 0` on `E`, the set `E ∩ {lev ≥ ∫_E g}` is null.
-/
import PointSol
import CumMap

open MeasureTheory Set Filter

namespace DepPoint

/-- The weighted cumulative function `x ↦ ∫_{E ∩ (-∞,x)} g`. -/
noncomputable def lev (E : Set ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in E ∩ Iio x, g t

/-- A Borel set `E ⊆ [0,1)` with a measurable weight `0 ≤ g ≤ K` on it. -/
structure WSet (E : Set ℝ) (g : ℝ → ℝ) (K : ℝ) : Prop where
  meas : MeasurableSet E
  sub : E ⊆ Ico 0 1
  gm : Measurable g
  nonneg : ∀ x ∈ E, 0 ≤ g x
  le : ∀ x ∈ E, g x ≤ K
  Kpos : 0 < K

variable {E : Set ℝ} {g : ℝ → ℝ} {K : ℝ}

theorem WSet.intOn (h : WSet E g K) {E' : Set ℝ} (hm : MeasurableSet E') (hE' : E' ⊆ E) :
    IntegrableOn g E' volume := by
  have hfin : volume E' ≠ ⊤ := volB_ne_top (hE'.trans h.sub)
  refine Measure.integrableOn_of_bounded (M := K) hfin h.gm.aestronglyMeasurable ?_
  rw [ae_restrict_iff' hm]
  refine Eventually.of_forall fun x hx => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg x (hE' hx))]
  exact h.le x (hE' hx)

theorem WSet.lev_nonneg (h : WSet E g K) (x : ℝ) : 0 ≤ lev E g x :=
  setIntegral_nonneg (h.meas.inter measurableSet_Iio) (fun t ht => h.nonneg t ht.1)

theorem WSet.lev_sub (h : WSet E g K) {x y : ℝ} (hxy : x ≤ y) :
    lev E g y - lev E g x = ∫ t in E ∩ Ico x y, g t := by
  have hU : E ∩ Iio y = (E ∩ Iio x) ∪ (E ∩ Ico x y) := by
    ext z
    constructor
    · rintro ⟨hz, hzy⟩
      by_cases hzx : z < x
      · exact Or.inl ⟨hz, hzx⟩
      · exact Or.inr ⟨hz, not_lt.1 hzx, hzy⟩
    · rintro (⟨hz, hzx⟩ | ⟨hz, _, hzy⟩)
      · exact ⟨hz, lt_of_lt_of_le hzx hxy⟩
      · exact ⟨hz, hzy⟩
  have hD : Disjoint (E ∩ Iio x) (E ∩ Ico x y) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hzx⟩ ⟨_, hxz, _⟩
    exact absurd hzx (not_lt.2 hxz)
  unfold lev
  rw [hU, setIntegral_union hD (h.meas.inter measurableSet_Ico)
    (h.intOn (h.meas.inter measurableSet_Iio) inter_subset_left)
    (h.intOn (h.meas.inter measurableSet_Ico) inter_subset_left)]
  ring

theorem WSet.lev_mono (h : WSet E g K) : Monotone (lev E g) := by
  intro x y hxy
  have h1 := h.lev_sub hxy
  have h2 : 0 ≤ ∫ t in E ∩ Ico x y, g t :=
    setIntegral_nonneg (h.meas.inter measurableSet_Ico) (fun t ht => h.nonneg t ht.1)
  linarith

theorem WSet.lev_measurable (h : WSet E g K) : Measurable (lev E g) :=
  h.lev_mono.measurable

theorem WSet.lev_le_add (h : WSet E g K) {x y : ℝ} (hxy : x ≤ y) :
    lev E g y ≤ lev E g x + K * (y - x) := by
  have h1 := h.lev_sub hxy
  have h2 : ∫ t in E ∩ Ico x y, g t ≤ K * (y - x) := by
    have hfin : volume (E ∩ Ico x y) < ⊤ :=
      (volB_ne_top (inter_subset_left.trans h.sub)).lt_top
    have hb : ‖∫ t in E ∩ Ico x y, g t‖ ≤ K * volume.real (E ∩ Ico x y) :=
      norm_setIntegral_le_of_norm_le_const hfin (fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg t ht.1)]; exact h.le t ht.1)
    have hr : volume.real (E ∩ Ico x y) ≤ y - x := by
      rw [measureReal_def]
      have hle : volume (E ∩ Ico x y) ≤ volume (Ico x y) := measure_mono inter_subset_right
      rw [Real.volume_Ico] at hle
      calc (volume (E ∩ Ico x y)).toReal ≤ (ENNReal.ofReal (y - x)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = y - x := ENNReal.toReal_ofReal (by linarith)
    calc ∫ t in E ∩ Ico x y, g t ≤ ‖∫ t in E ∩ Ico x y, g t‖ := Real.le_norm_self _
      _ ≤ K * volume.real (E ∩ Ico x y) := hb
      _ ≤ K * (y - x) := mul_le_mul_of_nonneg_left hr h.Kpos.le
  linarith

theorem WSet.lev_of_nonpos (h : WSet E g K) {x : ℝ} (hx : x ≤ 0) : lev E g x = 0 := by
  have he : E ∩ Iio x = ∅ := by
    ext z
    constructor
    · rintro ⟨hz, hzx⟩
      exact absurd (lt_of_lt_of_le hzx hx) (not_lt.2 (h.sub hz).1)
    · intro hz; exact absurd hz (notMem_empty z)
  unfold lev
  rw [he]
  simp

theorem WSet.lev_of_one_le (h : WSet E g K) {x : ℝ} (hx : 1 ≤ x) :
    lev E g x = ∫ t in E, g t := by
  have he : E ∩ Iio x = E := by
    ext z
    constructor
    · rintro ⟨hz, _⟩; exact hz
    · intro hz; exact ⟨hz, lt_of_lt_of_le (h.sub hz).2 hx⟩
  unfold lev
  rw [he]

/-- The level set `{lev < b}` carries weight exactly `b`, for `0 ≤ b ≤ ∫_E g`. -/
theorem WSet.level (h : WSet E g K) {b : ℝ} (hb0 : 0 ≤ b) (hbW : b ≤ ∫ t in E, g t) :
    ∫ t in E ∩ lev E g ⁻¹' Iio b, g t = b := by
  rcases hb0.eq_or_lt with hb | hb
  · have he : E ∩ lev E g ⁻¹' Iio b = ∅ := by
      ext z
      constructor
      · rintro ⟨_, hz⟩
        have hz' : lev E g z < b := hz
        have := h.lev_nonneg z
        linarith
      · intro hz; exact absurd hz (notMem_empty z)
    rw [he, ← hb]
    simp
  · have hK := h.Kpos
    have hne : ({x | b ≤ lev E g x} : Set ℝ).Nonempty :=
      ⟨1, by show b ≤ lev E g 1; rw [h.lev_of_one_le le_rfl]; exact hbW⟩
    have hlow : ∀ x ∈ ({x | b ≤ lev E g x} : Set ℝ), 0 ≤ x := by
      intro x hx
      have hx' : b ≤ lev E g x := hx
      by_contra hneg
      rw [h.lev_of_nonpos (not_le.1 hneg).le] at hx'
      linarith
    have hbdd : BddBelow ({x | b ≤ lev E g x} : Set ℝ) := ⟨0, hlow⟩
    set c := sInf {x | b ≤ lev E g x} with hc
    have hcb : lev E g c = b := by
      apply le_antisymm
      · by_contra hlt
        have hlt' : b < lev E g c := not_le.1 hlt
        set δ := (lev E g c - b) / (2 * K) with hδ
        have hδpos : 0 < δ := div_pos (by linarith) (by linarith)
        have hKδ : K * δ = (lev E g c - b) / 2 := by rw [hδ]; field_simp
        have h1 := h.lev_le_add (show c - δ ≤ c by linarith)
        have hmem : c - δ ∈ {x | b ≤ lev E g x} := by
          show b ≤ lev E g (c - δ)
          have : K * (c - (c - δ)) = K * δ := by ring
          linarith
        have h2 := csInf_le hbdd hmem
        rw [← hc] at h2
        linarith
      · by_contra hlt
        have hlt' : lev E g c < b := not_le.1 hlt
        set δ := (b - lev E g c) / (2 * K) with hδ
        have hδpos : 0 < δ := div_pos (by linarith) (by linarith)
        have hKδ : K * δ = (b - lev E g c) / 2 := by rw [hδ]; field_simp
        have hlb : c + δ ≤ sInf {x | b ≤ lev E g x} := by
          apply le_csInf hne
          intro x hx
          have hx' : b ≤ lev E g x := hx
          by_contra hxc
          have hxc' : x < c + δ := not_le.1 hxc
          have h1 : lev E g x ≤ lev E g (c + δ) := h.lev_mono hxc'.le
          have h2 := h.lev_le_add (show c ≤ c + δ by linarith)
          have : K * (c + δ - c) = K * δ := by ring
          linarith
        rw [← hc] at hlb
        linarith
    have hpre : lev E g ⁻¹' Iio b = Iio c := by
      ext x
      constructor
      · intro hx
        have hx' : lev E g x < b := hx
        show x < c
        by_contra hge
        have := h.lev_mono (not_lt.1 hge)
        linarith
      · intro hx
        have hx' : x < c := hx
        show lev E g x < b
        by_contra hge
        have hmem : x ∈ {x | b ≤ lev E g x} := not_lt.1 hge
        have h2 := csInf_le hbdd hmem
        rw [← hc] at h2
        linarith
    rw [hpre]
    exact hcb

/-- The level set `{a ≤ lev < b}` carries weight `b - a`, for `0 ≤ a ≤ b ≤ ∫_E g`. -/
theorem WSet.level_Ico (h : WSet E g K) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hbW : b ≤ ∫ t in E, g t) : ∫ t in E ∩ lev E g ⁻¹' Ico a b, g t = b - a := by
  have hm := h.lev_measurable
  have hU : E ∩ lev E g ⁻¹' Iio b = (E ∩ lev E g ⁻¹' Iio a) ∪ (E ∩ lev E g ⁻¹' Ico a b) := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      have hzb' : lev E g z < b := hzb
      by_cases hza : lev E g z < a
      · exact Or.inl ⟨hz, hza⟩
      · exact Or.inr ⟨hz, not_lt.1 hza, hzb'⟩
    · rintro (⟨hz, hza⟩ | ⟨hz, _, hzb⟩)
      · have hza' : lev E g z < a := hza
        exact ⟨hz, lt_of_lt_of_le hza' hab⟩
      · exact ⟨hz, hzb⟩
  have hD : Disjoint (E ∩ lev E g ⁻¹' Iio a) (E ∩ lev E g ⁻¹' Ico a b) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hza⟩ ⟨_, haz, _⟩
    have hza' : lev E g z < a := hza
    exact absurd hza' (not_lt.2 haz)
  have h1 := h.level (ha0.trans hab) hbW
  have h2 := h.level ha0 (hab.trans hbW)
  rw [hU, setIntegral_union hD (h.meas.inter (hm measurableSet_Ico))
    (h.intOn (h.meas.inter (hm measurableSet_Iio)) inter_subset_left)
    (h.intOn (h.meas.inter (hm measurableSet_Ico)) inter_subset_left), h2] at h1
  linarith

/-- The part of `E` above the top level carries no weight. -/
theorem WSet.level_top (h : WSet E g K) :
    ∫ t in E ∩ lev E g ⁻¹' Ici (∫ t in E, g t), g t = 0 := by
  have hm := h.lev_measurable
  set W := ∫ t in E, g t with hW
  have hW0 : 0 ≤ W := setIntegral_nonneg h.meas h.nonneg
  have hU : E = (E ∩ lev E g ⁻¹' Iio W) ∪ (E ∩ lev E g ⁻¹' Ici W) := by
    ext z
    constructor
    · intro hz
      by_cases hzW : lev E g z < W
      · exact Or.inl ⟨hz, hzW⟩
      · exact Or.inr ⟨hz, not_lt.1 hzW⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hD : Disjoint (E ∩ lev E g ⁻¹' Iio W) (E ∩ lev E g ⁻¹' Ici W) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hz1⟩ ⟨_, hz2⟩
    have hz1' : lev E g z < W := hz1
    have hz2' : W ≤ lev E g z := hz2
    linarith
  have h1 := h.level hW0 (le_refl W)
  have h2 : ∫ t in (E ∩ lev E g ⁻¹' Iio W) ∪ (E ∩ lev E g ⁻¹' Ici W), g t = W := by
    rw [← hU]
  rw [setIntegral_union hD (h.meas.inter (hm measurableSet_Ici))
    (h.intOn (h.meas.inter (hm measurableSet_Iio)) inter_subset_left)
    (h.intOn (h.meas.inter (hm measurableSet_Ici)) inter_subset_left), h1] at h2
  linarith

/-- If the weight is positive on `E`, the part of `E` above the top level is null. -/
theorem WSet.top_null (h : WSet E g K) (hpos : ∀ x ∈ E, 0 < g x) :
    volume (E ∩ lev E g ⁻¹' Ici (∫ t in E, g t)) = 0 := by
  have hm := h.lev_measurable
  set Rm := E ∩ lev E g ⁻¹' Ici (∫ t in E, g t) with hRm
  have hRmm : MeasurableSet Rm := h.meas.inter (hm measurableSet_Ici)
  have h0 : ∫ t in Rm, g t = 0 := h.level_top
  have hnn : 0 ≤ᵐ[volume.restrict Rm] g := by
    rw [Filter.EventuallyLE, ae_restrict_iff' hRmm]
    exact Eventually.of_forall fun x hx => h.nonneg x hx.1
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hnn (h.intOn hRmm inter_subset_left)).1 h0
  have hF : ∀ᵐ x ∂volume.restrict Rm, False := by
    filter_upwards [hae, ae_restrict_mem hRmm] with x hx hxR
    have hx' : g x = 0 := hx
    exact absurd hx' (hpos x hxR.1).ne'
  have h3 := ae_iff.1 hF
  simpa [Measure.restrict_apply_univ] using h3

end DepPoint
