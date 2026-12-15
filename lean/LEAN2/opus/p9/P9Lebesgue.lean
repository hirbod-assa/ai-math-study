import P9Ex

open MeasureTheory

namespace P9

/-- The state space of the example with the completed Lebesgue σ-algebra. -/
abbrev LebOm := {x : NullMeasurableSpace ℝ (volume : Measure ℝ) // x ∈ Set.Icc (0 : ℝ) 1}

private theorem lebesgue_interval :
    @MeasurableSet (NullMeasurableSpace ℝ (volume : Measure ℝ)) _ (show Set ℝ from Set.Icc 0 1) :=
  measurableSet_Icc.nullMeasurableSet

private theorem lebesgue_act {X : Om → ℝ} (hX : IsAct X) : @IsAct LebOm _ X := by
  refine ⟨?_, hX.2⟩
  intro s hs
  obtain ⟨t, ht, he⟩ := hX.1 hs
  exact ⟨t, ht.nullMeasurableSet, he⟩

theorem Wex_lebesgue_doubleCautious : @DoubleCautious LebOm _ Wex where
  empty := Wex_doubleCautious.empty
  univ := Wex_doubleCautious.univ
  mono := fun _ _ _ _ hEF => Wc_mono_of_subset (Subtype.coe_image_subset _ _) (Set.image_mono hEF)
  weightCautious := by
    intro E _ hne
    exact Wc_weightCautious_of_ne (fun h => hne
      (Set.image_injective.2 Subtype.val_injective (h.trans image_univ_Om.symm)))
  eventCautious := by
    intro E hE hpos
    change 0 < Wc (Subtype.val '' E) at hpos
    let E₀ : Set Om := E
    change Wc ((Subtype.val : Om → ℝ) '' E₀ᶜ) = 0
    rw [Set.image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]
    have hAeq : (Subtype.val '' E₀ : Set ℝ) = Subtype.val '' E := rfl
    rw [hAeq]
    refine Wc_eventCautious_of_measure ?_ hpos
    have hsub : (Subtype.val '' E : Set ℝ) ⊆ Set.Icc 0 1 := Subtype.coe_image_subset _ _
    have hA := MeasurableSet.subtype_image lebesgue_interval hE
    -- `NullMeasurableSet s μ` unfolds (by definition) to `MeasurableSet` w.r.t. the completed
    -- σ-algebra on the *original* type, so `hA` transfers directly, with no detour through
    -- `Measure.completion` and its type-synonym `NullMeasurableSpace` elaboration.
    have hNM : NullMeasurableSet (Subtype.val '' E : Set ℝ) volume := hA
    have hVol1 : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp
    have hle : volume (Subtype.val '' E : Set ℝ) ≤ 1 := hVol1 ▸ measure_mono hsub
    have hne : volume (Subtype.val '' E : Set ℝ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hdiff := measure_sdiff (μ := volume) hsub hNM hne
    rw [hVol1] at hdiff
    have hmeasure : ∀ B : Set ℝ, B ⊆ Set.Icc 0 1 → mu B = volume B := fun B hB => by
      rw [mu, Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr hB]
    exact ((hmeasure _ Set.diff_subset).trans hdiff).trans
      (congrArg (fun x => (1 : ENNReal) - x) (hmeasure _ hsub).symm)

/-- The example preference restricted to acts with nonnegative outcomes. -/
def lebesguePref (X Y : LebOm → ℝ) : Prop :=
  (∀ ω, 0 ≤ X ω) ∧ (∀ ω, 0 ≤ Y ω) ∧ @ceuPref LebOm _ Wex 1 0 X Y

theorem lebesguePref_convexOn {T : (LebOm → ℝ) → (LebOm → ℝ) → Prop}
    (h : TConvex (@ceuPref LebOm _ Wex 1 0) T) : TConvex lebesguePref T := by
  intro X Y hT hXY hYX α h0 h1
  refine ⟨fun ω => add_nonneg (mul_nonneg h0.le (hXY.1 ω))
    (mul_nonneg (sub_nonneg.mpr h1.le) (hXY.2.1 ω)), hXY.1, ?_⟩
  exact h X Y hT hXY.2.2 hYX.2.2 α h0 h1

/-- The documented example on Lebesgue-measurable events of `[0,1]`. -/
theorem ex_lebesgue_not_convex : ¬ TConvex lebesguePref (fun _ _ => True) := by
  intro h
  have eX : (fun ω : LebOm => 1 * Xo ω + 0) = Xo := funext fun ω => by ring
  have eY : (fun ω : LebOm => 1 * Yo ω + 0) = Yo := funext fun ω => by ring
  have hXY : @ceuPref LebOm _ Wex 1 0 Xo Yo :=
    ⟨lebesgue_act Xo_act, lebesgue_act Yo_act, by
      rw [eX, eY]
      change choquet Wex Yo ≤ choquet Wex Xo
      rw [ex_V_X, ex_V_Y]⟩
  have hYX : @ceuPref LebOm _ Wex 1 0 Yo Xo :=
    ⟨lebesgue_act Yo_act, lebesgue_act Xo_act, by
      rw [eX, eY]
      change choquet Wex Xo ≤ choquet Wex Yo
      rw [ex_V_X, ex_V_Y]⟩
  have hnX : ∀ ω : LebOm, 0 ≤ Xo ω := fun ω => by
    rcases Xa_vals ω.val with hv | hv | hv <;> norm_num [Xo, hv]
  have hnY : ∀ ω : LebOm, 0 ≤ Yo ω := fun ω => by
    rcases Ya_vals ω.val with hv | hv | hv <;> norm_num [Yo, hv]
  obtain ⟨-, -, -, -, hle⟩ := h Xo Yo trivial ⟨hnX, hnY, hXY⟩ ⟨hnY, hnX, hYX⟩
    (1/2) (by norm_num) (by norm_num)
  have eM : (fun ω : LebOm => 1 * (1/2 * Xo ω + (1 - 1/2) * Yo ω) + 0) =
      (fun ω => 1/2 * Xo ω + (1 - 1/2) * Yo ω) := funext fun ω => by ring
  beta_reduce at hle
  rw [eX, eM] at hle
  change choquet Wex Xo ≤ choquet Wex (fun ω => 1/2 * Xo ω + (1 - 1/2) * Yo ω) at hle
  rw [ex_V_X, ex_V_mid] at hle
  have : Real.sqrt (8/25) < 4/5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end P9
