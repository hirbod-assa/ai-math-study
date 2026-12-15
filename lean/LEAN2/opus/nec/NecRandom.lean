import NecReal
import Mathlib.Probability.Independence.Basic

open MeasureTheory Set ProbabilityTheory

namespace LayerNec

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem indep_of_real_cuts {μ : Measure Ω} [IsProbabilityMeasure μ] {X V : Ω → ℝ}
    (hX : Measurable X) (hV : Measurable V)
    (hfactor : ∀ a b : ℝ, μ.real ({ω | X ω < a} ∩ {ω | V ω < b}) =
      μ.real {ω | X ω < a} * μ.real {ω | V ω < b}) : IndepFun X V μ := by
  let cuts (W : Ω → ℝ) (a : ℝ) := {ω | W ω < a}
  have hpi (W : Ω → ℝ) : IsPiSystem (range (cuts W)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    refine ⟨min a b, ?_⟩
    ext ω
    show W ω < min a b ↔ W ω < a ∧ W ω < b
    exact lt_min_iff
  have hm {W : Ω → ℝ} (hW : Measurable W) : ∀ s ∈ range (cuts W), MeasurableSet s := by
    rintro _ ⟨a, rfl⟩
    exact measurableSet_lt hW measurable_const
  have hi : IndepSets (range (cuts X)) (range (cuts V)) μ := by
    rw [indepSets_iff_singleton_indepSets]
    rintro _ ⟨a, rfl⟩
    have hh : ∀ t ∈ range (cuts V), IndepSets {cuts X a} {t} μ := by
      rintro _ ⟨b, rfl⟩
      rw [indepSets_singleton_iff, ← ofReal_measureReal (s := cuts X a ∩ cuts V b)]
      change ENNReal.ofReal (μ.real (cuts X a ∩ cuts V b)) = _
      rw [hfactor a b, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
    have hsym : ∀ t ∈ range (cuts V), IndepSets {t} {cuts X a} μ :=
      fun t ht => (hh t ht).symm
    exact (indepSets_iff_singleton_indepSets.2 hsym).symm
  have hgen (W : Ω → ℝ) :
      MeasurableSpace.comap W (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom (range (cuts W)) := by
    have hb : (inferInstance : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
    rw [hb, borel_eq_generateFrom_Iio, MeasurableSpace.comap_generateFrom]
    rw [← range_comp]
    rfl
  have hi' := hi.indep' (hm hX) (hm hV) (hpi X) (hpi V)
  rw [← hgen X, ← hgen V] at hi'
  apply indepFun_iff_measure_inter_preimage_eq_mul.2
  intro s t hs ht
  exact ((indep_iff_forall_indepSet μ).1 hi' _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩).measure_inter_eq_mul

/-- On each of the three level events, rescale the original uniform coordinate
to obtain a uniform variable independent of the witness. -/
theorem independent_of_cuts {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hUm : Measurable U) (hU : ∀ a ∈ Icc (0:ℝ) 1, μ.real {ω | U ω < a} = a)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    ∃ V : Ω → ℝ, Measurable V ∧
      (∀ a ∈ Icc (0:ℝ) 1, μ.real {ω | V ω < a} = a) ∧
      IndepFun (layerWitness {ω | U ω < c} {ω | U ω < d}) V μ := by
  let A (a : ℝ) : Set Ω := {ω | U ω < a}
  have hAm (a : ℝ) : MeasurableSet (A a) := measurableSet_lt hUm measurable_const
  have hAmono : Monotone A := fun _ _ hab _ hω => lt_of_lt_of_le hω hab
  have hA0 : μ (A 0) = 0 := by
    rw [← ofReal_measureReal, hU 0 (by simp), ENNReal.ofReal_zero]
  have hA1 : μ ((A 1)ᶜ) = 0 := by
    rw [prob_compl_eq_zero_iff (hAm 1), ← ofReal_measureReal, hU 1 (by simp), ENNReal.ofReal_one]
  have hgood : ∀ᵐ ω ∂μ, 0 ≤ U ω ∧ U ω < 1 := by
    have hg₀ : ∀ᵐ ω ∂μ, ¬ U ω < 0 := by
      rw [ae_iff]
      simpa only [not_not] using hA0
    have hg₁ : ∀ᵐ ω ∂μ, U ω < 1 := by
      rw [ae_iff]
      exact hA1
    filter_upwards [hg₀, hg₁] with ω h₀ h₁
    exact ⟨le_of_not_gt h₀, h₁⟩
  let V (ω : Ω) : ℝ :=
    if U ω < c then U ω / c
    else if U ω < d then (U ω - c) / (d - c)
    else (U ω - d) / (1 - d)
  have hVm : Measurable V := Measurable.ite (hAm c) (hUm.div_const c)
    (Measurable.ite (hAm d) ((hUm.sub_const c).div_const (d - c))
      ((hUm.sub_const d).div_const (1 - d)))
  have hb₀ : ∀ᵐ ω ∂μ, 0 ≤ V ω ∧ V ω < 1 := by
    filter_upwards [hgood] with ω hω
    dsimp only [V]
    split_ifs with h₁ h₂
    · have hcp : 0 < c := hω.1.trans_lt h₁
      exact ⟨div_nonneg hω.1 hcp.le, (div_lt_one hcp).2 h₁⟩
    · have hdp : 0 < d - c := by linarith [le_of_not_gt h₁]
      exact ⟨div_nonneg (sub_nonneg.2 (le_of_not_gt h₁)) hdp.le, (div_lt_one hdp).2 (by linarith)⟩
    · have hdp : 0 < 1 - d := by linarith [le_of_not_gt h₂, hω.2]
      exact ⟨div_nonneg (sub_nonneg.2 (le_of_not_gt h₂)) hdp.le,
        (div_lt_one hdp).2 (by linarith [hω.2])⟩
  let B (a : ℝ) : Set Ω := {ω | V ω < a}
  have hBm (a : ℝ) : MeasurableSet (B a) := measurableSet_lt hVm measurable_const
  have hpiece {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
      (hformula : ∀ ω ∈ A r \ A l, V ω = (U ω - l) / (r - l))
      {a : ℝ} (ha : a ∈ Icc 0 1) :
      μ.real ((A r \ A l) ∩ B a) = (r - l) * a := by
    set q := l + (r - l) * a with hq
    have hlq : l ≤ q := by nlinarith [ha.1, sub_nonneg.2 hlr]
    have hqr : q ≤ r := by
      have := mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.2 hlr)
      linarith
    have heq : (A r \ A l) ∩ B a = A q \ A l := by
      ext ω
      change ((U ω < r ∧ ¬ U ω < l) ∧ V ω < a) ↔ U ω < q ∧ ¬ U ω < l
      constructor
      · rintro ⟨⟨hur, hul⟩, huv⟩
        have hpos : 0 < r - l := by linarith [le_of_not_gt hul]
        rw [hformula _ ⟨hur, hul⟩, div_lt_iff₀ hpos] at huv
        exact ⟨by linarith, hul⟩
      · rintro ⟨huq, hul⟩
        have hur := huq.trans_le hqr
        have hpos : 0 < r - l := by linarith [le_of_not_gt hul]
        refine ⟨⟨hur, hul⟩, ?_⟩
        rw [hformula _ ⟨hur, hul⟩, div_lt_iff₀ hpos]
        linarith
    rw [heq, measureReal_sdiff (hAmono hlq) (hAm l), hU q ⟨hl.trans hlq, hqr.trans hr⟩,
      hU l ⟨hl, hlr.trans hr⟩]
    linarith
  have hC {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : μ.real (A c ∩ B a) = c * a := by
    have heq : A c ∩ B a =ᵐ[μ] (A c \ A 0) ∩ B a := by
      filter_upwards [hgood] with ω hω
      simp only [mem_inter_iff, mem_sdiff, A, mem_setOf_eq, not_lt, hω.1, and_true]
    rw [measureReal_congr heq, hpiece le_rfl hc (hcd.trans hd) _ ha, sub_zero]
    intro ω hω
    simp [V, (show U ω < c from hω.1)]
  have hD {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : μ.real (A d ∩ B a) = d * a := by
    have heq : A d ∩ B a = (A d \ A c) ∩ B a ∪ A c ∩ B a := by
      ext ω
      have hsub : ω ∈ A c → ω ∈ A d := fun hω' => hAmono hcd hω'
      simp only [mem_inter_iff, mem_union, mem_sdiff]
      tauto
    have hdis : Disjoint ((A d \ A c) ∩ B a) (A c ∩ B a) :=
      disjoint_left.2 fun _ h₁ h₂ => h₁.1.2 h₂.1
    rw [heq, measureReal_union hdis ((hAm c).inter (hBm a)), hC ha,
      hpiece hc hcd hd _ ha]
    · ring
    · intro ω hω
      simp [V, (show ¬ U ω < c from hω.2), (show U ω < d from hω.1)]
  have hB (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : μ.real (B a) = a := by
    have heq : B a =ᵐ[μ] (A 1 \ A d) ∩ B a ∪ A d ∩ B a := by
      filter_upwards [hgood] with ω hω
      simp only [mem_inter_iff, mem_union, mem_sdiff, A, mem_setOf_eq, hω.2, true_and]
      exact propext (by tauto)
    have hdis : Disjoint ((A 1 \ A d) ∩ B a) (A d ∩ B a) :=
      disjoint_left.2 fun _ h₁ h₂ => h₁.1.2 h₂.1
    rw [measureReal_congr heq, measureReal_union hdis ((hAm d).inter (hBm a)), hD ha,
      hpiece (hc.trans hcd) hd le_rfl _ ha]
    · ring
    · intro ω hω
      have hnd : ¬ U ω < d := hω.2
      have hnc : ¬ U ω < c := fun hc' => hnd (hc'.trans_le hcd)
      simp [V, hnc, hnd]
  refine ⟨V, hVm, hB, ?_⟩
  let X := layerWitness (A c) (A d)
  have hXm : Measurable X :=
    (measurable_const.indicator (hAm d)).add (measurable_const.indicator (hAm c))
  apply indep_of_real_cuts hXm hVm
  intro x a
  change μ.real ({ω | X ω < x} ∩ B a) = μ.real {ω | X ω < x} * μ.real (B a)
  by_cases ha0 : a < 0
  · have hnull : B a =ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [hb₀] with ω hω
      simp [B, not_lt.mpr (ha0.le.trans hω.1)]
    have hinter : ({ω | X ω < x} ∩ B a) =ᵐ[μ] ({ω | X ω < x} ∩ ∅) := by
      filter_upwards [hnull] with ω hω
      exact propext (and_congr_right (fun _ => Iff.of_eq hω))
    rw [measureReal_congr hnull, measureReal_congr hinter]
    simp
  by_cases ha1 : a ≤ 1
  swap
  · have hfull : B a =ᵐ[μ] (univ : Set Ω) := by
      filter_upwards [hb₀] with ω hω
      simp [B, hω.2.trans (lt_of_not_ge ha1)]
    have hinter : ({ω | X ω < x} ∩ B a) =ᵐ[μ] ({ω | X ω < x} ∩ univ) := by
      filter_upwards [hfull] with ω hω
      exact propext (and_congr_right (fun _ => Iff.of_eq hω))
    rw [measureReal_congr hfull, measureReal_congr hinter]
    simp
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨le_of_not_gt ha0, ha1⟩
  have hcut (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) (hcut' : μ.real (A b ∩ B a) = b * a) :
      μ.real ((A b)ᶜ ∩ B a) = μ.real ((A b)ᶜ) * μ.real (B a) := by
    have heq : (A b)ᶜ ∩ B a = B a \ (A b ∩ B a) := by
      ext ω
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
      tauto
    rw [heq, measureReal_sdiff inter_subset_right ((hAm b).inter (hBm a)), hcut',
      measureReal_compl (hAm b), hB _ ha, hU _ hb]
    have hone : μ.real (univ : Set Ω) = 1 := by simp
    rw [hone]
    ring
  by_cases hx0 : x ≤ 0
  · have heq : {ω | X ω < x} = ∅ := by
      ext ω
      have hn : 0 ≤ X ω := add_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      simp [not_lt.mpr (hx0.trans hn)]
    rw [heq]
    simp
  by_cases hx1 : x ≤ 1
  · have heq : {ω | X ω < x} = (A d)ᶜ := by
      ext ω
      change X ω < x ↔ ¬ ω ∈ A d
      by_cases hD : ω ∈ A d
      · by_cases hC : ω ∈ A c <;>
          simp [X, layerWitness, hD, hC, not_lt.mpr hx1, not_lt.mpr (hx1.trans (by norm_num : (1:ℝ) ≤ 1 + 1))]
      · have hC : ω ∉ A c := fun hc' => hD (hAmono hcd hc')
        simp [X, layerWitness, hD, hC, lt_of_not_ge hx0]
    rw [heq]
    exact hcut d ⟨hc.trans hcd, hd⟩ (hD ha)
  by_cases hx2 : x ≤ 2
  · have heq : {ω | X ω < x} = (A c)ᶜ := by
      ext ω
      change X ω < x ↔ ¬ ω ∈ A c
      by_cases hC : ω ∈ A c
      · have hD : ω ∈ A d := hAmono hcd hC
        simp [X, layerWitness, hD, hC, show ¬ (1:ℝ) + 1 < x by linarith]
      · by_cases hD : ω ∈ A d <;>
          simp [X, layerWitness, hD, hC, lt_of_not_ge hx1, lt_of_not_ge hx0]
    rw [heq]
    exact hcut c ⟨hc, hcd.trans hd⟩ (hC ha)
  · have heq : {ω | X ω < x} = univ := by
      ext ω
      by_cases hC : ω ∈ A c <;> by_cases hD : ω ∈ A d <;>
        simp [X, layerWitness, hD, hC, lt_of_not_ge hx1, lt_of_not_ge hx0,
          show (1:ℝ) + 1 < x by linarith [lt_of_not_ge hx2]]
    rw [heq]
    simp

end LayerNec
