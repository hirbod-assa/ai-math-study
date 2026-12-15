/-
eq:rdu:sing. The claim excludes singular prices for pointwise nonnegative
endowments and almost-sure clearing. REFUTED when the endowment allocation
also clears only almost surely, as in the document's general convention.
P is uniform Lebesgue probability on (0,1], Q=(P+delta_2)/2. Both agents
receive the same endowment and demand Y=1/2 off {2}, zero at 2.
The distortion utility uses w(p)=p, so layer cake gives the expectation.
Both agents have positive wealth P-a.s. and can afford no improvement.
The missing requirement in the written proof is total endowment one
Q-a.s. (pointwise total endowment one would suffice for that step).
-/
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
namespace EqRduSing

noncomputable def P : Measure ℝ := volume.restrict (Ioc 0 1)
noncomputable def Q : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (P + Measure.dirac 2)
noncomputable def Y (x : ℝ) : ℝ := if x = 2 then 0 else 1/2

noncomputable def utility (Z : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), P.real {x | t < Z x}

theorem atomless :
    ∀ s : Set ℝ, MeasurableSet s → 0 < P s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < P t ∧ P t < P s := by
  intro s hs hp
  have hp1 : P univ = 1 := by norm_num [P,Real.volume_Ioc]
  let : IsProbabilityMeasure P := ⟨hp1⟩
  let f (x : ℝ) := P.real (s ∩ Iic x)
  have fmono : Monotone f := fun a b hab =>
    measureReal_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hab))
  have fdiff {a b : ℝ} (hab : a ≤ b) : f b - f a ≤ b - a := by
    have hu : (s ∩ Iic a) ∪ (s ∩ Ioc a b) = s ∩ Iic b := by
      ext x
      simp only [mem_union,mem_inter_iff,mem_Iic,mem_Ioc]
      constructor
      · rintro (⟨hx,hxa⟩ | ⟨hx,_,hxb⟩)
        · exact ⟨hx,hxa.trans hab⟩
        · exact ⟨hx,hxb⟩
      · intro hx
        by_cases h : x ≤ a
        · exact Or.inl ⟨hx.1,h⟩
        · exact Or.inr ⟨hx.1,lt_of_not_ge h,hx.2⟩
    have hdis : Disjoint (s ∩ Iic a) (s ∩ Ioc a b) :=
      disjoint_left.mpr fun _ h₁ h₂ => h₂.2.1.not_ge h₁.2
    have he := measureReal_union (μ := P) hdis (hs.inter measurableSet_Ioc)
    rw [hu] at he
    have hle : P.real (s ∩ Ioc a b) ≤ b-a := by
      rw [P,measureReal_restrict_apply (hs.inter measurableSet_Ioc)]
      calc
        _ ≤ volume.real (Ioc a b) :=
          measureReal_mono (fun x hx => hx.1.2) (by simp [Real.volume_Ioc])
        _ = _ := by simp [measureReal_def, Real.volume_Ioc,sub_nonneg.mpr hab]
    change f b = f a + _ at he
    linarith
  have hf : Continuous f := by
    apply (show LipschitzWith 1 f from ?_).continuous
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rcases le_total a b with h | h
    · rw [dist_comm (f a), dist_comm a, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (fmono h)), abs_of_nonneg (sub_nonneg.mpr h)]
      simpa using fdiff h
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (fmono h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      simpa using fdiff h
  have h0 : f 0 = 0 := by
    have he : (s ∩ Iic 0) ∩ Ioc (0 : ℝ) 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx => hx.2.1.not_ge hx.1.2
    dsimp [f]
    rw [P,measureReal_restrict_apply (hs.inter measurableSet_Iic),he]
    simp
  have h1 : f 1 = P.real s := by
    have he : (s ∩ Iic 1) ∩ Ioc (0 : ℝ) 1 = s ∩ Ioc (0 : ℝ) 1 := by
      ext x
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2⟩⟩
    dsimp [f]
    rw [P,measureReal_restrict_apply (hs.inter measurableSet_Iic),
      measureReal_restrict_apply hs,he]
  have hpos : 0 < P.real s := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hhalf : P.real s / 2 ∈ Icc (f 0) (f 1) := by
    rw [h0,h1]
    constructor <;> linarith
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf.continuousOn hhalf
  refine ⟨s ∩ Iic x, inter_subset_left,hs.inter measurableSet_Iic,?_,?_⟩
  · have hh : 0 < P.real (s ∩ Iic x) := by change 0 < f x; rw [hx]; positivity
    by_contra hn
    simp [measureReal_def,show P (s ∩ Iic x) = 0 from le_antisymm (not_lt.mp hn) bot_le] at hh
  · apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change f x < P.real s
    rw [hx]
    linarith

theorem singular_price_counterexample :
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ ¬ Q ≪ P ∧
    Measurable Y ∧ (∀ x, 0 ≤ Y x ∧ Y x ≤ 1) ∧
    (∀ᵐ x ∂P, Y x + Y x = 1 ∧ 0 < Y x) ∧
    ∀ Z : ℝ → ℝ, Measurable Z → (∀ x, 0 ≤ Z x ∧ Z x ≤ 1) →
      (∫ x, Z x ∂Q) ≤ (∫ x, Y x ∂Q) → utility Z ≤ utility Y := by
  have hP : P univ = 1 := by norm_num [P,Real.volume_Ioc]
  have hQ : Q univ = 1 := by
    simp [Q,hP]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_inv]
  let : IsProbabilityMeasure P := ⟨hP⟩
  let : IsProbabilityMeasure Q := ⟨hQ⟩
  have hnull : P {2} = 0 := by simp [P]
  have hy : Measurable Y :=
    Measurable.ite (measurableSet_singleton (2 : ℝ)) measurable_const measurable_const
  have hyb (x) : 0 ≤ Y x ∧ Y x ≤ 1 := by unfold Y; split <;> norm_num
  have hya : ∀ᵐ x ∂P, x ≠ (2 : ℝ) := by
    simpa [ae_iff] using hnull
  refine ⟨inferInstance,inferInstance,?_,hy,hyb,?_,?_⟩
  · intro hac
    have hz := hac hnull
    simp [Q,hnull] at hz
  · filter_upwards [hya] with x hx
    norm_num [Y,hx]
  · intro Z hZ hZb hcost
    have hbound (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
        ∀ μ : Measure ℝ, [IsFiniteMeasure μ] → Integrable f μ := by
      intro μ _
      exact Integrable.of_bound hf.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
          exact (hb x).2)
    have hformula (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
        (∫ x, f x ∂Q) = (2 : ℝ)⁻¹ * ((∫ x, f x ∂P) + f 2) := by
      rw [Q,integral_smul_measure,integral_add_measure (hbound f hf hb P)
        (hbound f hf hb (Measure.dirac 2)),integral_dirac]
      simp
    rw [hformula Z hZ hZb,hformula Y hy hyb] at hcost
    rw [utility,utility,← (hbound Z hZ hZb P).integral_eq_integral_meas_lt
      (Eventually.of_forall fun x => (hZb x).1),
      ← (hbound Y hy hyb P).integral_eq_integral_meas_lt
      (Eventually.of_forall fun x => (hyb x).1)]
    have hy2 : Y 2 = 0 := by simp [Y]
    linarith [hZb 2 |>.1]

#print axioms atomless
#print axioms singular_price_counterexample
end EqRduSing
