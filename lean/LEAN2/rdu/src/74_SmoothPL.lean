namespace LPB1

/-- Piecewise linear on `[0,1]`: there is a finite set `B` of break points such that on every closed
interval of `[0,1]` whose interior contains no point of `B` the function is affine. -/
def PLon01 (f : ℝ → ℝ) : Prop :=
  ∃ B : Finset ℝ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ x ∈ B, x ∉ Set.Ioo a b) →
    ∃ α β : ℝ, ∀ t ∈ Set.Icc a b, f t = α + β * t

lemma PLon01.of_B {f : ℝ → ℝ} (B : Finset ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ x ∈ B, x ∉ Set.Ioo a b) →
      ∃ α β : ℝ, ∀ t ∈ Set.Icc a b, f t = α + β * t) : PLon01 f := ⟨B, h⟩

lemma PLon01.combo {f g : ℝ → ℝ} (hf : PLon01 f) (hg : PLon01 g) (c d : ℝ) :
    PLon01 (fun s => c * f s + d * g s) := by
  classical
  obtain ⟨B1, h1⟩ := hf
  obtain ⟨B2, h2⟩ := hg
  refine ⟨B1 ∪ B2, fun a b ha hab hb hB => ?_⟩
  obtain ⟨α1, β1, e1⟩ := h1 a b ha hab hb (fun x hx => hB x (Finset.mem_union_left _ hx))
  obtain ⟨α2, β2, e2⟩ := h2 a b ha hab hb (fun x hx => hB x (Finset.mem_union_right _ hx))
  refine ⟨c * α1 + d * α2, c * β1 + d * β2, fun t ht => ?_⟩
  show c * f t + d * g t = _
  rw [e1 t ht, e2 t ht]; ring

lemma PLon01.of_affine (α β : ℝ) : PLon01 (fun s => α + β * s) :=
  ⟨∅, fun a b _ _ _ _ => ⟨α, β, fun t _ => rfl⟩⟩

/-- A step weighting extended by `0` below and `1` above. -/
lemma ext01_step (h : ℝ → ℝ) (J : ℕ) (τs γs : ℕ → ℝ) (hτs : ∀ j < J, 0 < τs j ∧ τs j ≤ 1)
    (hstep : ∀ s ∈ Set.Icc (0:ℝ) 1, h s = ∑ j ∈ Finset.range J, if τs j ≤ s then γs j else 0)
    (h1 : h 1 = 1) (r : ℝ) :
    ext01 h r = ∑ j ∈ Finset.range J, if τs j ≤ r then γs j else 0 := by
  have hsum : ∑ j ∈ Finset.range J, γs j = 1 := by
    rw [← h1, hstep 1 ⟨zero_le_one, le_rfl⟩]
    exact Finset.sum_congr rfl (fun j hj => by rw [if_pos (hτs j (Finset.mem_range.1 hj)).2])
  unfold ext01
  split_ifs with a b
  · exact (Finset.sum_eq_zero (fun j hj => by
      rw [if_neg (not_le.2 (lt_trans a (hτs j (Finset.mem_range.1 hj)).1))])).symm
  · exact hstep r ⟨not_lt.1 a, b⟩
  · rw [← hsum]
    exact Finset.sum_congr rfl (fun j hj => by
      rw [if_pos (le_trans (hτs j (Finset.mem_range.1 hj)).2 (not_le.1 b).le)]) |>.symm

lemma integral_const_on {f : ℝ → ℝ} {a t c : ℝ} (hat : a ≤ t) (h : ∀ r ∈ Set.Ioo a t, f r = c) :
    ∫ r in a..t, f r = c * (t - a) := by
  have : ∫ r in a..t, f r = ∫ r in a..t, c := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton t).ae_notMem MeasureTheory.volume] with x hx hxm
    rw [Set.uIoc_of_le hat] at hxm
    exact h x ⟨hxm.1, lt_of_le_of_ne hxm.2 (fun e => hx (e ▸ rfl))⟩
  rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The moving average of a step function is affine between break points. -/
lemma avg_step_affine (h : ℝ → ℝ) (hw : IsWeighting h) (J : ℕ) (τs γs : ℕ → ℝ)
    (hτs : ∀ j < J, 0 < τs j ∧ τs j ≤ 1)
    (hstep : ∀ s ∈ Set.Icc (0:ℝ) 1, h s = ∑ j ∈ Finset.range J, if τs j ≤ s then γs j else 0)
    {η : ℝ} (hη : 0 < η) (a b : ℝ) (hab : a ≤ b)
    (hB : ∀ j < J, τs j ∉ Set.Ioo a b ∧ τs j + η ∉ Set.Ioo a b) :
    ∃ α β : ℝ, ∀ t ∈ Set.Icc a b, avg (ext01 h) η t = α + β * t := by
  have hE := ext01_step h J τs γs hτs hstep hw.2.2.1
  have hmono := ext01_mono hw
  have hint : ∀ x y, IntervalIntegrable (ext01 h) MeasureTheory.volume x y :=
    fun x y => hmono.intervalIntegrable
  set c1 : ℝ := ∑ j ∈ Finset.range J, if τs j ≤ a then γs j else 0 with hc1
  set c2 : ℝ := ∑ j ∈ Finset.range J, if τs j ≤ a - η then γs j else 0 with hc2
  have f1 : ∀ r ∈ Set.Ioo a b, ext01 h r = c1 := by
    intro r hr
    rw [hE r]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    have nb := (hB j hj').1
    simp only [Set.mem_Ioo, not_and, not_lt] at nb
    by_cases hja : τs j ≤ a
    · rw [if_pos hja, if_pos (by linarith [hr.1])]
    · push Not at hja
      rw [if_neg (not_le.2 hja), if_neg]
      intro hc
      have := nb hja
      linarith [hr.2]
  have f2 : ∀ r ∈ Set.Ioo (a - η) (b - η), ext01 h r = c2 := by
    intro r hr
    rw [hE r]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    have nb := (hB j hj').2
    simp only [Set.mem_Ioo, not_and, not_lt] at nb
    by_cases hja : τs j ≤ a - η
    · rw [if_pos hja, if_pos (by linarith [hr.1])]
    · push Not at hja
      rw [if_neg (not_le.2 hja), if_neg]
      intro hc
      have := nb (by linarith)
      linarith [hr.2]
  set K := ∫ r in (a - η)..a, ext01 h r with hK
  refine ⟨(K - (c1 - c2) * a) / η, (c1 - c2) / η, fun t ht => ?_⟩
  have i1 : ∫ r in a..t, ext01 h r = c1 * (t - a) :=
    integral_const_on ht.1 (fun r hr => f1 r ⟨hr.1, lt_of_lt_of_le hr.2 ht.2⟩)
  have i2 : ∫ r in (a - η)..(t - η), ext01 h r = c2 * (t - a) := by
    have := integral_const_on (f := ext01 h) (a := a - η) (t := t - η) (c := c2)
      (by linarith [ht.1]) (fun r hr => f2 r ⟨hr.1, lt_of_lt_of_le hr.2 (by linarith [ht.2])⟩)
    rw [this]; ring
  have i3 : ∫ r in (a - η)..t, ext01 h r = K + c1 * (t - a) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (a - η) a) (hint a t), i1]
  have i4 : ∫ r in (t - η)..t, ext01 h r = K + (c1 - c2) * (t - a) := by
    rw [← intervalIntegral.integral_interval_sub_left (hint (a - η) t) (hint (a - η) (t - η)), i3, i2]
    ring
  unfold avg
  rw [i4]
  field_simp
  ring

end LPB1
