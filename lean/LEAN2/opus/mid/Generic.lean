import Mathlib

open Set MeasureTheory Filter Topology

namespace DepMidGen

lemma fiber_eq (s x : ℝ) :
    Prod.mk x ⁻¹' {p : ℝ × ℝ | s < p.1 + p.2} = Ioi (s - x) := by
  ext y; simp only [mem_preimage, Set.mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith

lemma fiber_eq' (s y : ℝ) :
    (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | s < p.1 + p.2} = Ioi (s - y) := by
  ext x; simp only [mem_preimage, Set.mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith

lemma sumSet_meas (s : ℝ) : MeasurableSet {p : ℝ × ℝ | s < p.1 + p.2} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- the two-copy tail as an integral of the one-copy tail -/
lemma prod_sum_eq (μ : Measure ℝ) [SFinite μ] (s : ℝ) :
    (μ.prod μ) {p : ℝ × ℝ | s < p.1 + p.2} = ∫⁻ x, μ (Ioi (s - x)) ∂μ := by
  rw [Measure.prod_apply (sumSet_meas s)]
  exact lintegral_congr (fun x => by rw [fiber_eq])

/-- stochastic dominance passes to the sum of two independent copies -/
theorem prod_tail_mono (μ μ' : Measure ℝ) [SFinite μ] [SFinite μ']
    (h : ∀ a, μ (Ioi a) ≤ μ' (Ioi a)) (s : ℝ) :
    (μ.prod μ) {p : ℝ × ℝ | s < p.1 + p.2} ≤ (μ'.prod μ') {p : ℝ × ℝ | s < p.1 + p.2} := by
  calc (μ.prod μ) {p : ℝ × ℝ | s < p.1 + p.2}
      = ∫⁻ x, μ (Ioi (s - x)) ∂μ := prod_sum_eq μ s
    _ ≤ ∫⁻ x, μ' (Ioi (s - x)) ∂μ := lintegral_mono (fun x => h _)
    _ = (μ.prod μ') {p : ℝ × ℝ | s < p.1 + p.2} := by
        rw [Measure.prod_apply (sumSet_meas s)]
        exact lintegral_congr (fun x => by rw [fiber_eq])
    _ = ∫⁻ y, μ (Ioi (s - y)) ∂μ' := by
        rw [Measure.prod_apply_symm (sumSet_meas s)]
        exact lintegral_congr (fun y => by rw [fiber_eq'])
    _ ≤ ∫⁻ y, μ' (Ioi (s - y)) ∂μ' := lintegral_mono (fun y => h _)
    _ = (μ'.prod μ') {p : ℝ × ℝ | s < p.1 + p.2} := (prod_sum_eq μ' s).symm

/-- `μ(a,b] = G a - G b` from the tail function -/
lemma Ioc_eq (μ : Measure ℝ) (G : ℝ → ℝ) (hG : ∀ x, μ (Ioi x) = ENNReal.ofReal (G x))
    {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ G b) :
    μ (Ioc a b) = ENNReal.ofReal (G a - G b) := by
  have hu : μ (Ioi a) = μ (Ioc a b) + μ (Ioi b) := by
    rw [← measure_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Set.Ioc_union_Ioi_eq_Ioi hab]
  rw [ENNReal.ofReal_sub _ hb, ← hG a, ← hG b]
  exact ENNReal.eq_sub_of_add_eq (by rw [hG b]; exact ENNReal.ofReal_ne_top) hu.symm

lemma real_ineq (u : ℝ) (hu : 768 ≤ u) :
    (9/8) / (u/2) ≤ (9/8) / (u-1) * (1 - 1/2) + (9/8) / u * (1/2 - (9/8)/(u-2))
      + 1/2 * ((9/8)/(u-2) - (9/8)/u) + 1 * ((9/8)/u) := by
  have h1 : 0 < u - 2 := by linarith
  have h2 : 0 < u - 1 := by linarith
  have h3 : 0 < u := by linarith
  rw [← sub_nonneg]
  have key : (9/8:ℝ) / (u-1) * (1 - 1/2) + (9/8) / u * (1/2 - (9/8)/(u-2))
      + 1/2 * ((9/8)/(u-2) - (9/8)/u) + 1 * ((9/8)/u) - (9/8)/(u/2)
      = (9/64) * (3*u - 7) / (u * (u-1) * (u-2)) := by
    field_simp; ring
  rw [key]
  apply div_nonneg
  · nlinarith
  · positivity

/-- pointwise lower bound of the fibre tail by a step function -/
lemma step_le (μ : Measure ℝ) (u : ℝ) (hu : 768 ≤ u) (x : ℝ) :
    (Ioc (1:ℝ) 2).indicator (fun _ => μ (Ioi (u-1))) x
      + (Ioc (2:ℝ) (u-2)).indicator (fun _ => μ (Ioi u)) x
      + (Ioc (u-2) u).indicator (fun _ => μ (Ioi (2:ℝ))) x
      + (Ioi u).indicator (fun _ => μ (Ioi (1:ℝ))) x ≤ μ (Ioi (u - x)) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [show u < x from h])]
    simp
  rcases le_or_gt x 2 with hx2 | hx2
  · rw [indicator_of_mem (show x ∈ Ioc (1:ℝ) 2 from ⟨hx1, hx2⟩),
      indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [show u < x from h])]
    simp only [add_zero]
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  rcases le_or_gt x (u-2) with hx3 | hx3
  · rw [indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_mem (show x ∈ Ioc (2:ℝ) (u-2) from ⟨hx2, hx3⟩),
      indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [show u < x from h])]
    simp only [add_zero, zero_add]
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  rcases le_or_gt x u with hx4 | hx4
  · rw [indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_mem (show x ∈ Ioc (u-2) u from ⟨hx3, hx4⟩),
      indicator_of_notMem (fun h => by linarith [show u < x from h])]
    simp only [add_zero, zero_add]
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  · rw [indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_mem (show x ∈ Ioi u from hx4)]
    simp only [zero_add]
    exact measure_mono (Ioi_subset_Ioi (by linarith))

/-- **Large-t midpoint estimate.** If the one-copy tail `G` has `G 1 = 1`, `G 2 = 1/2` and
`G x = (9/8)/x` for `x >= 384`, then for `u >= 768`,
`P(X1 + X2 > u) >= (9/8)/(u/2) = G(u/2)`. -/
theorem big_t (μ : Measure ℝ) [SFinite μ] (G : ℝ → ℝ)
    (hG : ∀ x, μ (Ioi x) = ENNReal.ofReal (G x)) (h1 : G 1 = 1) (h2 : G 2 = 1/2)
    (hc : ∀ x, 384 ≤ x → G x = (9/8) / x) (u : ℝ) (hu : 768 ≤ u) :
    ENNReal.ofReal ((9/8) / (u/2)) ≤ (μ.prod μ) {p : ℝ × ℝ | u < p.1 + p.2} := by
  rw [prod_sum_eq]
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  have hu2 : 0 < u - 2 := by linarith
  have hm : ∀ (s : Set ℝ) (hs : MeasurableSet s) (c : ENNReal),
      Measurable (s.indicator (fun _ : ℝ => c)) := fun s hs c => measurable_const.indicator hs
  have hint : ∫⁻ x, ((Ioc (1:ℝ) 2).indicator (fun _ => μ (Ioi (u-1))) x
      + (Ioc (2:ℝ) (u-2)).indicator (fun _ => μ (Ioi u)) x
      + (Ioc (u-2) u).indicator (fun _ => μ (Ioi (2:ℝ))) x
      + (Ioi u).indicator (fun _ => μ (Ioi (1:ℝ))) x) ∂μ
      = μ (Ioi (u-1)) * μ (Ioc (1:ℝ) 2) + μ (Ioi u) * μ (Ioc (2:ℝ) (u-2))
        + μ (Ioi (2:ℝ)) * μ (Ioc (u-2) u) + μ (Ioi (1:ℝ)) * μ (Ioi u) := by
    rw [lintegral_add_right _ (hm _ measurableSet_Ioi _),
      lintegral_add_right _ (hm _ measurableSet_Ioc _),
      lintegral_add_right _ (hm _ measurableSet_Ioc _),
      lintegral_indicator_const measurableSet_Ioc, lintegral_indicator_const measurableSet_Ioc,
      lintegral_indicator_const measurableSet_Ioc, lintegral_indicator_const measurableSet_Ioi]
  have v1 : μ (Ioi (u-1)) = ENNReal.ofReal ((9/8) / (u-1)) := by
    rw [hG, hc _ (by linarith)]
  have v2 : μ (Ioi u) = ENNReal.ofReal ((9/8) / u) := by rw [hG, hc _ (by linarith)]
  have v3 : μ (Ioi (2:ℝ)) = ENNReal.ofReal (1/2) := by rw [hG, h2]
  have v4 : μ (Ioi (1:ℝ)) = ENNReal.ofReal 1 := by rw [hG, h1]
  have w1 : μ (Ioc (1:ℝ) 2) = ENNReal.ofReal (1 - 1/2) := by
    rw [Ioc_eq μ G hG (by norm_num) (by rw [h2]; norm_num), h1, h2]
  have w2 : μ (Ioc (2:ℝ) (u-2)) = ENNReal.ofReal (1/2 - (9/8)/(u-2)) := by
    rw [Ioc_eq μ G hG (by linarith) (by rw [hc _ (by linarith)]; positivity), h2,
      hc _ (by linarith)]
  have w3 : μ (Ioc (u-2) u) = ENNReal.ofReal ((9/8)/(u-2) - (9/8)/u) := by
    rw [Ioc_eq μ G hG (by linarith) (by rw [hc _ (by linarith)]; positivity),
      hc _ (by linarith), hc _ (by linarith)]
  set a := (9/8:ℝ) / (u-1) * (1 - 1/2)
  set b := (9/8:ℝ) / u * (1/2 - (9/8)/(u-2))
  set c := (1/2:ℝ) * ((9/8)/(u-2) - (9/8)/u)
  set d := (1:ℝ) * ((9/8)/u)
  have e1 := ENNReal.ofReal_add_le (p := a + b + c) (q := d)
  have e2 := ENNReal.ofReal_add_le (p := a + b) (q := c)
  have e3 := ENNReal.ofReal_add_le (p := a) (q := b)
  calc ENNReal.ofReal ((9/8) / (u/2)) ≤ ENNReal.ofReal (a + b + c + d) :=
        ENNReal.ofReal_le_ofReal (real_ineq u hu)
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d :=
        e1.trans (add_le_add (e2.trans (add_le_add e3 le_rfl)) le_rfl)
    _ = μ (Ioi (u-1)) * μ (Ioc (1:ℝ) 2) + μ (Ioi u) * μ (Ioc (2:ℝ) (u-2))
        + μ (Ioi (2:ℝ)) * μ (Ioc (u-2) u) + μ (Ioi (1:ℝ)) * μ (Ioi u) := by
        rw [v1, v2, v3, v4, w1, w2, w3, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := hint.symm
    _ ≤ ∫⁻ x, μ (Ioi (u - x)) ∂μ := lintegral_mono (fun x => step_le μ u hu x)

end DepMidGen
