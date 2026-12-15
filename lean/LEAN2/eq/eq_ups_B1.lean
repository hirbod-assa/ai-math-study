/-
eq:ups:B1 (Example "K not convex, three distortion agents, constant wealth").

Claim (APPROACH/claims/eq.tex): X ≡ 1, three distortion agents with the S-shaped weighting function
w_S(s) = 0 on [0,2/5], 10(s-2/5) on [2/5,1/2], 1 on [1/2,1]. The utility vectors (1/2,1/2,1) and
(1,1/2,1/2) are attainable, but their midpoint (3/4,1/2,3/4) is not in K(1).

Lean objects (EqBase): `rho μ w Y` = ∫_0^∞ w(P(Y>t)) dt; `IsAlloc μ X Y` (measurable, ≥ 0, Σ = X
pointwise); `UPS`, `Kset` = UPS - R^3_+. `wS` below is w_S (as a function on ℝ; only [0,1] matters).

Theorems:
* `wS_weight`         : w_S is a weighting function.
* `attain_left/right` : on ANY probability space carrying an event E with P(E) = 1/2 (every atomless
                        space does), (1/2,1/2,1) and (1,1/2,1/2) lie in UPS(1).
* `midpoint_not_in_K` : on ANY probability space, (3/4,1/2,3/4) ∉ K(1). (Atomlessness is not needed for
                        this half; the statement is therefore slightly stronger than the claim.)
Differences: none beyond the pointwise convention for allocations (see EqBase).
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqUpsB1

noncomputable def wS (s : ℝ) : ℝ :=
  if s ≤ 2/5 then 0 else if s ≤ 1/2 then 10 * (s - 2/5) else 1

lemma wS_weight : IsWeight wS where
  mono := by
    intro a _ b _ hab
    unfold wS
    split_ifs <;> linarith
  zero := by norm_num [wS]
  one := by norm_num [wS]

lemma wS_le_one (s : ℝ) : wS s ≤ 1 := by unfold wS; split_ifs <;> linarith

lemma wS_zero_of_le {s : ℝ} (hs : s ≤ 2/5) : wS s = 0 := by simp [wS, hs]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Key step: if `ρ_{w_S}(Y) ≥ m` with `0 ≤ Y ≤ 1` and `0 ≤ m - δ ≤ 1`, `δ > 0`, then
`P(Y > m - δ) > 2/5`. -/
lemma surv_gt_of_rho_ge {Y : Ω → ℝ} {m δ : ℝ} (hY1 : ∀ ω, Y ω ≤ 1) (hδ : 0 < δ)
    (hm0 : 0 ≤ m - δ) (hm1 : m - δ ≤ 1) (hρ : m ≤ rho μ wS Y) : 2/5 < surv μ Y (m - δ) := by
  by_contra hcon
  rw [not_lt] at hcon
  rw [rho_eq_interval wS_weight.zero zero_le_one hY1] at hρ
  have hint := fun a b =>
    (wsurv_antitone (μ := μ) wS_weight Y).intervalIntegrable (μ := volume) (a := a) (b := b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (m - δ)) (hint (m - δ) 1)] at hρ
  have h1 : ∫ t in (0:ℝ)..(m - δ), wS (surv μ Y t) ≤ ∫ t in (0:ℝ)..(m - δ), (1:ℝ) :=
    intervalIntegral.integral_mono_on hm0 (hint _ _) intervalIntegrable_const
      (fun t _ => wS_le_one _)
  have h2 : ∫ t in (m - δ)..1, wS (surv μ Y t) = ∫ t in (m - δ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hm1] at ht
    exact wS_zero_of_le (le_trans (surv_antitone Y ht.1) hcon)
  rw [h2, intervalIntegral.integral_const, smul_zero, add_zero] at hρ
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  linarith

/-- the midpoint `(3/4,1/2,3/4)` is not in `K(1)`, on any probability space -/
theorem midpoint_not_in_K : (![3/4, 1/2, 3/4] : Fin 3 → ℝ) ∉ Kset μ wS (fun _ => (1:ℝ)) := by
  rintro ⟨u, ⟨Y, ⟨hm, hnn, hsum⟩, hu⟩, hle⟩
  have hY1 : ∀ i ω, Y i ω ≤ 1 := by
    intro i ω
    have := hsum ω
    simp only [Fin.sum_univ_three] at this
    fin_cases i <;> simp <;> linarith [hnn 0 ω, hnn 1 ω, hnn 2 ω]
  have hρ : ∀ i, (![3/4, 1/2, 3/4] : Fin 3 → ℝ) i ≤ rho μ wS (Y i) := fun i => (hle i).trans (hu i).le
  -- thresholds with δ = 1/16
  have s0 := surv_gt_of_rho_ge (μ := μ) (hY1 0) (show (0:ℝ) < 1/16 by norm_num) (by norm_num)
    (by norm_num) (hρ 0)
  have s1 := surv_gt_of_rho_ge (μ := μ) (hY1 1) (show (0:ℝ) < 1/16 by norm_num) (by norm_num)
    (by norm_num) (hρ 1)
  have s2 := surv_gt_of_rho_ge (μ := μ) (hY1 2) (show (0:ℝ) < 1/16 by norm_num) (by norm_num)
    (by norm_num) (hρ 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at s0 s1 s2
  norm_num at s0 s1 s2
  unfold surv at s0 s1 s2
  set E0 := {ω | (11:ℝ)/16 < Y 0 ω}
  set E1 := {ω | (7:ℝ)/16 < Y 1 ω}
  set E2 := {ω | (11:ℝ)/16 < Y 2 ω}
  have mE1 : MeasurableSet E1 := measurableSet_lt measurable_const (hm 1)
  have mE2 : MeasurableSet E2 := measurableSet_lt measurable_const (hm 2)
  have sumω : ∀ ω, Y 0 ω + Y 1 ω + Y 2 ω = 1 := fun ω => by
    have := hsum ω; simpa [Fin.sum_univ_three] using this
  have d01 : Disjoint E0 E1 := by
    rw [Set.disjoint_left]; intro ω h0 h1
    simp only [E0, E1, mem_ofPred_eq] at h0 h1; linarith [sumω ω, hnn 2 ω]
  have d02 : Disjoint E0 E2 := by
    rw [Set.disjoint_left]; intro ω h0 h2
    simp only [E0, E2, mem_ofPred_eq] at h0 h2; linarith [sumω ω, hnn 1 ω]
  have d12 : Disjoint E1 E2 := by
    rw [Set.disjoint_left]; intro ω h1 h2
    simp only [E1, E2, mem_ofPred_eq] at h1 h2; linarith [sumω ω, hnn 0 ω]
  have hU : μ.real (E0 ∪ E1 ∪ E2) = μ.real E0 + μ.real E1 + μ.real E2 := by
    rw [measureReal_union (Set.disjoint_union_left.2 ⟨d02, d12⟩) mE2,
      measureReal_union d01 mE1]
  have : μ.real (E0 ∪ E1 ∪ E2) ≤ 1 := measureReal_le_one
  linarith

lemma alloc3 {E : Set Ω} (hE : MeasurableSet E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsAlloc (fun _ => (1:ℝ)) (![E.indicator (fun _ => a), E.indicator (fun _ => b),
      Eᶜ.indicator (fun _ => 1)] : Fin 3 → Ω → ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact measurable_const.indicator hE
    · exact measurable_const.indicator hE
    · exact measurable_const.indicator hE.compl
  · intro i ω; fin_cases i <;> by_cases h : ω ∈ E <;> simp [h, ha, hb]
  · intro ω; by_cases h : ω ∈ E <;> simp [Fin.sum_univ_three, h, hab]

lemma wS_half : wS (1/2) = 1 := by norm_num [wS]

/-- attainability of `(1/2,1/2,1)` -/
theorem attain_left {E : Set Ω} (hE : MeasurableSet E) (hPE : μ.real E = 1/2) :
    (![1/2, 1/2, 1] : Fin 3 → ℝ) ∈ UPS μ wS (fun _ => (1:ℝ)) := by
  have hc : μ.real Eᶜ = 1/2 := by rw [probReal_compl_eq_one_sub hE, hPE]; norm_num
  refine ⟨_, alloc3 hE (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro i; fin_cases i
  · show (1/2:ℝ) = rho μ wS (E.indicator fun _ => 1/2)
    rw [rho_ind wS_weight E (by norm_num), hPE, wS_half]; norm_num
  · show (1/2:ℝ) = rho μ wS (E.indicator fun _ => 1/2)
    rw [rho_ind wS_weight E (by norm_num), hPE, wS_half]; norm_num
  · show (1:ℝ) = rho μ wS (Eᶜ.indicator fun _ => 1)
    rw [rho_ind wS_weight Eᶜ (by norm_num), hc, wS_half]; norm_num

/-- attainability of `(1,1/2,1/2)` (relabel the agents of the previous allocation) -/
theorem attain_right {E : Set Ω} (hE : MeasurableSet E) (hPE : μ.real E = 1/2) :
    (![1, 1/2, 1/2] : Fin 3 → ℝ) ∈ UPS μ wS (fun _ => (1:ℝ)) := by
  have hc : μ.real Eᶜ = 1/2 := by rw [probReal_compl_eq_one_sub hE, hPE]; norm_num
  obtain ⟨hm, hn, hs⟩ := alloc3 hE (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨![Eᶜ.indicator (fun _ => 1), E.indicator (fun _ => 1/2), E.indicator (fun _ => 1/2)],
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact measurable_const.indicator hE.compl
    · exact measurable_const.indicator hE
    · exact measurable_const.indicator hE
  · intro i ω; fin_cases i <;> by_cases h : ω ∈ E <;> simp [h]
  · intro ω; by_cases h : ω ∈ E <;> simp [Fin.sum_univ_three, h] <;> norm_num
  intro i; fin_cases i
  · show (1:ℝ) = rho μ wS (Eᶜ.indicator fun _ => 1)
    rw [rho_ind wS_weight Eᶜ (by norm_num), hc, wS_half]; norm_num
  · show (1/2:ℝ) = rho μ wS (E.indicator fun _ => 1/2)
    rw [rho_ind wS_weight E (by norm_num), hPE, wS_half]; norm_num
  · show (1/2:ℝ) = rho μ wS (E.indicator fun _ => 1/2)
    rw [rho_ind wS_weight E (by norm_num), hPE, wS_half]; norm_num

/-- the claim: both vectors attainable, midpoint not in `K(1)` -/
theorem B1 {E : Set Ω} (hE : MeasurableSet E) (hPE : μ.real E = 1/2) :
    (![1/2, 1/2, 1] : Fin 3 → ℝ) ∈ UPS μ wS (fun _ => (1:ℝ)) ∧
    (![1, 1/2, 1/2] : Fin 3 → ℝ) ∈ UPS μ wS (fun _ => (1:ℝ)) ∧
    (1/2 : ℝ) • (![1/2, 1/2, 1] : Fin 3 → ℝ) + (1/2 : ℝ) • ![1, 1/2, 1/2] ∉
      Kset μ wS (fun _ => (1:ℝ)) := by
  refine ⟨attain_left hE hPE, attain_right hE hPE, ?_⟩
  have : (1/2 : ℝ) • (![1/2, 1/2, 1] : Fin 3 → ℝ) + (1/2 : ℝ) • ![1, 1/2, 1/2] = ![3/4, 1/2, 3/4] := by
    ext i; fin_cases i <;> simp <;> norm_num
  rw [this]; exact midpoint_not_in_K

end EqUpsB1

#print axioms EqUpsB1.B1
#print axioms EqUpsB1.midpoint_not_in_K
