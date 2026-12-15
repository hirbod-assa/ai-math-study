/-
eq:ups:B2 (Example "K not convex, two agents, two-valued wealth").

Claim: X ∈ {1,2} with probability 1/2 each, two distortion agents with w_S (0 on [0,2/5], 10(s-2/5) on
[2/5,1/2], 1 on [1/2,1]). The jackpots (X 1_{X=1}, X 1_{X=2}) and its mirror give (1,2) and (2,1), but
(3/2,3/2) ∉ K.

Lean: EqBase objects (`rho`, `IsAlloc`, `UPS`, `Kset`); `wS` = w_S. X is any measurable function with
values in {1,2} and P(X=2) = 1/2, on any probability space (no atomlessness needed).
* `jackpot_left`, `jackpot_right` : the two jackpot allocations, written as (1_{X≠2}, 2·1_{X=2}) (equal
  to (X 1_{X=1}, X 1_{X=2}) pointwise), have utility vectors (1,2) and (2,1);
* `mid_not_in_K` : (3/2,3/2) ∉ K(X), and `B2` collects the claim (midpoint written as ½u+½v).
Differences: none (pointwise allocations, see EqBase).
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqUpsB2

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

lemma wS_half : wS (1/2) = 1 := by norm_num [wS]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- if `ρ_{w_S}(Y) ≥ m`, `0 ≤ Y ≤ M`, `0 ≤ m - δ ≤ M`, `δ > 0`, then `P(Y > m - δ) > 2/5` -/
lemma surv_gt_of_rho_ge {Y : Ω → ℝ} {m δ M : ℝ} (hM : 0 ≤ M) (hY1 : ∀ ω, Y ω ≤ M) (hδ : 0 < δ)
    (hm0 : 0 ≤ m - δ) (hm1 : m - δ ≤ M) (hρ : m ≤ rho μ wS Y) : 2/5 < surv μ Y (m - δ) := by
  by_contra hcon
  rw [not_lt] at hcon
  rw [rho_eq_interval wS_weight.zero hM hY1] at hρ
  have hint := fun a b =>
    (wsurv_antitone (μ := μ) wS_weight Y).intervalIntegrable (μ := volume) (a := a) (b := b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (m - δ)) (hint (m - δ) M)] at hρ
  have h1 : ∫ t in (0:ℝ)..(m - δ), wS (surv μ Y t) ≤ ∫ t in (0:ℝ)..(m - δ), (1:ℝ) :=
    intervalIntegral.integral_mono_on hm0 (hint _ _) intervalIntegrable_const
      (fun t _ => wS_le_one _)
  have h2 : ∫ t in (m - δ)..M, wS (surv μ Y t) = ∫ t in (m - δ)..M, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hm1] at ht
    exact wS_zero_of_le (le_trans (surv_antitone Y ht.1) hcon)
  rw [h2, intervalIntegral.integral_const, smul_zero, add_zero] at hρ
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  linarith

theorem mid_not_in_K {X : Ω → ℝ} (hX : Measurable X) (hval : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP : μ.real {ω | X ω = 2} = 1/2) :
    (![3/2, 3/2] : Fin 2 → ℝ) ∉ Kset μ wS X := by
  rintro ⟨u, ⟨Y, ⟨hm, hnn, hsum⟩, hu⟩, hle⟩
  have sumω : ∀ ω, Y 0 ω + Y 1 ω = X ω := fun ω => by simpa [Fin.sum_univ_two] using hsum ω
  have hX2 : ∀ ω, X ω ≤ 2 := fun ω => by rcases hval ω with h | h <;> rw [h] <;> norm_num
  have hY2 : ∀ i ω, Y i ω ≤ 2 := by
    intro i ω; fin_cases i <;> simp <;> linarith [sumω ω, hnn 0 ω, hnn 1 ω, hX2 ω]
  have hρ : ∀ i, (3/2 : ℝ) ≤ rho μ wS (Y i) := by
    intro i; have := (hle i).trans (hu i).le; fin_cases i <;> simpa using this
  have s0 := surv_gt_of_rho_ge (μ := μ) (by norm_num) (hY2 0) (show (0:ℝ) < 1/8 by norm_num)
    (by norm_num) (by norm_num) (hρ 0)
  have s1 := surv_gt_of_rho_ge (μ := μ) (by norm_num) (hY2 1) (show (0:ℝ) < 1/8 by norm_num)
    (by norm_num) (by norm_num) (hρ 1)
  norm_num at s0 s1
  unfold surv at s0 s1
  set E0 := {ω | (11:ℝ)/8 < Y 0 ω}
  set E1 := {ω | (11:ℝ)/8 < Y 1 ω}
  have mE1 : MeasurableSet E1 := measurableSet_lt measurable_const (hm 1)
  have d01 : Disjoint E0 E1 := by
    rw [Set.disjoint_left]; intro ω h0 h1
    simp only [E0, E1, mem_ofPred_eq] at h0 h1; linarith [sumω ω, hX2 ω]
  have sub : E0 ∪ E1 ⊆ {ω | X ω = 2} := by
    intro ω h
    rcases hval ω with hx | hx
    · exfalso
      rcases h with h | h
      · simp only [E0, mem_ofPred_eq] at h; linarith [sumω ω, hnn 1 ω]
      · simp only [E1, mem_ofPred_eq] at h; linarith [sumω ω, hnn 0 ω]
    · exact hx
  have hU : μ.real (E0 ∪ E1) = μ.real E0 + μ.real E1 := measureReal_union d01 mE1
  have : μ.real (E0 ∪ E1) ≤ 1/2 := hP ▸ measureReal_mono sub
  linarith

/-- the jackpot `(X 1_{X=1}, X 1_{X=2})`, written as `(1_{X≠2}, 2·1_{X=2})` -/
noncomputable def jack (X : Ω → ℝ) : Fin 2 → Ω → ℝ :=
  ![({ω | X ω = 2}ᶜ).indicator (fun _ => 1), {ω | X ω = 2}.indicator (fun _ => 2)]

lemma jack_eq {X : Ω → ℝ} (hval : ∀ ω, X ω = 1 ∨ X ω = 2) (ω : Ω) :
    jack X 0 ω = ({ω | X ω = 1}).indicator X ω ∧ jack X 1 ω = ({ω | X ω = 2}).indicator X ω := by
  rcases hval ω with h | h <;> simp [jack, Set.indicator, h]

lemma jack_alloc {X : Ω → ℝ} (hX : Measurable X) (hval : ∀ ω, X ω = 1 ∨ X ω = 2) :
    IsAlloc X (jack X) := by
  have hA : MeasurableSet {ω | X ω = 2} := hX (measurableSet_singleton 2)
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact measurable_const.indicator hA.compl
    · exact measurable_const.indicator hA
  · intro i ω; fin_cases i <;> by_cases h : X ω = 2 <;> simp [jack, h]
  · intro ω; rcases hval ω with h | h <;> simp [jack, Fin.sum_univ_two, h]

lemma jack_util {X : Ω → ℝ} (hX : Measurable X) (hP : μ.real {ω | X ω = 2} = 1/2) :
    rho μ wS (jack X 0) = 1 ∧ rho μ wS (jack X 1) = 2 := by
  have hA : MeasurableSet {ω | X ω = 2} := hX (measurableSet_singleton 2)
  have hc : μ.real {ω | X ω = 2}ᶜ = 1/2 := by rw [probReal_compl_eq_one_sub hA, hP]; norm_num
  constructor
  · show rho μ wS (({ω | X ω = 2}ᶜ).indicator (fun _ => 1)) = 1
    rw [rho_ind wS_weight _ (by norm_num), hc, wS_half]; norm_num
  · show rho μ wS ({ω | X ω = 2}.indicator (fun _ => 2)) = 2
    rw [rho_ind wS_weight _ (by norm_num), hP, wS_half]; norm_num

theorem jackpot_left {X : Ω → ℝ} (hX : Measurable X) (hval : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP : μ.real {ω | X ω = 2} = 1/2) : (![1, 2] : Fin 2 → ℝ) ∈ UPS μ wS X := by
  refine ⟨jack X, jack_alloc hX hval, ?_⟩
  obtain ⟨h0, h1⟩ := jack_util (μ := μ) hX hP
  intro i; fin_cases i
  · simp [h0]
  · simp [h1]

theorem jackpot_right {X : Ω → ℝ} (hX : Measurable X) (hval : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP : μ.real {ω | X ω = 2} = 1/2) : (![2, 1] : Fin 2 → ℝ) ∈ UPS μ wS X := by
  obtain ⟨hm, hn, hs⟩ := jack_alloc hX hval
  refine ⟨![jack X 1, jack X 0], ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact hm 1
    · exact hm 0
  · intro i ω; fin_cases i
    · exact hn 1 ω
    · exact hn 0 ω
  · intro ω; have := hs ω; simp only [Fin.sum_univ_two] at this ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  obtain ⟨h0, h1⟩ := jack_util (μ := μ) hX hP
  intro i; fin_cases i
  · simp [h1]
  · simp [h0]

theorem B2 {X : Ω → ℝ} (hX : Measurable X) (hval : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP : μ.real {ω | X ω = 2} = 1/2) :
    (![1, 2] : Fin 2 → ℝ) ∈ UPS μ wS X ∧ (![2, 1] : Fin 2 → ℝ) ∈ UPS μ wS X ∧
    (1/2 : ℝ) • (![1, 2] : Fin 2 → ℝ) + (1/2 : ℝ) • ![2, 1] ∉ Kset μ wS X := by
  refine ⟨jackpot_left hX hval hP, jackpot_right hX hval hP, ?_⟩
  have : (1/2 : ℝ) • (![1, 2] : Fin 2 → ℝ) + (1/2 : ℝ) • ![2, 1] = ![3/2, 3/2] := by
    ext i; fin_cases i <;> simp <;> norm_num
  rw [this]; exact mid_not_in_K hX hval hP

end EqUpsB2

#print axioms EqUpsB2.B2
#print axioms EqUpsB2.jack_eq
