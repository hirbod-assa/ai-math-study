/-
eq:ups:R3 (Example "a Pareto optimum that is not λ-optimal").

Claim: X ≡ 1, n = 3, distortion agents with the (non-cavex) piecewise-linear w through
(0,0),(1/3,9/20),(1/2,7/10),(1,1). Then w(s) ≤ 7/5 s with equality iff s ∈ {0,1/2}, so Σ_i U_i ≤ 7/5.
The allocation that is, with probability 1/6 each, one of (1,0,0), (1/2,1/2,0) and their permutations
has utility vector 37/80·1. Some Pareto optimum dominates this vector, and it is not λ-optimal for any
λ ∈ Δ_3. Also 7/15·1 ∈ conv UPS \ K.

Lean (EqBase objects `rho`, `IsAlloc`, `UPS`, `Kset`, `IsPO`, `IsLamOpt`, cells `IsCellPartition`,
`cellFun`), on an arbitrary probability space:
* `w_le`, `w_eq_iff`        : w(s) ≤ 7/5 s on [0,1], equality iff s ∈ {0, 1/2};
* `sum_le`                  : Σ_i ρ_w(Y_i) ≤ 7/5 for every allocation of 1;
* `A0_utility`              : given a measurable partition into six cells of probability 1/6, the
                              six-state allocation has utility 37/80 for each agent;
* `not_lamOpt`              : STRONGER than the claim: EVERY allocation with utility vector ≥ 37/80·1
                              is not λ-optimal for any λ ∈ Δ_3 (needs an event of probability 1/2, to
                              build the jackpots J_k = permutations of (7/10,7/10,0));
* `exists_PO_not_lamOpt`    : CONDITIONAL: assuming the compactness lemma of the proofs (every vector of
                              UPS(1) is dominated by the utility of a Pareto optimum), some Pareto
                              optimum dominates 37/80·1 and none such is λ-optimal;
* `seven_fifteenths`        : 7/15·1 is the average of three points of UPS(1) (so in conv UPS) and
                              7/15·1 ∉ K(1).
The only part not proved outright is the existence of a dominating Pareto optimum (compactness of
UPS(1) via weak compactness of laws), taken as the hypothesis `hcomp`.
The uniform-law theorem below verifies ER at constant wealth, constructs
the cells, and discharges compactness by weak convergence and law
realisation. The simplex-law construction uses measurable pointwise
representatives of allocations.
-/
import EqBase
import EqConstantCompact
import EqUniformLaw
import Mathlib.Analysis.Convex.Combination

open MeasureTheory Set EqBase

namespace EqUpsR3

noncomputable def w (s : ℝ) : ℝ :=
  if s ≤ 1/3 then 27/20 * s else if s ≤ 1/2 then 9/20 + 3/2 * (s - 1/3) else 7/10 + 3/5 * (s - 1/2)

lemma w_weight : IsWeight w where
  mono := by
    intro a _ b _ hab
    unfold w
    split_ifs <;> linarith
  zero := by norm_num [w]
  one := by norm_num [w]

lemma w_le {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : w s ≤ 7/5 * s := by
  obtain ⟨h0, h1⟩ := hs; unfold w; split_ifs <;> linarith

lemma w_eq_iff {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : w s = 7/5 * s ↔ s = 0 ∨ s = 1/2 := by
  obtain ⟨h0, h1⟩ := hs
  constructor
  · intro h; unfold w at h
    split_ifs at h with c1 c2
    · left; linarith
    · right; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num [w]

lemma w_half : w (1/2) = 7/10 := by norm_num [w]

/-- `w ≤ 7/10 + 3/4 (7/5 s - w)` on `[0,1]` -/
lemma w_bound1 {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : w s ≤ 7/10 + 3/4 * (7/5 * s - w s) := by
  obtain ⟨h0, h1⟩ := hs; unfold w; split_ifs <;> linarith

/-- `w ≤ 27 (7/5 s - w)` on `[0,1/3]` -/
lemma w_bound2 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1/3) : w s ≤ 27 * (7/5 * s - w s) := by
  unfold w; rw [if_pos h1]; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma alloc_le_one {Y : Fin 3 → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) (i : Fin 3) (ω : Ω) :
    Y i ω ≤ 1 := by
  obtain ⟨_, hn, hs⟩ := hY
  have := hs ω; simp only [Fin.sum_univ_three] at this
  fin_cases i <;> simp <;> linarith [hn 0 ω, hn 1 ω, hn 2 ω]

lemma alloc_mean {Y : Fin 3 → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∫ ω, Y 0 ω ∂μ + ∫ ω, Y 1 ω ∂μ + ∫ ω, Y 2 ω ∂μ = 1 := by
  obtain ⟨hm, hn, hs⟩ := hY
  have hi : ∀ i, Integrable (Y i) μ := fun i =>
    integrable_of_bounded (hm i) (hn i) (alloc_le_one ⟨hm, hn, hs⟩ i)
  have h := integral_finset_sum (μ := μ) Finset.univ (fun i _ => hi i)
  simp only [hs] at h
  simp only [Fin.sum_univ_three] at h
  rw [← h]; simp

lemma rho_le_mean {Y : Fin 3 → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) (i : Fin 3) :
    rho μ w (Y i) ≤ 7/5 * ∫ ω, Y i ω ∂μ := by
  have := rho_le_affine (μ := μ) w_weight (a := 0) (b := 7/5) (fun s hs => by linarith [w_le hs])
    (hY.1 i) (hY.2.1 i) (alloc_le_one hY i)
  linarith

/-- `Σ_i U_i ≤ 7/5` -/
theorem sum_le {Y : Fin 3 → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∑ i, rho μ w (Y i) ≤ 7/5 := by
  simp only [Fin.sum_univ_three]
  linarith [rho_le_mean (μ := μ) hY 0, rho_le_mean (μ := μ) hY 1, rho_le_mean (μ := μ) hY 2,
    alloc_mean (μ := μ) hY]

/-- deficit bound for a payoff with `P(Y > 1/2) ≤ 1/3` -/
lemma deficit {Y : Ω → ℝ} (hm : Measurable Y) (h0 : ∀ ω, 0 ≤ Y ω) (h1 : ∀ ω, Y ω ≤ 1)
    (hP : surv μ Y (1/2) ≤ 1/3) :
    rho μ w Y ≤ 7/20 + 27 * (7/5 * ∫ ω, Y ω ∂μ - rho μ w Y) := by
  rw [rho_eq_interval w_weight.zero zero_le_one h1, integral_eq_surv hm h0 zero_le_one h1]
  have iS : ∀ a b, IntervalIntegrable (surv μ Y) volume a b := fun a b =>
    (surv_antitone Y).intervalIntegrable
  have iF : ∀ a b, IntervalIntegrable (fun t => w (surv μ Y t)) volume a b := fun a b =>
    (wsurv_antitone (μ := μ) w_weight Y).intervalIntegrable
  have iG : ∀ a b, IntervalIntegrable (fun t => 7/5 * surv μ Y t - w (surv μ Y t)) volume a b :=
    fun a b => ((iS a b).const_mul _).sub (iF a b)
  have I1 : ∫ t in (0:ℝ)..(1/2), w (surv μ Y t) ≤
      ∫ t in (0:ℝ)..(1/2), (7/10 + 3/4 * (7/5 * surv μ Y t - w (surv μ Y t))) :=
    intervalIntegral.integral_mono_on (by norm_num) (iF _ _)
      (intervalIntegrable_const.add ((iG _ _).const_mul _)) (fun t _ => w_bound1 (surv_mem t))
  have I2 : ∫ t in (1/2:ℝ)..1, w (surv μ Y t) ≤
      ∫ t in (1/2:ℝ)..1, (27 * (7/5 * surv μ Y t - w (surv μ Y t))) :=
    intervalIntegral.integral_mono_on (by norm_num) (iF _ _) ((iG _ _).const_mul _)
      (fun t ht => w_bound2 (surv_nonneg t) (le_trans (surv_antitone Y ht.1) hP))
  have I3 : 0 ≤ ∫ t in (0:ℝ)..(1/2), (7/5 * surv μ Y t - w (surv μ Y t)) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => by
      have := w_le (surv_mem (μ := μ) (Y := Y) t); linarith)
  rw [intervalIntegral.integral_add intervalIntegrable_const ((iG _ _).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at I1
  rw [intervalIntegral.integral_const_mul] at I2
  have sF := intervalIntegral.integral_add_adjacent_intervals (iF 0 (1/2)) (iF (1/2) 1)
  have sG := intervalIntegral.integral_add_adjacent_intervals (iG 0 (1/2)) (iG (1/2) 1)
  have hG1 : ∫ t in (0:ℝ)..1, (7/5 * surv μ Y t - w (surv μ Y t)) =
      7/5 * (∫ t in (0:ℝ)..1, surv μ Y t) - ∫ t in (0:ℝ)..1, w (surv μ Y t) := by
    rw [intervalIntegral.integral_sub ((iS _ _).const_mul _) (iF _ _),
      intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul] at I1
  linarith

/-- if `Σ_i U_i ≥ 7/5`, some agent has `U_i ≤ 7/20` -/
theorem key {Y : Fin 3 → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y)
    (hsum : 7/5 ≤ ∑ i, rho μ w (Y i)) : ∃ i, rho μ w (Y i) ≤ 7/20 := by
  obtain ⟨hm, hn, hs⟩ := hY
  have sumω : ∀ ω, Y 0 ω + Y 1 ω + Y 2 ω = 1 := fun ω => by simpa [Fin.sum_univ_three] using hs ω
  set E : Fin 3 → Set Ω := fun i => {ω | (1/2:ℝ) < Y i ω}
  have mE : ∀ i, MeasurableSet (E i) := fun i => measurableSet_lt measurable_const (hm i)
  have d01 : Disjoint (E 0) (E 1) := Set.disjoint_left.2 fun ω h0 h1 => by
    simp only [E, mem_ofPred_eq] at h0 h1; linarith [sumω ω, hn 2 ω]
  have d02 : Disjoint (E 0) (E 2) := Set.disjoint_left.2 fun ω h0 h2 => by
    simp only [E, mem_ofPred_eq] at h0 h2; linarith [sumω ω, hn 1 ω]
  have d12 : Disjoint (E 1) (E 2) := Set.disjoint_left.2 fun ω h1 h2 => by
    simp only [E, mem_ofPred_eq] at h1 h2; linarith [sumω ω, hn 0 ω]
  have hU : μ.real (E 0 ∪ E 1 ∪ E 2) = μ.real (E 0) + μ.real (E 1) + μ.real (E 2) := by
    rw [measureReal_union (Set.disjoint_union_left.2 ⟨d02, d12⟩) (mE 2),
      measureReal_union d01 (mE 1)]
  have hle1 : μ.real (E 0 ∪ E 1 ∪ E 2) ≤ 1 := measureReal_le_one
  have hYa : IsAlloc (fun _ => (1:ℝ)) Y := ⟨hm, hn, hs⟩
  have r := fun i => rho_le_mean (μ := μ) hYa i
  have hmean := alloc_mean (μ := μ) hYa
  simp only [Fin.sum_univ_three] at hsum
  have z : ∀ i, 7/5 * ∫ ω, Y i ω ∂μ - rho μ w (Y i) = 0 := by
    intro i; fin_cases i <;> simp <;> linarith [r 0, r 1, r 2]
  have dfc := fun i (hP : surv μ (Y i) (1/2) ≤ 1/3) =>
    deficit (μ := μ) (hm i) (hn i) (alloc_le_one hYa i) hP
  by_cases c0 : μ.real (E 0) ≤ 1/3
  · exact ⟨0, by have := dfc 0 c0; rw [z 0] at this; linarith⟩
  by_cases c1 : μ.real (E 1) ≤ 1/3
  · exact ⟨1, by have := dfc 1 c1; rw [z 1] at this; linarith⟩
  have c2 : μ.real (E 2) ≤ 1/3 := by push_neg at c0 c1; linarith
  exact ⟨2, by have := dfc 2 c2; rw [z 2] at this; linarith⟩

/-! The jackpots `J_k`: agent `k` gets 0, the other two share `1_E`, `1_{E^c}`. -/

noncomputable def jack (E : Set Ω) : Fin 3 → Fin 3 → Ω → ℝ :=
  ![![fun _ => 0, E.indicator 1, Eᶜ.indicator 1],
    ![E.indicator 1, fun _ => 0, Eᶜ.indicator 1],
    ![E.indicator 1, Eᶜ.indicator 1, fun _ => 0]]

lemma jack_alloc {E : Set Ω} (hE : MeasurableSet E) (k : Fin 3) :
    IsAlloc (fun _ => (1:ℝ)) (jack E k) := by
  refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
  · fin_cases k <;> fin_cases i <;> simp only [jack, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> (first | exact measurable_const | exact measurable_const.indicator hE | exact measurable_const.indicator hE.compl)
  · fin_cases k <;> fin_cases i <;> by_cases h : ω ∈ E <;> simp [jack, h]
  · fin_cases k <;> by_cases h : ω ∈ E <;> simp [jack, Fin.sum_univ_three, h]

lemma jack_util {E : Set Ω} (hE : MeasurableSet E) (hPE : μ.real E = 1/2) (k i : Fin 3) :
    rho μ w (jack E k i) = if i = k then 0 else 7/10 := by
  have hc : μ.real Eᶜ = 1/2 := by rw [probReal_compl_eq_one_sub hE, hPE]; norm_num
  have r1 : rho μ w (E.indicator 1) = 7/10 := by
    rw [show (E.indicator 1 : Ω → ℝ) = E.indicator (fun _ => 1) from rfl,
      rho_ind w_weight E zero_le_one, hPE, w_half, one_mul]
  have r2 : rho μ w (Eᶜ.indicator 1) = 7/10 := by
    rw [show (Eᶜ.indicator 1 : Ω → ℝ) = Eᶜ.indicator (fun _ => 1) from rfl,
      rho_ind w_weight Eᶜ zero_le_one, hc, w_half, one_mul]
  have r0 : rho μ w (fun _ => (0:ℝ)) = 0 := rho_const w_weight le_rfl
  fin_cases k <;> fin_cases i <;> simp [jack, r0, r1, r2]

/-- every allocation with utility ≥ 37/80 in each coordinate is not λ-optimal, `λ ∈ Δ_3` -/
theorem not_lamOpt {E : Set Ω} (hE : MeasurableSet E) (hPE : μ.real E = 1/2)
    {Y : Fin 3 → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) (hU : ∀ i, 37/80 ≤ rho μ w (Y i))
    (lam : Fin 3 → ℝ) (hl : ∀ i, 0 ≤ lam i) (hl1 : ∑ i, lam i = 1) :
    ¬ IsLamOpt μ w (fun _ => (1:ℝ)) lam Y := by
  rintro ⟨-, hopt⟩
  obtain ⟨k, hk⟩ := Finite.exists_min lam
  have hJ := hopt (jack E k) (jack_alloc hE k)
  simp only [jack_util hE hPE] at hJ
  have hJk : ∑ i : Fin 3, lam i * (if i = k then (0:ℝ) else 7/10) = 7/10 * (∑ i, lam i - lam k) := by
    fin_cases k <;> simp [Fin.sum_univ_three] <;> ring
  rw [hJk, hl1] at hJ
  have hs := sum_le (μ := μ) hY
  simp only [Fin.sum_univ_three] at hJ hs hl1
  have u0 := hU 0; have u1 := hU 1; have u2 := hU 2
  have l0 := hl 0; have l1 := hl 1; have l2 := hl 2
  have k0 := hk 0; have k1 := hk 1; have k2 := hk 2
  by_cases hsmall : lam k < 1/3
  · have e0 := mul_nonneg (show 0 ≤ 1 - 2 * lam k - lam 0 by linarith)
      (show 0 ≤ rho μ w (Y 0) - 37/80 by linarith)
    have e1 := mul_nonneg (show 0 ≤ 1 - 2 * lam k - lam 1 by linarith)
      (show 0 ≤ rho μ w (Y 1) - 37/80 by linarith)
    have e2 := mul_nonneg (show 0 ≤ 1 - 2 * lam k - lam 2 by linarith)
      (show 0 ≤ rho μ w (Y 2) - 37/80 by linarith)
    have e3 := mul_nonneg (show 0 ≤ 1 - 2 * lam k by linarith)
      (show 0 ≤ 112/80 - (rho μ w (Y 0) + rho μ w (Y 1) + rho μ w (Y 2)) by linarith)
    nlinarith
  · push_neg at hsmall
    have a0 : lam 0 = 1/3 := by linarith
    have a1 : lam 1 = 1/3 := by linarith
    have a2 : lam 2 = 1/3 := by linarith
    have hk' : lam k = 1/3 := by linarith
    rw [a0, a1, a2, hk'] at hJ
    have hsum : 7/5 ≤ ∑ i, rho μ w (Y i) := by
      simp only [Fin.sum_univ_three]; linarith
    obtain ⟨i, hi⟩ := key (μ := μ) hY hsum
    linarith [hU i]

/-- the six-state allocation `A_0`: payoff table per cell (rows: cells, columns: agents) -/
noncomputable def tab : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/2, 1/2, 0], ![1/2, 0, 1/2], ![0, 1/2, 1/2]]

/-- the six-state allocation has utility vector 37/80·1 -/
theorem A0_utility {C : Fin 6 → Set Ω} (hC : IsCellPartition C) (hpC : ∀ k, μ.real (C k) = 1/6) :
    IsAlloc (fun _ => (1:ℝ)) (fun i => cellFun C (fun k => tab k i)) ∧
    ∀ i, rho μ w (cellFun C (fun k => tab k i)) = 37/80 := by
  refine ⟨cell_isAlloc hC tab (fun k i => by fin_cases k <;> fin_cases i <;> simp [tab] <;> norm_num)
    (fun k ω _ => by fin_cases k <;> simp [tab, Fin.sum_univ_three] <;> norm_num), fun i => ?_⟩
  rw [rho_cell_two_level (d1 := 1/2) (d2 := 1/2) w_weight hC (by norm_num) (by norm_num)
    (fun k => by fin_cases k <;> fin_cases i <;> simp [tab] <;> norm_num)]
  simp only [hpC]
  fin_cases i <;> simp [tab, Fin.sum_univ_succ] <;> norm_num [w]

/-- CONDITIONAL on the compactness lemma: a Pareto optimum dominating 37/80·1 exists, and it is
not λ-optimal for any λ ∈ Δ_3 -/
theorem exists_PO_not_lamOpt {E : Set Ω} (hE : MeasurableSet E) (hPE : μ.real E = 1/2)
    {C : Fin 6 → Set Ω} (hC : IsCellPartition C) (hpC : ∀ k, μ.real (C k) = 1/6)
    (hcomp : ∀ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y → ∃ Z, IsPO μ w (fun _ => (1:ℝ)) Z ∧
      ∀ i, rho μ w (Y i) ≤ rho μ w (Z i)) :
    ∃ Z, IsPO μ w (fun _ => (1:ℝ)) Z ∧ (∀ i, 37/80 ≤ rho μ w (Z i)) ∧
      ∀ lam : Fin 3 → ℝ, (∀ i, 0 ≤ lam i) → ∑ i, lam i = 1 → ¬ IsLamOpt μ w (fun _ => (1:ℝ)) lam Z := by
  obtain ⟨hA, hU⟩ := A0_utility (μ := μ) hC hpC
  obtain ⟨Z, hZ, hdom⟩ := hcomp _ hA
  refine ⟨Z, hZ, fun i => (hU i).symm.le.trans (hdom i), fun lam hl hl1 =>
    not_lamOpt hE hPE hZ.1 (fun i => (hU i).symm.le.trans (hdom i)) lam hl hl1⟩

/-- `7/15·1` is the average of `U(J_0), U(J_1), U(J_2) ∈ UPS(1)`, and `7/15·1 ∉ K(1)` -/
theorem seven_fifteenths {E : Set Ω} (hE : MeasurableSet E) (hPE : μ.real E = 1/2) :
    (∃ v : Fin 3 → Fin 3 → ℝ, (∀ k, v k ∈ UPS μ w (fun _ => (1:ℝ))) ∧
      (fun _ => (7/15 : ℝ)) = (1/3 : ℝ) • (v 0 + v 1 + v 2)) ∧
    (fun _ => (7/15 : ℝ)) ∉ Kset μ w (fun _ => (1:ℝ)) (n := 3) := by
  constructor
  · refine ⟨fun k i => rho μ w (jack E k i), fun k => ⟨jack E k, jack_alloc hE k, fun i => rfl⟩, ?_⟩
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, jack_util hE hPE]
    fin_cases i <;> simp <;> norm_num
  · rintro ⟨u, ⟨Y, hY, hu⟩, hle⟩
    have hU : ∀ i, 7/15 ≤ rho μ w (Y i) := fun i => (hle i).trans (hu i).le
    have hsum : 7/5 ≤ ∑ i, rho μ w (Y i) := by
      simp only [Fin.sum_univ_three]; linarith [hU 0, hU 1, hU 2]
    obtain ⟨i, hi⟩ := key (μ := μ) hY hsum
    linarith [hU i]



#print axioms EqUpsR3.w_eq_iff
#print axioms EqUpsR3.sum_le
#print axioms EqUpsR3.A0_utility
#print axioms EqUpsR3.not_lamOpt
#print axioms EqUpsR3.exists_PO_not_lamOpt
#print axioms EqUpsR3.seven_fifteenths

theorem w_continuous : Continuous w := by
  have hw : w = fun s => 27/20 * s + 3/20 * max (s-1/3) 0 - 9/10 * max (s-1/2) 0 := by
    funext s
    unfold w
    split_ifs with h₁ h₂
    · rw [max_eq_right (by linarith : s-1/3 ≤ 0), max_eq_right (by linarith : s-1/2 ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ s-1/3), max_eq_right (by linarith : s-1/2 ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ s-1/3), max_eq_left (by linarith : 0 ≤ s-1/2)]
      ring
  rw [hw]
  fun_prop

theorem w_not_cavex : ¬ IsCavex w := by
  rintro ⟨_,p,hp,hconc,hconv⟩
  by_cases h : 1/2 ≤ p
  · have hc := hconc.2 (show (0:ℝ) ∈ Icc 0 p from ⟨le_rfl,hp.1⟩)
      (show (1/2:ℝ) ∈ Icc 0 p from ⟨by norm_num,h⟩)
      (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num : (1:ℝ)/3+2/3=1)
    norm_num [smul_eq_mul, w] at hc
  · let r : ℝ := max p (1/3)
    have hr : r < 1/2 := max_lt (lt_of_not_ge h) (by norm_num)
    have hb : 1/3 ≤ r := le_max_right _ _
    let a := (1/2)/(1-r)
    have ha : 0 ≤ a := div_nonneg (by norm_num) (by linarith)
    have ha_lt : a < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hid : a * (1-r) = 1/2 := div_mul_cancel₀ _ (by linarith)
    have he : a*r+(1-a)*1=1/2 := by linarith
    have hc := hconv.2 (show r ∈ Icc p 1 from ⟨le_max_left _ _,by linarith⟩)
      (show (1:ℝ) ∈ Icc p 1 from ⟨hp.2,le_rfl⟩) ha (sub_nonneg.mpr ha_lt.le)
      (by ring : a+(1-a)=1)
    simp only [smul_eq_mul] at hc
    rw [he, w_half, w_weight.one] at hc
    have hwr : w r = 9/20 + 3/2*(r-1/3) := by
      unfold w
      split_ifs with h1 h2
      · rw [le_antisymm h1 hb]; norm_num
      · rfl
      · exact absurd hr.le h2
    rw [hwr] at hc
    nlinarith [hid, ha_lt]

theorem R3_of_uniform (U : Ω → ℝ) (hUm : Measurable U)
    (hU : μ.map U = volume.restrict (Ioo 0 1)) :
    (∃ Z, IsPO μ w (fun _ => (1:ℝ)) Z ∧ (∀ i : Fin 3, 37/80 ≤ rho μ w (Z i)) ∧
      ∀ lam : Fin 3 → ℝ, (∀ i, 0 ≤ lam i) → ∑ i, lam i = 1 →
        ¬ IsLamOpt μ w (fun _ => (1:ℝ)) lam Z) ∧
    (fun _ : Fin 3 => (7/15:ℝ)) ∈ convexHull ℝ (UPS μ w (fun _ => (1:ℝ))) ∧
    (fun _ : Fin 3 => (7/15:ℝ)) ∉ Kset μ w (fun _ => (1:ℝ)) := by
  have ha := EqUniformLaw.atomless_of_uniform U hUm hU
  obtain ⟨E,_,hE,hpE⟩ := EqAtomless.divide μ ha MeasurableSet.univ
    (show (0:ℝ) ≤ 1/2 by norm_num) (by simp; norm_num)
  obtain ⟨C,hCm,hCd,hCu,hCp⟩ := EqAtomless.partition μ ha MeasurableSet.univ
    (fun _ : Fin 6 => (1:ℝ)/6) (by norm_num) (by norm_num)
  have hC : IsCellPartition C := ⟨hCm,hCd,fun ω => mem_iUnion.mp (by rw [hCu]; trivial)⟩
  have hr : EqConstantCompact.RealisesAll μ 3 := by
    intro P
    let : Nonempty (EqConstantCompact.Simplex 3) := ⟨⟨_, single_mem_stdSimplex ℝ (0 : Fin 3)⟩⟩
    exact EqUniformLaw.realise U hUm hU P.toMeasure
  refine ⟨exists_PO_not_lamOpt hE hpE hC hCp
    (EqConstantCompact.dominating_allocation w_weight w_continuous.continuousOn hr), ?_⟩
  obtain ⟨⟨v,hv,he⟩,hK⟩ := seven_fifteenths hE hpE
  refine ⟨?_,hK⟩
  rw [he]
  have hmem := (convex_convexHull ℝ (UPS μ w (fun _ => (1:ℝ)))).sum_mem
    (t := Finset.univ) (w := fun _ : Fin 3 => (1:ℝ)/3)
    (z := v) (by norm_num) (by norm_num) (fun i _ => subset_convexHull ℝ _ (hv i))
  simpa [Fin.sum_univ_three, smul_add] using hmem

#print axioms EqUpsR3.w_not_cavex
#print axioms EqUpsR3.R3_of_uniform
end EqUpsR3
