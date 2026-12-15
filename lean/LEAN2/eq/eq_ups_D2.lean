/-
eq:ups:D2 (Example "Pareto optimum that is not a jackpot, two agents").

Claim: X ≡ 1, two distortion agents with w_C(s) = 8/5 s - 4/5 s² on [0,1/2] and 3/5 + 8/5 (s-1/2)² on
[1/2,1] (the function of Example ups:C1), λ = (3/5,2/5). Then Y_1 = 1/2 + 1/2·1_A, Y_2 = 1/2·1_{A^c}
with P(A) = 1/2 is Pareto optimal with utility vector (4/5,3/10), and no jackpot dominates it.

Lean (EqBase objects, arbitrary probability space, A measurable with P(A) = 1/2):
* `wC_weight`        : w_C is a weighting function;
* `phi_le`           : 3 w_C(s) + 2 w_C(1-s) ≤ 3 on [0,1] (equality at s = 1/2 and s = 1);
* `two_agent_bound`  : for EVERY allocation (Z_1,Z_2) of 1, 3ρ(Z_1) + 2ρ(Z_2) ≤ 3 (proved directly:
                       ρ(Z_2) = ∫_0^1 w(P(Z_2 > 1-t)) dt and P(Z_2 > 1-t) = P(Z_1 < t) ≤ 1 - P(Z_1 > t));
* `utility`          : U(Y) = (4/5, 3/10);
* `lamOpt`, `pareto` : Y is λ-optimal for λ = (3/5,2/5) (equivalently (3,2)), hence Pareto optimal;
* `no_jackpot_dominates` : no p ∈ [0,1] has w_C(p) ≥ 4/5 and w_C(1-p) ≥ 3/10, and hence no jackpot
                       allocation Z (partition (A_1,A_2)) has U(Z) ≥ U(Y) componentwise;
* `not_jackpot`      : Y itself is not a jackpot allocation.
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqUpsD2

noncomputable def wC (s : ℝ) : ℝ :=
  if s ≤ 1/2 then 8/5 * s - 4/5 * s^2 else 3/5 + 8/5 * (s - 1/2)^2

lemma wC_weight : IsWeight wC where
  mono := by
    intro a ha b hb hab
    obtain ⟨ha0, ha1⟩ := ha; obtain ⟨hb0, hb1⟩ := hb
    unfold wC
    split_ifs with h1 h2 h2
    · nlinarith
    · nlinarith
    · linarith
    · nlinarith
  zero := by norm_num [wC]
  one := by norm_num [wC]

lemma wC_half : wC (1/2) = 3/5 := by norm_num [wC]

lemma phi_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 3 * wC s + 2 * wC (1 - s) ≤ 3 := by
  unfold wC
  split_ifs with a b b
  · have : s = 1/2 := by linarith
    subst this; norm_num
  · nlinarith
  · nlinarith
  · linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem two_agent_bound {Z : Fin 2 → Ω → ℝ} (hZ : IsAlloc (fun _ => (1:ℝ)) Z) :
    3 * rho μ wC (Z 0) + 2 * rho μ wC (Z 1) ≤ 3 := by
  obtain ⟨hm, hn, hs⟩ := hZ
  have sumω : ∀ ω, Z 0 ω + Z 1 ω = 1 := fun ω => by simpa [Fin.sum_univ_two] using hs ω
  have h0le : ∀ ω, Z 0 ω ≤ 1 := fun ω => by linarith [sumω ω, hn 1 ω]
  have h1le : ∀ ω, Z 1 ω ≤ 1 := fun ω => by linarith [sumω ω, hn 0 ω]
  rw [rho_eq_interval wC_weight.zero zero_le_one h0le, rho_eq_interval wC_weight.zero zero_le_one h1le]
  -- substitution u = 1 - t in the second integral
  have hsub : ∫ u in (0:ℝ)..1, wC (surv μ (Z 1) u) = ∫ t in (0:ℝ)..1, wC (surv μ (Z 1) (1 - t)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => wC (surv μ (Z 1) u)) (1:ℝ)]
    norm_num
  rw [hsub]
  -- P(Z_2 > 1 - t) ≤ 1 - P(Z_1 > t)
  have hpt : ∀ t, surv μ (Z 1) (1 - t) ≤ 1 - surv μ (Z 0) t := by
    intro t
    have e : {ω | 1 - t < Z 1 ω} = {ω | Z 0 ω < t} := by
      ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith [sumω ω]
    unfold surv; rw [e]
    have hd : Disjoint {ω | Z 0 ω < t} {ω | t < Z 0 ω} :=
      Set.disjoint_left.2 fun ω h1 h2 => by simp only [mem_ofPred_eq] at h1 h2; linarith
    have := measureReal_union (μ := μ) hd (measurableSet_lt measurable_const (hm 0))
    have := measureReal_le_one (μ := μ) (s := {ω | Z 0 ω < t} ∪ {ω | t < Z 0 ω})
    linarith
  have hmono2 : Monotone (fun t => wC (surv μ (Z 1) (1 - t))) := by
    intro a b hab
    exact wC_weight.mono (surv_mem _) (surv_mem _) (surv_antitone (Z 1) (by linarith))
  have hmono3 : Monotone (fun t => wC (1 - surv μ (Z 0) t)) := by
    intro a b hab
    have h := surv_antitone (μ := μ) (Z 0) hab
    have a1 := surv_le_one (μ := μ) (Y := Z 0) a
    have a0 := surv_nonneg (μ := μ) (Y := Z 0) a
    have b1 := surv_le_one (μ := μ) (Y := Z 0) b
    have b0 := surv_nonneg (μ := μ) (Y := Z 0) b
    exact wC_weight.mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have i1 : IntervalIntegrable (fun t => wC (surv μ (Z 0) t)) volume 0 1 :=
    (wsurv_antitone wC_weight (Z 0)).intervalIntegrable
  have i2 : IntervalIntegrable (fun t => wC (surv μ (Z 1) (1 - t))) volume 0 1 :=
    hmono2.intervalIntegrable
  have i3 : IntervalIntegrable (fun t => wC (1 - surv μ (Z 0) t)) volume 0 1 :=
    hmono3.intervalIntegrable
  have step1 : ∫ t in (0:ℝ)..1, wC (surv μ (Z 1) (1 - t)) ≤ ∫ t in (0:ℝ)..1, wC (1 - surv μ (Z 0) t) := by
    refine intervalIntegral.integral_mono_on zero_le_one i2 i3 (fun t _ => ?_)
    have a1 := surv_le_one (μ := μ) (Y := Z 0) t
    have a0 := surv_nonneg (μ := μ) (Y := Z 0) t
    exact wC_weight.mono (surv_mem _) ⟨by linarith, by linarith⟩ (hpt t)
  have step2 : ∫ t in (0:ℝ)..1, (3 * wC (surv μ (Z 0) t) + 2 * wC (1 - surv μ (Z 0) t)) ≤
      ∫ t in (0:ℝ)..1, (3:ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one ((i1.const_mul 3).add (i3.const_mul 2))
      intervalIntegrable_const (fun t _ => phi_le (surv_nonneg t) (surv_le_one t))
  rw [intervalIntegral.integral_add (i1.const_mul 3) (i3.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at step2
  simp only [sub_zero, smul_eq_mul, one_mul] at step2
  linarith

/-- the allocation `(1/2 + 1/2·1_A, 1/2·1_{A^c})` -/
noncomputable def Y (A : Set Ω) : Fin 2 → Ω → ℝ :=
  ![fun ω => 1/2 + A.indicator (fun _ => 1/2) ω, Aᶜ.indicator (fun _ => 1/2)]

lemma Y_alloc {A : Set Ω} (hA : MeasurableSet A) : IsAlloc (fun _ => (1:ℝ)) (Y A) := by
  refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
  · fin_cases i
    · exact measurable_const.add (measurable_const.indicator hA)
    · exact measurable_const.indicator hA.compl
  · fin_cases i <;> by_cases h : ω ∈ A <;> simp [Y, h] <;> norm_num
  · by_cases h : ω ∈ A <;> simp [Y, Fin.sum_univ_two, h] <;> norm_num

theorem utility {A : Set Ω} (hA : MeasurableSet A) (hPA : μ.real A = 1/2) :
    rho μ wC (Y A 0) = 4/5 ∧ rho μ wC (Y A 1) = 3/10 := by
  have hc : μ.real Aᶜ = 1/2 := by rw [probReal_compl_eq_one_sub hA, hPA]; norm_num
  constructor
  · show rho μ wC (fun ω => 1/2 + A.indicator (fun _ => 1/2) ω) = 4/5
    rw [rho_two_level (E1 := univ) (E2 := A) (d1 := 1/2) (d2 := 1/2) wC_weight (by norm_num)
      (by norm_num) (fun ω h => by norm_num [h]) (fun ω _ h => by simp [h])
      (fun ω h => absurd (mem_univ ω) h) (subset_univ _)]
    rw [probReal_univ, hPA, wC_weight.one, wC_half]; norm_num
  · show rho μ wC (Aᶜ.indicator (fun _ => 1/2)) = 3/10
    rw [rho_ind wC_weight _ (by norm_num), hc, wC_half]; norm_num

noncomputable def lam : Fin 2 → ℝ := ![3/5, 2/5]

theorem lamOpt {A : Set Ω} (hA : MeasurableSet A) (hPA : μ.real A = 1/2) :
    IsLamOpt μ wC (fun _ => (1:ℝ)) lam (Y A) := by
  refine ⟨Y_alloc hA, fun Z hZ => ?_⟩
  obtain ⟨u0, u1⟩ := utility (μ := μ) hA hPA
  have := two_agent_bound (μ := μ) hZ
  simp only [Fin.sum_univ_two, lam, Matrix.cons_val_zero, Matrix.cons_val_one, u0, u1]
  linarith

theorem pareto {A : Set Ω} (hA : MeasurableSet A) (hPA : μ.real A = 1/2) :
    IsPO μ wC (fun _ => (1:ℝ)) (Y A) :=
  isPO_of_lamOpt (fun i => by fin_cases i <;> simp [lam]) (lamOpt hA hPA)

lemma no_dom_point {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : ¬ (4/5 ≤ wC p ∧ 3/10 ≤ wC (1 - p)) := by
  rintro ⟨a, b⟩
  have hp : 17/20 < p := by
    by_contra hc; push_neg at hc
    have := wC_weight.mono ⟨h0, h1⟩ ⟨by norm_num, by norm_num⟩ hc
    have e : wC (17/20) = 199/250 := by norm_num [wC]
    rw [e] at this; linarith
  have hq : 1/5 < 1 - p := by
    by_contra hc; push_neg at hc
    have := wC_weight.mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hc
    have e : wC (1/5) = 36/125 := by norm_num [wC]
    rw [e] at this; linarith
  linarith

/-- no jackpot allocation weakly dominates `U(Y) = (4/5, 3/10)` -/
theorem no_jackpot_dominates {A : Set Ω} (hA : MeasurableSet A) (hPA : μ.real A = 1/2)
    {Z : Fin 2 → Ω → ℝ} (hZ : IsJackpot μ (fun _ => (1:ℝ)) Z) :
    ¬ (rho μ wC (Y A 0) ≤ rho μ wC (Z 0) ∧ rho μ wC (Y A 1) ≤ rho μ wC (Z 1)) := by
  obtain ⟨p, hp, hs, hu⟩ := jackpot_util wC_weight hZ
  obtain ⟨u0, u1⟩ := utility (μ := μ) hA hPA
  rw [u0, u1, hu 0, hu 1]
  simp only [Fin.sum_univ_two] at hs
  have : p 1 = 1 - p 0 := by linarith
  rw [this]
  exact no_dom_point (hp 0) (by linarith [hp 1])

theorem not_jackpot {A : Set Ω} (hA : MeasurableSet A) (hPA : μ.real A = 1/2) :
    ¬ IsJackpot μ (fun _ => (1:ℝ)) (Y A) := by
  have hc : μ Aᶜ ≠ 0 := by
    intro h
    have := probReal_compl_eq_one_sub (μ := μ) hA
    rw [Measure.real, h, hPA] at this; norm_num at this
  exact not_jackpot_of_value 0 (c := 1/2) (by norm_num) (by norm_num) hc
    (fun ω hω => by simp [Y, show ω ∉ A from hω])

end EqUpsD2

#print axioms EqUpsD2.two_agent_bound
#print axioms EqUpsD2.utility
#print axioms EqUpsD2.pareto
#print axioms EqUpsD2.no_jackpot_dominates
#print axioms EqUpsD2.not_jackpot
