/-
eq:ups:D8 (Example "the source's own weighting function: a Pareto optimum that is not a jackpot, eight
agents").

Claim: X ≡ 1, n = 8, distortion agents with w_g(p) = p^g/(p^g+(1-p)^g)^{1/g}, g = 0.71. Let
Y_1 = c + (1-c)·1_{A_1}, Y_j = (1-c)·1_{A_j} (j = 2..8), c = 21/40, P(A_1) = 433/1000, P(A_j) = 81/1000.
Then U_1 > w_g(0.84243), U_j > w_g(0.025729) and 0.84243 + 7·0.025729 > 1, so no jackpot weakly dominates
U(Y); since w_g is strictly increasing, a Pareto optimum with utility at least U(Y) exists and it is not
a jackpot.

Lean (EqBase objects; EqTK: `wTK` = w_g with g = 71/100, numeric enclosures copied from the H12 K1 file,
and the NEW proof `wTK_strictMono` that w_g is strictly increasing on [0,1]):
* `alloc_utility` : on a measurable partition into 8 cells (A_1,...,A_8) of probabilities 433/1000,
  81/1000 (x7), (Y_i) is an allocation of 1 with U_1 = c + (1-c) w_g(433/1000), U_j = (1-c) w_g(81/1000);
* `bounds` : U_1 > w_g(84243/100000), U_j > w_g(25729/1000000), 84243/100000 + 7·25729/1000000 > 1;
* `no_jackpot_dominates` : no p ∈ Δ_8 has ŵ_g(p) ≥ U(Y) componentwise (uses strict monotonicity);
* `dominating_not_jackpot` : every allocation Z with U(Z) ≥ U(Y) componentwise is NOT a jackpot
  allocation (stronger than needed: no hypothesis);
* `exists_PO_not_jackpot` : CONDITIONAL on the compactness lemma of the proofs (every attainable
  utility vector is dominated by the utility of a Pareto optimum): a Pareto optimum dominating U(Y)
  exists and is not a jackpot.
Only the existence of a dominating Pareto optimum (compactness of UPS(1)) is assumed.
The uniform-law theorem below verifies ER at constant wealth, constructs
the eight cells, and discharges compactness by weak convergence and
law realisation. The shape cross-reference in rdu:tk is separate.
-/
import EqBase
import EqConstantCompact
import EqUniformLaw
import Mathlib.Analysis.Convex.Combination
import EqTK

open MeasureTheory Set EqBase EqTK

namespace EqUpsD8

noncomputable def c : ℝ := 21/40

/-- payoff table: cell `k` is `A_{k+1}`; agent `i` is agent `i+1` -/
noncomputable def tab (k i : Fin 8) : ℝ :=
  if i = 0 then (if k = 0 then 1 else c) else (if k = i then 1 - c else 0)

noncomputable def prob (k : Fin 8) : ℝ := if k = 0 then 433/1000 else 81/1000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def Y (C : Fin 8 → Set Ω) : Fin 8 → Ω → ℝ := fun i => cellFun C (fun k => tab k i)

theorem alloc_utility {C : Fin 8 → Set Ω} (hC : IsCellPartition C)
    (hp : ∀ k, μ.real (C k) = prob k) :
    IsAlloc (fun _ => (1:ℝ)) (Y C) ∧ rho μ wTK (Y C 0) = c + (1 - c) * wTK (433/1000) ∧
      ∀ j : Fin 8, j ≠ 0 → rho μ wTK (Y C j) = (1 - c) * wTK (81/1000) := by
  refine ⟨cell_isAlloc hC tab (fun k i => ?_) (fun k ω _ => ?_), ?_, fun j hj => ?_⟩
  · unfold tab c; split_ifs <;> norm_num
  · unfold tab
    rw [Fin.sum_univ_succ]
    simp only [if_pos rfl, Fin.succ_ne_zero, if_false]
    by_cases hk : k = 0
    · subst hk
      have : ∀ x : Fin 7, ((0 : Fin 8) = x.succ) = False := fun x => by simp [(Fin.succ_ne_zero x).symm]
      simp [this]
    · obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk
      simp only [Fin.succ_ne_zero, if_false, Fin.succ_inj]
      rw [Finset.sum_ite_eq]; simp [c]
  · show rho μ wTK (cellFun C fun k => tab k 0) = c + (1 - c) * wTK (433/1000)
    rw [rho_cell_two_level (d1 := c) (d2 := 1 - c) wTK_weight hC (by norm_num [c])
      (by norm_num [c]) (fun k => by unfold tab; by_cases hk : k = 0 <;> simp [hk])]
    simp only [hp]
    have e1 : (∑ k : Fin 8, if tab k 0 ≠ 0 then prob k else 0) = 1 := by
      simp [tab, prob, c, Fin.sum_univ_succ]; norm_num
    have e2 : (∑ k : Fin 8, if tab k 0 = c + (1 - c) then prob k else 0) = 433/1000 := by
      simp [tab, prob, c, Fin.sum_univ_succ]; norm_num
    rw [e1, e2, wTK_one, mul_one]
  · show rho μ wTK (cellFun C fun k => tab k j) = (1 - c) * wTK (81/1000)
    rw [rho_cell_two_level (d1 := 1 - c) (d2 := 0) wTK_weight hC (by norm_num [c]) le_rfl
      (fun k => by unfold tab; simp only [hj, if_false]; by_cases hk : k = j <;> simp [hk])]
    simp only [hp, zero_mul, add_zero]
    have e1 : (∑ k : Fin 8, if tab k j ≠ 0 then prob k else 0) = 81/1000 := by
      unfold tab
      simp only [hj, if_false]
      rw [Finset.sum_eq_single j]
      · simp [c, prob, hj]; norm_num
      · intro k _ hk; simp [hk]
      · simp
    rw [e1]

theorem bounds :
    wTK (84243/100000) < c + (1 - c) * wTK (433/1000) ∧
    wTK (25729/1000000) < (1 - c) * wTK (81/1000) ∧ (84243/100000 : ℝ) + 7 * (25729/1000000) > 1 :=
  ⟨D8_agent1, D8_agentj, D8_sum.1⟩

/-- no jackpot vector `ŵ_g(p)`, `p ∈ Δ_8`, weakly dominates `U(Y)` -/
theorem no_jackpot_dominates (p : Fin 8 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (h1 : c + (1 - c) * wTK (433/1000) ≤ wTK (p 0))
    (hj : ∀ j : Fin 8, j ≠ 0 → (1 - c) * wTK (81/1000) ≤ wTK (p j)) : False := by
  have hle1 : ∀ i, p i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i); linarith
  have b1 : 84243/100000 < p 0 := by
    by_contra h; push_neg at h
    have := wTK_strictMono.monotoneOn ⟨hp 0, hle1 0⟩ ⟨by norm_num, by norm_num⟩ h
    linarith [bounds.1]
  have bj : ∀ j : Fin 8, j ≠ 0 → 25729/1000000 < p j := by
    intro j hj0
    by_contra h; push_neg at h
    have := wTK_strictMono.monotoneOn ⟨hp j, hle1 j⟩ ⟨by norm_num, by norm_num⟩ h
    linarith [bounds.2.1, hj j hj0]
  rw [Fin.sum_univ_succ] at hs
  have hrest : ∑ i : Fin 7, (25729/1000000 : ℝ) < ∑ i : Fin 7, p i.succ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => bj i.succ (Fin.succ_ne_zero i))
  simp at hrest
  linarith [bounds.2.2]

/-- every allocation dominating `U(Y)` is not a jackpot allocation -/
theorem dominating_not_jackpot {C : Fin 8 → Set Ω} (hC : IsCellPartition C)
    (hp : ∀ k, μ.real (C k) = prob k) {Z : Fin 8 → Ω → ℝ}
    (hdom : ∀ i, rho μ wTK (Y C i) ≤ rho μ wTK (Z i)) : ¬ IsJackpot μ (fun _ => (1:ℝ)) Z := by
  intro hJ
  obtain ⟨q, hq, hqs, hu⟩ := jackpot_util wTK_weight hJ
  obtain ⟨-, u0, uj⟩ := alloc_utility (μ := μ) hC hp
  refine no_jackpot_dominates q hq hqs ?_ (fun j hj => ?_)
  · rw [← hu 0, ← u0]; exact hdom 0
  · rw [← hu j, ← uj j hj]; exact hdom j

/-- CONDITIONAL on the compactness lemma: a Pareto optimum dominating `U(Y)` exists; it is not a
jackpot allocation -/
theorem exists_PO_not_jackpot {C : Fin 8 → Set Ω} (hC : IsCellPartition C)
    (hp : ∀ k, μ.real (C k) = prob k)
    (hcomp : ∀ W : Fin 8 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) W → ∃ Z, IsPO μ wTK (fun _ => (1:ℝ)) Z ∧
      ∀ i, rho μ wTK (W i) ≤ rho μ wTK (Z i)) :
    ∃ Z, IsPO μ wTK (fun _ => (1:ℝ)) Z ∧ (∀ i, rho μ wTK (Y C i) ≤ rho μ wTK (Z i)) ∧
      ¬ IsJackpot μ (fun _ => (1:ℝ)) Z := by
  obtain ⟨Z, hZ, hdom⟩ := hcomp _ (alloc_utility (μ := μ) hC hp).1
  exact ⟨Z, hZ, hdom, dominating_not_jackpot hC hp hdom⟩



#print axioms EqUpsD8.alloc_utility
#print axioms EqUpsD8.bounds
#print axioms EqUpsD8.no_jackpot_dominates
#print axioms EqUpsD8.dominating_not_jackpot
#print axioms EqUpsD8.exists_PO_not_jackpot
#print axioms EqTK.wTK_strictMono

theorem D8_of_uniform (U : Ω → ℝ) (hUm : Measurable U)
    (hU : μ.map U = volume.restrict (Ioo 0 1)) :
    ∃ C : Fin 8 → Set Ω, IsCellPartition C ∧ (∀ k, μ.real (C k) = prob k) ∧
      ∃ Z, IsPO μ wTK (fun _ => (1:ℝ)) Z ∧ (∀ i, rho μ wTK (Y C i) ≤ rho μ wTK (Z i)) ∧
        ¬ IsJackpot μ (fun _ => (1:ℝ)) Z := by
  have ha := EqUniformLaw.atomless_of_uniform U hUm hU
  obtain ⟨C,hCm,hCd,hCu,hCp⟩ := EqAtomless.partition μ ha MeasurableSet.univ prob
    (by intro i; fin_cases i <;> norm_num [prob]) (by norm_num [Fin.sum_univ_succ, prob])
  have hC : IsCellPartition C := ⟨hCm,hCd,fun ω => mem_iUnion.mp (by rw [hCu]; trivial)⟩
  have hr : EqConstantCompact.RealisesAll μ 8 := by
    intro P
    let : Nonempty (EqConstantCompact.Simplex 8) := ⟨⟨_, single_mem_stdSimplex ℝ (0 : Fin 8)⟩⟩
    exact EqUniformLaw.realise U hUm hU P.toMeasure
  have hcont : ContinuousOn wTK (Icc 0 1) := by
    unfold wTK
    have h₁ : Continuous (fun p : ℝ => p ^ (71/100 : ℝ)) := Real.continuous_rpow_const (by norm_num)
    have h₂ : Continuous (fun p : ℝ => (1-p) ^ (71/100 : ℝ)) :=
      h₁.comp (continuous_const.sub continuous_id)
    apply h₁.continuousOn.div
    · apply Continuous.continuousOn
      exact (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 100/71)).comp (h₁.add h₂)
    · intro p hp
      have hsum : 0 < p ^ (71/100 : ℝ) + (1-p) ^ (71/100 : ℝ) := by
        have hp' : 0 ≤ p := hp.1
        have hq' : 0 ≤ 1-p := sub_nonneg.mpr hp.2
        rcases hp'.eq_or_lt with h | h
        · rw [← h]; norm_num
        · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h _) (Real.rpow_nonneg hq' _)
      exact (Real.rpow_pos_of_pos hsum _).ne'
  exact ⟨C,hC,hCp,exists_PO_not_jackpot hC hCp
    (EqConstantCompact.dominating_allocation wTK_weight hcont hr)⟩

#print axioms EqUpsD8.D8_of_uniform
end EqUpsD8
