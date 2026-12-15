/-
eq:ups:wT (Example "jackpot conjecture fails for a non-cavex weighting function").

Claim: w_T = piecewise linear through (0,0),(1/2,0),(2/3,9/10),(1,1); n = 3, X ≡ 1: the allocation uniform
over the permutations of (1/2,1/2,0) has Σ_i U_i = 27/20 > 1 = h(1). So J_3 fails for w_T.

Lean: EqBase (`rho`, `IsAlloc`). `wT` = w_T. h(1) = sup_{p∈Δ_3} Σ w_T(p_i) is `hset`'s greatest element.
"Uniform over the permutations of (1/2,1/2,0)": three events B0, B1, B2 = (B0 ∪ B1)ᶜ, with B0, B1
disjoint of probability 1/3 each (so each B_i has probability 1/3); agent i receives 1/2 off B_i and
0 on B_i (this is the uniform mixture of the three permutations; the six permutations of the claim
give the same three payoff vectors, each twice).
* `wT_weight`   : w_T is a weighting function;
* `h_one`       : IsGreatest {Σ w_T(p_i) : p ∈ Δ_3} 1, i.e. h(1) = 1 (attained at (1,0,0));
* `perm_alloc`  : the allocation is an allocation of 1 and Σ ρ_{w_T}(Y_i) = 27/20;
* `J3_fails`    : there is an allocation with Σ_i U_i > h(1) (the negation of V(1) = h(1)).
On any probability space carrying two disjoint events of probability 1/3 (every atomless space).
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqUpsWT

noncomputable def wT (s : ℝ) : ℝ :=
  if s ≤ 1/2 then 0 else if s ≤ 2/3 then 27/5 * (s - 1/2) else 9/10 + 3/10 * (s - 2/3)

lemma wT_weight : IsWeight wT where
  mono := by
    intro a _ b _ hab
    unfold wT
    split_ifs <;> linarith
  zero := by norm_num [wT]
  one := by norm_num [wT]

lemma wT_le_one {s : ℝ} (hs : s ≤ 1) : wT s ≤ 1 := by unfold wT; split_ifs <;> linarith

lemma wT_zero {s : ℝ} (hs : s ≤ 1/2) : wT s = 0 := by unfold wT; rw [if_pos hs]

/-- the set of jackpot scores `Σ_i w_T(p_i)`, `p ∈ Δ_3` -/
def hset : Set ℝ := {v | ∃ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ v = ∑ i, wT (p i)}

theorem h_one : IsGreatest hset 1 := by
  constructor
  · refine ⟨![1, 0, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three, wT_weight.one, wT_weight.zero]
  · rintro v ⟨p, hp, hs, rfl⟩
    simp only [Fin.sum_univ_three] at hs ⊢
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
    by_cases a : p 0 ≤ 1/2
    · rw [wT_zero a]
      by_cases b : p 1 ≤ 1/2
      · rw [wT_zero b]
        linarith [wT_le_one (s := p 2) (by linarith)]
      · rw [wT_zero (show p 2 ≤ 1/2 by linarith)]
        linarith [wT_le_one (s := p 1) (by linarith)]
    · rw [wT_zero (show p 1 ≤ 1/2 by linarith), wT_zero (show p 2 ≤ 1/2 by linarith)]
      linarith [wT_le_one (s := p 0) (by linarith)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- the allocation: agent `i` receives `1/2` off `B_i` -/
noncomputable def permAlloc (B0 B1 : Set Ω) : Fin 3 → Ω → ℝ :=
  ![B0ᶜ.indicator (fun _ => 1/2), B1ᶜ.indicator (fun _ => 1/2),
    ((B0 ∪ B1)ᶜ)ᶜ.indicator (fun _ => 1/2)]

theorem perm_alloc {B0 B1 : Set Ω} (m0 : MeasurableSet B0) (m1 : MeasurableSet B1)
    (hd : Disjoint B0 B1) (p0 : μ.real B0 = 1/3) (p1 : μ.real B1 = 1/3) :
    IsAlloc (fun _ => (1:ℝ)) (permAlloc B0 B1) ∧
    ∑ i, rho μ wT (permAlloc B0 B1 i) = 27/20 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact measurable_const.indicator m0.compl
    · exact measurable_const.indicator m1.compl
    · exact measurable_const.indicator (m0.union m1).compl.compl
  · intro i ω; fin_cases i <;> simp [permAlloc, Set.indicator] <;> split_ifs <;> norm_num
  · intro ω
    simp only [Fin.sum_univ_three, permAlloc]
    by_cases h0 : ω ∈ B0
    · have h1 : ω ∉ B1 := Set.disjoint_left.1 hd h0
      simp [h0, h1]; norm_num
    · by_cases h1 : ω ∈ B1
      · simp [h0, h1]; norm_num
      · simp [h0, h1]; norm_num
  · have c0 : μ.real B0ᶜ = 2/3 := by rw [probReal_compl_eq_one_sub m0, p0]; norm_num
    have c1 : μ.real B1ᶜ = 2/3 := by rw [probReal_compl_eq_one_sub m1, p1]; norm_num
    have c2 : μ.real ((B0 ∪ B1)ᶜ)ᶜ = 2/3 := by
      rw [compl_compl, measureReal_union hd m1, p0, p1]; norm_num
    have w23 : wT (2/3) = 9/10 := by norm_num [wT]
    simp only [Fin.sum_univ_three, permAlloc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [rho_ind wT_weight _ (by norm_num), rho_ind wT_weight _ (by norm_num),
      rho_ind wT_weight _ (by norm_num), c0, c1, c2, w23]
    norm_num

/-- J_3 fails: an allocation of 1 with `Σ_i U_i = 27/20 > 1 = h(1)` -/
theorem J3_fails {B0 B1 : Set Ω} (m0 : MeasurableSet B0) (m1 : MeasurableSet B1)
    (hd : Disjoint B0 B1) (p0 : μ.real B0 = 1/3) (p1 : μ.real B1 = 1/3) :
    ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ ∑ i, rho μ wT (Y i) = 27/20 ∧
      ∀ v ∈ hset, v < ∑ i, rho μ wT (Y i) := by
  obtain ⟨ha, hs⟩ := perm_alloc (μ := μ) m0 m1 hd p0 p1
  refine ⟨_, ha, hs, fun v hv => ?_⟩
  rw [hs]; have := h_one.2 hv; linarith

end EqUpsWT

#print axioms EqUpsWT.h_one
#print axioms EqUpsWT.perm_alloc
#print axioms EqUpsWT.J3_fails
