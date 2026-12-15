/-
eq:ups:ev (Example "computational evidence for the jackpot conjecture", claimed, unrefereed).

Claim: Exact re-evaluation of finite models (mixed-integer programmes on payoff grids and on
equal-probability cells, n = 3, X ≡ 1, piecewise-linear w; searches over n ≤ 6) found no value above
h(λ) for cavex w: gap 0 (up to solver tolerance) for several cavex w, 37 random cavex w with γ ≥ 1/3,
47 random cavex w with 0 < γ < 1/3 at n = 3, and 40 random cavex w with γ ∈ [1/4,1/3) at n = 4;
positive controls with w_T find the gap 7/60. This is numerical evidence only, on finite models.

What can be checked exactly: only the positive control. The random weighting functions and the solver
runs are not listed in the document (and a zero gap on a grid proves nothing, as the proof says), so the
cavex part is NOT checked (NOT-DONE by nature: statistical/numerical evidence without stated instances).

Lean (EqBase; w_T through (0,0),(1/2,0),(2/3,9/10),(1,1); n = 3; λ = (1/3,1/3,1/3) ∈ Δ_3):
* `upper` : for EVERY allocation Y of 1, Σ_i (1/3) ρ_{w_T}(Y_i) ≤ 9/20 (from w_T(s) ≤ 27/20 s);
* `attained` : the allocation uniform over the permutations of (1/2,1/2,0) (on any space with two
  disjoint events of probability 1/3) attains 9/20, and it lies on the grid (1/12)Z³ used by the MIP;
* `h_third` : h(λ) = max_{p∈Δ_3} Σ (1/3) w_T(p_i) = 1/3;
* `gap` : V(λ) - h(λ) = 9/20 - 1/3 = 7/60 exactly (V(λ) is the supremum, attained).
So the positive-control value 7/60 is the exact gap for λ = 1/3·1 (equivalently 7/20 for λ = 1).
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqUpsEv

noncomputable def wT (s : ℝ) : ℝ :=
  if s ≤ 1/2 then 0 else if s ≤ 2/3 then 27/5 * (s - 1/2) else 9/10 + 3/10 * (s - 2/3)

lemma wT_weight : IsWeight wT where
  mono := by
    intro a _ b _ hab
    unfold wT
    split_ifs <;> linarith
  zero := by norm_num [wT]
  one := by norm_num [wT]

lemma wT_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : wT s ≤ 27/20 * s := by
  unfold wT; split_ifs <;> linarith

lemma wT_le_one {s : ℝ} (hs : s ≤ 1) : wT s ≤ 1 := by unfold wT; split_ifs <;> linarith

lemma wT_zero {s : ℝ} (hs : s ≤ 1/2) : wT s = 0 := by unfold wT; rw [if_pos hs]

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

theorem upper {Y : Fin 3 → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∑ i, (1/3 : ℝ) * rho μ wT (Y i) ≤ 9/20 := by
  have r := fun i => rho_le_affine (μ := μ) wT_weight (a := 0) (b := 27/20)
    (fun s hs => by linarith [wT_le hs.1 hs.2]) (hY.1 i) (hY.2.1 i) (alloc_le_one hY i)
  simp only [Fin.sum_univ_three]
  linarith [r 0, r 1, r 2, alloc_mean (μ := μ) hY]

/-- the allocation uniform over the permutations of `(1/2,1/2,0)`: agent `i` gets `1/2` off `B_i` -/
noncomputable def permAlloc (B0 B1 : Set Ω) : Fin 3 → Ω → ℝ :=
  ![B0ᶜ.indicator (fun _ => 1/2), B1ᶜ.indicator (fun _ => 1/2),
    ((B0 ∪ B1)ᶜ)ᶜ.indicator (fun _ => 1/2)]

theorem attained {B0 B1 : Set Ω} (m0 : MeasurableSet B0) (m1 : MeasurableSet B1)
    (hd : Disjoint B0 B1) (p0 : μ.real B0 = 1/3) (p1 : μ.real B1 = 1/3) :
    IsAlloc (fun _ => (1:ℝ)) (permAlloc B0 B1) ∧
    ∑ i, (1/3 : ℝ) * rho μ wT (permAlloc B0 B1 i) = 9/20 ∧
    (∀ i ω, ∃ k : ℤ, permAlloc B0 B1 i ω = k / 12) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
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
  · have key : ∀ i ω, permAlloc B0 B1 i ω = 0 ∨ permAlloc B0 B1 i ω = 1/2 := by
      intro i ω; fin_cases i <;> simp [permAlloc, Set.indicator] <;> tauto
    intro i ω
    rcases key i ω with h | h
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨6, by rw [h]; norm_num⟩

/-- `h(λ) = 1/3` for `λ = (1/3,1/3,1/3)` -/
theorem h_third : IsGreatest {v | ∃ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    v = ∑ i, (1/3 : ℝ) * wT (p i)} (1/3) := by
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
      · rw [wT_zero b]; linarith [wT_le_one (s := p 2) (by linarith)]
      · rw [wT_zero (show p 2 ≤ 1/2 by linarith)]
        linarith [wT_le_one (s := p 1) (by linarith)]
    · rw [wT_zero (show p 1 ≤ 1/2 by linarith), wT_zero (show p 2 ≤ 1/2 by linarith)]
      linarith [wT_le_one (s := p 0) (by linarith)]

/-- the positive-control gap: `V(λ) - h(λ) = 7/60` with `V(λ) = 9/20` attained -/
theorem gap {B0 B1 : Set Ω} (m0 : MeasurableSet B0) (m1 : MeasurableSet B1)
    (hd : Disjoint B0 B1) (p0 : μ.real B0 = 1/3) (p1 : μ.real B1 = 1/3) :
    IsGreatest {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      v = ∑ i, (1/3 : ℝ) * rho μ wT (Y i)} (9/20) ∧ (9/20 : ℝ) - 1/3 = 7/60 := by
  obtain ⟨ha, hv, -⟩ := attained (μ := μ) m0 m1 hd p0 p1
  refine ⟨⟨⟨_, ha, hv.symm⟩, ?_⟩, by norm_num⟩
  rintro v ⟨Y, hY, rfl⟩
  exact upper hY

end EqUpsEv

#print axioms EqUpsEv.upper
#print axioms EqUpsEv.attained
#print axioms EqUpsEv.h_third
#print axioms EqUpsEv.gap
