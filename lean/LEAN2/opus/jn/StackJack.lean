/-
StackJack: jackpot allocations on an atomless space and the identity `V = H` once the upper bound
`Σ ρ_{f_i}(Y_i) ≤ H` is known for every allocation; attainment of `H` for upper semicontinuous
functions (compactness of `Δ_n`).
-/
import StackCore

open MeasureTheory Set Filter Topology EqBase StackMajor StackBlock StackCore

namespace StackJack

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `ρ_f(1_C) = f(P(C))` for any `f` with `f(0) = 0` -/
lemma rho_ind_gen {f : ℝ → ℝ} (hf0 : f 0 = 0) {C : Set Ω} :
    rho μ f (C.indicator fun _ => (1:ℝ)) = f (μ.real C) := by
  have h1 : ∀ ω, C.indicator (fun _ => (1:ℝ)) ω ≤ 1 := fun ω => by
    by_cases h : ω ∈ C <;> simp [h]
  rw [rho_eq_interval hf0 zero_le_one h1, integral_eq_const_on_Ioo zero_le_one (c := f (μ.real C))]
  · ring
  intro s hs
  congr 1
  unfold surv
  congr 1
  ext ω
  by_cases h : ω ∈ C <;> simp [h, hs.2, not_lt.2 hs.1.le]

/-- on an atomless space every `p ∈ Δ_n` is the winning-probability vector of a jackpot
allocation of 1 -/
theorem jackpot_exists (ha : EqAtomless.Atomless μ) {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ simplex n) :
    ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ IsJackpot μ (fun _ => (1:ℝ)) Y ∧
      ∀ f : ℝ → ℝ, f 0 = 0 → ∀ i, rho μ f (Y i) = f (p i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exfalso; have := hp.2; simp at this
    · exact ⟨m, rfl⟩
  obtain ⟨C, hCm, hCd, hCu, hCp⟩ := EqAtomless.partition μ ha MeasurableSet.univ p hp.1
    (by rw [hp.2, probReal_univ])
  refine ⟨fun i => (C i).indicator fun _ => (1:ℝ), ⟨fun i => measurable_const.indicator (hCm i),
    fun i ω => by by_cases h : ω ∈ C i <;> simp [h], fun ω => ?_⟩, ⟨C, hCm, hCd, ?_, fun i => ?_⟩,
    fun f hf0 i => by rw [rho_ind_gen hf0, hCp i]⟩
  · have : ω ∈ ⋃ i, C i := by rw [hCu]; trivial
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    show ∑ i, (C i).indicator (fun _ => (1:ℝ)) ω = 1
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro i _ hik
      have : ω ∉ C i := Set.disjoint_left.1 (hCd hik.symm) hk
      simp [this]
    · simp
  · exact hCu
  · exact Filter.EventuallyEq.rfl

/-- `V = H` and attainment by a jackpot, given the upper bound for every allocation -/
theorem V_eq_H (ha : EqAtomless.Atomless μ) {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ → ℝ}
    (hu0 : ∀ i, u i 0 = 0) (hbdd : BddAbove (Hset u))
    (hbound : ∀ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y → ∑ i, rho μ (u i) (Y i) ≤ Hval u) :
    Vval μ u = Hval u ∧
      ∀ p ∈ simplex n, ∑ i, u i (p i) = Hval u →
        ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ IsJackpot μ (fun _ => (1:ℝ)) Y ∧
          ∑ i, rho μ (u i) (Y i) = Vval μ u := by
  have hVb : BddAbove (Vset μ u) := ⟨Hval u, by rintro _ ⟨Y, hY, rfl⟩; exact hbound Y hY⟩
  have hjack : ∀ p ∈ simplex n, ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      IsJackpot μ (fun _ => (1:ℝ)) Y ∧ ∑ i, rho μ (u i) (Y i) = ∑ i, u i (p i) := by
    intro p hp
    obtain ⟨Y, hY, hJ, hr⟩ := jackpot_exists ha hp
    exact ⟨Y, hY, hJ, Finset.sum_congr rfl fun i _ => hr (u i) (hu0 i) i⟩
  have hVne : (Vset μ u).Nonempty := by
    obtain ⟨p, hp⟩ := simplex_nonempty hn
    obtain ⟨Y, hY, -, -⟩ := hjack p hp
    exact ⟨_, Y, hY, rfl⟩
  have hVH : Vval μ u = Hval u := by
    apply le_antisymm
    · exact csSup_le hVne (by rintro _ ⟨Y, hY, rfl⟩; exact hbound Y hY)
    · refine csSup_le ((simplex_nonempty hn).image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨Y, hY, -, hs⟩ := hjack p hp
      show ∑ i, u i (p i) ≤ Vval μ u
      rw [← hs]; exact le_csSup hVb ⟨Y, hY, rfl⟩
  refine ⟨hVH, fun p hp hpH => ?_⟩
  obtain ⟨Y, hY, hJ, hs⟩ := hjack p hp
  exact ⟨Y, hY, hJ, by rw [hs, hpH, hVH]⟩

/-- `Δ_n` is compact -/
lemma simplex_compact (n : ℕ) : IsCompact (simplex n) := by
  have hsub : simplex n ⊆ Set.pi univ fun _ => Icc (0:ℝ) 1 :=
    fun p hp i _ => simplex_mem hp i
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {p : Fin n → ℝ | ∀ i, 0 ≤ p i} := by
    simp only [setOf_forall, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {p : Fin n → ℝ | ∑ i, p i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

/-- `H` is attained when every `f_i` is upper semicontinuous on `[0,1]` -/
theorem H_attained_of_usc {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ → ℝ}
    (husc : ∀ i, UpperSemicontinuousOn (u i) (Icc 0 1)) :
    ∃ p ∈ simplex n, ∑ i, u i (p i) = Hval u := by
  have hF : UpperSemicontinuousOn (fun p : Fin n → ℝ => ∑ i, u i (p i)) (simplex n) :=
    upperSemicontinuousOn_sum fun i _ =>
      (husc i).comp (continuous_apply i).continuousOn fun p hp => simplex_mem hp i
  obtain ⟨p, hp, hmax⟩ := hF.exists_isMaxOn (simplex_nonempty hn) (simplex_compact n)
  have hbdd : BddAbove (Hset u) := ⟨_, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩
  refine ⟨p, hp, le_antisymm (le_Hval hbdd hp) ?_⟩
  exact csSup_le ((simplex_nonempty hn).image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq)

end StackJack

#print axioms StackJack.V_eq_H
#print axioms StackJack.H_attained_of_usc
