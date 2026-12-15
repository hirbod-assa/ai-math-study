/-
eq:ups:stack (Theorem "stacking: two arbitrary agents and any number of concave agents"),
APPROACH/claims/eq.tex l.222; proof APPROACH/proofs/eq.tex, label eqP:ups, paragraph "Stacking".

Statement checked: for `n ≥ 2`, generalised weightings `f_1, f_2` and continuous concave `g_j`
(`g_j(0) = 0`), every allocation `Y` of 1 has
  `ρ_{f_1}(Y_1) + ρ_{f_2}(Y_2) + Σ_{j≥3} ρ_{g_j}(Y_j) ≤ H(f_1, f_2, g_3, …, g_n)`;
hence `V = H`, attained by a jackpot allocation when `H` is attained (for instance when all
functions are upper semicontinuous); three copies of `w_T` give `V > H`.

Lean (definitions in StackCore, checked against eq.tex l.211-220):
* the two arbitrary agents are any two distinct indices `b` (placed at the bottom) and `t` (at the
  top); every other index `j` carries a function concave on `[0,1]` with `u j 0 = 0`.  Continuity of
  the `g_j` is NOT needed (the statement below is stronger than the claim);
* `IsGenW f`: bounded and Borel on `[0,1]`, `f 0 = 0`;  `Hval u = sup_{Δ_n} Σ u_i(p_i)`,
  `Vval μ u = sup_Y Σ ρ_{u_i}(Y_i)` (sSup); jackpot = EqBase `IsJackpot μ 1`;
* atomless: `EqAtomless.Atomless μ`.  The bound (part 1) holds on every probability space; atomlessness
  is used only to realise jackpots with prescribed winning probabilities (parts 2-5).
* `w_T` = `EqUpsWT.wT` (piecewise linear through (0,0),(1/2,0),(2/3,9/10),(1,1)).

Proof of the bound (all in StackMajor/StackBlock/StackCore, no hypothesis beyond those displayed):
the level `s ∈ (0,1]` is covered by the bottom agent with probability `S_{Y_b}(s)`, by the top
agent with probability `P(1 - Y_t ≤ s)` and by a middle agent `j` with probability
`E[(Y_j/M) 1{Y_b ≤ s < 1 - Y_t}]`, `M = Σ_{middle} Y_k` (consecutive placement averaged over a
uniform rotation of the middle block); the coverage vector lies in `Δ_n` at every level; the
bottom and top agents are exact, a middle agent satisfies `ρ_g(Y_j) ≤ ∫ g(coverage)` by the
majorisation inequality (`StackBlock.block_major`); integrate the pointwise bound by `H`.
-/
import StackJack
import EqUpsWT

open MeasureTheory Set Filter EqBase StackMajor StackBlock StackCore StackJack

namespace EqUpsStackFull

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma wT_Hval : Hval (fun _ : Fin 3 => EqUpsWT.wT) = 1 := by
  have : Hset (fun _ : Fin 3 => EqUpsWT.wT) = EqUpsWT.hset := by
    ext v; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp.1, hp.2, rfl⟩
    · rintro ⟨p, h0, h1, rfl⟩; exact ⟨p, ⟨h0, h1⟩, rfl⟩
  unfold Hval; rw [this]; exact EqUpsWT.h_one.csSup_eq

lemma wT_V (ha : EqAtomless.Atomless μ) : 27/20 ≤ Vval μ (fun _ : Fin 3 => EqUpsWT.wT) := by
  obtain ⟨C, hCm, hCd, -, hCp⟩ := EqAtomless.partition μ ha MeasurableSet.univ
    (n := 2) (fun _ => 1/3) (fun _ => by norm_num) (by simp)
  obtain ⟨hA, hs⟩ := EqUpsWT.perm_alloc (μ := μ) (hCm 0) (hCm 1) (hCd (by decide)) (hCp 0) (hCp 1)
  have hb : BddAbove (Vset μ (fun _ : Fin 3 => EqUpsWT.wT)) := by
    refine ⟨3, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    have : ∀ i, rho μ EqUpsWT.wT (Y i) ≤ 1 := fun i => by
      have := rho_le_affine (μ := μ) EqUpsWT.wT_weight (a := 1) (b := 0)
        (fun s hs => by simpa using EqUpsWT.wT_le_one hs.2) (hY.1 i) (hY.2.1 i) (alloc_one hY i)
      simpa using this
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  rw [← hs]
  exact le_csSup hb ⟨_, hA, rfl⟩

/-- **eq:ups:stack, full statement.** -/
theorem eq_ups_stack_full (ha : EqAtomless.Atomless μ) :
    (∀ {n : ℕ} (u : Fin n → ℝ → ℝ) (b t : Fin n), b ≠ t → IsGenW (u b) → IsGenW (u t) →
      (∀ j, j ≠ b → j ≠ t → ConcaveOn ℝ (Icc 0 1) (u j) ∧ u j 0 = 0) →
      -- (1) the stacking bound for every allocation of 1
      (∀ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y → ∑ i, rho μ (u i) (Y i) ≤ Hval u) ∧
      -- (2) V = H
      Vval μ u = Hval u ∧
      -- (3) attained by a jackpot allocation when H is attained
      (∀ p ∈ simplex n, ∑ i, u i (p i) = Hval u →
        ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ IsJackpot μ (fun _ => (1:ℝ)) Y ∧
          ∑ i, rho μ (u i) (Y i) = Vval μ u) ∧
      -- (4) in particular when all functions are upper semicontinuous on [0,1]
      ((∀ i, UpperSemicontinuousOn (u i) (Icc 0 1)) →
        ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ IsJackpot μ (fun _ => (1:ℝ)) Y ∧
          ∑ i, rho μ (u i) (Y i) = Vval μ u)) ∧
    -- (5) three copies of w_T: V > H (H = 1, V ≥ 27/20)
    (Hval (fun _ : Fin 3 => EqUpsWT.wT) = 1 ∧ 27/20 ≤ Vval μ (fun _ : Fin 3 => EqUpsWT.wT) ∧
      Hval (fun _ : Fin 3 => EqUpsWT.wT) < Vval μ (fun _ : Fin 3 => EqUpsWT.wT)) := by
  refine ⟨fun {n} u b t hbt hb ht hmid => ?_, ⟨wT_Hval, wT_V ha, by linarith [wT_Hval, wT_V (μ := μ) ha]⟩⟩
  have hn : 0 < n := Fin.pos b
  have hbdd : BddAbove (Hset u) := Hset_bdd fun i => by
    by_cases hib : i = b
    · subst hib; exact hb.bdd
    by_cases hit : i = t
    · subst hit; exact ht.bdd
    obtain ⟨hc, -⟩ := hmid i hib hit
    exact ⟨_, StackMajor.concave_bound hc⟩
  have hu0 : ∀ i, u i 0 = 0 := fun i => by
    by_cases hib : i = b
    · subst hib; exact hb.zero
    by_cases hit : i = t
    · subst hit; exact ht.zero
    exact (hmid i hib hit).2
  have hbound : ∀ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y → ∑ i, rho μ (u i) (Y i) ≤ Hval u :=
    fun Y hY => stack_bound u hbt hb ht hmid (fun p hp => le_Hval hbdd hp) hY
  obtain ⟨hVH, hatt⟩ := V_eq_H ha hn hu0 hbdd hbound
  refine ⟨hbound, hVH, hatt, fun husc => ?_⟩
  obtain ⟨p, hp, hpH⟩ := H_attained_of_usc hn husc
  exact hatt p hp hpH

end EqUpsStackFull

#print axioms EqUpsStackFull.eq_ups_stack_full
