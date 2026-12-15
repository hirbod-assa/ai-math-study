/-
eq:ups:L (Theorem "one dominant agent, weights (L,1,…,1)"), APPROACH/claims/eq.tex; proof
APPROACH/proofs/eq.tex, "Proof of Theorem eq:ups:L".

Claim. Let `P` be atomless, `X ≡ 1`, `w` a continuous weighting function with `γ(w) ≥ 1/n`,
`L ≥ 1` and `λ = (L,1,…,1)`. Then `V(λ) = h(λ)`, attained by a jackpot allocation. Cavexity is not
used.

Lean modelling (conventions of opus/stack eq_ups_centre_full, definitions reused): `n = m+1 ≥ 1`
agents `Fin (m+1)`, agent `0` the dominant one, `lamL m L i = if i = 0 then L else 1`;
`IsWeight w`, `ContinuousOn w [0,1]`, `IsConcEnv w wb`, `IsGreatest (gammaSet w wb) γ`,
`1/(m+1) ≤ γ`, `1 ≤ L`; `V = Vlam` (sSup over allocations of 1), `h = hlam` (sSup over `Δ_n`).
Proof: centre bound with `c = 0` (EqUpsCentreFull.eq_ups_centre_full, opus/stack) gives `V ≤ h_0`;
`h_0 ≤ h` by the Jensen-and-secant improvement of codex2/A (EqUpsL.improve_mixed, unchanged),
applied to `w` extended constantly outside `[0,1]` (that lemma asks for global monotonicity);
attainment by continuity (StackJack.H_attained_of_usc) and jackpot realisation
(StackJack.jackpot_exists). The case `n = 1` is immediate (`h_0 = h`).
-/
import DomEnvBase
import eq_ups_L

open MeasureTheory Set Filter Topology EqBase StackCore StackJack EqUpsCentreFull

namespace EqUpsLFull

/-- the weights `(L,1,…,1)` -/
def lamL (m : ℕ) (L : ℝ) (i : Fin (m+1)) : ℝ := if i = 0 then L else 1

/-- `w` extended constantly outside `[0,1]` -/
noncomputable def wext (w : ℝ → ℝ) (x : ℝ) : ℝ := w (max 0 (min x 1))

variable {w wb : ℝ → ℝ} {γ : ℝ}

lemma wext_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : wext w x = w x := by
  unfold wext; rw [min_eq_left hx.2, max_eq_right hx.1]

lemma wext_mono (hw : IsWeight w) : Monotone (wext w) := by
  intro x y hxy
  unfold wext
  have hm : ∀ z : ℝ, max 0 (min z 1) ∈ Icc (0:ℝ) 1 :=
    fun z => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  exact hw.mono (hm x) (hm y) (max_le_max le_rfl (min_le_min hxy le_rfl))

/-- the finite step: `h_0(λ) ≤ h(λ)` for `λ = (L,1,…,1)` -/
theorem h0_le_hlam {m : ℕ} (hw : IsWeight w) (hwb : IsConcEnv w wb)
    (hγ : IsGreatest (gammaSet w wb) γ) (hγn : 1 / ((m:ℝ) + 1) ≤ γ) {L : ℝ} (hL : 1 ≤ L) :
    hc (lamL m L) w wb 0 ≤ hlam (lamL m L) w := by
  have hhb : BddAbove (Hset fun i x => lamL m L i * w x) :=
    Hset_bdd fun i => bdd_smul (w_bdd hw) _
  refine csSup_le ((simplex_nonempty (Nat.succ_pos m)).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  show ∑ i, uC (lamL m L) w wb 0 i (p i) ≤ hlam (lamL m L) w
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- one agent: the two objectives coincide
    refine le_trans (le_of_eq ?_) (le_Hval hhb hp)
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i
    simp [uC]
  · have hsplit : ∑ i, uC (lamL m L) w wb 0 i (p i) =
        L * wext w (p 0) + ∑ i : Fin m, wb (p i.succ) := by
      rw [Fin.sum_univ_succ]
      simp [uC, lamL, wext_eq (simplex_mem hp 0), Fin.succ_ne_zero]
    have hsimp : EqUpsL.simplex (p 0) (fun i : Fin m => p i.succ) := by
      refine ⟨simplex_mem hp 0, fun i => simplex_mem hp _, ?_⟩
      have := hp.2
      rwa [Fin.sum_univ_succ] at this
    have hcontact : ∀ s ∈ Icc 0 γ, wext w s = wb s := by
      intro s hs
      have hs1 : s ≤ 1 := hs.2.trans hγ.1.1.2
      rw [wext_eq ⟨hs.1, hs1⟩]
      exact hγ.1.2 s hs
    obtain ⟨g, hg, hle⟩ := EqUpsL.improve_mixed hm (wext w) wb L γ hL hγn hwb.1 (wext_mono hw)
      hcontact hsimp
    -- the improved point as a point of Δ_{m+1}
    set q : Fin (m+1) → ℝ := Fin.cons g (fun _ : Fin m => (1 - g) / m) with hq
    have hqs : q ∈ simplex (m+1) := by
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp [hq, hg.1.1]
        · simp only [hq, Fin.cons_succ]; exact (hg.2.1 j).1
      · rw [Fin.sum_univ_succ]
        simpa [hq] using hg.2.2
    have hval : ∑ i, lamL m L i * w (q i) = L * wext w g + (m:ℝ) * wext w ((1 - g) / m) := by
      rw [Fin.sum_univ_succ]
      simp [hq, lamL, Fin.succ_ne_zero, wext_eq hg.1, wext_eq (hg.2.1 ⟨0, hm⟩)]
    rw [hsplit]
    have hH := le_Hval hhb hqs
    rw [hval] at hH
    exact hle.trans hH

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **eq:ups:L, full statement.** `n = m+1` agents, weights `(L,1,…,1)`. -/
theorem eq_ups_L_full (ha : EqAtomless.Atomless μ) {m : ℕ} {w wb : ℝ → ℝ} (hw : IsWeight w)
    (hwc : ContinuousOn w (Icc 0 1)) (hwb : IsConcEnv w wb) {γ : ℝ}
    (hγ : IsGreatest (gammaSet w wb) γ) (hγn : 1 / ((m:ℝ) + 1) ≤ γ) {L : ℝ} (hL : 1 ≤ L) :
    Vlam μ (lamL m L) w = hlam (lamL m L) w ∧
    ∃ Y : Fin (m+1) → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ IsJackpot μ (fun _ => (1:ℝ)) Y ∧
      ∑ i, lamL m L i * rho μ w (Y i) = Vlam μ (lamL m L) w := by
  have hlam0 : ∀ i, 0 ≤ lamL m L i := fun i => by
    unfold lamL; split_ifs <;> linarith
  have hn : 0 < m + 1 := Nat.succ_pos m
  obtain ⟨_, ⟨hhV, hVinf, -⟩, -, -⟩ := (eq_ups_centre_full ha).1 hn (lamL m L) hlam0 hw hwb hγ
  have hVc : Vlam μ (lamL m L) w ≤ hc (lamL m L) w wb 0 :=
    hVinf.trans (Finset.inf'_le _ (Finset.mem_univ 0))
  have hVh : Vlam μ (lamL m L) w = hlam (lamL m L) w :=
    le_antisymm (hVc.trans (h0_le_hlam hw hwb hγ hγn hL)) hhV
  refine ⟨hVh, ?_⟩
  obtain ⟨p, hp, hpH⟩ := H_attained_of_usc (u := fun i x => lamL m L i * w x) hn
    fun i => (continuousOn_const.mul hwc).upperSemicontinuousOn
  obtain ⟨Y, hY, hJ, hr⟩ := jackpot_exists ha hp
  refine ⟨Y, hY, hJ, ?_⟩
  rw [hVh, hlam, ← hpH]
  exact Finset.sum_congr rfl fun i _ => by rw [hr w hw.zero i]

end EqUpsLFull

#print axioms EqUpsLFull.eq_ups_L_full
