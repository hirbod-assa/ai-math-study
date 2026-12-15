/-
eq_ups_ev_full (opus/upsev, 12 Dec 2026): what of Example eq:ups:ev (claims/eq.tex l.434) is exact.

(a) Class theorem (from Theorem eq:ups:Jn, JnCore.V_le_h): for EVERY weighting function `w` with
    `γ(w) ≥ 1/3` (cavexity not needed), every `n ≥ 2`, every `λ ≥ 0`: on every probability space (so on
    every finite model: equal-probability cells with continuous payoffs, laws on a payoff grid) no
    allocation of `1` exceeds `h(λ)`; on an atomless space the payoff-grid value `Vgrid` (payoffs in
    `{0,1/N,…,1}`, any `N ≥ 1`) equals `h(λ)` exactly. This is stronger than the "37 random cavex w with
    `γ ≥ 1/3`" runs (and than the R2 cell-model / P2 grid-model runs of the named `w` with `γ ≥ 1/3`).
(b) The recorded instances: the 44 recorded weighting functions of those runs with `γ ≥ 1/3`
    (39 R2 random w, regenerated from R2's seeds; cav3c, hrdu2, cavex2, cavex3, kink3) are weighting
    functions with `w = w̄` on `[0,1/3]` (explicit concave majorants), hence (a) applies to each.
(c) Directions closed by the mixed stacking bound (any `γ`, used for the `γ < 1/3` runs: the
    hypothesis is a finite piecewise-linear inequality, checked for the recorded instances in exact
    rational arithmetic by gen/inventory.py, not in Lean).
(d) Positive control `w_T`: `Vgrid(1/3·1) = 9/20` on the 1/12 grid, `h = 1/3`, gap `7/60` exactly
    (EqUpsEv.upper/attained/h_third of codex2/A/eq_ups_ev.lean, copied unchanged).
-/
import UpsEvList
import eq_ups_ev

open MeasureTheory Set EqBase

namespace EqUpsEvFull

/-- (d) the positive control on the payoff grid `N = 12` -/
theorem control_grid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ha : EqAtomless.Atomless μ) :
    UpsEvCor.Vgrid μ EqUpsEv.wT 12 (fun _ : Fin 3 => (1/3:ℝ)) = 9/20 ∧
      EqUpsRedOpus.hval EqUpsEv.wT (fun _ : Fin 3 => (1/3:ℝ)) = 1/3 ∧
      (9/20 : ℝ) - 1/3 = 7/60 := by
  obtain ⟨C, hCm, hCd, -, hCp⟩ := EqAtomless.partition μ ha MeasurableSet.univ
    (fun _ : Fin 3 => (1/3:ℝ)) (fun _ => by norm_num)
    (by rw [probReal_univ]; norm_num [Fin.sum_univ_three])
  obtain ⟨hA, hv, -⟩ := EqUpsEv.attained (μ := μ) (B0 := C 0) (B1 := C 1)
    (hCm 0) (hCm 1) (hCd (by decide : (0 : Fin 3) ≠ 1))
    (hCp 0) (hCp 1)
  have key : ∀ i ω, EqUpsEv.permAlloc (C 0) (C 1) i ω = 0 ∨
      EqUpsEv.permAlloc (C 0) (C 1) i ω = 1/2 := by
    intro i ω; fin_cases i <;> simp [EqUpsEv.permAlloc, Set.indicator] <;> tauto
  have hgrid : UpsEvCor.IsGridAlloc 12 (EqUpsEv.permAlloc (C 0) (C 1)) := by
    refine ⟨hA, fun i ω => ?_⟩
    rcases key i ω with h | h
    · exact ⟨0, by norm_num, by rw [h]; norm_num⟩
    · exact ⟨6, by norm_num, by rw [h]; norm_num⟩
  refine ⟨?_, ?_, by norm_num⟩
  · have hG : IsGreatest {r | ∃ Y : Fin 3 → Ω → ℝ, UpsEvCor.IsGridAlloc 12 Y ∧
        r = ∑ i, (fun _ : Fin 3 => (1/3:ℝ)) i * rho μ EqUpsEv.wT (Y i)} (9/20) := by
      refine ⟨⟨_, hgrid, hv.symm⟩, ?_⟩
      rintro r ⟨Y, hY, rfl⟩
      exact EqUpsEv.upper hY.1
    exact hG.csSup_eq
  · have hG : IsGreatest {r | ∃ p ∈ EqUpsRedOpus.Dn 3,
        r = ∑ i, (fun _ : Fin 3 => (1/3:ℝ)) i * EqUpsEv.wT (p i)} (1/3) := by
      obtain ⟨⟨p, h0, h1, hp⟩, hmax⟩ := EqUpsEv.h_third
      refine ⟨⟨p, ⟨h0, h1⟩, hp⟩, ?_⟩
      rintro r ⟨p, hp, rfl⟩
      exact hmax ⟨p, hp.1, hp.2, rfl⟩
    exact hG.csSup_eq

/-- Kernel-checked mathematical consequences for Example eq:ups:ev. -/
theorem eq_ups_ev_full :
    -- (a) every `w` with `γ(w) ≥ 1/3`: no value above `h(λ)` on any probability space ...
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ},
      2 ≤ n → ∀ {w wb : ℝ → ℝ} {γ : ℝ}, IsWeight w → IsConcEnv w wb →
      IsGreatest (gammaSet w wb) γ → 1/3 ≤ γ → ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) →
      ∀ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y →
        ∑ i, lam i * rho μ w (Y i) ≤ EqUpsRedOpus.hval w lam) ∧
    -- ... and the payoff-grid value is exactly `h(λ)` (gap exactly 0 at every direction)
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      EqAtomless.Atomless μ → ∀ {N n : ℕ}, 1 ≤ N → 2 ≤ n → ∀ {w wb : ℝ → ℝ} {γ : ℝ},
      IsWeight w → IsConcEnv w wb → IsGreatest (gammaSet w wb) γ → 1/3 ≤ γ →
      ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) →
        UpsEvCor.Vgrid μ w N lam = EqUpsRedOpus.hval w lam) ∧
    -- (b) the 44 recorded weighting functions with `γ ≥ 1/3`
    (UpsEvList.recordedThird.length = 44 ∧
     ∀ w ∈ UpsEvList.recordedThird, IsWeight w ∧ (∀ s ∈ Icc (0:ℝ) (1/3), w s = UpsEvCor.env w s) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ},
        2 ≤ n → ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → ∀ Y : Fin n → Ω → ℝ,
        IsAlloc (fun _ => (1:ℝ)) Y → ∑ i, lam i * rho μ w (Y i) ≤ EqUpsRedOpus.hval w lam) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
        EqAtomless.Atomless μ → ∀ {N n : ℕ}, 1 ≤ N → 2 ≤ n → ∀ lam : Fin n → ℝ,
        (∀ i, 0 ≤ lam i) → UpsEvCor.Vgrid μ w N lam = EqUpsRedOpus.hval w lam)) ∧
    -- (c) any `w`: a direction closed by the mixed stacking bound has no value above `h(λ)`
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
      {w wb : ℝ → ℝ}, IsWeight w → IsConcEnv w wb → ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) →
      ∀ {b t : Fin n}, b ≠ t →
      (∀ p ∈ StackCore.simplex n, ∑ i, JnCore.uM lam w wb b t i (p i) ≤ EqUpsRedOpus.hval w lam) →
      ∀ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y →
        ∑ i, lam i * rho μ w (Y i) ≤ EqUpsRedOpus.hval w lam) ∧
    -- (d) positive control `w_T`, `λ = (1/3,1/3,1/3)`, grid `1/12`: gap `7/60`
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      EqAtomless.Atomless μ →
      UpsEvCor.Vgrid μ EqUpsEv.wT 12 (fun _ : Fin 3 => (1/3:ℝ)) = 9/20 ∧
      EqUpsRedOpus.hval EqUpsEv.wT (fun _ : Fin 3 => (1/3:ℝ)) = 1/3 ∧
      (9/20 : ℝ) - 1/3 = 7/60) := by
  refine ⟨?_, ?_, ⟨UpsEvList.recordedThird_length, ?_⟩, ?_, ?_⟩
  · intro Ω _ μ _ n hn w wb γ hw hwb hγ h3 lam hl Y hY
    exact UpsEvCor.every_model_le_h hn hw hwb hγ h3 lam hl hY
  · intro Ω _ μ _ ha N n hN hn w wb γ hw hwb hγ h3 lam hl
    exact UpsEvCor.grid_eq_h ha hN hn hw hwb hγ h3 lam hl
  · intro w hw
    obtain ⟨hW, h3⟩ := UpsEvList.recorded_third w hw
    refine ⟨hW, h3, ?_, ?_⟩
    · intro Ω _ μ _ n hn lam hl Y hY
      exact UpsEvCor.every_model_le_h' hn hW h3 lam hl hY
    · intro Ω _ μ _ ha N n hN hn lam hl
      exact UpsEvCor.grid_eq_h' ha hN hn hW h3 lam hl
  · intro Ω _ μ _ n w wb hw hwb lam hl b t hbt hH Y hY
    exact UpsEvCor.mixed_closed_le_h hw hwb lam hl hbt hH hY
  · intro Ω _ μ _ ha
    exact control_grid μ ha

end EqUpsEvFull

#print axioms EqUpsEvFull.control_grid
#print axioms EqUpsEvFull.eq_ups_ev_full
#print axioms EqUpsEv.gap
#print axioms UpsEvCor.every_model_le_h
#print axioms UpsEvCor.grid_eq_h
#print axioms UpsEvCor.mixed_closed_grid_eq_h
#print axioms UpsEvList.recorded_third
