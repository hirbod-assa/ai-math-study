/-
UpsEvLBridge (opus/upsev, 12 Dec 2026): extends part (a) of Example eq:ups:ev's class theorem
(EqUpsEvFull.eq_ups_ev_full / UpsEvCor.every_model_le_h, which needs γ(w) ≥ 1/3) to γ(w) < 1/3,
for the weight shape λ = (L,1,…,1), L ≥ 1 ("one dominant weight" of Proposition eq:ups:open1,
l.445: listed there as "Settled"). This uses Theorem eq:ups:L (EqUpsLFull.eq_ups_L_full, opus/dom,
copied unchanged with its dependency chain CentreEx, eq_ups_centre_full, QBase, QConvexW,
QTransfer, QParts, DomEnvBase, eq_ups_L (codex2/A)): there V(λ) = h(λ) is proved for `n = m+1`
agents under the weaker hypothesis γ(w) ≥ 1/n, not γ(w) ≥ 1/3. In particular, for `n = 4` this
reaches γ ∈ [1/4,1/3), inside the range of the 40 recorded X2 n=4 instances (gen/instances.json
`x2_n4`, all with γ ∈ [1/4,1/3)): wherever their recorded λ is a permutation of `(L,1,1,1)` the
bound is now a Lean theorem, not a numerical MILP check.

Bridge needed: EqUpsRedOpus.hval/Vval (opus/red; used throughout eq_ups_ev_full/UpsEvCor) and
EqUpsCentreFull.hlam/Vlam (opus/stack's centre-bound objects; used by eq_ups_L_full) are sSup of
the same sets: `EqUpsRedOpus.Dn n` and `StackCore.simplex n` are the same set-builder expression
(`{p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}`, used interchangeably already in JnCore.hval_attained without
any explicit conversion lemma), so `hval w lam` and `hlam lam w` unfold to the same supremum up to
the direction of the defining equation (`r = f p` vs `f p = r`); likewise `Vval μ w lam` and
`Vlam μ lam w` (via `EqUpsCentreFull.Vlam_eq`, already proved there) are sSup of the same set of
allocation sums. `hval_eq_hlam`, `Vval_eq_Vlam` make this explicit; `every_model_le_h_L` and
`grid_eq_h_L` then restate `eq_ups_L_full` in the vocabulary of `UpsEvCor`/`eq_ups_ev_full`.
-/
import eq_ups_L_full
import UpsEvCor

open MeasureTheory Set EqBase StackCore

namespace UpsEvLBridge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `EqUpsRedOpus.hval` and `EqUpsCentreFull.hlam` are the same supremum. -/
theorem hval_eq_hlam {n : ℕ} (w : ℝ → ℝ) (lam : Fin n → ℝ) :
    EqUpsRedOpus.hval w lam = EqUpsCentreFull.hlam lam w := by
  unfold EqUpsRedOpus.hval EqUpsCentreFull.hlam StackCore.Hval StackCore.Hset
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, hp, hr⟩; exact ⟨p, hp, hr.symm⟩
  · rintro ⟨p, hp, hr⟩; exact ⟨p, hp, hr.symm⟩

/-- `EqUpsRedOpus.Vval` and `EqUpsCentreFull.Vlam` are the same supremum. -/
theorem Vval_eq_Vlam {n : ℕ} (w : ℝ → ℝ) (lam : Fin n → ℝ) :
    EqUpsRedOpus.Vval μ w lam = EqUpsCentreFull.Vlam μ lam w := by
  rw [EqUpsCentreFull.Vlam_eq]
  unfold EqUpsRedOpus.Vval
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨Y, hY, hr⟩; exact ⟨Y, hY, hr.symm⟩
  · rintro ⟨Y, hY, hr⟩; exact ⟨Y, hY, hr.symm⟩

lemma lamL_nonneg (m : ℕ) {L : ℝ} (hL : 1 ≤ L) (i : Fin (m+1)) : 0 ≤ EqUpsLFull.lamL m L i := by
  unfold EqUpsLFull.lamL; split_ifs <;> linarith

/-- **extension of part (a) beyond `γ(w) ≥ 1/3`**: weight shape `λ = (L,1,…,1)` (`L ≥ 1`),
`n = m+1` agents, needs only `γ(w) ≥ 1/n` (e.g. `n = 4`, `γ ∈ [1/4,1/3)`: Proposition
eq:ups:open1, "one dominant weight", listed there as settled). No cavexity. On an atomless space
(as supplied by `eq_ups_L_full`), no allocation of `1` exceeds `h(λ)`. -/
theorem every_model_le_h_L (ha : EqAtomless.Atomless μ) {m : ℕ} {w wb : ℝ → ℝ} (hw : IsWeight w)
    (hwc : ContinuousOn w (Icc 0 1)) (hwb : IsConcEnv w wb) {γ : ℝ}
    (hγ : IsGreatest (gammaSet w wb) γ) (hγn : 1 / ((m:ℝ) + 1) ≤ γ) {L : ℝ} (hL : 1 ≤ L)
    {Y : Fin (m+1) → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∑ i, EqUpsLFull.lamL m L i * rho μ w (Y i) ≤ EqUpsRedOpus.hval w (EqUpsLFull.lamL m L) := by
  obtain ⟨hVh, -⟩ := EqUpsLFull.eq_ups_L_full ha hw hwc hwb hγ hγn hL
  have hle : ∑ i, EqUpsLFull.lamL m L i * rho μ w (Y i) ≤
      EqUpsRedOpus.Vval μ w (EqUpsLFull.lamL m L) :=
    le_csSup (EqUpsRedOpus.Vset_bdd hw (lamL_nonneg m hL)) ⟨Y, hY, rfl⟩
  rwa [Vval_eq_Vlam, hVh, ← hval_eq_hlam] at hle

/-- **the grid-model value is exactly `h(λ)`** at `λ = (L,1,…,1)`, `γ(w) ≥ 1/n`: the gap is `0`,
every `N ≥ 1`. -/
theorem grid_eq_h_L (ha : EqAtomless.Atomless μ) {N : ℕ} (hN : 1 ≤ N) {m : ℕ} {w wb : ℝ → ℝ}
    (hw : IsWeight w) (hwc : ContinuousOn w (Icc 0 1)) (hwb : IsConcEnv w wb) {γ : ℝ}
    (hγ : IsGreatest (gammaSet w wb) γ) (hγn : 1 / ((m:ℝ) + 1) ≤ γ) {L : ℝ} (hL : 1 ≤ L) :
    UpsEvCor.Vgrid μ w N (EqUpsLFull.lamL m L) = EqUpsRedOpus.hval w (EqUpsLFull.lamL m L) :=
  UpsEvCor.grid_eq_h_of_bound ha hN (Nat.succ_pos m) hw _ (lamL_nonneg m hL)
    (fun _ hY => every_model_le_h_L ha hw hwc hwb hγ hγn hL hY)

end UpsEvLBridge

#print axioms UpsEvLBridge.hval_eq_hlam
#print axioms UpsEvLBridge.Vval_eq_Vlam
#print axioms UpsEvLBridge.every_model_le_h_L
#print axioms UpsEvLBridge.grid_eq_h_L
