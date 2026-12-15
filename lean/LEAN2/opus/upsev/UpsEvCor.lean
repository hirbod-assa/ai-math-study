/-
UpsEvCor (opus/upsev, 12 Dec 2026): the finite-model corollaries behind Example eq:ups:ev
(claims/eq.tex l.434) that follow from the proved Theorem eq:ups:Jn (JnCore.V_le_h, opus/jn).

* `env`, `env_isConcEnv` : every weighting function has a concave envelope on `[0,1]` (pointwise
  infimum of the concave majorants); `eq_env_of_majorant` : if some concave majorant `g` agrees with
  `w` on `[0,c]`, then `w = w̄` on `[0,c]` (so `γ(w) ≥ c`).
* `every_model_le_h` : `γ(w) ≥ 1/3`, `n ≥ 2`, `λ ≥ 0`: on EVERY probability space (in particular on
  every finite model: equal-probability cells with continuous payoffs, laws on a payoff grid),
  every allocation of `1` has `Σ λ_i ρ_w(Y_i) ≤ h(λ)`. No cavexity, no continuity.
* `cell_model_le_h` : the same on `Fin m` with the uniform law (the `m`-cell model).
* `IsGridAlloc`, `Vgrid` : allocations of `1` with values in `{0, 1/N, …, 1}` (the payoff-grid model).
  `grid_ge_h` : on an atomless space `Vgrid ≥ h(λ)` for every weighting function (jackpots lie on
  the grid). `grid_eq_h` : with `γ(w) ≥ 1/3`, `Vgrid(λ) = h(λ)` exactly, for every `N ≥ 1`, every
  `n ≥ 2`, every `λ ≥ 0`: the grid gap is exactly `0` at every direction.
* `mixed_closed_le_h`, `mixed_closed_grid_eq_h` : for any `w` (no `γ` condition): if the mixed jackpot
  bound (two agents `b ≠ t` exact, the others with `w̄`) is at most `h(λ)` on the simplex, the same
  two conclusions hold at that `λ` (JnCore.mixed_bound, i.e. Theorem eq:ups:stack).
-/
import JnCore

open MeasureTheory Set EqBase StackCore

namespace UpsEvCor

/-! ### The concave envelope exists -/

/-- the concave envelope: infimum of all concave majorants on `[0,1]` -/
noncomputable def env (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {r | ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) g ∧ (∀ x ∈ Icc (0:ℝ) 1, w x ≤ g x) ∧ r = g s}

lemma w_le_one {w : ℝ → ℝ} (hw : IsWeight w) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : w x ≤ 1 := by
  have := hw.mono hx ⟨zero_le_one, le_rfl⟩ hx.2
  rwa [hw.one] at this

lemma envSet_ne {w : ℝ → ℝ} (hw : IsWeight w) (s : ℝ) :
    {r | ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) g ∧ (∀ x ∈ Icc (0:ℝ) 1, w x ≤ g x) ∧
      r = g s}.Nonempty :=
  ⟨1, fun _ => 1, concaveOn_const 1 (convex_Icc 0 1), fun _ hx => w_le_one hw hx, rfl⟩

lemma envSet_bdd {w : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    BddBelow {r | ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) g ∧ (∀ x ∈ Icc (0:ℝ) 1, w x ≤ g x) ∧
      r = g s} :=
  ⟨w s, by rintro r ⟨g, -, hg, rfl⟩; exact hg s hs⟩

/-- **every weighting function has a concave envelope** -/
theorem env_isConcEnv {w : ℝ → ℝ} (hw : IsWeight w) : IsConcEnv w (env w) := by
  refine ⟨⟨convex_Icc 0 1, ?_⟩, fun s hs => le_csInf (envSet_ne hw s) ?_,
    fun h hc hle s hs => csInf_le (envSet_bdd hs) ⟨h, hc, hle, rfl⟩⟩
  · intro x hx y hy a b ha hb hab
    apply le_csInf (envSet_ne hw _)
    rintro r ⟨g, hg, hgw, rfl⟩
    have h1 : env w x ≤ g x := csInf_le (envSet_bdd hx) ⟨g, hg, hgw, rfl⟩
    have h2 : env w y ≤ g y := csInf_le (envSet_bdd hy) ⟨g, hg, hgw, rfl⟩
    have h3 := hg.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · rintro r ⟨g, -, hg, rfl⟩
    exact hg s hs

/-- a concave majorant that agrees with `w` on `[0,c]` certifies `w = w̄` on `[0,c]` (any envelope) -/
theorem eq_env_of_majorant {w wb g : ℝ → ℝ} (hwb : IsConcEnv w wb) (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hgw : ∀ x ∈ Icc (0:ℝ) 1, w x ≤ g x) {c : ℝ} (hc1 : c ≤ 1)
    (hgc : ∀ s ∈ Icc (0:ℝ) c, g s ≤ w s) : ∀ s ∈ Icc (0:ℝ) c, w s = wb s := by
  intro s hs
  have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans hc1⟩
  exact le_antisymm (hwb.2.1 s hs1) ((hwb.2.2 g hg hgw s hs1).trans (hgc s hs))

/-! ### Every probability space, every finite model -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **(a) `γ(w) ≥ 1/3`: no value above `h(λ)` on any probability space.**
`γ` is the greatest element of `gammaSet w wb` for the envelope `wb` (claims file, l.30). -/
theorem every_model_le_h {n : ℕ} (hn : 2 ≤ n) {w wb : ℝ → ℝ} (hw : IsWeight w)
    (hwb : IsConcEnv w wb) {γ : ℝ} (hγ : IsGreatest (gammaSet w wb) γ) (h3 : 1/3 ≤ γ)
    (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i) {Y : Fin n → Ω → ℝ}
    (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∑ i, lam i * rho μ w (Y i) ≤ EqUpsRedOpus.hval w lam :=
  JnCore.V_le_h hn lam hl hw hwb
    ((JnCore.gamma_ge_iff hγ (1/3) ⟨by norm_num, by norm_num⟩).1 h3) hY

/-- the same with the hypothesis `w = w̄` on `[0,1/3]` for the envelope `env w` -/
theorem every_model_le_h' {n : ℕ} (hn : 2 ≤ n) {w : ℝ → ℝ} (hw : IsWeight w)
    (h3 : ∀ s ∈ Icc (0:ℝ) (1/3), w s = env w s)
    (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i) {Y : Fin n → Ω → ℝ}
    (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∑ i, lam i * rho μ w (Y i) ≤ EqUpsRedOpus.hval w lam :=
  JnCore.V_le_h hn lam hl hw (env_isConcEnv hw) h3 hY

/-- the `m`-cell model: `Fin m` (all subsets measurable) with every cell of probability `1/m`,
continuous payoffs (the cell-probability hypothesis only fixes the model; the bound holds for every
probability measure on `Fin m`) -/
theorem cell_model_le_h (m : ℕ) (ν : Measure (Fin m)) [IsProbabilityMeasure ν]
    (_hcell : ∀ j : Fin m, ν.real {j} = 1 / m) {n : ℕ} (hn : 2 ≤ n) {w wb : ℝ → ℝ}
    (hw : IsWeight w) (hwb : IsConcEnv w wb) {γ : ℝ} (hγ : IsGreatest (gammaSet w wb) γ)
    (h3 : 1/3 ≤ γ) (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i) {Y : Fin n → Fin m → ℝ}
    (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∑ i, lam i * rho ν w (Y i) ≤ EqUpsRedOpus.hval w lam :=
  every_model_le_h hn hw hwb hγ h3 lam hl hY

/-! ### The payoff-grid model -/

/-- an allocation of `1` with all payoffs in `{0, 1/N, …, 1}` -/
def IsGridAlloc (N : ℕ) {n : ℕ} (Y : Fin n → Ω → ℝ) : Prop :=
  IsAlloc (fun _ => (1:ℝ)) Y ∧ ∀ i ω, ∃ k : ℕ, k ≤ N ∧ Y i ω = k / N

/-- the grid-model value: supremum over grid allocations -/
noncomputable def Vgrid (μ : Measure Ω) (w : ℝ → ℝ) (N : ℕ) {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  sSup {r | ∃ Y : Fin n → Ω → ℝ, IsGridAlloc N Y ∧ r = ∑ i, lam i * rho μ w (Y i)}

/-- grid jackpots: on an atomless space every `p ∈ Δ_n` is realised by a jackpot whose payoffs
`0, 1` lie on the grid -/
theorem grid_jackpot (ha : EqAtomless.Atomless μ) {N : ℕ} (hN : 1 ≤ N) {n : ℕ}
    {p : Fin n → ℝ} (hp : p ∈ EqUpsRedOpus.Dn n) {w : ℝ → ℝ} (hw : IsWeight w) :
    ∃ Y : Fin n → Ω → ℝ, IsGridAlloc N Y ∧ ∀ i, rho μ w (Y i) = w (p i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exfalso; have := hp.2; simp at this
    · exact ⟨m, rfl⟩
  obtain ⟨C, hCm, hCd, hCu, hCp⟩ := EqAtomless.partition μ ha MeasurableSet.univ p hp.1
    (by rw [hp.2, probReal_univ])
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨fun i => (C i).indicator fun _ => (1:ℝ), ⟨⟨fun i => measurable_const.indicator (hCm i),
    fun i ω => by by_cases h : ω ∈ C i <;> simp [h], fun ω => ?_⟩, fun i ω => ?_⟩, fun i => ?_⟩
  · have : ω ∈ ⋃ i, C i := by rw [hCu]; trivial
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    show ∑ i, (C i).indicator (fun _ => (1:ℝ)) ω = 1
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro i _ hik
      have : ω ∉ C i := Set.disjoint_left.1 (hCd hik.symm) hk
      simp [this]
    · simp
  · by_cases h : ω ∈ C i
    · exact ⟨N, le_rfl, by simp [h, hN0]⟩
    · exact ⟨0, Nat.zero_le _, by simp [h]⟩
  · rw [rho_ind hw (C i) zero_le_one, hCp i, one_mul]

/-- **the grid gap is never negative**: `Vgrid(λ) ≥ h(λ)` on an atomless space, any weighting `w`,
provided the grid values are bounded (they are, by `Σ λ_i`) -/
theorem grid_ge_h (ha : EqAtomless.Atomless μ) {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : 0 < n)
    {w : ℝ → ℝ} (hw : IsWeight w) (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i) :
    EqUpsRedOpus.hval w lam ≤ Vgrid μ w N lam := by
  have hbdd : BddAbove {r | ∃ Y : Fin n → Ω → ℝ, IsGridAlloc N Y ∧
      r = ∑ i, lam i * rho μ w (Y i)} := by
    obtain ⟨B, hB⟩ := EqUpsRedOpus.Vset_bdd (μ := μ) hw hl
    exact ⟨B, by rintro r ⟨Y, hY, rfl⟩; exact hB ⟨Y, hY.1, rfl⟩⟩
  refine csSup_le (EqUpsRedOpus.hset_ne hn lam) ?_
  rintro r ⟨p, hp, rfl⟩
  obtain ⟨Y, hY, hr⟩ := grid_jackpot (μ := μ) ha hN hp hw
  have e : ∑ i, lam i * w (p i) = ∑ i, lam i * rho μ w (Y i) :=
    Finset.sum_congr rfl fun i _ => by rw [hr i]
  rw [e]
  exact le_csSup hbdd ⟨Y, hY, rfl⟩

/-- grid value equals `h(λ)` as soon as every allocation is bounded by `h(λ)` -/
theorem grid_eq_h_of_bound (ha : EqAtomless.Atomless μ) {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : 0 < n)
    {w : ℝ → ℝ} (hw : IsWeight w) (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i)
    (hb : ∀ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y →
      ∑ i, lam i * rho μ w (Y i) ≤ EqUpsRedOpus.hval w lam) :
    Vgrid μ w N lam = EqUpsRedOpus.hval w lam := by
  apply le_antisymm _ (grid_ge_h ha hN hn hw lam hl)
  obtain ⟨p, hp⟩ : (EqUpsRedOpus.Dn n).Nonempty := by
    obtain ⟨r, p, hp, -⟩ := EqUpsRedOpus.hset_ne (w := w) hn lam
    exact ⟨p, hp⟩
  obtain ⟨Y0, hY0, -⟩ := grid_jackpot (μ := μ) ha hN hp hw
  exact csSup_le ⟨_, Y0, hY0, rfl⟩ (by rintro r ⟨Y, hY, rfl⟩; exact hb Y hY.1)

/-- **(a) for the grid model: `γ(w) ≥ 1/3` ⟹ `Vgrid(λ) = h(λ)` exactly, every `N ≥ 1`, every `λ ≥ 0`** -/
theorem grid_eq_h (ha : EqAtomless.Atomless μ) {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : 2 ≤ n)
    {w wb : ℝ → ℝ} (hw : IsWeight w) (hwb : IsConcEnv w wb) {γ : ℝ}
    (hγ : IsGreatest (gammaSet w wb) γ) (h3 : 1/3 ≤ γ) (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i) :
    Vgrid μ w N lam = EqUpsRedOpus.hval w lam :=
  grid_eq_h_of_bound ha hN (by omega) hw lam hl
    (fun _ hY => every_model_le_h hn hw hwb hγ h3 lam hl hY)

/-- the same with `w = env w` on `[0,1/3]` -/
theorem grid_eq_h' (ha : EqAtomless.Atomless μ) {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : 2 ≤ n)
    {w : ℝ → ℝ} (hw : IsWeight w) (h3 : ∀ s ∈ Icc (0:ℝ) (1/3), w s = env w s)
    (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i) :
    Vgrid μ w N lam = EqUpsRedOpus.hval w lam :=
  grid_eq_h_of_bound ha hN (by omega) hw lam hl
    (fun _ hY => every_model_le_h' hn hw h3 lam hl hY)

/-! ### Directions closed by the mixed stacking bound (any `γ`) -/

/-- if the mixed jackpot bound (agents `b ≠ t` exact, the others with an envelope) is `≤ h(λ)`, then
no allocation on any probability space exceeds `h(λ)` -/
theorem mixed_closed_le_h {n : ℕ} {w wb : ℝ → ℝ} (hw : IsWeight w) (hwb : IsConcEnv w wb)
    (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i) {b t : Fin n} (hbt : b ≠ t)
    (hH : ∀ p ∈ simplex n, ∑ i, JnCore.uM lam w wb b t i (p i) ≤ EqUpsRedOpus.hval w lam)
    {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∑ i, lam i * rho μ w (Y i) ≤ EqUpsRedOpus.hval w lam :=
  JnCore.mixed_bound lam hl hw hwb hbt hH hY

theorem mixed_closed_grid_eq_h (ha : EqAtomless.Atomless μ) {N : ℕ} (hN : 1 ≤ N) {n : ℕ}
    {w wb : ℝ → ℝ} (hw : IsWeight w) (hwb : IsConcEnv w wb)
    (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i) {b t : Fin n} (hbt : b ≠ t)
    (hH : ∀ p ∈ simplex n, ∑ i, JnCore.uM lam w wb b t i (p i) ≤ EqUpsRedOpus.hval w lam) :
    Vgrid μ w N lam = EqUpsRedOpus.hval w lam :=
  grid_eq_h_of_bound ha hN (Fin.pos b) hw lam hl
    (fun _ hY => mixed_closed_le_h hw hwb lam hl hbt hH hY)

end UpsEvCor

#print axioms UpsEvCor.env_isConcEnv
#print axioms UpsEvCor.eq_env_of_majorant
#print axioms UpsEvCor.every_model_le_h
#print axioms UpsEvCor.every_model_le_h'
#print axioms UpsEvCor.cell_model_le_h
#print axioms UpsEvCor.grid_jackpot
#print axioms UpsEvCor.grid_ge_h
#print axioms UpsEvCor.grid_eq_h
#print axioms UpsEvCor.grid_eq_h'
#print axioms UpsEvCor.mixed_closed_le_h
#print axioms UpsEvCor.mixed_closed_grid_eq_h
