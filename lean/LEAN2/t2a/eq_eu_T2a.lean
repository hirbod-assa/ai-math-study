/-
eq:eu:T2a (existence, no ties). APPROACH/claims/eq.tex, Section eq:eu; proof APPROACH/proofs/eq.tex,
section eqP:eu.

(a) Claim. Assume (Hu) for every agent and (NT). For every n ≥ 2 and every ξ ∈ 𝒜_n(X) there is
λ ∈ Δ_n such that (X 1_{A_1^λ}, …, X 1_{A_n^λ}, Q^λ) is a competitive equilibrium; equivalently,
f(λ) = g(λ) has a solution, with f_i(λ) = E_{Q^λ}[X 1_{A_i^λ}]/E_{Q^λ}X and
g_i(λ) = E_{Q^λ}ξ_i/E_{Q^λ}X. ER is not needed.

(b) Lean definitions against the document (definitions in EqEuT2aCore.lean, EqEuS4.lean):
* Probability space: `μ` with `[IsProbabilityMeasure μ]` on a measurable space `Ω`.
* Total wealth (Setting, "Economy"): `X : Ω → ℝ` measurable, `0 ≤ X`, bounded (`∃ M, X ≤ M`),
  `μ {X > 0} ≠ 0` (the document's P(X > 0) > 0).
* Agents: `Fin n`, `n ≥ 2`. Utilities `u i : ℝ → ℝ` with `u i 0 = 0` (document: u_i : ℝ₊ → ℝ₊,
  u_i(0) = 0; only values on [0,∞) are used, nonnegativity there follows from (Hu)).
* (Hu) = `Hu (u i)`: `u i x > 0` for `x > 0` and `x ↦ u i x / x` is `MonotoneOn` `(0,∞)`.
  `EURS_Hu` checks the document's remark that EURS (strictly increasing, strictly convex,
  u(0) = 0) implies (Hu) (continuity is not even needed).
* (NT) = `NT μ X u`: for every `λ ∈ Δ_n`, `i ≠ j`, `λ_i, λ_j > 0`, the set
  `{x ≥ 0 | λ_i u_i x = λ_j u_j x}` is finite; and `μ (X⁻¹{x}) = 0` for every `x`
  ("X has a continuous distribution").
* `Δ (Fin n)` = Δ_n = {p ∈ ℝⁿ₊ : Σ p_i = 1}.
* Endowments: `Alloc μ X ξ` = 𝒜_n(X): each `ξ i` a random variable (measurable), `ξ i ≥ 0` a.s.,
  `Σ_i ξ i = X` a.s.
* `Vmax u λ X ω` = V_λ(X(ω)) = max_i λ_i u_i(X(ω)).
* `A u λ X i` = A_i^λ = {λ_i u_i(X) = V_λ(X)} with ties assigned to the smallest index
  (ω ∈ A_i^λ iff i is the least maximiser).
* `Q μ X (Vmax u λ X)` = Q^λ: `μ.withDensity (q / ∫ q dμ)` with `q = V_λ(X)/X` (Lean's x/0 = 0
  gives the document's 0/0 = 0), i.e. density V_λ(X)/(X d(λ)), d(λ) = E[V_λ(X)/X].
* `J X (A i)` = X 1_{A_i}.
* `f μ X u λ i`, `g μ X u ξ λ i`: literally E_{Q^λ}[X 1_{A_i^λ}]/E_{Q^λ}X and E_{Q^λ}ξ_i/E_{Q^λ}X.
* Competitive equilibrium (Setting, "Competitive equilibrium") = `IsCE μ X u ξ Xs P`:
  `(Xs i) ∈ 𝒜_n(X)`, `P` a probability with `P ≪ μ`, and for every `i`: `Xs i` is affordable,
  `E_P Xs_i ≤ E_P ξ_i`, and `E u_i(Y) ≤ E u_i(Xs_i)` for every random variable `Y` with
  `0 ≤ Y ≤ X` a.s. and `E_P Y ≤ E_P ξ_i` (EU agent: U_i(Y) = E u_i(Y)).

Main theorems: `T2a` (the claim: existence of λ with the jackpot equilibrium AND f(λ) = g(λ)),
`ce_iff_fg` (for each λ ∈ Δ_n: the jackpot pair at λ is a competitive equilibrium iff
f(λ) = g(λ); this is the "equivalently"). ER is not assumed anywhere.

Proof route (as in the document): f and g map Δ_n into itself, are continuous on Δ_n (dominated
convergence; under NT the integrand 1_{A_i^λ}V_λ(X) is continuous in λ at λ₀ outside the null
event {X ∈ finite tie set at λ₀}), f_i = 0 when λ_i = 0 (by (Hu)); Brouwer (proved, external
Gametheory library, via EqEuT2aBrouwer.balance) gives f(λ) = g(λ); EqEuS4.equilibrium (eq:eu:S4)
gives the equilibrium.

(c) Differences.
* X is taken with 0 ≤ X ≤ M at every ω (a fixed representative of the bounded random variable);
  the document's convention is almost sure. Everything else (endowments, choice set Y, allocation
  identities in 𝒜_n) is almost sure as in the document.
* `[NeZero n]` is an instance argument needed to state V_λ = max over Fin n; it follows from n ≥ 2.
* (NT) is required for weights λ ∈ Δ_n (the only weights the document uses); this is weaker than
  (and, by scaling, equivalent for n ≥ 2 to) the same statement for arbitrary positive reals.
No hypothesis is added.
-/
import EqEuT2aCore

open MeasureTheory Filter Set Topology

set_option linter.unusedSectionVars false

namespace EqEuT2aFull

open EqEuS4 (J q Vmax Q)
open EqEuT2a (Δ)

variable {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]

/-- EURS implies (Hu) (remark in the Definitions of Section eq:eu). -/
theorem EURS_Hu (v : ℝ → ℝ) (hv0 : v 0 = 0) (hinc : StrictMonoOn v (Ici 0))
    (hconv : StrictConvexOn ℝ (Ici 0) v) : Hu v := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · have := hinc (Set.mem_Ici.2 (le_refl (0:ℝ))) (Set.mem_Ici.2 hx.le) hx
    rwa [hv0] at this
  · have hx' : 0 < x := Set.mem_Ioi.1 hx
    have hy' : 0 < y := Set.mem_Ioi.1 hy
    have := hconv.convexOn.secant_mono (a := 0) (x := x) (y := y)
      (Set.mem_Ici.2 (le_refl (0:ℝ))) (Set.mem_Ici.2 hx'.le) (Set.mem_Ici.2 hy'.le)
      (ne_of_gt hx') (ne_of_gt hy') hxy
    simpa [hv0] using this

/-- Competitive equilibrium for EU agents (document, Setting "Competitive equilibrium"). -/
def IsCE (μ : Measure Ω) (X : Ω → ℝ) (u : Fin n → ℝ → ℝ) (ξ : Fin n → Ω → ℝ)
    (Xs : Fin n → Ω → ℝ) (P : Measure Ω) : Prop :=
  Alloc μ X Xs ∧ (IsProbabilityMeasure P ∧ P ≪ μ) ∧
  ∀ i, (∫ ω, Xs i ω ∂P) ≤ (∫ ω, ξ i ω ∂P) ∧
    ∀ Y : Ω → ℝ, Measurable Y → (∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ X ω) →
      (∫ ω, Y ω ∂P) ≤ (∫ ω, ξ i ω ∂P) → (∫ ω, u i (Y ω) ∂μ) ≤ ∫ ω, u i (Xs i ω) ∂μ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {M : ℝ} {u : Fin n → ℝ → ℝ}

theorem xi_bound {ξ : Fin n → Ω → ℝ} (hξ : Alloc μ X ξ) (i : Fin n) :
    ∀ᵐ ω ∂μ, 0 ≤ ξ i ω ∧ ξ i ω ≤ X ω := by
  filter_upwards [ae_all_iff.2 hξ.2.1, hξ.2.2] with ω h0 hs
  refine ⟨h0 i, ?_⟩
  rw [← hs]
  exact Finset.single_le_sum (f := fun j => ξ j ω) (fun j _ => h0 j) (Finset.mem_univ i)

theorem sum_J (l : Fin n → ℝ) (ω : Ω) : ∑ i, J X (A u l X i) ω = X ω := by
  obtain ⟨k, hk, huniq⟩ := A_part (u := u) (X := X) l ω
  rw [Fintype.sum_eq_single k]
  · simp [J, Set.indicator_of_mem hk]
  · intro j hj
    exact Set.indicator_of_notMem (fun h => hj (huniq j h)) _

/-- `f(λ) = g(λ)` gives the jackpot equilibrium (via eq:eu:S4). -/
theorem ce_of_fg {ξ : Fin n → Ω → ℝ} (hS : Setting μ X M u) (_hξ : Alloc μ X ξ)
    {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (hfg : f μ X u l = g μ X u ξ l) :
    IsCE μ X u ξ (fun i => J X (A u l X i)) (Q μ X (Vmax u l X)) := by
  have hb : ∀ i, (∫ ω, (A u l X i).indicator (Vmax u l X) ω ∂μ) =
      ∫ ω, Vmax u l X ω * (ξ i ω / X ω) ∂μ := fun i => by
    have := congrFun hfg i
    rw [f_eq hS hl, g_eq hS hl] at this
    exact (div_left_inj' (c_pos hS hl).ne').1 this
  have h := EqEuS4.equilibrium μ X ξ u l (A u l X) M hS.M_pos hS.X_meas hS.X_nonneg hS.X_le
    hS.X_pos hl.1 hl.2 hS.u_zero (fun i => (hS.hu i).1)
    (fun i => (hS.hu i).chord (hS.u_zero i)) (A_meas hS l) (A_part l)
    (fun i ω h _ => A_win h) hb
  dsimp only at h
  obtain ⟨hP, hac, hsum, hi⟩ := h
  refine ⟨⟨fun i => (hi i).1, fun i => Eventually.of_forall fun ω => ((hi i).2.1 ω).1,
    Eventually.of_forall hsum⟩, ⟨hP, hac⟩, fun i => ⟨(hi i).2.2.1.le, ?_⟩⟩
  intro Y hY hYae hbud
  let Y' : Ω → ℝ := fun ω => max 0 (min (Y ω) (X ω))
  have hY'm : Measurable Y' := measurable_const.max (hY.min hS.X_meas)
  have hYY : Y' =ᵐ[μ] Y := by
    filter_upwards [hYae] with ω h
    simp only [Y']
    rw [min_eq_left h.2, max_eq_right h.1]
  have h1 : (∫ ω, Y' ω ∂(Q μ X (Vmax u l X))) = ∫ ω, Y ω ∂(Q μ X (Vmax u l X)) :=
    integral_congr_ae (hac.ae_le hYY)
  have h2 : (∫ ω, u i (Y' ω) ∂μ) = ∫ ω, u i (Y ω) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hYY] with ω h
    rw [h]
  rw [← h2]
  exact (hi i).2.2.2 Y' hY'm (fun ω => le_max_left _ _)
    (fun ω => max_le (hS.X_nonneg ω) (min_le_right _ _)) (h1 ▸ hbud)

/-- A jackpot equilibrium at `λ` forces `f(λ) = g(λ)`. -/
theorem fg_of_ce {ξ : Fin n → Ω → ℝ} (hS : Setting μ X M u) (hξ : Alloc μ X ξ)
    {l : Fin n → ℝ} (hce : IsCE μ X u ξ (fun i => J X (A u l X i)) (Q μ X (Vmax u l X))) :
    f μ X u l = g μ X u ξ l := by
  obtain ⟨_, ⟨hP, hac⟩, hi⟩ := hce
  have := hP
  have hJint : ∀ i, Integrable (J X (A u l X i)) (Q μ X (Vmax u l X)) := fun i =>
    bdd_int (hS.X_meas.indicator (A_meas hS l i)) (Eventually.of_forall fun ω => by
      by_cases h : ω ∈ A u l X i
      · simp only [J, Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (hS.X_nonneg ω)]
        exact hS.X_le ω
      · simp only [J, Set.indicator_of_notMem h, norm_zero]
        exact (hS.X_nonneg ω).trans (hS.X_le ω))
  have hξint : ∀ i, Integrable (ξ i) (Q μ X (Vmax u l X)) := fun i =>
    bdd_int (hξ.1 i) (by
      filter_upwards [hac.ae_le (xi_bound hξ i)] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2.trans (hS.X_le ω))
  have hsumJ : (∑ i, ∫ ω, J X (A u l X i) ω ∂(Q μ X (Vmax u l X))) =
      ∫ ω, X ω ∂(Q μ X (Vmax u l X)) := by
    rw [← integral_finsetSum _ (fun i _ => hJint i)]
    exact integral_congr_ae (Eventually.of_forall fun ω => sum_J l ω)
  have hsumξ : (∑ i, ∫ ω, ξ i ω ∂(Q μ X (Vmax u l X))) =
      ∫ ω, X ω ∂(Q μ X (Vmax u l X)) := by
    rw [← integral_finsetSum _ (fun i _ => hξint i)]
    exact integral_congr_ae (hac.ae_le hξ.2.2)
  have hdiff : ∀ i, (∫ ω, J X (A u l X i) ω ∂(Q μ X (Vmax u l X))) =
      ∫ ω, ξ i ω ∂(Q μ X (Vmax u l X)) := by
    intro i
    have h0 : (∑ j, ((∫ ω, ξ j ω ∂(Q μ X (Vmax u l X))) -
        ∫ ω, J X (A u l X j) ω ∂(Q μ X (Vmax u l X)))) = 0 := by
      rw [Finset.sum_sub_distrib, hsumξ, hsumJ, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.2 (hi j).1)).1 h0 i
      (Finset.mem_univ i)
    linarith
  funext i
  simp only [f, g]
  rw [hdiff i]

/-- The "equivalently" of the claim, for each weight vector. -/
theorem ce_iff_fg {ξ : Fin n → Ω → ℝ} (hS : Setting μ X M u) (hξ : Alloc μ X ξ)
    {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) :
    IsCE μ X u ξ (fun i => J X (A u l X i)) (Q μ X (Vmax u l X)) ↔
      f μ X u l = g μ X u ξ l :=
  ⟨fg_of_ce hS hξ, ce_of_fg hS hξ hl⟩

/-- **eq:eu:T2a.** Under (Hu) for every agent and (NT), for every `n ≥ 2` and every endowment
vector `ξ ∈ 𝒜_n(X)` there is `λ ∈ Δ_n` such that `(X 1_{A_1^λ}, …, X 1_{A_n^λ}, Q^λ)` is a
competitive equilibrium, and `f(λ) = g(λ)`. No ER. -/
theorem T2a (n : ℕ) [NeZero n] (_hn : 2 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hXm : Measurable X) (hX : ∀ ω, 0 ≤ X ω) (hbdd : ∃ M, ∀ ω, X ω ≤ M)
    (hpos : μ {ω | 0 < X ω} ≠ 0)
    (u : Fin n → ℝ → ℝ) (hu0 : ∀ i, u i 0 = 0) (hHu : ∀ i, Hu (u i)) (hNT : NT μ X u)
    (ξ : Fin n → Ω → ℝ) (hξ : Alloc μ X ξ) :
    ∃ l ∈ Δ (Fin n),
      IsCE μ X u ξ (fun i => J X (A u l X i)) (Q μ X (Vmax u l X)) ∧
      f μ X u l = g μ X u ξ l := by
  obtain ⟨M, hM⟩ := hbdd
  have hS : Setting μ X (max M 1) u :=
    { X_meas := hXm, X_nonneg := hX, X_le := fun ω => (hM ω).trans (le_max_left _ _),
      M_pos := lt_of_lt_of_le one_pos (le_max_right _ _), X_pos := hpos,
      u_zero := hu0, hu := hHu }
  obtain ⟨l, hl, hfg⟩ := exists_fg hS hNT hξ
  exact ⟨l, hl, ce_of_fg hS hξ hl hfg, hfg⟩

#print axioms EURS_Hu
#print axioms ce_of_fg
#print axioms fg_of_ce
#print axioms ce_iff_fg
#print axioms T2a

end EqEuT2aFull
