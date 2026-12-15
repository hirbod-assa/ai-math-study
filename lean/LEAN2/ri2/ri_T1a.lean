/-
ri:T1a (Theorem "one invariant pair", APPROACH/claims/ri.tex l.40-52; proof APPROACH/proofs/ri.tex
l.120-160). Raised from SPECIALISED to FULL.

Statement in words. Assume (H): H is continuous and strictly convex on the closed simplex Δ and differentiable
at every point of its relative interior. Let n ≥ 2, i ≠ j. Equivalent:
 (i) {i,j} is invariant; (i') {i,j} is weakly invariant; (ii) there is φ with D_ij H(γ) = φ(γ_i/γ_j) on the
 open simplex; (iii) with σ = γ_i + γ_j there are a continuous strictly convex Φ : [0,1] → ℝ and a function G
 with H(γ) = σ Φ(γ_i/σ) + G(σ, (γ_w)_{w≠i,j}) whenever σ > 0 (and H = G(0,·) where σ = 0).
 The implication (iii) ⇒ (i) holds without differentiability.

Lean (this file imports the module `RiCore` = ri2/lib/RiCore.lean, a verbatim copy, with unused blocks
removed, of PROOF/LEAN/LP-B2/T214_one_pair.lean, the earlier SPECIALISED check; its definitions are used
unchanged):
  * Δ n, S n: closed and open simplex. `D H i j x` = derivative at 0 of t ↦ H(x + t(e_i - e_j)).
  * `Invariant`, `WeakInvariant`: the behavioural definitions of the document (all finite action sets Fin m,
    all interior priors; "weakly": some optimal policy, for non-empty action sets). Policies are finite
    families of (weight, posterior, action), posteriors anywhere in the closed simplex; Optimal = Bayes
    plausible and value-maximal among all such policies, value = expected payoff - (Σ p H(γ) - H(μ)).
  * `RatioForm H i j` = (ii).
  * `PairFormC H i j` = (iii) exactly: Φ strictly convex AND continuous on [0,1], G : ℝ → (Fin n → ℝ) → ℝ
    a function of σ and of `outside i j γ` (γ with coordinates i, j set to 0, i.e. (γ_w)_{w≠i,j}); the
    identity holds on the whole closed simplex; at σ = 0 the first term is 0 (Lean: 0 * Φ(0/0) = 0), so
    H = G(0,·) there. (`RiCore.PairForm` is the same without continuity of Φ.)
  * (H) is `StrictConvexOn ℝ (Δ n) H`, `ContinuousOn H (Δ n)` and `DiffOnS H`: H agrees on the open simplex
    with a function differentiable on an open set containing it. This is differentiability of H at every
    point of the relative interior (restricted to the affine hull): if the restriction is differentiable,
    G := H ∘ P with P the projection onto the hyperplane Σ = 1 along (1,...,1) is such a function.
New Lean material (beyond the earlier check, which assumed C^1 and stopped at the open simplex):
  * `ckOnS1_of_diff`: (H) implies C^1 on the open simplex (the "standard fact" quoted in (H)); via
    `fderiv_dir_continuousOn` (a convex function differentiable on an open set has continuous directional
    derivatives: upper and lower semicontinuity from one-sided slopes).
  * `exists_optimal`: for H continuous and convex on Δ, every decision problem (non-empty action set,
    interior prior) has an optimal policy (merging posteriors by action, Jensen, compactness); this closes
    (i) ⇒ (i').
  * `pairFormC_of_interior`: the boundary-extension step (ii) ⇒ (iii) on the closed simplex, with Φ
    continuous on [0,1] (Φ defined on a reference segment; Lemma riP:ext by a limit along segments to the
    barycentre).
Main theorems: `T1a_full` (the cycle (i) ⇒ (i') ⇒ (ii) ⇒ (iii) ⇒ (i) under (H)), `T1a_iff` (the three
equivalences with (i)), and `LPB2.invariant_of_pairForm` ((iii) ⇒ (i) for ANY H, re-exported as
`iii_imp_i_any`). Differences from the document: none. (The proof remarks "Φ is C^1 with Φ' = φ(t/(1-t)),
G continuous" are not part of the statement and are not checked.)
-/
-- The proofs are in the module ri2/lib/RiT1a.lean (built with wip/runlib.sh RiCore; wip/runlib.sh RiT1a),
-- which imports ri2/lib/RiCore.lean. This file re-states the main theorems and prints their axioms.
import RiT1a

open LPB2 RiT1a

theorem T1a_full' {n : ℕ} {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H)
    (hcont : ContinuousOn H (Δ n)) (hdiff : DiffOnS H) {i j : Fin n} (hij : i ≠ j) :
    (Invariant H i j ↔ WeakInvariant H i j) ∧ (Invariant H i j ↔ RatioForm H i j) ∧
    (Invariant H i j ↔ PairFormC H i j) := T1a_iff hconv hcont hdiff hij

#print axioms T1a_full'
#print axioms RiT1a.T1a_full
#print axioms RiT1a.iii_imp_i_any
#print axioms RiT1a.ckOnS1_of_diff
#print axioms RiT1a.exists_optimal
#print axioms RiT1a.pairFormC_of_interior
