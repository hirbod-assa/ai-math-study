/-
eq:layer:main (APPROACH/claims/eq.tex, Theorem eq:layer:main), bundled.

Document statement: Let n = 2 and h ∈ H be S-shaped.
 (i)  On any probability space, ρ_h(X1) + ρ_h(X2) ≥ ρ_{h□h}(X) for every X ≥ 0 and every allocation
      (X1, X2).
 (ii) On an atomless space, □^2ρ_h(X) ≤ ρ_{h□h}(X) for every bounded X ≥ 0.
 Hence □^2ρ_h(X) = ρ_{h□h}(X) for every bounded X ≥ 0.

Lean objects (all definitions are in EqBase / LayerShape / LayerLower and are checked there):
* μ : a probability measure on Ω (any measurable space); `IsWeight h` = h ∈ H; `IsSShaped h` =
  continuous on [0,1], convex on [0,t0], concave on [t0,1] for some t0 ∈ [0,1].
* allocation (X1,X2) of X : `IsAlloc X ![X1, X2]` (measurable, ≥ 0, X1 + X2 = X pointwise; X ≥ 0 follows).
* h□h = `boxn 2 h` (inf over x1 + x2 = s, x_i ∈ [0,1]); □^2ρ_h(X) = `boxRho μ 2 h X` (sInf of the costs
  of all allocations).
* ρ_w(Y) = ∫_0^∞ w(P(Y>t)) dt: `rho` (real, Bochner) for bounded variables; for unbounded X the
  document's ρ can be +∞, so (i) is stated with the extended-valued `rhoE` (lintegral) — part (a) —
  and, in real form, under finiteness of the right side — part (c).  `rhoE = ofReal rho` for bounded
  variables (`rhoE_eq_ofReal`).
* atomless : `EqAtomless.Atomless μ`.
-/
import LayerUpper

open MeasureTheory Set EqBase LayerOpus

theorem eq_layer_main_full {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ℝ → ℝ) (hw : IsWeight h) (hS : IsSShaped h) :
    -- (i), every X ≥ 0 (unbounded allowed), extended-valued ρ
    (∀ X X1 X2 : Ω → ℝ, IsAlloc X ![X1, X2] →
      rhoE μ (boxn 2 h) X ≤ rhoE μ h X1 + rhoE μ h X2) ∧
    -- (i), bounded X, real-valued ρ
    (∀ (M : ℝ) (X X1 X2 : Ω → ℝ), 0 ≤ M → (∀ ω, 0 ≤ X ω ∧ X ω ≤ M) → IsAlloc X ![X1, X2] →
      rho μ (boxn 2 h) X ≤ rho μ h X1 + rho μ h X2) ∧
    -- (i), every X ≥ 0, real-valued ρ, when ρ_h(X1), ρ_h(X2) are finite (then ρ_{h□h}(X) is finite)
    (∀ X X1 X2 : Ω → ℝ, IsAlloc X ![X1, X2] →
      IntegrableOn (fun t => h (surv μ X1 t)) (Ioi 0) →
      IntegrableOn (fun t => h (surv μ X2 t)) (Ioi 0) →
      IntegrableOn (fun t => boxn 2 h (surv μ X t)) (Ioi 0) ∧
        rho μ (boxn 2 h) X ≤ rho μ h X1 + rho μ h X2) ∧
    -- (ii), atomless space, bounded X ≥ 0
    (EqAtomless.Atomless μ → ∀ (M : ℝ) (X : Ω → ℝ), 0 ≤ M → Measurable X →
      (∀ ω, 0 ≤ X ω ∧ X ω ≤ M) → boxRho μ 2 h X ≤ rho μ (boxn 2 h) X) ∧
    -- hence the layer identity, atomless space, bounded X ≥ 0
    (EqAtomless.Atomless μ → ∀ (M : ℝ) (X : Ω → ℝ), 0 ≤ M → Measurable X →
      (∀ ω, 0 ≤ X ω ∧ X ω ≤ M) → boxRho μ 2 h X = rho μ (boxn 2 h) X) :=
  ⟨fun _ _ _ hal => lower_unbdd hw hS hal,
   fun _ _ _ _ hM hXM hal => lower_bdd hw hS hM hXM hal,
   fun _ _ _ hal hi1 hi2 => lower_unbdd_real hw hS hal hi1 hi2,
   fun ha _ _ hM hXm hXM => upper_bdd ha hw hS hM hXm hXM,
   fun ha _ _ hM hXm hXM => layer_identity ha hw hS hM hXm hXM⟩

#print axioms eq_layer_main_full
#print axioms LayerOpus.qc_incr
#print axioms LayerOpus.qc_incr_strict
#print axioms LayerOpus.peel
#print axioms LayerOpus.hint_nat
#print axioms LayerOpus.HInt
#print axioms LayerOpus.lower_bdd
#print axioms LayerOpus.lower_unbdd
#print axioms LayerOpus.lower_unbdd_real
#print axioms LayerOpus.rhoE_eq_ofReal
#print axioms LayerOpus.rho_chain
#print axioms LayerOpus.refine_chain
#print axioms LayerOpus.realise
#print axioms LayerOpus.alloc_of_splits
#print axioms LayerOpus.sel_a
#print axioms LayerOpus.sel_b
#print axioms LayerOpus.sel_c
#print axioms LayerOpus.sel_d
#print axioms LayerOpus.unimodal_sel
#print axioms LayerOpus.upper_int
#print axioms LayerOpus.upper_bdd
#print axioms LayerOpus.layer_identity
