/-
eq:layer:nec (APPROACH/claims/eq.tex, Theorem eq:layer:nec "corrected necessity"), bundled.

Document statement: Let h ∈ H be continuous and concave on some [0,τ], τ ∈ (0,1), and not concave on
[0,1]. Put t0 = sup{t : h concave on [0,t]} and assume (ND): either h is not affine on [0,t0], or h is
affine on [0,t0] with slope k = h(t0)/t0 and liminf_{ε↓0} (h(t0+ε)-h(t0))/ε < k (every inverse-S h
satisfies (ND)). Then for every n ≥ 2 some X with values in {0,1,2} (with enough randomness) has
□^n ρ_h(X) < ρ_{□^n h}(X). Consequently, for n = 2 and h S-shaped or inverse-S, the identity holds for
all bounded X ≥ 0 iff h is S-shaped.

Lean objects:
* h ∈ H : `IsWeight h` (EqBase); continuity: `ContinuousOn h (Icc 0 1)`.
* □^n h = `boxn n h`, □^n ρ_h(X) = `boxRho μ n h X` (sInf of costs of measurable allocations),
  ρ_w(X) = `rho μ w X` (LayerShape/EqBase, unchanged from opus/layer, the model of eq_layer_main_full).
* t0 = `tConc h`, (ND) = `ND h`, inverse-S = `IsInvS h`, affine = `IsAffineOn` (NecConc);
  S-shaped = `IsSShaped h` (LayerShape, unchanged).
* "enough randomness": an atomless probability space (`EqAtomless.Atomless μ`) — part (a);
  alternatively a space carrying a uniform variable U (P(U<a) = a on [0,1]) — part (b).
* the identity "for all bounded X ≥ 0": for every measurable X with 0 ≤ X ≤ M for some M ≥ 0
  (the same form as eq_layer_main_full).
-/
import NecRandom
import NecInvS
import eq_layer_main_full

open MeasureTheory Set EqBase LayerOpus LayerNec ProbabilityTheory

/-- Theorem eq:layer:nec: the necessity statement (first sentence) for every n ≥ 2 -/
theorem eq_layer_nec_full {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ℝ → ℝ) (hw : IsWeight h) (hc : ContinuousOn h (Icc 0 1))
    (hτ : ∃ τ ∈ Ioo (0:ℝ) 1, ConcaveOn ℝ (Icc 0 τ) h) (hnc : ¬ ConcaveOn ℝ (Icc 0 1) h)
    (hND : ND h) :
    -- (a) atomless space
    (EqAtomless.Atomless μ → ∀ n : ℕ, 2 ≤ n →
      ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1 ∨ X ω = 2) ∧
        boxRho μ n h X < rho μ (boxn n h) X) ∧
    -- (b) a space carrying a uniform variable
    (∀ U : Ω → ℝ, Measurable U → (∀ a ∈ Icc (0:ℝ) 1, μ.real {ω | U ω < a} = a) →
      ∀ n : ℕ, 2 ≤ n →
      ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1 ∨ X ω = 2) ∧
        boxRho μ n h X < rho μ (boxn n h) X) :=
  ⟨fun ha _ hn => nec_atomless ha hw hc hτ hnc hND hn,
   fun _ hUm hU _ hn => nec_uniform hUm hU hw hc hτ hnc hND hn⟩

/-- the parenthetical "every inverse-S h satisfies (ND)", together with the other hypotheses -/
theorem eq_layer_nec_invS (h : ℝ → ℝ) (hw : IsWeight h) (hI : IsInvS h) :
    ContinuousOn h (Icc 0 1) ∧ (∃ τ ∈ Ioo (0:ℝ) 1, ConcaveOn ℝ (Icc 0 τ) h) ∧
      ¬ ConcaveOn ℝ (Icc 0 1) h ∧ ND h :=
  ⟨(invS_hyps hI).1, (invS_hyps hI).2.1, (invS_hyps hI).2.2, invS_ND hw hI⟩

/-- "Consequently": for n = 2 and h S-shaped or inverse-S, on an atomless space, the layer identity
holds for all bounded X ≥ 0 iff h is S-shaped -/
theorem eq_layer_nec_charact {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ) (h : ℝ → ℝ) (hw : IsWeight h)
    (hSI : IsSShaped h ∨ IsInvS h) :
    (∀ (M : ℝ) (X : Ω → ℝ), 0 ≤ M → Measurable X → (∀ ω, 0 ≤ X ω ∧ X ω ≤ M) →
      boxRho μ 2 h X = rho μ (boxn 2 h) X) ↔ IsSShaped h := by
  constructor
  · intro hid
    rcases hSI with hS | hI
    · exact hS
    · exfalso
      obtain ⟨hc, hτ, hnc, hND⟩ := eq_layer_nec_invS h hw hI
      obtain ⟨X, hXm, hvals, hlt⟩ := nec_atomless ha hw hc hτ hnc hND (le_refl 2)
      have hXb : ∀ ω, 0 ≤ X ω ∧ X ω ≤ 2 := fun ω => by
        rcases hvals ω with h1 | h1 | h1 <;> rw [h1] <;> norm_num
      have := hid 2 X (by norm_num) hXm hXb
      linarith
  · intro hS M X hM hXm hXM
    exact (eq_layer_main_full μ h hw hS).2.2.2.2 ha M X hM hXm hXM

/-- The strict-gap witness has an independent uniform variable on the same space. -/
theorem eq_layer_nec_independent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h : ℝ → ℝ) (hw : IsWeight h) (hc : ContinuousOn h (Icc 0 1))
    (hτ : ∃ τ ∈ Ioo (0:ℝ) 1, ConcaveOn ℝ (Icc 0 τ) h) (hnc : ¬ ConcaveOn ℝ (Icc 0 1) h)
    (hND : ND h) (U : Ω → ℝ) (hUm : Measurable U)
    (hU : ∀ a ∈ Icc (0:ℝ) 1, μ.real {ω | U ω < a} = a) (n : ℕ) (hn : 2 ≤ n) :
    ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1 ∨ X ω = 2) ∧
      (∃ W : Ω → ℝ, Measurable W ∧
        (∀ a ∈ Icc (0:ℝ) 1, μ.real {ω | W ω < a} = a) ∧ IndepFun X W μ) ∧
      boxRho μ n h X < rho μ (boxn n h) X := by
  obtain ⟨c, e, f, d, hc0, hce, hed, -, -, hd1, hsum, hlt⟩ := key hw hc hτ hnc hND hn
  obtain ⟨hXm, hX, hgap⟩ := strict_uniform_cuts hUm hU hw hn hc0 hce hed hd1 hsum hlt
  exact ⟨_, hXm, hX, independent_of_cuts hUm hU hc0 (hce.trans hed) hd1, hgap⟩

/-- The same characterisation on a space carrying a uniform variable. -/
theorem eq_layer_nec_charact_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (hUm : Measurable U)
    (hU : ∀ a ∈ Icc (0:ℝ) 1, μ.real {ω | U ω < a} = a)
    (h : ℝ → ℝ) (hw : IsWeight h) (hSI : IsSShaped h ∨ IsInvS h) :
    (∀ (M : ℝ) (X : Ω → ℝ), 0 ≤ M → Measurable X → (∀ ω, 0 ≤ X ω ∧ X ω ≤ M) →
      boxRho μ 2 h X = rho μ (boxn 2 h) X) ↔ IsSShaped h :=
  eq_layer_nec_charact μ (atomless_of_uniform hUm hU) h hw hSI

#print axioms eq_layer_nec_full
#print axioms eq_layer_nec_invS
#print axioms eq_layer_nec_charact
#print axioms eq_layer_nec_independent
#print axioms eq_layer_nec_charact_uniform
#print axioms LayerNec.key
#print axioms LayerNec.nec_atomless
#print axioms LayerNec.nec_uniform
#print axioms LayerNec.strict_of_sets
#print axioms LayerNec.invS_ND
#print axioms LayerNec.tConc_facts
#print axioms LayerNec.mid_fail
#print axioms LayerNec.linear_of_split
#print axioms LayerNec.box_two_parts
#print axioms LayerNec.boxn_eq_of_conc
#print axioms LayerNec.boxn_mono
#print axioms eq_layer_main_full
