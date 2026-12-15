/-
# rm:pool:thm — the five-way equivalence (Theorem rm:pool:thm)

Model (see `PoolProb.lean` for `surv`, `rho`, `Admissible`, `pool`, `T`, `SDist`, `SPE`, `SPM`,
`P3`, `P4`; `PoolCore.lean` for `CStar`; `PoolRich.lean` for `Scen2`):

* `Scen2 μ S` : `μ` is a probability measure, atomless in the document's sense
  (`EqAtomless.Atomless`), and `S 0, …, S (s-1)` are measurable, pairwise disjoint, covering,
  of positive probability.
* admissible sequences: values in `[0,1]`, and for each scenario `j` a finite-valued `Z_j` such
  that, under `P_j` conditioned on each value of `Z_j` of positive probability, the `L_n` are
  independent and identically distributed.

Main results, for EVERY S-distortion function `g` (increasing on the cube, `g 0 = 0`,
`g 1 = 1`; no continuity):

* `rm_pool_thm`  : (i) [S-PE] ⇔ (ii) [S-PM] ⇔ (iii) ⇔ (iv) ⇔ (v) (C*), as `List.TFAE`.
* `sufficiency`  : (v) ⇒ (i) on any space where the scenario laws are probabilities
                   (no atomlessness, no disjointness needed).
* `sufficiency_exch` : the same inequalities for every sequence with the two properties
                   `ExchPos` (covers conditioning on an arbitrary `Z_j`).
* `necessity`    : (iv) ⇒ (v) on `Scen2`.
-/
import PoolSuff
import PoolRich

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RMPoolMain

open RMPoolReal RMPoolProb RMPoolSuff RMPoolRich

variable {Ω : Type*} [MeasurableSpace Ω] {s : ℕ} {μ : Measure Ω} {S : Fin s → Set Ω}

lemma condProb_of_scen2 (h : Scen2 μ S) : CondProb μ S := fun j => h.condProb j

lemma condProb_of_scen (h : Scen μ S) : CondProb μ S := fun j => by
  have := h.prob
  exact cond_isProbabilityMeasure (h.pos j)

/-- Sufficiency (v) ⇒ (i): every S-distortion function with (C*) satisfies [S-PE]. -/
theorem sufficiency (hP : CondProb μ S) (g : (Fin s → ℝ) → ℝ) (hg : SDist g) (hC : CStar g) :
    SPE μ S g :=
  cstar_implies_spe hP hg hC

/-- Sufficiency beyond the finite-`Z_j` model: (C*) gives the [S-PE] inequalities for every
`[0,1]`-valued sequence whose finite subfamilies have index-free joint laws under each `P_j` and
which has the joint-positivity property (`ExchPos`); these are the only two consequences of
"conditionally i.i.d. given `Z_j`" used in the document's proof. -/
theorem sufficiency_exch (hP : CondProb μ S) (g : (Fin s → ℝ) → ℝ) (hg : SDist g) (hC : CStar g)
    (L : ℕ → Ω → ℝ) (hL : ExchPos μ S L) (ℓ ℓ' : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ ℓ') (K : ℝ)
    (hK0 : 0 ≤ K) (hK : K < 1) :
    rho μ S g (fun ω => T K (pool L ℓ' ω)) ≤ rho μ S g (fun ω => T K (pool L ℓ ω)) :=
  cstar_pool_exch hP hg hC hL ℓ ℓ' h1 h2 hK0 hK

/-- Sufficiency on the scenario spaces of `PoolProb.lean`. -/
theorem sufficiency_scen (h : Scen μ S) (g : (Fin s → ℝ) → ℝ) (hg : SDist g) (hC : CStar g) :
    SPE μ S g :=
  sufficiency (condProb_of_scen h) g hg hC

/-- The realisation hypothesis of `PoolProb.lean` holds on atomless scenario spaces. -/
theorem rich (h : Scen2 μ S) : Rich μ S := rich_of_scen2 h

/-- Necessity (iv) ⇒ (v). -/
theorem necessity (h : Scen2 μ S) (g : (Fin s → ℝ) → ℝ) (hg : SDist g) (h4 : P4 μ S g) :
    CStar g :=
  necessity_cstar μ S (rich_of_scen2 h) g hg h4

/-- **Theorem rm:pool:thm.**  For every S-distortion function `g` on an atomless scenario
space: [S-PE], [S-PM], (iii), (iv) and (C*) are equivalent. -/
theorem rm_pool_thm (h : Scen2 μ S) (g : (Fin s → ℝ) → ℝ) (hg : SDist g) :
    List.TFAE [SPE μ S g, SPM μ S g, P3 μ S g, P4 μ S g, CStar g] := by
  tfae_have 1 → 2 := spe_to_spm μ S g
  tfae_have 2 → 3 := spm_to_p3 μ S g
  tfae_have 3 → 4 := p3_to_p4 μ S g
  tfae_have 4 → 5 := necessity h g hg
  tfae_have 5 → 1 := sufficiency (condProb_of_scen2 h) g hg
  tfae_finish

/-- The same statement as four explicit equivalences. -/
theorem rm_pool_thm_iff (h : Scen2 μ S) (g : (Fin s → ℝ) → ℝ) (hg : SDist g) :
    (SPE μ S g ↔ SPM μ S g) ∧ (SPM μ S g ↔ P3 μ S g) ∧ (P3 μ S g ↔ P4 μ S g) ∧
      (P4 μ S g ↔ CStar g) := by
  have t := rm_pool_thm h g hg
  exact ⟨t.out 1 2, t.out 2 3, t.out 3 4, t.out 4 5⟩

/-- Version on the scenario spaces of `PoolProb.lean` (Mathlib's `NoAtoms`), where the
realisation hypothesis `Rich` has to be assumed. -/
theorem rm_pool_thm_of_rich (h : Scen μ S) (hR : Rich μ S) (g : (Fin s → ℝ) → ℝ)
    (hg : SDist g) :
    List.TFAE [SPE μ S g, SPM μ S g, P3 μ S g, P4 μ S g, CStar g] := by
  tfae_have 1 → 2 := spe_to_spm μ S g
  tfae_have 2 → 3 := spm_to_p3 μ S g
  tfae_have 3 → 4 := p3_to_p4 μ S g
  tfae_have 4 → 5 := necessity_cstar μ S hR g hg
  tfae_have 5 → 1 := sufficiency_scen h g hg
  tfae_finish

end RMPoolMain

#print axioms RMPoolMain.rm_pool_thm
#print axioms RMPoolMain.rm_pool_thm_iff
#print axioms RMPoolMain.sufficiency
#print axioms RMPoolMain.sufficiency_scen
#print axioms RMPoolMain.sufficiency_exch
#print axioms RMPoolMain.necessity
#print axioms RMPoolMain.rich
#print axioms RMPoolMain.rm_pool_thm_of_rich
#print axioms RMPoolSuff.pair_finite
#print axioms RMPoolSuff.contactJensen
#print axioms RMPoolSuff.pool_step
