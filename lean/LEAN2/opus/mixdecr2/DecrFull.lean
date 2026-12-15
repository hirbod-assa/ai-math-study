/-
DecrFull (opus/mixdecr2, 12 Dec 2026): Theorem dep:mix:decr (APPROACH/claims/dep.tex,
"non-increasing density") with NO external hypothesis.

(a) Statement (claim): "Let G have a non-increasing density and essential infimum 0.
  (i) If the support is unbounded, Delta_n/b_n -> 1.
  (ii) If K_inf < inf, then Delta_n = b_n + o(1), so limsup_n Delta_n <= K_inf/mu, and the constant 1
       in front of K_inf/mu cannot be improved.
  (iii) If Gbar is regularly varying with index -beta, with beta > 2, or beta = 2 and K_inf < inf,
       then Delta_n ~ (n mu)^2 Gbar(n mu)/((beta-1) mu)."

(b) `dep_mix_decr_full` is `MixDecr.dep_mix_decr_E12` (mixdecr/DecrAtom.lean) with its two
  hypotheses discharged:
  * `MixDecr.HypE1` (the document's external result (E1): complete mixability of laws with a
    non-increasing density, at m = n, joint-law form) is `MixDecr2.hypE1_proof` (E1Proof.lean);
  * `MixDecr.HypE2` (the document's external result (E2): closure of complete mixability under weak
    convergence on a compact set) is `MixDecr2.hypE2_proof` (E2Proof.lean).
  The statements of HypE1 and HypE2 are those of mixdecr, unchanged. All definitions (W, Delta, b,
  surv, Kinf, mean, LossLaw, DecrDensity, EssInfZero, Unbdd, RegVar, atomless space) are those of
  mixdecr/mixweak, unchanged; see the headers of DecrBase.lean and DecrMain.lean.
  `dep_mix_decr_sharp` restates `MixDecr.part_ii_sharp` (the sharpness clause of (ii), which never
  needed a hypothesis).

(c) How (E1) and (E2) are proved (not in the document, which takes them on trust):
  (E2) from Mathlib's Prokhorov-type compactness of finite measures supported in a compact set
  (CMClosure.lean); (E1) by the published route of the 2011 complete-mixability paper: a combinatorial lemma on
  non-increasing lattice mass functions (CMDiscrete.lean), the passage to joint laws
  (CMJoint.lean), lattice approximation and the closure lemma (CMLattice.lean), and the case n = 2
  (uniform law) separately (E1Proof.lean).
-/
import E1Proof
import E2Proof

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal

namespace MixDecr2
open MixDecr MixWeak MixEng

/-- **Theorem dep:mix:decr**, all three parts, with no external hypothesis. -/
theorem dep_mix_decr_full {G : Measure ℝ} {f : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P)
    (hG : LossLaw G) (hf : DecrDensity G f) (hinf : EssInfZero G) :
    (Unbdd G → Tendsto (fun n : ℕ => Delta P G n / b G n) atTop (𝓝 1)) ∧
    (Kinf G < ⊤ → Tendsto (fun n : ℕ => Delta P G n - b G n) atTop (𝓝 0) ∧
      limsup (fun n : ℕ => ENNReal.ofReal (Delta P G n)) atTop ≤
        Kinf G / ENNReal.ofReal (mean G)) ∧
    (∀ β : ℝ, (2 < β ∨ (β = 2 ∧ Kinf G < ⊤)) → RegVar G β →
      Tendsto (fun n : ℕ => Delta P G n /
        ((n * mean G) ^ 2 * surv G (n * mean G) / ((β - 1) * mean G))) atTop (𝓝 1)) :=
  dep_mix_decr_E12 ha hypE1_proof hypE2_proof hG hf hinf

/-- the sharpness clause of part (ii) (`MixDecr.part_ii_sharp`, unconditional) -/
theorem dep_mix_decr_sharp (κ : ℝ≥0∞) (hκ : κ < 1) :
    ∃ (G : Measure ℝ) (f : ℝ → ℝ), LossLaw G ∧ DecrDensity G f ∧ EssInfZero G ∧
      0 < Kinf G ∧ Kinf G < ⊤ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
        EqAtomless.Atomless P →
        ¬ limsup (fun n : ℕ => ENNReal.ofReal (Delta P G n)) atTop ≤
          κ * (Kinf G / ENNReal.ofReal (mean G)) :=
  part_ii_sharp κ hκ

end MixDecr2

#print axioms MixDecr2.cm_closure
#print axioms MixDecr2.cone_of_decr
#print axioms MixDecr2.jl_of_cone
#print axioms MixDecr2.cm_of_shift_mono
#print axioms MixDecr2.hypE1open_proof
#print axioms MixDecr2.hypE1_proof
#print axioms MixDecr2.hypE2_proof
#print axioms MixDecr2.dep_mix_decr_full
#print axioms MixDecr2.dep_mix_decr_sharp
