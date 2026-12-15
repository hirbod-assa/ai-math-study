/-
dep:mix:S, full (opus/mixS, 12 Dec 2026).

(a) Statement in words (APPROACH/claims/dep.tex, Theorem dep:mix:S, label dep:mix:S):
  "Let G have essential infimum 0, μ ∈ (0,∞) and K < ∞, and assume either that the atoms of G are
   not contained in one arithmetic progression a + hℤ, or that G has a non-zero absolutely
   continuous part. Then Δ_n = b_n + o(1)."
  Definitions of the subsection (dep:mix): G a law on [0,∞) with mean μ ∈ (0,∞);
  W_n = sup{ess inf (X_1+...+X_n) : X_i ~ G} over all joint laws on an atomless probability space;
  Δ_n = nμ - W_n; b_n = n E(X - nμ)_+; K = sup_{x>0} x² Ḡ(x).

(b) Lean (definitions of mixweak/MixWeakA.lean and haiku/mixS/MixSMain.lean, unchanged):
  * `LossLaw G`: probability law with G((-∞,0)) = 0, integrable identity, mean G > 0;
  * `W`, `Delta`, `b`, `surv` as in MixWeakA (W is the supremum of the a.s. floors of sums of
    couplings on the given probability space P, with `EqAtomless.Atomless P`);
  * essential infimum 0: `∀ η > 0, 0 < G [0, η]`;
  * K < ∞: a real `K` with `x² Ḡ(x) ≤ K` for all `x ≥ 0` (`dep_mix_S_full`), or equivalently
    `BddAbove {x² Ḡ(x) : x ≥ 0}` (`dep_mix_S_full'`);
  * (N1): `¬ ∃ a h, 0 < h ∧ atomsOf G ⊆ a + hℤ`; (N2): `¬ (G.rnDeriv volume =ᵐ 0)` (the absolutely
    continuous part of the Lebesgue decomposition of G is `volume.withDensity (G.rnDeriv volume)`);
  * conclusion: `Tendsto (Δ_n - b_n) atTop (𝓝 0)`.
  `quantS_full` is the document's quantitative Lemma depP:mix:sharp-thmS (statement `MixS.QuantS` of
  haiku/mixS/MixSMain.lean, unchanged) proved under (H1)-(H4), with no hypothesis beyond the claim's.

(c) Proof chain (all in opus/mixS): absorber lemma and small combinations (MixSAbsorber, copied),
  N2 measure-theoretic reduction (N2Density, copied), configurations and mixtures (MixSConf),
  Borel weights (MixSWeights), systematic sampling (MixSSample), the core lemma (MixSCoreP, MixSCore,
  MixSCore2), the main estimate (MixSMainA-D), thresholds and QuantS from absorbers (MixSThresh),
  case N1 (MixSN1), case N2 (MixSN2a, MixSN2b); the limit deduction is
  `MixS.dep_mix_S_of_quant` (haiku/mixS/MixSMain.lean, copied as MixSQuant.lean, unchanged).
-/
import MixSN2b

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace MixSO
open MixS MixWeak

/-- **Lemma depP:mix:sharp-thmS (quantitative form)**, proved. -/
theorem quantS_full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) {G : Measure ℝ} (hG : LossLaw G) (K : ℝ)
    (hK : ∀ x : ℝ, 0 ≤ x → x ^ 2 * surv G x ≤ K)
    (H1 : ∀ η : ℝ, 0 < η → 0 < G (Icc 0 η))
    (H4 : (¬ ∃ a h : ℝ, 0 < h ∧ atomsOf G ⊆ {x | ∃ k : ℤ, x = a + h * k}) ∨
      ¬ (G.rnDeriv volume =ᵐ[volume] 0)) :
    QuantS P G K :=
  quantS_of_absorber ha hG hK H1 fun ε hε =>
    H4.elim (fun h => absorberData_N1 hG h hε) (fun h => absorberData_N2 hG h hε)

/-- **dep:mix:S**, with no hypothesis beyond the claim's. -/
theorem dep_mix_S_full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) {G : Measure ℝ} (hG : LossLaw G) (K : ℝ)
    (hK : ∀ x : ℝ, 0 ≤ x → x ^ 2 * surv G x ≤ K)
    (H1 : ∀ η : ℝ, 0 < η → 0 < G (Icc 0 η))
    (H4 : (¬ ∃ a h : ℝ, 0 < h ∧ atomsOf G ⊆ {x | ∃ k : ℤ, x = a + h * k}) ∨
      ¬ (G.rnDeriv volume =ᵐ[volume] 0)) :
    Tendsto (fun n : ℕ => Delta P G n - b G n) atTop (𝓝 0) :=
  dep_mix_S_of_quant ha hG K hK H1 H4 (quantS_full ha hG K hK H1 H4)

/-- **dep:mix:S**, with `K = sup_{x ≥ 0} x² Ḡ(x) < ∞` written as boundedness. -/
theorem dep_mix_S_full' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) {G : Measure ℝ} (hG : LossLaw G)
    (hK : BddAbove ((fun x : ℝ => x ^ 2 * surv G x) '' Ici 0))
    (H1 : ∀ η : ℝ, 0 < η → 0 < G (Icc 0 η))
    (H4 : (¬ ∃ a h : ℝ, 0 < h ∧ atomsOf G ⊆ {x | ∃ k : ℤ, x = a + h * k}) ∨
      ¬ (G.rnDeriv volume =ᵐ[volume] 0)) :
    Tendsto (fun n : ℕ => Delta P G n - b G n) atTop (𝓝 0) := by
  obtain ⟨K, hKb⟩ := hK
  exact dep_mix_S_full ha hG K (fun x hx => hKb ⟨x, hx, rfl⟩) H1 H4

/-- the bundled statement: the quantitative form (with the lower bound `b_n ≤ Δ_n`) and the limit -/
theorem dep_mix_S_bundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) {G : Measure ℝ} (hG : LossLaw G) (K : ℝ)
    (hK : ∀ x : ℝ, 0 ≤ x → x ^ 2 * surv G x ≤ K)
    (H1 : ∀ η : ℝ, 0 < η → 0 < G (Icc 0 η))
    (H4 : (¬ ∃ a h : ℝ, 0 < h ∧ atomsOf G ⊆ {x | ∃ k : ℤ, x = a + h * k}) ∨
      ¬ (G.rnDeriv volume =ᵐ[volume] 0)) :
    QuantS P G K ∧ (∀ n, b G n ≤ Delta P G n) ∧
      Tendsto (fun n : ℕ => Delta P G n - b G n) atTop (𝓝 0) :=
  ⟨quantS_full ha hG K hK H1 H4, fun n => b_le_Delta ha hG n, dep_mix_S_full ha hG K hK H1 H4⟩

end MixSO

#print axioms MixSO.quantS_full
#print axioms MixSO.dep_mix_S_full
#print axioms MixSO.dep_mix_S_full'
#print axioms MixSO.dep_mix_S_bundle
