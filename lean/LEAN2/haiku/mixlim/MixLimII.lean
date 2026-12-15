/-
dep:mix:lim, part (ii) (mixlim, 11 Dec 2026). Final statement and axiom check.

Claim (APPROACH/claims/dep.tex, Proposition dep:mix:lim, part (ii)), in words:
  "There is G with a bounded density, essential infimum 0 and K_∞ = ∞ such that Δ_n/b_n → ∞ along a
   subsequence."
Definitions (all from MixWeakA.lean, the document's Section "dep:mix"; see the docstring there):
  * G is a law on [0,∞) with finite mean μ > 0: `MixWeak.LossLaw G` (G(Iio 0) = 0, integrable identity,
    mean > 0); mean μ = `MixWeak.mean G` = ∫ x dG.
  * W_n = sup of the essential infima of X_1+...+X_n over couplings of n copies of G on the probability
    space P: `MixWeak.W P G n` = sSup {s | some coupling has sum ≥ s P-a.s.} (the document's
    sup{ess inf(X_1+...+X_n)}); Δ_n = nμ - W_n: `MixWeak.Delta P G n`.
  * b_n = n E(X-nμ)_+: `MixWeak.b G n`;  Ḡ(x) = G((x,∞)): `MixWeak.surv G x`;
    K_∞ = limsup_{x→∞} x² Ḡ(x) in [0,∞]: `MixWeak.Kinf G`.
  * bounded density: `∃ g : ℝ → ℝ≥0∞, (∃ C : ℝ≥0, ∀ x, g x ≤ C) ∧ G = volume.withDensity g`.
  * essential infimum 0: G(Iio 0) = 0 (part of LossLaw) and G(Iio ε) > 0 for every ε > 0.
  * "Δ_n/b_n → ∞ along a subsequence": ∃ φ : ℕ → ℕ strictly increasing, b_{φ(k)} > 0 for all k, and
    Tendsto (fun k => Δ_{φ k}/b_{φ k}) atTop atTop.
  * P is an arbitrary probability space with `EqAtomless.Atomless P` (the atomless convention of the
    document; it is used only to know that the set of floors is nonempty, i.e. that W_n is a supremum
    over a nonempty set).

Lean statement `MixLim.dep_mix_lim_ii_exists` : for every atomless probability space P there is a law G
with all the properties above; the witness is `MixLim.lumpG` (LumpA.lean), proved by `MixLim.dep_mix_lim_ii`
(LumpF.lean).

Differences from the document:
  1. The document's Proof uses one explicit lumpy law (z_1 = 100, z_{k+1} = z_k^5, q_k = z_k^{-5/4},
     w_0 = 1 - Σq_k). The Lean witness is a different lumpy law of the same shape:
     uniform piece w_0 U[0,1] with w_0 = 1 - Σ_{j≥0} q_j, plus bumps q_j U[z_j, z_j+1] for j ≥ 0, where
     z_j = 2^(2^j) and q_j = 2^j / 2^(2^(j+1)) (so z_j q_j = 2^j/2^(2^j), and q_j ≤ (1/2)^(j+2)).
     The mass is 1 and the bumps are disjoint from [0,1]. The claim is an existence claim, so this is
     not a weakening; the properties are proved, not assumed.
  2. The mean μ is not computed in closed form: it is only bounded, 1/8 ≤ μ ≤ 5 (`MixLim.mean_ge`,
     `MixLim.mean_le`), which is all the proof uses.
  3. The subsequence is n_k = ⌊z_{k+4}/μ⌋ (the document uses n_k = ⌊z_k/μ⌋ with its own z_k); the
     index shift by 4 is needed for the numerical bounds.
  4. The lower bound on Δ is proved directly (`MixLim.delta_lower`) from the pointwise capping argument
     (dual inequality); the document's external results (E0)-(E4) are not used. The upper bound on b_n
     (`MixLim.b_bounds`) and the rate Δ/b ≥ 2^k/1792000 are explicit; the document gives Δ_{n_k} ≥ c z^{1/2}
     and b_{n_k} = O(z^{-1/4}), which is a different but also valid argument.
  5. Nothing else is weakened: K_∞ = ∞ holds exactly (`MixLim.Kinf_lumpG_top`), the density is bounded
     (by 2), the essential infimum is 0, and the lower bound Δ_n ≥ b_n of the document holds (it is
     `MixWeak.b_le_Delta`, not re-proved here).
-/
import LumpF
import dep_mix_lim_atomless

open MeasureTheory Set Filter
open scoped ENNReal

namespace MixLim

/-- **dep:mix:lim (ii)**, existence form, for every atomless probability space. -/
theorem dep_mix_lim_ii_exists {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P) :
    ∃ G : Measure ℝ,
      (∃ g : ℝ → ℝ≥0∞, (∃ C : NNReal, ∀ x, g x ≤ C) ∧ G = volume.withDensity g) ∧
      MixWeak.LossLaw G ∧
      (∀ ε : ℝ, 0 < ε → 0 < G (Iio ε)) ∧
      MixWeak.Kinf G = ⊤ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 0 < MixWeak.b G (φ k)) ∧
        Tendsto (fun k => MixWeak.Delta P G (φ k) / MixWeak.b G (φ k)) atTop atTop :=
  ⟨lumpG, dep_mix_lim_ii P ha⟩

end MixLim

#print axioms MixLim.dep_mix_lim_ii_exists
#print axioms dep_bernoulli_W_atomless
