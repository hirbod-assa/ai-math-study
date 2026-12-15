/-
# WassA — rm:wass:thm (a)

(a) Statement (APPROACH/claims/rm.tex, Theorem rm:wass:thm (a)): for `F_0 = Exp(1)` and `ε < 1`
(and `ε > 0`, as in the Definitions): for every `θ ∈ (0,1)`, `D(θ,t) < 0` for all large `t`, where
`D(θ,t) = P(θY₁ + (1-θ)Y₂ > t) - P(Y > t)` for independent `Y, Y₁, Y₂ ~ G_ε`.

(b) Lean definitions.
* `Dfun μ θ t = (μ.prod μ).real {p | t < θ p.1 + (1-θ) p.2} - μ.real (Ioi t)`: the joint law of
  independent `Y₁, Y₂ ~ μ` is `μ.prod μ` (bridge to random variables on a probability space:
  `Dfun_eq_of_indep`).
* `WassExp.Gexp ε`: the law whose quantile function is `qexp ε α = log(1/(1-α)) + W(ε/(1-α))`,
  the unique root of the document's defining equation (`WassExp.qexp_solves`, `qexp_unique`).

(c) Differences. None. The proof goes through `WassUL.D_upper` (envelope form of inequality (U)
of Lemma rmP:wass:UL) and `WassExp.tailHyp_exp` (`Ḡ(y) = ε/y + ε log y/y² + O(1/y²)`, i.e.
`r(y) = log y + O(1)`), giving `t² D(θ,t) ≤ 2θ(1-θ)ε(ε-1) log t + C`.
-/
import WassExp
import Mathlib.Probability.Independence.Basic

open MeasureTheory Set Real Filter ProbabilityTheory

namespace WassA

/-- `D(θ,t)` for a law `μ`: `P(θY₁+(1-θ)Y₂ > t) − P(Y > t)`, `Y, Y₁, Y₂ ~ μ` independent. -/
noncomputable def Dfun (μ : Measure ℝ) (θ t : ℝ) : ℝ :=
  (μ.prod μ).real {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2} - μ.real (Ioi t)

/-- Bridge: on any probability space, for independent `Y₁, Y₂` with law `μ` and `Y` with law `μ`,
`P(θY₁+(1-θ)Y₂>t) − P(Y>t) = Dfun μ θ t`. -/
theorem Dfun_eq_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {Y Y₁ Y₂ : Ω → ℝ} (hY : Measurable Y) (h1 : Measurable Y₁) (h2 : Measurable Y₂)
    (hind : IndepFun Y₁ Y₂ P) (hl : P.map Y = μ) (hl1 : P.map Y₁ = μ) (hl2 : P.map Y₂ = μ)
    (θ t : ℝ) :
    P.real {ω | t < θ * Y₁ ω + (1 - θ) * Y₂ ω} - P.real {ω | t < Y ω} = Dfun μ θ t := by
  have hS : MeasurableSet {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2} :=
    measurableSet_lt measurable_const
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  have hprod : P.map (fun ω => (Y₁ ω, Y₂ ω)) = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).mp hind, hl1, hl2]
  unfold Dfun
  congr 1
  · rw [← hprod, measureReal_def, measureReal_def, Measure.map_apply (h1.prodMk h2) hS]; rfl
  · rw [← hl, measureReal_def, measureReal_def, Measure.map_apply hY measurableSet_Ioi]; rfl

/-- **rm:wass:thm (a).** -/
theorem wass_a {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ t in atTop, Dfun (WassExp.Gexp ε) θ t < 0 := by
  obtain ⟨y0, K, h, hK⟩ := WassExp.tailHyp_exp hε0
  obtain ⟨C, hC⟩ := WassUL.D_upper h hθ0 hθ1
  set a := θ with ha
  set b := 1 - θ with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  set C' := a ^ 2 * (K - ε * log a) + b ^ 2 * (K - ε * log b) + K + C with hC'
  set κ := 2 * a * b * ε * (1 - ε) with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]; have : 0 < 1 - ε := by linarith
    positivity
  filter_upwards [hC, eventually_gt_atTop 0,
    tendsto_log_atTop.eventually_gt_atTop (C' / κ)] with t ht ht0 hlog
  have e1 : log (t / a) = log t - log a := Real.log_div ht0.ne' hθ0.ne'
  have e2 : log (t / b) = log t - log b := Real.log_div ht0.ne' hb0.ne'
  simp only [e1, e2] at ht
  have hab : a ^ 2 + b ^ 2 = 1 - 2 * a * b := by rw [hb]; ring
  have hrhs : 2 * a * b * ε ^ 2 * log t + a ^ 2 * (ε * (log t - log a) + K)
      + b ^ 2 * (ε * (log t - log b) + K) - (ε * log t - K) + C = C' - κ * log t := by
    rw [hC', hκ]
    have : a ^ 2 * (ε * (log t - log a) + K) + b ^ 2 * (ε * (log t - log b) + K)
        = (a ^ 2 + b ^ 2) * ε * log t + a ^ 2 * (K - ε * log a) + b ^ 2 * (K - ε * log b) := by
      ring
    rw [show 2 * a * b * ε ^ 2 * log t + a ^ 2 * (ε * (log t - log a) + K)
      + b ^ 2 * (ε * (log t - log b) + K) - (ε * log t - K) + C
      = 2 * a * b * ε ^ 2 * log t + (a ^ 2 * (ε * (log t - log a) + K)
      + b ^ 2 * (ε * (log t - log b) + K)) - (ε * log t - K) + C by ring, this, hab]
    ring
  rw [hrhs] at ht
  have hneg : C' - κ * log t < 0 := by
    rw [div_lt_iff₀ hκ0] at hlog; linarith
  have : t ^ 2 * Dfun (WassExp.Gexp ε) θ t < 0 := by
    unfold Dfun; unfold WassUL.Gbar at ht; linarith
  by_contra hD; push Not at hD
  have := mul_nonneg (sq_nonneg t) hD
  linarith

end WassA

#print axioms WassA.wass_a
#print axioms WassA.Dfun_eq_of_indep
#print axioms WassExp.qexp_solves
#print axioms WassExp.qexp_unique
#print axioms WassUL.D_upper
