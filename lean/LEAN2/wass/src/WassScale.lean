/-
# WassScale — positive scaling (used for the Pareto scale parameter and for `Exp(λ)`)

(a) Content. "WUVS is scale invariant" (proof of rm:wass:thm (b)) and the scaling statement of
Lemma rmP:wass:exp ("for `F_0 = Exp(λ)`, `G_ε` is the law of `Y/λ` where `Y` has the worst-case law
for `Exp(1)` and radius `λε`").
* `Dfun_scale`: `D` for the law of `cY` at `t` equals `D` for the law of `Y` at `t/c` (`c > 0`).
* `root_scale`: if `q` solves `∫_u^1 (q - F^{-1}(v))_+ dv = ε/c` then `cq` solves
  `∫_u^1 (cq - cF^{-1}(v))_+ dv = ε` (the defining equation of the document is homogeneous).
* `not_wuvs_of_eventually`: if `D(θ,t) < 0` eventually for some `θ ∈ (0,1)`, WUVS fails.

(b) Definitions: `WUVS μ := ∀ θ ∈ (0,1), ∀ t, 0 ≤ Dfun μ θ t`, the document's definition.

(c) Differences: none.
-/
import WassA

open MeasureTheory Set Real Filter

namespace WassScale

/-- The document's WUVS property of a law `μ`. -/
def WUVS (μ : Measure ℝ) : Prop := ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ t : ℝ, 0 ≤ WassA.Dfun μ θ t

theorem Dfun_scale (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) (θ t : ℝ) :
    WassA.Dfun (μ.map (fun y => c * y)) θ t = WassA.Dfun μ θ (t / c) := by
  have hf : Measurable (fun y : ℝ => c * y) := measurable_const.mul measurable_id
  unfold WassA.Dfun
  have hS : MeasurableSet {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2} :=
    measurableSet_lt measurable_const
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  rw [Measure.map_prod_map μ μ hf hf, measureReal_def, Measure.map_apply (hf.prodMap hf) hS,
    measureReal_def, Measure.map_apply hf measurableSet_Ioi]
  have e1 : (Prod.map (fun y : ℝ => c * y) (fun y : ℝ => c * y)) ⁻¹'
      {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2} =
      {p : ℝ × ℝ | t / c < θ * p.1 + (1 - θ) * p.2} := by
    ext p; simp only [mem_preimage, Prod.map_fst, Prod.map_snd, mem_ofPred_eq, div_lt_iff₀ hc]
    constructor <;> intro h <;> linarith
  have e2 : (fun y : ℝ => c * y) ⁻¹' Ioi t = Ioi (t / c) := by
    ext y; simp only [mem_preimage, mem_Ioi, div_lt_iff₀ hc]; constructor <;> intro h <;> linarith
  rw [e1, e2]; rfl

theorem root_scale {F : ℝ → ℝ} {u q ε c : ℝ} (hc : 0 < c)
    (hq : ∫ v in u..1, max (q - F v) 0 = ε / c) :
    ∫ v in u..1, max (c * q - c * F v) 0 = ε := by
  have : ∀ v, max (c * q - c * F v) 0 = c * max (q - F v) 0 := by
    intro v; rw [← mul_sub, mul_max_of_nonneg _ _ hc.le, mul_zero]
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, hq]; field_simp

theorem not_wuvs_of_eventually {μ : Measure ℝ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : ∀ᶠ t in atTop, WassA.Dfun μ θ t < 0) : ¬ WUVS μ := by
  intro hw
  obtain ⟨t, ht⟩ := h.exists
  exact absurd (hw θ hθ0 hθ1 t) (not_le.mpr ht)

theorem eventually_scale {μ : Measure ℝ} [IsProbabilityMeasure μ] {c θ : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, WassA.Dfun μ θ t < 0) :
    ∀ᶠ t in atTop, WassA.Dfun (μ.map (fun y => c * y)) θ t < 0 := by
  have ht : Tendsto (fun t : ℝ => t / c) atTop atTop := tendsto_id.atTop_div_const hc
  filter_upwards [ht.eventually h] with t h'
  rw [Dfun_scale μ hc]; exact h'

end WassScale
