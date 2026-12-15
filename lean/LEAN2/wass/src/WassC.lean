/-
# WassC — rm:wass:thm (c) and the sufficiency half of the final sentence (CONDITIONAL)

(a) Statement (APPROACH/claims/rm.tex, rm:wass:thm (c)): for `F_0 = Exp(1)` and every `ε ≥ 1`,
`D(θ,t) > 0` for every `θ ∈ (0,1)` and `t > W(ε)`. Final sentence: for `F_0 = Exp(λ)` the radii for
which `G_ε` is WUVS are exactly `[1/λ, ∞)`.

The document's proof rests on (L1)–(L3) (classical facts on the totally skewed 1-stable law `Z`,
cited, not proved), on Lemma B(i) (stability `θZ₁+(1-θ)Z₂ =d Z + h(θ)`, derived from `E e^{-uZ} = u^u`
and uniqueness of Laplace transforms), and on Step C (convexity of `ψ = f_1(1/S)`, certified by
interval arithmetic). These are taken as ONE explicit hypothesis `StableHyp ν`:
* `cont`  : the distribution function of `ν` is continuous            (from L1: density),
* `strict`: the survival function `S(z) = ν(Z > z)` is strictly decreasing (from L1: `f > 0`),
* `stable`: for `θ ∈ (0,1)`, the law of `θZ₁+(1-θ)Z₂` (`Z₁,Z₂` i.i.d. `ν`) is the law of `Z + h(θ)`,
  `h(θ) = -θ log θ - (1-θ) log(1-θ)`                                       (Lemma B(i)),
* `psi_convex`: `z ↦ f_1(1/S(z))` is convex on `ℝ`                         (Step C).
Everything else is proved: Step A (WassStepA), Step B(ii) (`stepB`, the coupling), the law identity
`Ψ_ε(Z) ~ G_ε` (probability integral transform, CdfTransform.pit), and `h(θ) > 0`.

Main theorems:
* `wass_c`: `StableHyp ν → 1 ≤ ε → θ ∈ (0,1) → W ε < t → 0 < D(θ,t)` for `G_ε = Gexp ε`.
* `wuvs_exp_of_ge`: `StableHyp ν → 1 ≤ ε → WUVS (Gexp ε)` (for `t ≤ W(ε)` both probabilities are 1).
* `hence_iff`: `StableHyp ν → (WUVS (Gexpl λ ε) ↔ 1/λ ≤ ε)` for `λ, ε > 0` (necessity from (a), FULL;
  sufficiency from (c), conditional).

(b) Lean definitions: `Dfun`, `Gexp`, `Gexpl`, `WUVS` as in WassA/WassExp/WassExpLam/WassScale;
`hent θ = -θ log θ - (1-θ) log(1-θ)`.

(c) Differences. CONDITIONAL on `StableHyp ν` for some probability measure `ν` (the hypothesis is
existential: the theorem is stated for any `ν` satisfying it). The hypothesis replaces (L1)–(L3), the
Laplace-transform derivation of B(i), and the interval-arithmetic certificate of Step C; it is not
proved in Lean. No `axiom` is declared.
-/
import WassStepA
import WassExpLam
import CdfTransform

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology

namespace WassC

/-- `h(θ) = -θ log θ - (1-θ) log(1-θ)` -/
noncomputable def hent (θ : ℝ) : ℝ := -θ * log θ - (1 - θ) * log (1 - θ)

lemma hent_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : 0 < hent θ := by
  unfold hent
  have a := log_neg h0 h1
  have b := log_neg (show 0 < 1 - θ by linarith) (by linarith)
  have : 0 < -θ * log θ := by nlinarith
  have : 0 < -(1 - θ) * log (1 - θ) := by nlinarith
  linarith

/-- The hypothesis replacing (L1)–(L3), Lemma B(i) and the certified Step C. -/
structure StableHyp (ν : Measure ℝ) [IsProbabilityMeasure ν] : Prop where
  cont : Continuous (cdf ν)
  strict : StrictAnti (fun z => ν.real (Ioi z))
  stable : ∀ θ : ℝ, 0 < θ → θ < 1 →
    (ν.prod ν).map (fun p : ℝ × ℝ => θ * p.1 + (1 - θ) * p.2) = ν.map (fun z => z + hent θ)
  psi_convex : ConvexOn ℝ univ (fun z => WassStepA.fe 1 (1 / ν.real (Ioi z)))

/-- **Step B (ii)**: the coupling argument. -/
theorem stepB {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {Ψ : ℝ → ℝ}
    (hΨs : StrictMono Ψ) (hΨc : ConvexOn ℝ univ Ψ) (hlaw : ν.map Ψ = μ) {θ h : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hstab : (ν.prod ν).map (fun p : ℝ × ℝ => θ * p.1 + (1 - θ) * p.2) = ν.map (fun z => z + h))
    (hh : 0 < h) (hS : StrictAnti (fun z => ν.real (Ioi z))) {t zt : ℝ} (hzt : Ψ zt = t) :
    0 < WassA.Dfun μ θ t := by
  have hΨm : Measurable Ψ := hΨs.monotone.measurable
  have hL : Measurable (fun p : ℝ × ℝ => θ * p.1 + (1 - θ) * p.2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hsh : Measurable (fun z : ℝ => z + h) := measurable_id.add_const h
  have hS1 : MeasurableSet {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2} :=
    measurableSet_lt measurable_const hL
  have hT : MeasurableSet (Ψ ⁻¹' Ioi t) := hΨm measurableSet_Ioi
  rw [← hlaw]; unfold WassA.Dfun
  rw [Measure.map_prod_map ν ν hΨm hΨm, measureReal_def, Measure.map_apply (hΨm.prodMap hΨm) hS1,
    measureReal_def, Measure.map_apply hΨm measurableSet_Ioi]
  -- lower bound by convexity
  have hsub : {q : ℝ × ℝ | t < Ψ (θ * q.1 + (1 - θ) * q.2)} ⊆
      Prod.map Ψ Ψ ⁻¹' {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2} := by
    intro q hq
    simp only [mem_ofPred_eq] at hq
    simp only [mem_preimage, Prod.map_fst, Prod.map_snd, mem_ofPred_eq]
    have := hΨc.2 (mem_univ q.1) (mem_univ q.2) hθ0.le (by linarith : (0:ℝ) ≤ 1 - θ)
      (by ring)
    simp only [smul_eq_mul] at this
    linarith
  have hA : (ν.prod ν) {q : ℝ × ℝ | t < Ψ (θ * q.1 + (1 - θ) * q.2)} = ν (Ioi (zt - h)) := by
    have e1 : {q : ℝ × ℝ | t < Ψ (θ * q.1 + (1 - θ) * q.2)} =
        (fun p : ℝ × ℝ => θ * p.1 + (1 - θ) * p.2) ⁻¹' (Ψ ⁻¹' Ioi t) := rfl
    rw [e1, ← Measure.map_apply hL hT, hstab, Measure.map_apply hsh hT]
    congr 1
    ext z; simp only [mem_preimage, mem_Ioi]
    rw [← hzt, hΨs.lt_iff_lt]; constructor <;> intro hz <;> linarith
  have hB : ν (Ψ ⁻¹' Ioi t) = ν (Ioi zt) := by
    congr 1; ext z; simp only [mem_preimage, mem_Ioi]; rw [← hzt, hΨs.lt_iff_lt]
  have hmono := measure_mono (μ := ν.prod ν) hsub
  rw [hA] at hmono
  rw [hB]
  have h1 : (ν (Ioi (zt - h))).toReal ≤ ((ν.prod ν) (Prod.map Ψ Ψ ⁻¹'
      {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2})).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) hmono
  have h2 : (ν (Ioi zt)).toReal < (ν (Ioi (zt - h))).toReal := hS (by linarith)
  linarith

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma surv_eq (z : ℝ) : ν.real (Ioi z) = 1 - cdf ν z := by
  rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]

lemma surv_pos (h : StableHyp ν) (z : ℝ) : 0 < ν.real (Ioi z) :=
  lt_of_le_of_lt measureReal_nonneg (h.strict (lt_add_one z))

lemma surv_lt_one (h : StableHyp ν) (z : ℝ) : ν.real (Ioi z) < 1 :=
  lt_of_lt_of_le (h.strict (sub_one_lt z)) measureReal_le_one

/-- **rm:wass:thm (c)**, conditional on `StableHyp ν`. -/
theorem wass_c (h : StableHyp ν) {ε θ t : ℝ} (hε : 1 ≤ ε) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ht : WassExp.W ε < t) : 0 < WassA.Dfun (WassExp.Gexp ε) θ t := by
  have hε0 : 0 < ε := by linarith
  set S : ℝ → ℝ := fun z => ν.real (Ioi z) with hSdef
  set Ψ : ℝ → ℝ := fun z => WassStepA.fe ε (1 / S z) with hΨdef
  have hSpos : ∀ z, 0 < S z := surv_pos h
  have hS1 : ∀ z, S z < 1 := surv_lt_one h
  have hScont : Continuous S := by
    have : S = fun z => 1 - cdf ν z := funext surv_eq
    rw [this]; exact continuous_const.sub h.cont
  -- the law of Ψ(Z) is G_ε
  have hΨq : Ψ = fun z => WassExp.qexp ε (cdf ν z) := by
    funext z
    simp only [hΨdef, WassStepA.fe, WassExp.qexp, hSdef]
    rw [surv_eq z, mul_one_div]
  have hlaw : ν.map Ψ = WassExp.Gexp ε := by
    rw [hΨq, WassExp.Gexp,
      ← CdfTransform.pit (P := ν) (μ := ν) h.cont measurable_id Measure.map_id,
      Measure.map_map (g := WassExp.qexp ε) (f := fun ω => cdf ν (id ω)) (WassExp.qexp_meas ε)
        (h.cont.measurable.comp measurable_id)]
    rfl
  -- strict monotonicity, continuity, convexity
  have hinv : StrictMono (fun z => 1 / S z) := by
    intro x y hxy
    exact one_div_lt_one_div_of_lt (hSpos y) (h.strict hxy)
  have hΨs : StrictMono Ψ := fun x y hxy =>
    WassStepA.fe_strictMonoOn hε0 (show 1 / S x ∈ Ioi 0 from one_div_pos.mpr (hSpos x))
      (show 1 / S y ∈ Ioi 0 from one_div_pos.mpr (hSpos y)) (hinv hxy)
  have hΨc : ConvexOn ℝ univ Ψ :=
    WassStepA.convex_fe_comp hε (fun z => one_div_pos.mpr (hSpos z)) h.psi_convex
  have hΨcont : Continuous Ψ := by
    rw [continuous_iff_continuousAt]; intro z
    have hc1 : ContinuousAt (fun z => 1 / S z) z :=
      (continuous_const.div hScont (fun z => (hSpos z).ne')).continuousAt
    exact ContinuousAt.comp (f := fun z => 1 / S z) (g := WassStepA.fe ε)
      ((WassStepA.fe_contOn hε0).continuousAt (Ioi_mem_nhds (one_div_pos.mpr (hSpos z)))) hc1
  -- a point z_t with Ψ z_t = t
  have hlo : ∀ᶠ z in atBot, Ψ z < t := by
    have hS_bot : Tendsto S atBot (𝓝 1) := by
      have : S = fun z => 1 - cdf ν z := funext surv_eq
      rw [this]; simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_cdf_atBot (μ := ν))
    have hlim : Tendsto Ψ atBot (𝓝 (log 1 + WassExp.W (ε * 1))) := by
      have h1 : Tendsto (fun z => 1 / S z) atBot (𝓝 (1 / 1)) :=
        (tendsto_const_nhds (x := (1:ℝ))).div hS_bot one_ne_zero
      rw [div_one] at h1
      have hW : ContinuousAt WassExp.W (ε * 1) := WassStepA.W_contAt (by linarith)
      exact ((continuousAt_log one_ne_zero).tendsto.comp h1).add
        (hW.tendsto.comp (tendsto_const_nhds.mul h1))
    rw [log_one, zero_add, mul_one] at hlim
    exact hlim.eventually (gt_mem_nhds ht)
  have hhi : ∀ᶠ z in atTop, t < Ψ z := by
    have hS_top : Tendsto S atTop (𝓝 0) := by
      have : S = fun z => 1 - cdf ν z := funext surv_eq
      rw [this]; simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_cdf_atTop (μ := ν))
    have h0 : Tendsto S atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hS_top, Eventually.of_forall (fun z => (hSpos z : S z ∈ Ioi 0))⟩
    have h1 : Tendsto (fun z => 1 / S z) atTop atTop := by
      exact h0.inv_tendsto_nhdsGT_zero.congr (fun z => by rw [Pi.inv_apply, one_div])
    have h2 : Tendsto (fun z => log (1 / S z)) atTop atTop := tendsto_log_atTop.comp h1
    filter_upwards [h2.eventually_gt_atTop t] with z hz
    simp only [hΨdef, WassStepA.fe]
    linarith [WassExp.W_nonneg (ε * (1 / S z))]
  obtain ⟨z1, hz1⟩ := hlo.exists
  obtain ⟨z2, hz2⟩ := hhi.exists
  have hz12 : z1 ≤ z2 := by
    by_contra hc; push Not at hc
    have := hΨs hc; linarith
  obtain ⟨zt, -, hzt⟩ := intermediate_value_Icc hz12 hΨcont.continuousOn ⟨hz1.le, hz2.le⟩
  exact stepB hΨs hΨc hlaw hθ0 hθ1 (h.stable θ hθ0 hθ1) (hent_pos hθ0 hθ1) h.strict hzt

/-- For `t ≤ W(ε)` both probabilities in `D` equal 1 (the support of `G_ε` is `[W(ε),∞)`). -/
theorem Dfun_low {ε θ t : ℝ} (hε : 0 < ε) (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : t < WassExp.W ε) :
    WassA.Dfun (WassExp.Gexp ε) θ t = 0 := by
  have hsupp : ∀ u ∈ Ioo (0:ℝ) 1, WassExp.W ε ≤ WassExp.qexp ε u := by
    intro u hu
    have := (WassExp.qexp_strictMonoOn hε).monotoneOn (show (0:ℝ) ∈ Iio 1 by norm_num)
      (show u ∈ Iio 1 from hu.2) hu.1.le
    simpa [WassExp.qexp] using this
  have h1 : (WassExp.Gexp ε) (Iic t) = 0 := by
    rw [WassExp.Gexp_apply ε measurableSet_Iic]
    have : WassExp.qexp ε ⁻¹' Iic t ∩ Ioo 0 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
        not_and]
      intro hu hu'; linarith [hsupp u hu']
    rw [this, measure_empty]
  have hI : (WassExp.Gexp ε).real (Ioi t) = 1 := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, h1]; simp
  have h2 : ((WassExp.Gexp ε).prod (WassExp.Gexp ε)).real
      {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2} = 1 := by
    have hsub : Ioi t ×ˢ Ioi t ⊆ {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [mem_Ioi] at hx hy; simp only [mem_ofPred_eq]; nlinarith
    have := measureReal_mono (μ := (WassExp.Gexp ε).prod (WassExp.Gexp ε)) hsub
    rw [measureReal_prod_prod, hI, one_mul] at this
    exact le_antisymm measureReal_le_one this
  unfold WassA.Dfun; rw [h2, hI]; ring

/-- `G_ε` is WUVS for `Exp(1)` and `ε ≥ 1`, conditional on `StableHyp ν`. -/
theorem wuvs_exp_of_ge (h : StableHyp ν) {ε : ℝ} (hε : 1 ≤ ε) : WassScale.WUVS (WassExp.Gexp ε) := by
  intro θ hθ0 hθ1 t
  rcases lt_or_ge (WassExp.W ε) t with ht | ht
  · exact (wass_c h hε hθ0 hθ1 ht).le
  · rcases ht.lt_or_eq with ht | ht
    · rw [Dfun_low (by linarith) hθ0 hθ1 ht]
    · -- t = W ε: both probabilities are 1 as well
      have hε0 : 0 < ε := by linarith
      have hsupp : ∀ u ∈ Ioo (0:ℝ) 1, WassExp.W ε < WassExp.qexp ε u := by
        intro u hu
        have := (WassExp.qexp_strictMonoOn hε0) (show (0:ℝ) ∈ Iio 1 by norm_num)
          (show u ∈ Iio 1 from hu.2) hu.1
        simpa [WassExp.qexp] using this
      have h1 : (WassExp.Gexp ε) (Iic t) = 0 := by
        rw [WassExp.Gexp_apply ε measurableSet_Iic]
        have : WassExp.qexp ε ⁻¹' Iic t ∩ Ioo 0 1 = ∅ := by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
            not_and]
          intro hu hu'; rw [ht] at hu; linarith [hsupp u hu']
        rw [this, measure_empty]
      have hI : (WassExp.Gexp ε).real (Ioi t) = 1 := by
        rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, h1]; simp
      have h2 : ((WassExp.Gexp ε).prod (WassExp.Gexp ε)).real
          {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2} = 1 := by
        have hsub : Ioi t ×ˢ Ioi t ⊆ {p : ℝ × ℝ | t < θ * p.1 + (1 - θ) * p.2} := by
          rintro ⟨x, y⟩ ⟨hx, hy⟩
          simp only [mem_Ioi] at hx hy; simp only [mem_ofPred_eq]; nlinarith
        have := measureReal_mono (μ := (WassExp.Gexp ε).prod (WassExp.Gexp ε)) hsub
        rw [measureReal_prod_prod, hI, one_mul] at this
        exact le_antisymm measureReal_le_one this
      unfold WassA.Dfun; rw [h2, hI]; simp

/-- **Final sentence of rm:wass:thm** (sufficiency conditional on `StableHyp ν`):
for `F_0 = Exp(λ)`, `G_ε` is WUVS iff `ε ≥ 1/λ`. -/
theorem hence_iff (h : StableHyp ν) {lam ε : ℝ} (hl : 0 < lam) (hε : 0 < ε) :
    WassScale.WUVS (WassExpLam.Gexpl lam ε) ↔ 1 / lam ≤ ε := by
  constructor
  · intro hw
    by_contra hc; push Not at hc
    exact WassExpLam.hence_necessity hl hε hc hw
  · intro hle θ hθ0 hθ1 t
    have h1 : 1 ≤ lam * ε := by rw [div_le_iff₀ hl] at hle; linarith
    unfold WassExpLam.Gexpl
    rw [WassScale.Dfun_scale _ (by positivity : (0:ℝ) < 1 / lam)]
    exact wuvs_exp_of_ge h h1 θ hθ0 hθ1 _

end WassC

#print axioms WassC.stepB
#print axioms WassC.wass_c
#print axioms WassC.wuvs_exp_of_ge
#print axioms WassC.hence_iff
