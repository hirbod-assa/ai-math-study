/-
MixQuant (mixweak, 11 Dec 2026): the quantile function of G and the three bands of the coupling
engine of Lemma depP:mix:weak-engine (APPROACH/proofs/dep.tex), on the uniform phase space (0,1).

* `Q G = EqUniformLaw.quantile G` is the lower quantile function (document: Q(v) = inf{x : G(x) >= v}
  on (0,1); set to 0 outside (0,1)). Facts (Q1)-(Q3) of the document: Q >= 0, Q non-decreasing on
  (0,1), Q(v) <= x iff v <= G(x), Q(U) ~ G; hence ∫_0^1 Q = mu.
* Bands (document: "Bands"): low band [0,a], high band (a,A], tail (A,inf) with a = mu (the document's
  own choice "one can take a = mu"). In quantile terms: (0, alpha], (alpha, g], (g, 1) with
  alpha = G(mu) = p_lo, g = G(A) = 1 - p_T, p_hi = g - alpha.
  `exists_bands` chooses A with p_hi > 0 and E[X; X > A] = ∫_g^1 Q <= alpha (mu - mu_lo)/2.
  This choice replaces the document's use of tau_n in condition (C2): with the tail mass small,
  the crude bound S_T >= 0 suffices for the low band count to stay non-negative.
* `alpha_pos` (always) and `alpha_lt_one` (for non-degenerate G) are the document's
  "G([0,mu]) > 0" and "G((mu,inf)) > 0"; `Ilo_lt` gives mu_lo < mu (strict).
-/
import MixSys

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace MixEng
open MixWeak

variable {G : Measure ℝ}

noncomputable def Q (G : Measure ℝ) : ℝ → ℝ := EqUniformLaw.quantile G

theorem Q_out {u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) : Q G u = 0 := by
  simp [Q, EqUniformLaw.quantile, hu]

theorem Q_le_iff {u x : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : Q G u ≤ x ↔ u ≤ cdf G x :=
  EqUniformLaw.quantile_le G hu

theorem cdf_neg (hG : LossLaw G) {x : ℝ} (hx : x < 0) : cdf G x = 0 := by
  have := hG.prob
  rw [cdf_eq_real]
  have h : G (Iic x) = 0 := measure_mono_null (Iic_subset_Iio.2 hx) hG.nonneg
  simp [measureReal_def, h]

theorem Q_nonneg (hG : LossLaw G) (u : ℝ) : 0 ≤ Q G u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · by_contra h
    push Not at h
    have := (Q_le_iff (G := G) hu).1 le_rfl
    rw [cdf_neg hG h] at this
    linarith [hu.1]
  · rw [Q_out hu]

theorem Q_mono : MonotoneOn (Q G) (Ioo 0 1) := fun u hu v hv huv => by
  rw [Q_le_iff hu]; exact huv.trans ((Q_le_iff hv).1 le_rfl)

theorem Q_meas : Measurable (Q G) := EqUniformLaw.measurable_quantile G

theorem Q_map (hG : LossLaw G) : (volume.restrict (Ioo (0 : ℝ) 1)).map (Q G) = G := by
  have := hG.prob; exact EqUniformLaw.quantile_map G

theorem Q_integrableOn (hG : LossLaw G) : IntegrableOn (Q G) (Ioo 0 1) := by
  have h : Integrable (fun x : ℝ => x) ((volume.restrict (Ioo (0 : ℝ) 1)).map (Q G)) := by
    rw [Q_map hG]; exact hG.integrable
  exact (integrable_map_measure h.aestronglyMeasurable Q_meas.aemeasurable).1 h

theorem Q_integrable (hG : LossLaw G) : Integrable (Q G) volume := by
  have : Q G = (Ioo (0 : ℝ) 1).indicator (Q G) := by
    funext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, Q_out hu]
  rw [this]; exact (integrable_indicator_iff measurableSet_Ioo).2 (Q_integrableOn hG)

theorem Q_ii (hG : LossLaw G) (a b : ℝ) : IntervalIntegrable (Q G) volume a b :=
  (Q_integrable hG).intervalIntegrable

theorem lintegral_Q (hG : LossLaw G) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in Ioo (0 : ℝ) 1, f (Q G u) = ∫⁻ x, f x ∂G := by
  conv_rhs => rw [← Q_map hG]
  rw [lintegral_map hf Q_meas]

theorem integral_Q_comp (hG : LossLaw G) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u in Ioo (0 : ℝ) 1, f (Q G u) = ∫ x, f x ∂G := by
  conv_rhs => rw [← Q_map hG]
  rw [integral_map Q_meas.aemeasurable hf.aestronglyMeasurable]

theorem setIntegral_Q (hG : LossLaw G) : ∫ u in Ioo (0 : ℝ) 1, Q G u = mean G :=
  integral_Q_comp hG measurable_id

theorem Q_mean (hG : LossLaw G) : ∫ u in (0 : ℝ)..1, Q G u = mean G := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, setIntegral_Q hG]

theorem alpha_pos (hG : LossLaw G) : 0 < cdf G (mean G) := by
  by_contra h
  push Not at h
  have h0 : cdf G (mean G) = 0 := le_antisymm h (cdf_nonneg _ _)
  have hpos : 0 < ∫ u in (0 : ℝ)..1, (Q G u - mean G) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((Q_ii hG 0 1).sub intervalIntegrable_const)
      (fun u hu => by
        have : ¬ Q G u ≤ mean G := by rw [Q_le_iff hu, h0]; exact not_le.2 hu.1
        linarith [not_le.1 this]) zero_lt_one
  rw [intervalIntegral.integral_sub (Q_ii hG 0 1) intervalIntegrable_const, Q_mean hG] at hpos
  simp at hpos

theorem alpha_lt_one (hG : LossLaw G) (hnd : ∀ c, G ≠ Measure.dirac c) : cdf G (mean G) < 1 := by
  have := hG.prob
  by_contra h
  have h1 : cdf G (mean G) = 1 := le_antisymm (cdf_le_one _ _) (not_lt.1 h)
  have hle : ∀ u ∈ Ioo (0 : ℝ) 1, Q G u ≤ mean G :=
    fun u hu => (Q_le_iff hu).2 (by rw [h1]; exact hu.2.le)
  have hint : Integrable (fun u => mean G - Q G u) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (integrable_const _).sub (Q_integrableOn hG)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun u => mean G - Q G u) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu => sub_nonneg.2 (hle u hu)
  have hz : ∫ u in Ioo (0 : ℝ) 1, (mean G - Q G u) = 0 := by
    rw [integral_sub (integrable_const _) (Q_integrableOn hG), setIntegral_Q hG]
    simp [Real.volume_Ioo]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hz
  have hmap : G = Measure.dirac (mean G) := by
    have e1 : (volume.restrict (Ioo (0 : ℝ) 1)).map (Q G) =
        (volume.restrict (Ioo (0 : ℝ) 1)).map (fun _ => mean G) :=
      Measure.map_congr (hae.mono fun u hu => by simp only [Pi.zero_apply] at hu; linarith)
    rw [Measure.map_const, Q_map hG] at e1
    exact e1.trans (by simp [Real.volume_Ioo])
  exact hnd _ hmap

/-- `∫_0^α Q < α μ` (the document's `μ_lo < μ`) -/
theorem Ilo_lt (hG : LossLaw G) (hnd : ∀ c, G ≠ Measure.dirac c) :
    ∫ u in (0 : ℝ)..cdf G (mean G), Q G u < cdf G (mean G) * mean G := by
  set α := cdf G (mean G)
  have hα1 := alpha_lt_one hG hnd
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (Q_ii hG 0 α) (Q_ii hG α 1)
  rw [Q_mean hG] at hsplit
  have hpos : 0 < ∫ u in α..1, (Q G u - mean G) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((Q_ii hG α 1).sub intervalIntegrable_const)
      (fun u hu => by
        have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨(alpha_pos hG).trans hu.1, hu.2⟩
        have : ¬ Q G u ≤ mean G := by rw [Q_le_iff hu']; exact not_le.2 hu.1
        linarith [not_le.1 this]) hα1
  rw [intervalIntegral.integral_sub (Q_ii hG α 1) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hpos
  nlinarith

/-- the band data of the engine -/
structure Bands (G : Measure ℝ) where
  α : ℝ
  g : ℝ
  A : ℝ
  hα : α = cdf G (mean G)
  hα0 : 0 < α
  hαg : α < g
  hg1 : g ≤ 1
  hA0 : 0 ≤ A
  hmuA : mean G ≤ A
  hlo : ∀ u ∈ Ioo (0 : ℝ) 1, u ≤ α → Q G u ≤ mean G
  hhi : ∀ u ∈ Ioo (0 : ℝ) 1, α < u → mean G < Q G u
  hhiA : ∀ u ∈ Ioo (0 : ℝ) 1, u ≤ g → Q G u ≤ A
  hlt : ∫ u in (0 : ℝ)..α, Q G u < α * mean G
  htail : ∫ u in g..1, Q G u ≤ (α * mean G - ∫ u in (0 : ℝ)..α, Q G u) / 2

theorem exists_bands (hG : LossLaw G) (hnd : ∀ c, G ≠ Measure.dirac c) : Nonempty (Bands G) := by
  have := hG.prob
  set α := cdf G (mean G) with hαdef
  have hα0 := alpha_pos hG
  have hα1 := alpha_lt_one hG hnd
  have hlt := Ilo_lt hG hnd
  set ε := (α * mean G - ∫ u in (0 : ℝ)..α, Q G u) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  -- continuity of the primitive at 1
  have hcont : Continuous fun y => ∫ x in (1 : ℝ)..y, Q G x :=
    intervalIntegral.continuous_primitive (Q_ii hG) 1
  obtain ⟨η, hη, hηε⟩ := Metric.continuousAt_iff.1 hcont.continuousAt ε hε
  have hlim := tendsto_cdf_atTop G
  have hmax : max α (1 - η) < 1 := max_lt hα1 (by linarith)
  obtain ⟨A, hA⟩ := (hlim.eventually (lt_mem_nhds hmax)).exists
  set g := cdf G A
  have hg1 : g ≤ 1 := cdf_le_one _ _
  have hαg : α < g := lt_of_le_of_lt (le_max_left _ _) hA
  have hgη : 1 - η < g := lt_of_le_of_lt (le_max_right _ _) hA
  have hA0 : 0 ≤ A := by
    by_contra h; push Not at h
    have : g = 0 := cdf_neg hG h
    linarith
  have hlo : ∀ u ∈ Ioo (0 : ℝ) 1, u ≤ α → Q G u ≤ mean G := fun u hu h => (Q_le_iff hu).2 h
  have hhi : ∀ u ∈ Ioo (0 : ℝ) 1, α < u → mean G < Q G u := fun u hu h => by
    by_contra h'; push Not at h'; exact absurd ((Q_le_iff hu).1 h') (not_le.2 h)
  have hhiA : ∀ u ∈ Ioo (0 : ℝ) 1, u ≤ g → Q G u ≤ A := fun u hu h => (Q_le_iff hu).2 h
  have hmuA : mean G ≤ A := by
    set u := (α + g) / 2
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
    linarith [hhi u hu (by simp only [u]; linarith), hhiA u hu (by simp only [u]; linarith)]
  have htail : ∫ u in g..1, Q G u ≤ ε := by
    have hd : dist g 1 < η := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have := hηε hd
    simp only [intervalIntegral.integral_same, dist_zero_right, Real.norm_eq_abs] at this
    rw [intervalIntegral.integral_symm]
    linarith [neg_abs_le (∫ x in (1 : ℝ)..g, Q G x)]
  exact ⟨⟨α, g, A, rfl, hα0, hαg, hg1, hA0, hmuA, hlo, hhi, hhiA, hlt, htail⟩⟩

section derived
variable (B : Bands G)

noncomputable def Bands.mlo : ℝ := (∫ u in (0 : ℝ)..B.α, Q G u) / B.α
noncomputable def Bands.mhi : ℝ := (∫ u in B.α..B.g, Q G u) / (B.g - B.α)
noncomputable def Bands.eT : ℝ := ∫ u in B.g..1, Q G u
noncomputable def Bands.δ : ℝ := B.mhi - B.mlo
noncomputable def Bands.Γ : ℝ := (B.g - B.α) * B.δ

variable {B}

theorem Bands.mem01 {u : ℝ} (h0 : 0 < u) (h1 : u < B.g) : u ∈ Ioo (0 : ℝ) 1 :=
  ⟨h0, lt_of_lt_of_le h1 B.hg1⟩

theorem Bands.mlo_nonneg (hG : LossLaw G) : 0 ≤ B.mlo :=
  div_nonneg (intervalIntegral.integral_nonneg B.hα0.le fun u _ => Q_nonneg hG u) B.hα0.le

theorem Bands.mlo_lt : B.mlo < mean G := by
  rw [Bands.mlo, div_lt_iff₀ B.hα0]; linarith [B.hlt]

theorem Bands.mhi_ge (hG : LossLaw G) : mean G ≤ B.mhi := by
  have hpos : 0 < B.g - B.α := by linarith [B.hαg]
  rw [Bands.mhi, le_div_iff₀ hpos]
  have := intervalIntegral.integral_mono_on_of_le_Ioo B.hαg.le intervalIntegrable_const
    (Q_ii hG B.α B.g) (fun u hu => (B.hhi u (B.mem01 (B.hα0.trans hu.1) hu.2) hu.1).le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

theorem Bands.mhi_le (hG : LossLaw G) : B.mhi ≤ B.A := by
  have hpos : 0 < B.g - B.α := by linarith [B.hαg]
  rw [Bands.mhi, div_le_iff₀ hpos]
  have := intervalIntegral.integral_mono_on_of_le_Ioo B.hαg.le (Q_ii hG B.α B.g)
    intervalIntegrable_const (fun u hu => B.hhiA u (B.mem01 (B.hα0.trans hu.1) hu.2) hu.2.le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

theorem Bands.δ_ge (hG : LossLaw G) : mean G - B.mlo ≤ B.δ := by
  unfold Bands.δ; linarith [B.mhi_ge hG]

theorem Bands.δ_pos (hG : LossLaw G) : 0 < B.δ := by
  linarith [B.δ_ge hG, B.mlo_lt]

theorem Bands.δ_le (hG : LossLaw G) : B.δ ≤ B.A := by
  unfold Bands.δ; linarith [B.mhi_le hG, B.mlo_nonneg hG]

theorem Bands.Γ_pos (hG : LossLaw G) : 0 < B.Γ :=
  mul_pos (by linarith [B.hαg]) (B.δ_pos hG)

theorem Bands.eT_nonneg (hG : LossLaw G) : 0 ≤ B.eT :=
  intervalIntegral.integral_nonneg B.hg1 fun u _ => Q_nonneg hG u

theorem Bands.eT_le (hG : LossLaw G) : B.eT ≤ B.α * B.δ / 2 := by
  have h1 := B.htail
  have h2 : B.α * mean G - ∫ u in (0 : ℝ)..B.α, Q G u = B.α * (mean G - B.mlo) := by
    unfold Bands.mlo; rw [mul_sub, mul_div_cancel₀ _ B.hα0.ne']
  have h3 := mul_le_mul_of_nonneg_left (B.δ_ge hG) B.hα0.le
  unfold Bands.eT; linarith

/-- the split of the mean over the three bands -/
theorem Bands.split (hG : LossLaw G) :
    mean G = B.α * B.mlo + (B.g - B.α) * B.mhi + B.eT := by
  have hpos : B.g - B.α ≠ 0 := by linarith [B.hαg]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (Q_ii hG 0 B.α) (Q_ii hG B.α B.g)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (Q_ii hG 0 B.g) (Q_ii hG B.g 1)
  rw [Q_mean hG] at h2
  unfold Bands.mlo Bands.mhi Bands.eT
  rw [mul_div_cancel₀ _ B.hα0.ne', mul_div_cancel₀ _ hpos]
  linarith

end derived

end MixEng

#print axioms MixEng.exists_bands
#print axioms MixEng.Bands.split
#print axioms MixEng.Bands.eT_le
