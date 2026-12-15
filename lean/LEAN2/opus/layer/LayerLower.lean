/-
eq:layer:main, file LayerLower (opus/layer): Theorem eq:layer:main (i), the lower bound
ρ_h(X1) + ρ_h(X2) ≥ ρ_{h□h}(X) for every X ≥ 0 and every allocation, on any probability space.

* `lower_bdd`    : bounded X (0 ≤ X ≤ M), real-valued `rho` (Bochner integral, which is the true
                   integral here). From HInt (LayerPeel) + rounding/limits (LayerRoundB, LayerLimit,
                   haiku, copied unchanged).
* `rhoE`         : ρ_w(Y) = ∫_0^∞ w(P(Y>t)) dt as an extended real (lintegral), the faithful reading of
                   the document's ρ for unbounded Y (value +∞ allowed).
* `rhoE_eq_ofReal` : for bounded Y, rhoE = ofReal rho (the two readings agree).
* `lower_unbdd`  : every X ≥ 0 (measurable, unbounded allowed), every allocation:
                   rhoE_g(X) ≤ rhoE_h(X1) + rhoE_h(X2)   (document: "for unbounded X do the same with
                   X ∧ N and let N → ∞").
* `lower_unbdd_real` : the same with the real-valued `rho`, when ρ_h(X1), ρ_h(X2) are finite
                   (integrable integrands); then ρ_g(X) is finite too.
-/
import LayerPeel
import LayerLimit

open MeasureTheory Set EqBase EqLayerRoundA EqLayerLimit
open scoped ENNReal

namespace LayerOpus

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {h : ℝ → ℝ}

lemma weight_nonneg (hw : IsWeight h) : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x := fun x hx => by
  have := hw.mono ⟨le_rfl, zero_le_one⟩ hx hx.1; rwa [hw.zero] at this

/-- **Theorem eq:layer:main (i), bounded `X`.** -/
theorem lower_bdd (hw : IsWeight h) (hS : IsSShaped h) {M : ℝ} (hM : 0 ≤ M) {X X1 X2 : Ω → ℝ}
    (hXM : ∀ ω, 0 ≤ X ω ∧ X ω ≤ M) (hal : IsAlloc X ![X1, X2]) :
    rho μ (boxn 2 h) X ≤ rho μ h X1 + rho μ h X2 := by
  obtain ⟨-, t0, ht0, hcv, hcc⟩ := hS
  have hnn := weight_nonneg hw
  exact limit_lower hw.mono hw.zero (box2_mono hw.mono hnn) (fun s hs => box2_nonneg hnn hs)
    (box2_zero hnn hw.zero) (HInt ht0 hcv hcc hw.mono hw.zero) hM hXM hal

/-! ## The extended-valued functional -/

/-- `ρ_w(Y) = ∫_0^∞ w(P(Y>t)) dt` in `[0,∞]` -/
noncomputable def rhoE (μ : Measure Ω) (w : ℝ → ℝ) (Y : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (w (surv μ Y t))

lemma wsurv_measurable {w : ℝ → ℝ} (hm : MonotoneOn w (Icc 0 1)) (Y : Ω → ℝ) :
    Measurable (fun t => w (surv μ Y t)) :=
  (wsurv_antitone' (μ := μ) hm Y).measurable

lemma integrableOn_wsurv {w : ℝ → ℝ} (hm : MonotoneOn w (Icc 0 1)) (hw0 : w 0 = 0) {B : ℝ}
    (hB : 0 ≤ B) {Y : Ω → ℝ} (hY : ∀ ω, Y ω ≤ B) :
    IntegrableOn (fun t => w (surv μ Y t)) (Ioi 0) := by
  have h1 : IntegrableOn (fun t => w (surv μ Y t)) (Ioc 0 B) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).1 (wsurv_antitone' hm Y).intervalIntegrable
  have h2 : IntegrableOn (fun t => w (surv μ Y t)) (Ioi B) := by
    refine (integrableOn_zero (μ := volume)).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [surv_eq_zero_of_ge hY (le_of_lt ht), hw0]
  refine (h1.union h2).mono_set (fun t ht => ?_)
  rcases le_or_gt t B with h | h
  · exact Or.inl ⟨ht, h⟩
  · exact Or.inr h

/-- for bounded `Y` the two readings of `ρ` agree -/
theorem rhoE_eq_ofReal {w : ℝ → ℝ} (hm : MonotoneOn w (Icc 0 1)) (hw0 : w 0 = 0) {B : ℝ}
    (hB : 0 ≤ B) {Y : Ω → ℝ} (hY : ∀ ω, Y ω ≤ B) :
    rhoE μ w Y = ENNReal.ofReal (rho μ w Y) := by
  have hnn : ∀ t, 0 ≤ w (surv μ Y t) := fun t => by
    have := hm ⟨le_rfl, zero_le_one⟩ (surv_mem (μ := μ) (Y := Y) t) (surv_mem t).1; rwa [hw0] at this
  unfold rhoE rho
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_wsurv hm hw0 hB hY)
    (Filter.Eventually.of_forall hnn)]

lemma rhoE_mono {w : ℝ → ℝ} (hm : MonotoneOn w (Icc 0 1)) {Y Y' : Ω → ℝ}
    (hle : ∀ ω, Y ω ≤ Y' ω) : rhoE μ w Y ≤ rhoE μ w Y' := by
  unfold rhoE
  refine lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_)
  exact hm (surv_mem t) (surv_mem t)
    (measureReal_mono (fun ω (hω : t < Y ω) => lt_of_lt_of_le hω (hle ω)))

/-- **Theorem eq:layer:main (i)**, every `X ≥ 0` (unbounded allowed), extended-valued `ρ`. -/
theorem lower_unbdd (hw : IsWeight h) (hS : IsSShaped h) {X X1 X2 : Ω → ℝ}
    (hal : IsAlloc X ![X1, X2]) :
    rhoE μ (boxn 2 h) X ≤ rhoE μ h X1 + rhoE μ h X2 := by
  have hnn := weight_nonneg hw
  have hgm := box2_mono hw.mono hnn
  have hg0 := box2_zero hnn hw.zero
  obtain ⟨hmeas, hpos, hsum⟩ := hal
  have hs : ∀ ω, X1 ω + X2 ω = X ω := fun ω => by
    have := hsum ω; simpa [Fin.sum_univ_two] using this
  have hX1 : Measurable X1 := hmeas 0
  have hX2 : Measurable X2 := hmeas 1
  have hn1 : ∀ ω, 0 ≤ X1 ω := hpos 0
  have hn2 : ∀ ω, 0 ≤ X2 ω := hpos 1
  have hX : Measurable X := by
    have : X = fun ω => X1 ω + X2 ω := funext fun ω => (hs ω).symm
    rw [this]; exact hX1.add hX2
  -- truncated problems
  have trunc : ∀ N : ℕ, rhoE μ (boxn 2 h) (fun ω => min (X ω) N) ≤ rhoE μ h X1 + rhoE μ h X2 := by
    intro N
    set XN : Ω → ℝ := fun ω => min (X ω) N
    set A1 : Ω → ℝ := fun ω => min (X1 ω) (XN ω)
    set A2 : Ω → ℝ := fun ω => XN ω - A1 ω
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have hXN : ∀ ω, 0 ≤ XN ω ∧ XN ω ≤ N := fun ω =>
      ⟨le_min (by linarith [hs ω, hn1 ω, hn2 ω]) hN, min_le_right _ _⟩
    have hA1 : ∀ ω, A1 ω ≤ X1 ω := fun ω => min_le_left _ _
    have hA2 : ∀ ω, A2 ω ≤ X2 ω := fun ω => by
      simp only [A2, A1, XN]
      rcases le_total (X1 ω) (min (X ω) N) with h1 | h1
      · rw [min_eq_left h1]; linarith [min_le_left (X ω) N, hs ω]
      · rw [min_eq_right h1]; linarith [hn2 ω]
    have hal' : IsAlloc XN ![A1, A2] := by
      refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
      · fin_cases i
        · exact hX1.min (hX.min measurable_const)
        · exact (hX.min measurable_const).sub (hX1.min (hX.min measurable_const))
      · fin_cases i
        · exact le_min (hn1 ω) (hXN ω).1
        · exact sub_nonneg.2 (min_le_right _ _)
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, A2]; ring
    have hb := lower_bdd (μ := μ) hw hS hN hXN hal'
    have hA1B : ∀ ω, A1 ω ≤ N := fun ω => (min_le_right _ _).trans (hXN ω).2
    have hA2B : ∀ ω, A2 ω ≤ N := fun ω => by
      simp only [A2]; linarith [(hXN ω).2, le_min (hn1 ω) (hXN ω).1]
    have hr1 : 0 ≤ rho μ h A1 := setIntegral_nonneg measurableSet_Ioi
      (fun t _ => hnn _ (surv_mem t))
    have hr2 : 0 ≤ rho μ h A2 := setIntegral_nonneg measurableSet_Ioi
      (fun t _ => hnn _ (surv_mem t))
    calc rhoE μ (boxn 2 h) XN = ENNReal.ofReal (rho μ (boxn 2 h) XN) :=
          rhoE_eq_ofReal hgm hg0 hN (fun ω => (hXN ω).2)
      _ ≤ ENNReal.ofReal (rho μ h A1 + rho μ h A2) := ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal (rho μ h A1) + ENNReal.ofReal (rho μ h A2) := ENNReal.ofReal_add hr1 hr2
      _ = rhoE μ h A1 + rhoE μ h A2 := by
          rw [rhoE_eq_ofReal hw.mono hw.zero hN hA1B, rhoE_eq_ofReal hw.mono hw.zero hN hA2B]
      _ ≤ rhoE μ h X1 + rhoE μ h X2 := add_le_add (rhoE_mono hw.mono hA1) (rhoE_mono hw.mono hA2)
  -- monotone convergence
  set F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (boxn 2 h (surv μ X t))
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (wsurv_measurable hgm X)
  have hsup : F = fun t => ⨆ N : ℕ, (Iio (N : ℝ)).indicator F t := by
    funext t
    refine le_antisymm ?_ (iSup_le fun N => indicator_le_self _ _ t)
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact le_iSup_of_le N (by rw [indicator_of_mem (show t ∈ Iio (N:ℝ) from hN)])
  have hmono : Monotone fun (N : ℕ) => (Iio (N : ℝ)).indicator F := by
    intro N N' hNN'
    exact indicator_le_indicator_of_subset (Iio_subset_Iio (by exact_mod_cast hNN'))
      (fun _ => by simp)
  unfold rhoE
  change ∫⁻ t in Ioi (0:ℝ), F t ≤ _
  rw [hsup, lintegral_iSup (fun N => hFm.indicator measurableSet_Iio) hmono]
  refine iSup_le fun N => le_trans (lintegral_mono fun t => ?_) (trunc N)
  by_cases ht : t < N
  · rw [indicator_of_mem (show t ∈ Iio (N:ℝ) from ht)]
    have : surv μ (fun ω => min (X ω) N) t = surv μ X t := by
      unfold surv; congr 1; ext ω
      simp only [mem_ofPred_eq, lt_min_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
    simp only [F, this, le_refl]
  · rw [indicator_of_notMem (show t ∉ Iio (N:ℝ) from ht)]
    simp

/-- **Theorem eq:layer:main (i)**, real-valued form: when `ρ_h(X1)`, `ρ_h(X2)` are finite (integrable
integrands), `ρ_g(X)` is finite and `ρ_g(X) ≤ ρ_h(X1) + ρ_h(X2)`. -/
theorem lower_unbdd_real (hw : IsWeight h) (hS : IsSShaped h) {X X1 X2 : Ω → ℝ}
    (hal : IsAlloc X ![X1, X2])
    (hi1 : IntegrableOn (fun t => h (surv μ X1 t)) (Ioi 0))
    (hi2 : IntegrableOn (fun t => h (surv μ X2 t)) (Ioi 0)) :
    IntegrableOn (fun t => boxn 2 h (surv μ X t)) (Ioi 0) ∧
      rho μ (boxn 2 h) X ≤ rho μ h X1 + rho μ h X2 := by
  have hnn := weight_nonneg hw
  have hgm := box2_mono hw.mono hnn
  have hgn : ∀ t, 0 ≤ boxn 2 h (surv μ X t) := fun t => box2_nonneg hnn (surv_mem t)
  have hhn : ∀ (Y : Ω → ℝ) t, 0 ≤ h (surv μ Y t) := fun Y t => hnn _ (surv_mem t)
  have e1 : rhoE μ h X1 = ENNReal.ofReal (rho μ h X1) := by
    unfold rhoE rho
    rw [ofReal_integral_eq_lintegral_ofReal hi1 (Filter.Eventually.of_forall (hhn X1))]
  have e2 : rhoE μ h X2 = ENNReal.ofReal (rho μ h X2) := by
    unfold rhoE rho
    rw [ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall (hhn X2))]
  have hl := lower_unbdd (μ := μ) hw hS hal
  rw [e1, e2] at hl
  have hfin : rhoE μ (boxn 2 h) X < ∞ :=
    lt_of_le_of_lt hl (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have hint : IntegrableOn (fun t => boxn 2 h (surv μ X t)) (Ioi 0) := by
    refine ⟨(wsurv_measurable hgm X).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hgn)]
    exact hfin
  refine ⟨hint, ?_⟩
  have eg : rhoE μ (boxn 2 h) X = ENNReal.ofReal (rho μ (boxn 2 h) X) := by
    unfold rhoE rho
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hgn)]
  have p1 : 0 ≤ rho μ h X1 := setIntegral_nonneg measurableSet_Ioi (fun t _ => hhn X1 t)
  have p2 : 0 ≤ rho μ h X2 := setIntegral_nonneg measurableSet_Ioi (fun t _ => hhn X2 t)
  rw [eg, ← ENNReal.ofReal_add p1 p2] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg p1 p2)).1 hl

end LayerOpus
