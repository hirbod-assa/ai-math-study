/-
dep:point:thm (opus/point2), module 8: the ε-range version as a hypothesis, and its transfer
to a Borel piece of `[0,1)`.

`EpsRange` is the statement of Lemma depP:point:thmA on the model `([0,1), Leb)`:
for every bounded measurable `f` with `∫ f = 0` and every `ε > 0` there are an invertible
measure-preserving `S` and a measurable `G` with `essinf f - ε ≤ G ≤ esssup f + ε` everywhere and
`f = G - G ∘ S` a.e.  It is NOT proved here (its proof in the document is the Cantor-product
scanning construction); it is the single hypothesis of the conditional results of module 9.

`eps_piece`: `EpsRange` implies the same statement on every Borel piece `A ⊆ [0,1)` of positive
measure (a piece of a standard atomless space is a standard atomless space: cumulative map and
a dilation).
-/
import PointSol
import CumMap
import Rotation
import Pairing
import Main
import Countable

open MeasureTheory Set Filter

namespace DepPoint

/-- Lemma depP:point:thmA (the ε-range version) on the model `([0,1), Leb)`, as a hypothesis. -/
def EpsRange : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → (∃ C : ℝ, ∀ᵐ x ∂μ₀, |f x| ≤ C) → ∫ x, f x ∂μ₀ = 0 →
    ∀ ε : ℝ, 0 < ε → Sol μ₀ f (essInf f μ₀ - ε) (essSup f μ₀ + ε)

/-- The ε-range version with arbitrary a.e. bounds `[l,u]` instead of the essential bounds. -/
theorem eps_model (H : EpsRange) {f : ℝ → ℝ} (hf : Measurable f) {l u : ℝ}
    (hfb : ∀ᵐ x ∂μ₀, f x ∈ Icc l u) (hint : ∫ x, f x ∂μ₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    Sol μ₀ f (l - ε) (u + ε) := by
  have hC : ∃ C : ℝ, ∀ᵐ x ∂μ₀, |f x| ≤ C :=
    ⟨max |l| |u|, hfb.mono fun x hx => abs_le_max_abs_abs hx.1 hx.2⟩
  have hbu : IsBoundedUnder (· ≤ ·) (ae μ₀) f :=
    ⟨u, Filter.eventually_map.2 (hfb.mono fun x hx => hx.2)⟩
  have hbl : IsBoundedUnder (· ≥ ·) (ae μ₀) f :=
    ⟨l, Filter.eventually_map.2 (hfb.mono fun x hx => hx.1)⟩
  have h1 : l ≤ essInf f μ₀ :=
    le_essInf_of_ae_le l (hfb.mono fun x hx => hx.1) hbu.isCoboundedUnder_ge
  have h2 : essSup f μ₀ ≤ u :=
    essSup_le_of_ae_le u (hfb.mono fun x hx => hx.2) hbl.isCoboundedUnder_le
  exact (H f hf hC hint ε hε).mono (by linarith) (by linarith)

/-- The dilation `s ↦ s / b` carries `Leb|[0,b)` to `b · Leb|[0,1)`. -/
theorem map_mul_restrict (b : ℝ) (hb : 0 < b) :
    Measure.map (fun s => b⁻¹ * s) (volume.restrict (Ico 0 b)) = ENNReal.ofReal b • μ₀ := by
  have hb' : 0 < b⁻¹ := inv_pos.2 hb
  have hpre : (fun s : ℝ => b⁻¹ * s) ⁻¹' Ico 0 1 = Ico 0 b := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : 0 ≤ b⁻¹ * s := h1
      have h2' : b⁻¹ * s < 1 := h2
      refine ⟨(mul_nonneg_iff_of_pos_left hb').1 h1', ?_⟩
      have h3 : b * (b⁻¹ * s) < b * 1 := mul_lt_mul_of_pos_left h2' hb
      rw [mul_inv_cancel_left₀ hb.ne', mul_one] at h3
      exact h3
    · rintro ⟨h1, h2⟩
      refine ⟨mul_nonneg hb'.le h1, ?_⟩
      show b⁻¹ * s < 1
      have h3 : b⁻¹ * s < b⁻¹ * b := mul_lt_mul_of_pos_left h2 hb'
      rw [inv_mul_cancel₀ hb.ne'] at h3
      exact h3
  unfold μ₀
  rw [← hpre, ← Measure.restrict_map (measurable_const_mul b⁻¹) measurableSet_Ico,
    Real.map_volume_mul_left hb'.ne', Measure.restrict_smul, inv_inv, abs_of_pos hb]

/-- `EpsRange` on a Borel piece `A ⊆ [0,1)` of positive measure, with bounds valid on `A`. -/
theorem eps_piece (H : EpsRange) {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Ico 0 1)
    (hpos : 0 < (volume A).toReal) {f : ℝ → ℝ} (hf : Measurable f) {l u : ℝ}
    (hfb : ∀ x ∈ A, f x ∈ Icc l u) (hint : ∫ x in A, f x = 0) {ε : ℝ} (hε : 0 < ε) :
    Sol (volume.restrict A) f (l - ε) (u + ε) := by
  set b := (volume A).toReal with hbdef
  set Ψ : ℝ → ℝ := fun x => b⁻¹ * cum A x with hΨdef
  set Φ : ℝ → ℝ := fun t => cinv A (b * t) with hΦdef
  set ν : Measure ℝ := ENNReal.ofReal b • μ₀ with hνdef
  have hΨm : Measurable Ψ := (cum_measurable hAm hA).const_mul b⁻¹
  have hΦm : Measurable Φ := (cinv_measurable hA).comp (measurable_const_mul b)
  have hΨ : MeasurePreserving Ψ (volume.restrict A) ν := by
    refine ⟨hΨm, ?_⟩
    rw [show Ψ = (fun s => b⁻¹ * s) ∘ cum A from rfl,
      ← Measure.map_map (measurable_const_mul b⁻¹) (cum_measurable hAm hA), map_cum hAm hA]
    exact map_mul_restrict b hpos
  have hΦΨ : ∀ᵐ x ∂volume.restrict A, Φ (Ψ x) = x := by
    filter_upwards [ae_cinv_cum hAm hA] with x hx
    show cinv A (b * (b⁻¹ * cum A x)) = x
    rw [mul_inv_cancel_left₀ hpos.ne', hx.2]
  have hΨΦ : ∀ᵐ t ∂ν, Ψ (Φ t) = t := ae_right_inverse hΨ hΦm hΦΨ
  have hΦP : MeasurePreserving Φ ν (volume.restrict A) :=
    measurePreserving_inverse hΨ hΦm hΦΨ
  have hc : ENNReal.ofReal b ≠ 0 := by
    intro h0
    rw [ENNReal.ofReal_eq_zero] at h0
    linarith
  have hae : ae ν = ae μ₀ := Measure.ae_ennreal_smul_measure_eq hc μ₀
  set ft : ℝ → ℝ := fun t => f (Φ t) with hftdef
  have hftm : Measurable ft := hf.comp hΦm
  have hftb : ∀ᵐ t ∂μ₀, ft t ∈ Icc l u := by
    have h1 : ∀ᵐ t ∂ν, ft t ∈ Icc l u :=
      hΦP.quasiMeasurePreserving.ae ((ae_restrict_iff' hAm).2 (Eventually.of_forall hfb))
    rw [← hae]
    exact h1
  have hftint : ∫ t, ft t ∂μ₀ = 0 := by
    have h1 : ∫ t, ft t ∂ν = ∫ x, ft (Ψ x) ∂volume.restrict A := by
      rw [← hΨ.map_eq]
      exact integral_map hΨm.aemeasurable hftm.aestronglyMeasurable
    have h2 : ∫ x, ft (Ψ x) ∂volume.restrict A = ∫ x in A, f x := by
      apply integral_congr_ae
      filter_upwards [hΦΨ] with x hx
      show f (Φ (Ψ x)) = f x
      rw [hx]
    have h3 : ∫ t, ft t ∂ν = b * ∫ t, ft t ∂μ₀ := by
      rw [hνdef, integral_smul_measure, ENNReal.toReal_ofReal hpos.le, smul_eq_mul]
    have h4 : b * ∫ t, ft t ∂μ₀ = 0 := by rw [← h3, h1, h2, hint]
    exact (mul_eq_zero.1 h4).resolve_left hpos.ne'
  have hsol : Sol ν ft (l - ε) (u + ε) :=
    (eps_model H hftm hftb hftint hε).smul (ENNReal.ofReal b)
  refine hsol.conj hΨ hΦm hΦΨ hΨΦ ?_
  filter_upwards [hΦΨ] with x hx
  show f x = f (Φ (Ψ x))
  rw [hx]

end DepPoint
