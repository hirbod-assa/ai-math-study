/-
# WassRoot — the worst-case law `G_ε` for a general benchmark quantile function (Lemma rmP:wass:rep)

(a) Content. For a benchmark with quantile function `F⁻¹ = Finv`, positive, continuous and strictly
increasing on (0,1), integrable, with `Finv(u) → ∞` as `u → 1` (`QHyp Finv`), and `ε > 0`:
* `Qr Finv ε u` is the unique root `q` of the document's defining equation
  `∫_u^1 (q − F⁻¹(v))_+ dv = ε` (`Qr_solves`, `Qr_unique`), `u ∈ (0,1)`;
* `Qr` is strictly increasing; every large `y` is a value of `Qr` (`Qr_surj`);
* `Glaw Finv ε` = the law whose quantile function is `Qr Finv ε`, and `Ḡ(Qr u) = 1-u` (`Gbar_Qr`);
* the identity of Lemma rmP:wass:rep, `y s − ε = M(u) − π(u,y)` at `y = Qr u`, `s = 1-u`, with
  `M(u) = ∫_u^1 F⁻¹` (`= s·ES_s`) and `0 ≤ π(u,y) = ∫_u^1 (F⁻¹ − y)_+ ≤ M(u)` (`identity`).

(b) Definitions as in the document; `I Finv u q = ∫_u^1 (q − Finv v)_+ dv` is the defining integral.

(c) Differences: levels `u ∈ (0,1)` (the level `0` is not used: the law is the image of the uniform law
on (0,1)). The hypotheses `QHyp` are those of a continuous benchmark with positive density, positive
values and finite mean; they hold for the lognormal law (WassLogn).
-/
import WassScale
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Real Filter
open scoped Topology

namespace WassRoot

structure QHyp (Finv : ℝ → ℝ) : Prop where
  pos : ∀ u ∈ Ioo (0:ℝ) 1, 0 < Finv u
  mono : StrictMonoOn Finv (Ioo 0 1)
  cont : ContinuousOn Finv (Ioo 0 1)
  integ : IntegrableOn Finv (Ioo 0 1)
  top : Tendsto Finv (𝓝[<] 1) atTop

/-- the defining integral -/
noncomputable def I (Finv : ℝ → ℝ) (u q : ℝ) : ℝ := ∫ v in u..1, max (q - Finv v) 0

variable {Finv : ℝ → ℝ}

lemma aesm (h : QHyp Finv) : AEStronglyMeasurable Finv (volume.restrict (Ioo 0 1)) :=
  h.cont.aestronglyMeasurable measurableSet_Ioo

lemma integrand_int (h : QHyp Finv) {u q : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    IntervalIntegrable (fun v => max (q - Finv v) 0) volume u 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu1]
  have hsub : Ioo u 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left hu
  refine (integrableOn_const (C := max q 0) (by simp [Real.volume_Ioo])).mono' ?_ ?_
  · exact (aestronglyMeasurable_const.sub ((aesm h).mono_measure
      (Measure.restrict_mono hsub le_rfl))).sup aestronglyMeasurable_const
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (fun v hv => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (by linarith [h.pos v (hsub hv)]) le_rfl

lemma ae_ne_one : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ (1:ℝ) := by rw [ae_iff]; simp

lemma I_zero (h : QHyp Finv) {u q : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ≤ Finv u) : I Finv u q = 0 := by
  unfold I
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
  · simp
  filter_upwards [ae_ne_one] with v hv1 hv
  rw [uIoc_of_le hu.2.le] at hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans hv.1, lt_of_le_of_ne hv.2 hv1⟩
  exact max_eq_right (by linarith [h.mono hu hv' hv.1])

lemma I_nonneg {u q : ℝ} (hu : u ≤ 1) : 0 ≤ I Finv u q :=
  intervalIntegral.integral_nonneg hu (fun v _ => le_max_right _ _)

lemma I_mono_q (h : QHyp Finv) {u q q' : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hqq : q ≤ q') :
    I Finv u q ≤ I Finv u q' :=
  intervalIntegral.integral_mono_on hu.2.le (integrand_int h hu.1.le hu.2.le) (integrand_int h hu.1.le hu.2.le)
    (fun v _ => max_le_max (by linarith) le_rfl)

lemma I_lip (h : QHyp Finv) {u q q' : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hqq : q ≤ q') :
    I Finv u q' - I Finv u q ≤ q' - q := by
  unfold I
  rw [← intervalIntegral.integral_sub (integrand_int h hu.1.le hu.2.le) (integrand_int h hu.1.le hu.2.le)]
  calc ∫ v in u..1, (max (q' - Finv v) 0 - max (q - Finv v) 0) ≤ ∫ v in u..1, (q' - q) :=
        intervalIntegral.integral_mono_on hu.2.le
          ((integrand_int h hu.1.le hu.2.le).sub (integrand_int h hu.1.le hu.2.le)) intervalIntegrable_const
          (fun v _ => by
            rcases le_total (q' - Finv v) 0 with h1 | h1 <;>
            rcases le_total (q - Finv v) 0 with h2 | h2 <;>
            simp [max_eq_right, max_eq_left, *] <;> linarith)
    _ = (1 - u) * (q' - q) := by simp only [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ q' - q := by nlinarith [hu.1]

lemma I_cont_q (h : QHyp Finv) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : Continuous (I Finv u) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro q q'
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total q q' with hqq | hqq
  · rw [abs_sub_comm (I Finv u q), abs_sub_comm q,
      abs_of_nonneg (sub_nonneg.mpr (I_mono_q h hu hqq)), abs_of_nonneg (sub_nonneg.mpr hqq)]
    exact I_lip h hu hqq
  · rw [abs_of_nonneg (sub_nonneg.mpr (I_mono_q h hu hqq)), abs_of_nonneg (sub_nonneg.mpr hqq)]
    exact I_lip h hu hqq

lemma I_lower (h : QHyp Finv) {u u' q : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hu' : u' ∈ Ioo u 1) :
    (q - Finv u') * (u' - u) ≤ I Finv u q := by
  have hu'1 : u' ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans hu'.1, hu'.2⟩
  unfold I
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := u) (b := u') (c := 1)
    ((integrand_int h hu.1.le hu.2.le).mono_set (by
      rw [uIcc_of_le hu.2.le, uIcc_of_le hu'.1.le]; exact Icc_subset_Icc_right hu'.2.le))
    (integrand_int h hu'1.1.le hu'1.2.le)]
  have h2 : 0 ≤ ∫ v in u'..1, max (q - Finv v) 0 :=
    intervalIntegral.integral_nonneg hu'.2.le (fun v _ => le_max_right _ _)
  have h1 : ∫ v in u..u', (q - Finv u') ≤ ∫ v in u..u', max (q - Finv v) 0 := by
    apply intervalIntegral.integral_mono_ae_restrict hu'.1.le intervalIntegrable_const
      ((integrand_int h hu.1.le hu.2.le).mono_set (by
        rw [uIcc_of_le hu.2.le, uIcc_of_le hu'.1.le]; exact Icc_subset_Icc_right hu'.2.le))
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [ae_ne_one] with v hv1 hv
    rcases hv.1.lt_or_eq with hvu | hvu
    · have hvI : v ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans hvu, lt_of_le_of_lt hv.2 hu'.2⟩
      exact (by linarith [h.mono.monotoneOn hvI hu'1 hv.2] : q - Finv u' ≤ q - Finv v).trans
        (le_max_left _ _)
    · rw [← hvu]
      exact (by linarith [h.mono.monotoneOn hu hu'1 hu'.1.le] : q - Finv u' ≤ q - Finv u).trans
        (le_max_left _ _)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

lemma I_strict_q (h : QHyp Finv) {u q q' : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hq' : Finv u < q')
    (hqq : q < q') : I Finv u q < I Finv u q' := by
  -- a point u' > u with Finv u' < q'
  have hev : ∀ᶠ v in 𝓝[>] u, Finv v < q' := by
    have hc : ContinuousWithinAt Finv (Ioi u) u :=
      (h.cont.continuousAt (Ioo_mem_nhds hu.1 hu.2)).continuousWithinAt
    exact hc.eventually (gt_mem_nhds hq')
  obtain ⟨u', hu'q, hu'⟩ := (hev.and (Ioo_mem_nhdsGT hu.2)).exists
  have hu'1 : u' ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans hu'.1, hu'.2⟩
  set c := min (q' - q) (q' - Finv u') with hc
  have hc0 : 0 < c := lt_min (by linarith) (by linarith)
  unfold I
  have hint := integrand_int h (q := q) hu.1.le hu.2.le
  have hint' := integrand_int h (q := q') hu.1.le hu.2.le
  rw [← sub_pos, ← intervalIntegral.integral_sub hint' hint]
  have hdiff_nn : ∀ v, 0 ≤ max (q' - Finv v) 0 - max (q - Finv v) 0 := fun v => by
    have := max_le_max (show q - Finv v ≤ q' - Finv v by linarith) (le_refl (0:ℝ))
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun v => max (q' - Finv v) 0 - max (q - Finv v) 0) (a := u) (b := u') (c := 1)
    ((hint'.sub hint).mono_set (by
      rw [uIcc_of_le hu.2.le, uIcc_of_le hu'.1.le]; exact Icc_subset_Icc_right hu'.2.le))
    ((hint'.sub hint).mono_set (by
      rw [uIcc_of_le hu.2.le, uIcc_of_le hu'.2.le]; exact Icc_subset_Icc_left hu'.1.le))
  rw [← hsplit]
  have h2 : 0 ≤ ∫ v in u'..1, (max (q' - Finv v) 0 - max (q - Finv v) 0) :=
    intervalIntegral.integral_nonneg hu'.2.le (fun v _ => hdiff_nn v)
  have h1 : ∫ v in u..u', c ≤ ∫ v in u..u', (max (q' - Finv v) 0 - max (q - Finv v) 0) := by
    apply intervalIntegral.integral_mono_ae_restrict hu'.1.le intervalIntegrable_const
      ((hint'.sub hint).mono_set (by
        rw [uIcc_of_le hu.2.le, uIcc_of_le hu'.1.le]; exact Icc_subset_Icc_right hu'.2.le))
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (fun v hv => ?_))
    have hFv : Finv v ≤ Finv u' := by
      rcases hv.1.lt_or_eq with hvu | hvu
      · exact h.mono.monotoneOn ⟨hu.1.trans hvu, lt_of_le_of_lt hv.2 hu'.2⟩ hu'1 hv.2
      · rw [← hvu]; exact h.mono.monotoneOn hu hu'1 hu'.1.le
    simp only
    rcases le_total (q - Finv v) 0 with h3 | h3
    · rw [max_eq_right h3, max_eq_left (by linarith)]
      have := min_le_right (q' - q) (q' - Finv u'); linarith
    · rw [max_eq_left h3, max_eq_left (by linarith)]
      have := min_le_left (q' - q) (q' - Finv u'); linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  have : 0 < (u' - u) * c := mul_pos (by linarith [hu'.1]) hc0
  linarith

lemma exists_root (h : QHyp Finv) {ε u : ℝ} (hε : 0 < ε) (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ q, Finv u < q ∧ I Finv u q = ε := by
  set u' := (u + 1) / 2 with hu'
  have hu'I : u' ∈ Ioo u 1 := ⟨by rw [hu']; linarith [hu.2], by rw [hu']; linarith [hu.2]⟩
  have hu'1 : u' ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans hu'I.1, hu'I.2⟩
  have hFF : Finv u ≤ Finv u' := h.mono.monotoneOn hu hu'1 hu'I.1.le
  set M := Finv u' + ε / (u' - u) with hM
  have hd : 0 < u' - u := by linarith [hu'I.1]
  have hMge : Finv u ≤ M := by have : 0 < ε / (u' - u) := by positivity
                               linarith
  have hIM : ε ≤ I Finv u M := by
    have := I_lower h (q := M) hu hu'I
    have e : (M - Finv u') * (u' - u) = ε := by rw [hM]; field_simp; ring
    linarith
  obtain ⟨q, hq, hqe⟩ := intermediate_value_Icc hMge (I_cont_q h hu).continuousOn
    ⟨by rw [I_zero h hu le_rfl]; exact hε.le, hIM⟩
  refine ⟨q, ?_, hqe⟩
  rcases hq.1.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, I_zero h hu le_rfl] at hqe; linarith

open Classical in
/-- the root of the defining equation (quantile of `G_ε` at level `u`) -/
noncomputable def Qr (Finv : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  if hh : QHyp Finv ∧ 0 < ε ∧ u ∈ Ioo (0:ℝ) 1 then
    Classical.choose (exists_root hh.1 hh.2.1 hh.2.2) else 0

variable {ε : ℝ}

lemma Qr_spec (h : QHyp Finv) (hε : 0 < ε) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Finv u < Qr Finv ε u ∧ I Finv u (Qr Finv ε u) = ε := by
  unfold Qr; rw [dif_pos ⟨h, hε, hu⟩]
  exact Classical.choose_spec (exists_root h hε hu)

theorem Qr_solves (h : QHyp Finv) (hε : 0 < ε) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∫ v in u..1, max (Qr Finv ε u - Finv v) 0 = ε := (Qr_spec h hε hu).2

theorem Qr_unique (h : QHyp Finv) (hε : 0 < ε) {u q : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hq : ∫ v in u..1, max (q - Finv v) 0 = ε) : q = Qr Finv ε u := by
  obtain ⟨h1, h2⟩ := Qr_spec h hε hu
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := I_strict_q h hu h1 hlt; unfold I at this h2; linarith
  · rcases le_or_gt q (Finv u) with hq' | hq'
    · have := I_zero h hu hq'; unfold I at this; linarith
    · have := I_strict_q h hu hq' hlt; unfold I at this h2; linarith

lemma I_anti_u (h : QHyp Finv) {u u' q : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hu' : u' ∈ Ioo (0:ℝ) 1)
    (huu : u ≤ u') : I Finv u' q ≤ I Finv u q := by
  unfold I
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := u) (b := u') (c := 1)
    ((integrand_int h hu.1.le hu.2.le).mono_set (by
      rw [uIcc_of_le hu.2.le, uIcc_of_le huu]; exact Icc_subset_Icc_right hu'.2.le))
    (integrand_int h hu'.1.le hu'.2.le)]
  have : 0 ≤ ∫ v in u..u', max (q - Finv v) 0 :=
    intervalIntegral.integral_nonneg huu (fun v _ => le_max_right _ _)
  linarith

lemma I_strict_u (h : QHyp Finv) {u u' q : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hu' : u' ∈ Ioo (0:ℝ) 1)
    (huu : u < u') (hq : Finv u' < q) : I Finv u' q < I Finv u q := by
  unfold I
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := u) (b := u') (c := 1)
    ((integrand_int h hu.1.le hu.2.le).mono_set (by
      rw [uIcc_of_le hu.2.le, uIcc_of_le huu.le]; exact Icc_subset_Icc_right hu'.2.le))
    (integrand_int h hu'.1.le hu'.2.le)]
  have : 0 < ∫ v in u..u', max (q - Finv v) 0 := by
    have h1 : ∫ v in u..u', (q - Finv u') ≤ ∫ v in u..u', max (q - Finv v) 0 := by
      apply intervalIntegral.integral_mono_on huu.le intervalIntegrable_const
        ((integrand_int h hu.1.le hu.2.le).mono_set (by
          rw [uIcc_of_le hu.2.le, uIcc_of_le huu.le]; exact Icc_subset_Icc_right hu'.2.le))
      intro v hv
      have : Finv v ≤ Finv u' := by
        rcases hv.1.lt_or_eq with hvu | hvu
        · exact h.mono.monotoneOn ⟨hu.1.trans hvu, lt_of_le_of_lt hv.2 hu'.2⟩ hu' hv.2
        · rw [← hvu]; exact h.mono.monotoneOn hu hu' huu.le
      exact (by linarith : q - Finv u' ≤ q - Finv v).trans (le_max_left _ _)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    have : 0 < (u' - u) * (q - Finv u') := mul_pos (by linarith) (by linarith)
    linarith
  linarith

lemma I_cont_u (h : QHyp Finv) {q : ℝ} : ContinuousOn (fun u => I Finv u q) (Ioo 0 1) := by
  intro u hu
  -- |I u q - I u' q| ≤ |u - u'| max q 0
  have hb : ∀ u' ∈ Ioo (0:ℝ) 1, |I Finv u' q - I Finv u q| ≤ |u' - u| * max q 0 := by
    intro u' hu'
    unfold I
    have hint : IntervalIntegrable (fun v => max (q - Finv v) 0) volume u' u := by
      rcases le_total u' u with hle | hle
      · exact (integrand_int h hu'.1.le hu'.2.le).mono_set (by
          rw [uIcc_of_le hle, uIcc_of_le hu'.2.le]; exact Icc_subset_Icc_right hu.2.le)
      · exact ((integrand_int h hu.1.le hu.2.le).mono_set (by
          rw [uIcc_of_le hle, uIcc_of_le hu.2.le]; exact Icc_subset_Icc_right hu'.2.le)).symm
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint
      (integrand_int h (q := q) hu.1.le hu.2.le)
    rw [← hsplit, add_sub_cancel_right]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u') (b := u) (C := max q 0)
      (f := fun v => max (q - Finv v) 0) (fun v hv => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        have hv' : v ∈ Ioo (0:ℝ) 1 := by
          rcases le_total u' u with hle | hle
          · rw [uIoc_of_le hle] at hv; exact ⟨hu'.1.trans hv.1, lt_of_le_of_lt hv.2 hu.2⟩
          · rw [uIoc_of_ge hle] at hv; exact ⟨hu.1.trans hv.1, lt_of_le_of_lt hv.2 hu'.2⟩
        exact max_le_max (by linarith [h.pos v hv']) le_rfl)
    rw [Real.norm_eq_abs] at this
    rw [abs_sub_comm u' u]; linarith
  rw [Metric.continuousWithinAt_iff]
  intro e he
  refine ⟨e / (max q 0 + 1), by positivity, fun u' hu' hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  calc |I Finv u' q - I Finv u q| ≤ |u' - u| * max q 0 := hb u' hu'
    _ ≤ e / (max q 0 + 1) * max q 0 := mul_le_mul_of_nonneg_right hd.le (le_max_right _ _)
    _ < e := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [le_max_right q 0]

lemma Qr_strictMono (h : QHyp Finv) (hε : 0 < ε) : StrictMonoOn (Qr Finv ε) (Ioo 0 1) := by
  intro u hu u' hu' huu
  by_contra hc; push Not at hc
  obtain ⟨h1, h2⟩ := Qr_spec h hε hu
  obtain ⟨h1', h2'⟩ := Qr_spec h hε hu'
  have a := I_strict_u h hu hu' huu h1'
  have b := I_mono_q h hu hc
  linarith

lemma Qr_surj (h : QHyp Finv) (hε : 0 < ε) {y : ℝ} (hy : Qr Finv ε (1/2) ≤ y) :
    ∃ u ∈ Ioo (1/2:ℝ) 1 ∪ {1/2}, Qr Finv ε u = y := by
  have hhalf : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  obtain ⟨h1, h2⟩ := Qr_spec h hε hhalf
  -- a level u_y with Finv u_y > y
  have hev : ∀ᶠ v in 𝓝[<] (1:ℝ), y < Finv v := h.top.eventually (eventually_gt_atTop y)
  obtain ⟨uy, huy, huyI⟩ := (hev.and (Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num))).exists
  have huy1 : uy ∈ Ioo (0:ℝ) 1 := ⟨by linarith [huyI.1], huyI.2⟩
  have hcont : ContinuousOn (fun u => I Finv u y) (Icc (1/2) uy) :=
    (I_cont_u h).mono (Icc_subset_Ioo (by norm_num) huyI.2)
  have hlo : I Finv uy y = 0 := I_zero h huy1 huy.le
  have hhi : ε ≤ I Finv (1/2) y := by rw [← h2]; exact I_mono_q h hhalf hy
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc' huyI.1.le hcont ⟨by rw [hlo]; exact hε.le, hhi⟩
  have huI : u ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 huyI.2⟩
  refine ⟨u, ?_, (Qr_unique h hε huI hue).symm⟩
  rcases hu.1.lt_or_eq with h' | h'
  · exact Or.inl ⟨h', huI.2⟩
  · exact Or.inr h'.symm

noncomputable abbrev unif : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

/-- `G_ε`: the law whose quantile function is `Qr Finv ε` -/
noncomputable def Glaw (Finv : ℝ → ℝ) (ε : ℝ) : Measure ℝ := unif.map (Qr Finv ε)

instance (Finv : ℝ → ℝ) (ε : ℝ) : IsProbabilityMeasure (Glaw Finv ε) := by
  unfold Glaw; infer_instance

lemma Qr_aemeas (h : QHyp Finv) (hε : 0 < ε) : AEMeasurable (Qr Finv ε) unif :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (Qr_strictMono h hε).monotoneOn

lemma Glaw_apply (h : QHyp Finv) (hε : 0 < ε) {S : Set ℝ} (hS : MeasurableSet S) :
    Glaw Finv ε S = volume (Qr Finv ε ⁻¹' S ∩ Ioo 0 1) := by
  rw [Glaw, Measure.map_apply_of_aemeasurable (Qr_aemeas h hε) hS,
    Measure.restrict_apply' measurableSet_Ioo]

lemma Glaw_nonneg (h : QHyp Finv) (hε : 0 < ε) : Glaw Finv ε (Iio 0) = 0 := by
  rw [Glaw_apply h hε measurableSet_Iio]
  have : Qr Finv ε ⁻¹' Iio 0 ∩ Ioo 0 1 = ∅ := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false,
      not_and]
    intro hq hu
    have := (Qr_spec h hε hu).1; have := h.pos u hu; linarith
  rw [this, measure_empty]

theorem Gbar_Qr (h : QHyp Finv) (hε : 0 < ε) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    WassUL.Gbar (Glaw Finv ε) (Qr Finv ε u) = 1 - u := by
  rw [WassUL.Gbar, measureReal_def, Glaw_apply h hε measurableSet_Ioi]
  have hset : Qr Finv ε ⁻¹' Ioi (Qr Finv ε u) ∩ Ioo 0 1 = Ioo u 1 := by
    ext v; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨hq, hv0, hv1⟩
      refine ⟨?_, hv1⟩
      by_contra hc; push Not at hc
      have := (Qr_strictMono h hε).monotoneOn ⟨hv0, hv1⟩ hu hc; linarith
    · rintro ⟨huv, hv1⟩
      exact ⟨Qr_strictMono h hε hu ⟨hu.1.trans huv, hv1⟩ huv, hu.1.trans huv, hv1⟩
  rw [hset, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hu.2])]

/-- `M(u) = ∫_u^1 F⁻¹` -/
noncomputable def Mtail (Finv : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in u..1, Finv v

lemma Finv_int (h : QHyp Finv) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable Finv volume u 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le]
  exact h.integ.mono_set (Ioo_subset_Ioo_left hu.1.le)

/-- the identity of Lemma rmP:wass:rep: `y s − ε = M − π`, `0 ≤ π ≤ M`, at `y = Qr u`. -/
theorem identity (h : QHyp Finv) (hε : 0 < ε) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ pp : ℝ, 0 ≤ pp ∧ pp ≤ Mtail Finv u ∧
      Qr Finv ε u * (1 - u) - ε = Mtail Finv u - pp := by
  set y := Qr Finv ε u
  have hint := Finv_int h hu
  have hint2 : IntervalIntegrable (fun v => max (Finv v - y) 0) volume u 1 := by
    have e : (fun v => max (Finv v - y) 0) = fun v => max (y - Finv v) 0 - (y - Finv v) := by
      funext v; rcases le_total (y - Finv v) 0 with h1 | h1
      · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    rw [e]; exact (integrand_int h hu.1.le hu.2.le).sub (intervalIntegrable_const.sub hint)
  refine ⟨∫ v in u..1, max (Finv v - y) 0, ?_, ?_, ?_⟩
  · exact intervalIntegral.integral_nonneg hu.2.le (fun v _ => le_max_right _ _)
  · unfold Mtail
    apply intervalIntegral.integral_mono_ae_restrict hu.2.le hint2 hint
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [ae_ne_one] with v hv1 hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := by
      rcases hv.1.lt_or_eq with h' | h'
      · exact ⟨hu.1.trans h', lt_of_le_of_ne hv.2 hv1⟩
      · rw [← h']; exact hu
    have hy0 : 0 < y := (h.pos u hu).trans (Qr_spec h hε hu).1
    exact max_le (by linarith) (h.pos v hv').le
  · have hI : I Finv u y = ε := (Qr_spec h hε hu).2
    unfold I at hI
    have e : ∀ v, max (y - Finv v) 0 = (y - Finv v) + max (Finv v - y) 0 := by
      intro v; rcases le_total (y - Finv v) 0 with h1 | h1
      · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    simp_rw [e] at hI
    have e1 : ∫ v in u..1, ((y - Finv v) + max (Finv v - y) 0) =
        (∫ v in u..1, (y - Finv v)) + ∫ v in u..1, max (Finv v - y) 0 :=
      intervalIntegral.integral_add (intervalIntegrable_const.sub hint) hint2
    have e2 : ∫ v in u..1, (y - Finv v) = (1 - u) * y - ∫ v in u..1, Finv v := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint]; simp
    unfold Mtail
    linarith

end WassRoot

#print axioms WassRoot.Qr_solves
#print axioms WassRoot.Qr_unique
#print axioms WassRoot.Gbar_Qr
#print axioms WassRoot.identity
#print axioms WassRoot.Qr_surj
