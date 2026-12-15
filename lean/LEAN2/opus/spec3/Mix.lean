/-
# rm:spec:thm -- mixtures of laws in M_s.

A law in M_s is represented by its quantile function `F.Q` (file Core).  The
expectation of a measurable `f : ℝ → [0,∞]` under the law of `F` is
`lawExp F f = ∫⁻_{(0,1]} f (F.Q u) du`.  `IsMix H F G a` says that the law of
`H` is the mixture `a • law F + (1-a) • law G` (equality of all expectations of
measurable `[0,∞]`-valued functions).

* `exists_inverse`: inverse of a continuous strictly increasing function on an interval.
* `exists_mix`: two laws of `M_s` with common support `[0,B]` have, for every
  weight `a ∈ (0,1)`, a mixture that again lies in `M_s` (this is item (a) of
  the proof of rm:spec:thm).
* `hinge_mix`, `Emean_mix`: hinge objective and mean are affine under mixing.
* `ES_mix_ge`, `ES_mix_gt`: Lemma rmP:spec:conc at the level of a single ES.
-/

import Mathlib
import Core

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace RMC

/-! ### Inverse of a continuous strictly increasing function on an interval -/

lemma exists_inverse {a b c d : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    (hfa : f a = c) (hfb : f b = d) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ y, g y ∈ Icc a b) ∧ (∀ y, y ≤ c → g y = a) ∧
      (∀ y, d ≤ y → g y = b) ∧ (∀ x ∈ Icc a b, g (f x) = x) ∧
      (∀ y ∈ Icc c d, f (g y) = y) ∧ StrictMonoOn g (Icc c d) := by
  have ha : a ∈ Icc a b := ⟨le_refl a, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_refl b⟩
  have hcd : c ≤ d := by
    rw [← hfa, ← hfb]; exact hm.monotoneOn ha hb hab.le
  have hfmem : ∀ x ∈ Icc a b, f x ∈ Icc c d := by
    intro x hx
    exact ⟨by rw [← hfa]; exact hm.monotoneOn ha hx hx.1,
      by rw [← hfb]; exact hm.monotoneOn hx hb hx.2⟩
  let s : Icc a b → Icc c d := fun x => ⟨f x.1, hfmem x.1 x.2⟩
  have hs : StrictMono s := fun x y hxy => hm x.2 y.2 hxy
  have hsurj : Function.Surjective s := by
    intro y
    have hy : y.1 ∈ Icc (f a) (f b) := by rw [hfa, hfb]; exact y.2
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hab.le hc hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : Icc a b ≃o Icc c d := StrictMono.orderIsoOfSurjective s hs hsurj
  have he : ∀ x : Icc a b, ((e x : Icc c d) : ℝ) = f x.1 := fun x => rfl
  refine ⟨fun y => ((e.symm (Set.projIcc c d hcd y) : Icc a b) : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp ((OrderIso.continuous e.symm).comp continuous_projIcc)
  · intro y; exact (e.symm (Set.projIcc c d hcd y)).2
  · intro y hy
    show ((e.symm (Set.projIcc c d hcd y) : Icc a b) : ℝ) = a
    rw [Set.projIcc_of_le_left hcd hy]
    have h1 : e.symm ⟨c, left_mem_Icc.2 hcd⟩ = ⟨a, ha⟩ :=
      (OrderIso.symm_apply_eq e).2 (Subtype.ext (by
        show c = ((e ⟨a, ha⟩ : Icc c d) : ℝ)
        rw [he]; exact hfa.symm))
    rw [h1]
  · intro y hy
    show ((e.symm (Set.projIcc c d hcd y) : Icc a b) : ℝ) = b
    rw [Set.projIcc_of_right_le hcd hy]
    have h1 : e.symm ⟨d, right_mem_Icc.2 hcd⟩ = ⟨b, hb⟩ :=
      (OrderIso.symm_apply_eq e).2 (Subtype.ext (by
        show d = ((e ⟨b, hb⟩ : Icc c d) : ℝ)
        rw [he]; exact hfb.symm))
    rw [h1]
  · intro x hx
    show ((e.symm (Set.projIcc c d hcd (f x)) : Icc a b) : ℝ) = x
    rw [Set.projIcc_of_mem hcd (hfmem x hx)]
    have h1 : e.symm ⟨f x, hfmem x hx⟩ = ⟨x, hx⟩ :=
      (OrderIso.symm_apply_eq e).2 (Subtype.ext (he ⟨x, hx⟩).symm)
    rw [h1]
  · intro y hy
    show f ((e.symm (Set.projIcc c d hcd y) : Icc a b) : ℝ) = y
    rw [Set.projIcc_of_mem hcd hy]
    have h1 := he (e.symm ⟨y, hy⟩)
    rw [OrderIso.apply_symm_apply] at h1
    exact h1.symm
  · intro y1 h1 y2 h2 h12
    show ((e.symm (Set.projIcc c d hcd y1) : Icc a b) : ℝ) <
      ((e.symm (Set.projIcc c d hcd y2) : Icc a b) : ℝ)
    rw [Set.projIcc_of_mem hcd h1, Set.projIcc_of_mem hcd h2]
    exact e.symm.strictMono (show (⟨y1, h1⟩ : Icc c d) < ⟨y2, h2⟩ from h12)

/-- `f u ≤ x ↔ u ≤ g x` for the inverse `g` of `f`. -/
lemma inv_iff {a b c d : ℝ} (hab : a < b) {f g : ℝ → ℝ} (hm : StrictMonoOn f (Icc a b))
    (hfa : f a = c) (hfb : f b = d) (hg : ∀ y, g y ∈ Icc a b) (hgl : ∀ y, y ≤ c → g y = a)
    (hgr : ∀ y, d ≤ y → g y = b) (hfg : ∀ y ∈ Icc c d, f (g y) = y) :
    ∀ u ∈ Ioc a b, ∀ x, f u ≤ x ↔ u ≤ g x := by
  intro u hu x
  have hu' : u ∈ Icc a b := ⟨hu.1.le, hu.2⟩
  have ha : a ∈ Icc a b := ⟨le_refl a, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_refl b⟩
  by_cases hx1 : x < c
  · have h1 : c < f u := by rw [← hfa]; exact hm ha hu' hu.1
    rw [hgl x hx1.le]
    constructor
    · intro h; linarith
    · intro h; linarith [hu.1]
  · by_cases hx2 : d < x
    · have h1 : f u ≤ d := by rw [← hfb]; exact hm.monotoneOn hu' hb hu.2
      rw [hgr x hx2.le]
      exact ⟨fun _ => hu.2, fun _ => by linarith⟩
    · have hxm : x ∈ Icc c d := ⟨not_lt.1 hx1, not_lt.1 hx2⟩
      have h3 := hfg x hxm
      rw [← hm.le_iff_le hu' (hg x), h3]

/-- `g y ≤ x ↔ y ≤ f x` for the inverse `g` of `f`, `f` constant outside `[a,b]`. -/
lemma inv_iff' {a b c d : ℝ} (hab : a < b) {f g : ℝ → ℝ} (hm : StrictMonoOn f (Icc a b))
    (hfl : ∀ x, x ≤ a → f x = c) (hfr : ∀ x, b ≤ x → f x = d)
    (hg : ∀ y, g y ∈ Icc a b) (hgl : ∀ y, y ≤ c → g y = a)
    (hfg : ∀ y ∈ Icc c d, f (g y) = y) (hgm : StrictMonoOn g (Icc c d))
    (hcd : c ≤ d) :
    ∀ y ∈ Ioc c d, ∀ x, g y ≤ x ↔ y ≤ f x := by
  intro y hy x
  have hy' : y ∈ Icc c d := ⟨hy.1.le, hy.2⟩
  have hc : c ∈ Icc c d := ⟨le_refl c, hcd⟩
  by_cases hx1 : x < a
  · have h1 : a < g y := by
      rw [← hgl c (le_refl c)]; exact hgm hc hy' hy.1
    rw [hfl x hx1.le]
    constructor
    · intro h; linarith
    · intro h; linarith [hy.1]
  · by_cases hx2 : b < x
    · have h1 : g y ≤ b := (hg y).2
      rw [hfr x hx2.le]
      exact ⟨fun _ => hy.2, fun _ => by linarith⟩
    · have hxm : x ∈ Icc a b := ⟨not_lt.1 hx1, not_lt.1 hx2⟩
      rw [← hm.le_iff_le (hg y) hxm, hfg y hy']

/-! ### Laws and mixtures -/

/-- Expectation of `f : ℝ → [0,∞]` under the law of `F` (the law of `F.Q U`, `U` uniform). -/
noncomputable def lawExp (F : Ms) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ u in Ioc (0:ℝ) 1, f (F.Q u)

/-- `H` is the mixture `a • F + (1-a) • G` of laws. -/
def IsMix (H F G : Ms) (a : ℝ) : Prop :=
  ∀ f : ℝ → ℝ≥0∞, Measurable f →
    lawExp H f = ENNReal.ofReal a * lawExp F f + ENNReal.ofReal (1 - a) * lawExp G f

noncomputable def lawMeas (F : Ms) : Measure ℝ := (volume.restrict (Ioc (0:ℝ) 1)).map F.Q

lemma Ms.aemeas (F : Ms) : AEMeasurable F.Q (volume.restrict (Ioc (0:ℝ) 1)) :=
  (F.contOn.aemeasurable measurableSet_Icc).mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

lemma lawExp_eq (F : Ms) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    lawExp F f = ∫⁻ y, f y ∂(lawMeas F) := by
  unfold lawExp lawMeas
  rw [lintegral_map' hf.aemeasurable F.aemeas]

lemma lawMeas_Iic (F : Ms) (C : ℝ → ℝ) (hC : ∀ u ∈ Ioc (0:ℝ) 1, ∀ x, F.Q u ≤ x ↔ u ≤ C x)
    (hCmem : ∀ x, C x ∈ Icc (0:ℝ) 1) (x : ℝ) :
    lawMeas F (Iic x) = ENNReal.ofReal (C x) := by
  unfold lawMeas
  rw [Measure.map_apply_of_aemeasurable F.aemeas measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioc]
  have : F.Q ⁻¹' Iic x ∩ Ioc (0:ℝ) 1 = Ioc 0 (C x) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, (hC u ⟨h2, h3⟩ x).1 h1⟩
    · rintro ⟨h2, h3⟩
      have hu : u ∈ Ioc (0:ℝ) 1 := ⟨h2, h3.trans (hCmem x).2⟩
      exact ⟨(hC u hu x).2 h3, h2, hu.2⟩
  rw [this, Real.volume_Ioc, sub_zero]

lemma isMix_of_cdf (F G H : Ms) (CF CG CH : ℝ → ℝ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hF : ∀ u ∈ Ioc (0:ℝ) 1, ∀ x, F.Q u ≤ x ↔ u ≤ CF x) (hFm : ∀ x, CF x ∈ Icc (0:ℝ) 1)
    (hG : ∀ u ∈ Ioc (0:ℝ) 1, ∀ x, G.Q u ≤ x ↔ u ≤ CG x) (hGm : ∀ x, CG x ∈ Icc (0:ℝ) 1)
    (hH : ∀ u ∈ Ioc (0:ℝ) 1, ∀ x, H.Q u ≤ x ↔ u ≤ CH x) (hHm : ∀ x, CH x ∈ Icc (0:ℝ) 1)
    (hCH : ∀ x, CH x = a * CF x + (1 - a) * CG x) : IsMix H F G a := by
  have hmeas : lawMeas H =
      ENNReal.ofReal a • lawMeas F + ENNReal.ofReal (1 - a) • lawMeas G := by
    haveI : IsFiniteMeasure (lawMeas H) := by unfold lawMeas; infer_instance
    refine Measure.ext_of_Iic _ _ (fun x => ?_)
    rw [lawMeas_Iic H CH hH hHm x, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      lawMeas_Iic F CF hF hFm x, lawMeas_Iic G CG hG hGm x, hCH x, smul_eq_mul, smul_eq_mul,
      ENNReal.ofReal_add (mul_nonneg ha0 (hFm x).1) (mul_nonneg (by linarith) (hGm x).1),
      ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul (by linarith)]
  intro f hf
  rw [lawExp_eq H hf, lawExp_eq F hf, lawExp_eq G hf, hmeas, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]

/-- Item (a) of the proof of rm:spec:thm: two laws of `M_s` with the common support `[0,B]`
have, for every weight in `(0,1)`, a mixture in `M_s`. -/
theorem exists_mix (F G : Ms) {B : ℝ} (hB : 0 < B) (hF0 : F.Q 0 = 0) (hF1 : F.Q 1 = B)
    (hG0 : G.Q 0 = 0) (hG1 : G.Q 1 = B) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ H : Ms, IsMix H F G a := by
  obtain ⟨CF, hCFc, hCFm, hCFl, hCFr, hCFinv, hFCF, hCFmono⟩ :=
    exists_inverse (a := 0) (b := 1) (c := 0) (d := B) zero_lt_one F.Q F.contOn F.strictMonoOn
      hF0 hF1
  obtain ⟨CG, hCGc, hCGm, hCGl, hCGr, hCGinv, hGCG, hCGmono⟩ :=
    exists_inverse (a := 0) (b := 1) (c := 0) (d := B) zero_lt_one G.Q G.contOn G.strictMonoOn
      hG0 hG1
  let CH : ℝ → ℝ := fun x => a * CF x + (1 - a) * CG x
  have hCHc : Continuous CH := (continuous_const.mul hCFc).add (continuous_const.mul hCGc)
  have hCHm : ∀ x, CH x ∈ Icc (0:ℝ) 1 := by
    intro x
    have h1 := hCFm x; have h2 := hCGm x
    constructor
    · show 0 ≤ a * CF x + (1 - a) * CG x
      nlinarith [mul_nonneg ha0.le h1.1, mul_nonneg (sub_nonneg.2 ha1.le) h2.1]
    · show a * CF x + (1 - a) * CG x ≤ 1
      nlinarith [mul_le_mul_of_nonneg_left h1.2 ha0.le,
        mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 ha1.le)]
  have hCHmono : StrictMonoOn CH (Icc 0 B) := by
    intro x hx y hy hxy
    have h1 := hCFmono hx hy hxy
    have h2 := hCGmono hx hy hxy
    show a * CF x + (1 - a) * CG x < a * CF y + (1 - a) * CG y
    nlinarith [mul_pos ha0 (sub_pos.2 h1), mul_pos (sub_pos.2 ha1) (sub_pos.2 h2)]
  have hCH0 : CH 0 = 0 := by
    show a * CF 0 + (1 - a) * CG 0 = 0
    rw [hCFl 0 le_rfl, hCGl 0 le_rfl]; ring
  have hCHB : CH B = 1 := by
    show a * CF B + (1 - a) * CG B = 1
    rw [hCFr B le_rfl, hCGr B le_rfl]; ring
  obtain ⟨HQ, hHc, hHm, hHl, hHr, hHinv, hHCH, hHmono⟩ :=
    exists_inverse (a := 0) (b := B) (c := 0) (d := 1) hB CH hCHc.continuousOn hCHmono hCH0 hCHB
  let H : Ms := ⟨HQ, hHc.continuousOn, hHmono, (hHl 0 le_rfl).ge⟩
  refine ⟨H, ?_⟩
  have hCHl : ∀ x, x ≤ 0 → CH x = 0 := by
    intro x hx; show a * CF x + (1 - a) * CG x = 0
    rw [hCFl x hx, hCGl x hx]; ring
  have hCHr : ∀ x, B ≤ x → CH x = 1 := by
    intro x hx; show a * CF x + (1 - a) * CG x = 1
    rw [hCFr x hx, hCGr x hx]; ring
  refine isMix_of_cdf F G H CF CG CH a ha0.le ha1.le ?_ hCFm ?_ hCGm ?_ hCHm (fun x => rfl)
  · exact inv_iff zero_lt_one F.strictMonoOn hF0 hF1 hCFm hCFl hCFr hFCF
  · exact inv_iff zero_lt_one G.strictMonoOn hG0 hG1 hCGm hCGl hCGr hGCG
  · exact inv_iff' hB hCHmono hCHl hCHr hHm hHl hHCH hHmono zero_le_one

/-! ### Real-integral consequences of mixing -/

lemma lawExp_hinge (F : Ms) (x : ℝ) :
    ENNReal.ofReal (∫ u in (0:ℝ)..1, max (F.Q u - x) 0) =
      lawExp F (fun y => ENNReal.ofReal (max (y - x) 0)) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hint : IntegrableOn (fun u => max (F.Q u - x) 0) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (F.integrableOn_hinge x)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun u => le_max_right _ _))]
  rfl

lemma hinge_integral_nonneg (F : Ms) (x : ℝ) : 0 ≤ ∫ u in (0:ℝ)..1, max (F.Q u - x) 0 :=
  intervalIntegral.integral_nonneg zero_le_one (fun u _ => le_max_right _ _)

lemma integral_hinge_mix {H F G : Ms} {a : ℝ} (hmix : IsMix H F G a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (x : ℝ) :
    ∫ u in (0:ℝ)..1, max (H.Q u - x) 0 =
      a * (∫ u in (0:ℝ)..1, max (F.Q u - x) 0) + (1 - a) * ∫ u in (0:ℝ)..1, max (G.Q u - x) 0 := by
  have hf : Measurable (fun y : ℝ => ENNReal.ofReal (max (y - x) 0)) :=
    ((measurable_id.sub_const x).max measurable_const).ennreal_ofReal
  have h := hmix _ hf
  rw [← lawExp_hinge, ← lawExp_hinge, ← lawExp_hinge,
    ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 1 - a by linarith),
    ← ENNReal.ofReal_add (mul_nonneg ha0 (hinge_integral_nonneg F x))
      (mul_nonneg (by linarith) (hinge_integral_nonneg G x))] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (hinge_integral_nonneg H x)
    (add_nonneg (mul_nonneg ha0 (hinge_integral_nonneg F x))
      (mul_nonneg (by linarith) (hinge_integral_nonneg G x)))).1 h

lemma hinge_mix {H F G : Ms} {a : ℝ} (hmix : IsMix H F G a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (β x : ℝ) : hinge β H x = a * hinge β F x + (1 - a) * hinge β G x := by
  unfold hinge
  rw [integral_hinge_mix hmix ha0 ha1 x]
  ring

lemma Emean_eq_hinge_zero (F : Ms) : Emean F = ∫ u in (0:ℝ)..1, max (F.Q u - 0) 0 := by
  unfold Emean
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have : 0 ≤ F.Q u := by
    have := F.strictMonoOn.monotoneOn ⟨le_refl 0, zero_le_one⟩ hu hu.1
    exact le_trans F.nonneg0 this
  simp [max_eq_left this]

lemma Emean_mix {H F G : Ms} {a : ℝ} (hmix : IsMix H F G a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Emean H = a * Emean F + (1 - a) * Emean G := by
  rw [Emean_eq_hinge_zero, Emean_eq_hinge_zero, Emean_eq_hinge_zero]
  exact integral_hinge_mix hmix ha0 ha1 0

/-- ES of a mixture is at least the mixture of the ESs (`β ∈ [0,1)`). -/
lemma ES_mix_ge {H F G : Ms} {a : ℝ} (hmix : IsMix H F G a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    a * ES β F + (1 - a) * ES β G ≤ ES β H := by
  rw [← hinge_eq_ES H β hβ0 hβ1, hinge_mix hmix ha0 ha1]
  exact mix_eq F G β a hβ0 hβ1 ha0 (by linarith) _

/-- Lemma rmP:spec:conc: strict inequality when the VaRs differ at `β ∈ (0,1)`. -/
lemma ES_mix_gt {H F G : Ms} {a : ℝ} (hmix : IsMix H F G a) (ha0 : 0 < a) (ha1 : a < 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hne : F.Q β ≠ G.Q β) :
    a * ES β F + (1 - a) * ES β G < ES β H := by
  rw [← hinge_eq_ES H β hβ0.le hβ1, hinge_mix hmix ha0.le ha1.le]
  exact mix_strict F G β a hβ0 hβ1 ha0 ha1 hne _

end RMC

#print axioms RMC.exists_mix
#print axioms RMC.ES_mix_gt
#print axioms RMC.Emean_mix
