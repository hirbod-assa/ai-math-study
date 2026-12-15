/-
CdfTransform (wave 5 infrastructure, group B, 11 Dec 2026).

Statements in words.
* `pit`: probability integral transform. If the law μ of Y has a continuous distribution function F, then
  F(Y) is uniform on (0,1).
* `quantile_monotoneOn`: the quantile function `EqUniformLaw.quantile μ` (codex2/A, copied unchanged) is
  non-decreasing on (0,1).
* `exists_uniform_everywhere`: on an atomless space there is a uniform U on (0,1) with U(ω) ∈ (0,1) for every ω.
* `comonotone_W1_ae`: `W1Comonotone.comonotone_W1` when V lies in S only almost surely.
No difference from the standard statements.
-/
import AtomlessUniform
import W1Comonotone
import Mathlib.Probability.CDF

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace CdfTransform

theorem pit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hc : Continuous (cdf μ)) {Y : Ω → ℝ}
    (hY : Measurable Y) (hmap : P.map Y = μ) :
    P.map (fun ω => cdf μ (Y ω)) = volume.restrict (Ioo 0 1) := by
  have hm : Measurable (fun ω => cdf μ (Y ω)) := hc.measurable.comp hY
  have : IsProbabilityMeasure (P.map (fun ω => cdf μ (Y ω))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  have hpre : (fun ω => cdf μ (Y ω)) ⁻¹' Iic u = Y ⁻¹' {y | cdf μ y ≤ u} := rfl
  have hT : MeasurableSet {y | cdf μ y ≤ u} := measurableSet_le hc.measurable measurable_const
  rw [hpre, ← Measure.map_apply hY hT, hmap]
  set T := {y | cdf μ y ≤ u}
  rcases lt_or_ge u 0 with hu0 | hu0
  · have e1 : T = ∅ := by
      ext y; simp only [T, mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      linarith [cdf_nonneg μ y]
    have e2 : Iic u ∩ Ioo (0:ℝ) 1 = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [e1, e2]; simp
  rcases le_or_gt 1 u with hu1 | hu1
  · have e1 : T = univ := by
      ext y; simp only [T, mem_setOf_eq, mem_univ, iff_true]
      linarith [cdf_le_one μ y]
    rw [e1, show Iic u ∩ Ioo (0:ℝ) 1 = Ioo 0 1 from
      inter_eq_right.mpr (fun y (hy : y ∈ Ioo (0:ℝ) 1) => (show y ≤ u by linarith [hy.2]))]
    simp [Real.volume_Ioo]
  -- 0 ≤ u < 1
  have hR : volume (Iic u ∩ Ioo (0:ℝ) 1) = ENNReal.ofReal u := by
    rw [show Iic u ∩ Ioo (0:ℝ) 1 = Ioc 0 u by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩]
    simp [Real.volume_Ioc]
  rw [hR]
  have hbdd : BddAbove T := by
    obtain ⟨y0, hy0⟩ := ((tendsto_cdf_atTop (μ := μ)).eventually (lt_mem_nhds hu1)).exists
    refine ⟨y0, fun y hy => le_of_not_gt fun hlt => ?_⟩
    have := monotone_cdf μ hlt.le
    simp only [T, mem_setOf_eq] at hy
    linarith
  have hclosed : IsClosed T := isClosed_le hc continuous_const
  have hlower : ∀ {a b : ℝ}, b ∈ T → a ≤ b → a ∈ T := fun hb hab =>
    le_trans (monotone_cdf μ hab) hb
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he, measure_empty]
    -- then u = 0: otherwise points far left have cdf < u
    rcases eq_or_lt_of_le hu0 with h | h
    · rw [← h]; simp
    · exfalso
      obtain ⟨y0, hy0⟩ := ((tendsto_cdf_atBot (μ := μ)).eventually (gt_mem_nhds h)).exists
      have : y0 ∈ T := hy0.le
      rw [he] at this; exact this
  · set q := sSup T
    have hq : q ∈ T := hclosed.csSup_mem hne hbdd
    have hTq : T = Iic q := by
      ext y; constructor
      · intro hy; exact le_csSup hbdd hy
      · intro hy; exact hlower hq hy
    have hcq : cdf μ q = u := by
      apply le_antisymm hq
      by_contra hlt
      push_neg at hlt
      have hev := (hc.tendsto q).eventually (gt_mem_nhds hlt)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hy : q + ε / 2 ∈ T := (hball (by
        rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)).le
      have := le_csSup hbdd hy
      linarith
    rw [hTq, ← ofReal_cdf, hcq]

theorem quantile_monotoneOn (μ : Measure ℝ) : MonotoneOn (EqUniformLaw.quantile μ) (Ioo 0 1) := by
  intro u hu v hv huv
  rw [EqUniformLaw.quantile_le μ hu]
  exact huv.trans ((EqUniformLaw.quantile_le μ hv).1 le_rfl)

theorem exists_uniform_everywhere {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P) :
    ∃ W : Ω → ℝ, Measurable W ∧ (∀ ω, W ω ∈ Ioo (0:ℝ) 1) ∧
      P.map W = volume.restrict (Ioo 0 1) := by
  classical
  obtain ⟨U, hU, hmap⟩ := AtomlessUniform.exists_uniform ha
  have hae : ∀ᵐ ω ∂P, U ω ∈ Ioo (0:ℝ) 1 := by
    apply ae_of_ae_map hU.aemeasurable
    rw [hmap]; exact ae_restrict_mem measurableSet_Ioo
  let W : Ω → ℝ := fun ω => if U ω ∈ Ioo (0:ℝ) 1 then U ω else 1/2
  have hW : Measurable W := Measurable.ite (hU measurableSet_Ioo) hU measurable_const
  have hWU : W =ᵐ[P] U := by
    filter_upwards [hae] with ω hω; simp only [W, if_pos hω]
  refine ⟨W, hW, fun ω => ?_, ?_⟩
  · by_cases h : U ω ∈ Ioo (0:ℝ) 1
    · simp only [W, if_pos h]; exact h
    · simp only [W, if_neg h]; constructor <;> norm_num
  · rw [Measure.map_congr hWU, hmap]

theorem comonotone_W1_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → ℝ} (hV : Measurable V) {S : Set ℝ} (hSm : MeasurableSet S) {s0 : ℝ} (hs0 : s0 ∈ S)
    (hS : ∀ᵐ ω ∂P, V ω ∈ S) {g h : ℝ → ℝ} (hg : MonotoneOn g S) (hh : MonotoneOn h S)
    (hgm : Measurable g) (hhm : Measurable h) :
    ∫⁻ ω, ENNReal.ofReal |g (V ω) - h (V ω)| ∂P =
      ∫⁻ x, ENNReal.ofReal |P.real {ω | g (V ω) ≤ x} - P.real {ω | h (V ω) ≤ x}| := by
  classical
  let V' : Ω → ℝ := fun ω => if V ω ∈ S then V ω else s0
  have hV' : Measurable V' := Measurable.ite (hV hSm) hV measurable_const
  have hS' : ∀ ω, V' ω ∈ S := by
    intro ω; by_cases h : V ω ∈ S
    · simp [V', h]
    · simp [V', h, hs0]
  have hVV : V' =ᵐ[P] V := by filter_upwards [hS] with ω hω; simp [V', hω]
  have key := W1Comonotone.comonotone_W1 (P := P) hV' hS' hg hh hgm hhm
  have e1 : ∫⁻ ω, ENNReal.ofReal |g (V' ω) - h (V' ω)| ∂P =
      ∫⁻ ω, ENNReal.ofReal |g (V ω) - h (V ω)| ∂P := by
    apply lintegral_congr_ae; filter_upwards [hVV] with ω hω; rw [hω]
  have e2 : ∀ (k : ℝ → ℝ) x, P.real {ω | k (V' ω) ≤ x} = P.real {ω | k (V ω) ≤ x} := by
    intro k x
    apply measureReal_congr
    filter_upwards [hVV] with ω hω
    simp only [eq_iff_iff]
    change k (V' ω) ≤ x ↔ k (V ω) ≤ x
    rw [hω]
  rw [← e1, key]
  simp only [e2]

end CdfTransform

#print axioms CdfTransform.pit
#print axioms CdfTransform.quantile_monotoneOn
#print axioms CdfTransform.exists_uniform_everywhere
#print axioms CdfTransform.comonotone_W1_ae
