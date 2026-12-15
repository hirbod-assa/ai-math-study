/-
CxRestQuant (dep:cxmin:rest part (ii), transport bound; haiku/cxrest, 11 Dec 2026).

Statements in words.
* `W1 μ ν` is the Wasserstein-1 distance of two laws on ℝ in distribution-function form,
  W_1(F,G) = ∫ |F(x) - G(x)| dx, with F = cdf μ and G = cdf ν. It is written as a lower Lebesgue
  integral with values in [0, ∞] (dep.tex, notation before Proposition dep:cxmin:rest).
* `coupling_W1`: for probability laws μ, ν on ℝ there is a probability law γ on ℝ × ℝ with first
  marginal μ, second marginal ν and ∫ |x - y| dγ = W_1(μ,ν). This is the comonotone (quantile)
  coupling; the document uses it through its Lemma "two facts about W_1", part (i).
* `W1_lt_top`: if μ and ν have finite mean (Integrable id), then W_1(μ,ν) < ∞.
* `W1_comm`: W_1 is symmetric.

Definitions against the document.
* `W1`: document W_1(F,G)=∫|F-G|dx. Lean: ∫⁻ x, ofReal |cdf μ x - cdf ν x|. Same value; Lean's
  version is in [0,∞] and needs no integrability to be stated.
* quantile: `EqUniformLaw.quantile μ u = sInf {x | u ≤ cdf μ x}` for u in (0,1), the document's
  F^{-1}(u) = inf{x : F(x) ≥ u} (dep.tex, Notation at the start of dep:cxmin:weak / depP:cxmin).
* The uniform law on (0,1) is `volume.restrict (Ioo 0 1)`, which is a probability measure.

Differences from the document.
* Only the quantile coupling on ℝ is built; the document's Lemma "the space does not matter"
  (realising couplings on an atomless space) is not used here.
* The Lean proof of `coupling_W1` reuses CdfTransform.comonotone_W1_ae (checked in wave5/B), which
  is the Tonelli identity E|X-Y| = ∫|F-G| for comonotone pairs.
-/
import CdfTransform
import Mathlib.Probability.CDF

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace CxRest

/-- W_1(μ,ν) = ∫ |F_μ(x) - F_ν(x)| dx, in [0,∞]. -/
noncomputable def W1 (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |cdf μ x - cdf ν x|

theorem W1_comm (μ ν : Measure ℝ) : W1 μ ν = W1 ν μ := by
  unfold W1
  congr 1
  funext x
  rw [abs_sub_comm]

/-- The uniform law on (0,1) as a probability measure. -/
noncomputable abbrev P01 : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance : IsProbabilityMeasure P01 := ⟨by
  unfold P01
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  simp⟩

theorem real_quantile_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    P01.real {ω | EqUniformLaw.quantile μ ω ≤ x} = cdf μ x := by
  have hm := EqUniformLaw.measurable_quantile μ
  have h := EqUniformLaw.quantile_map μ
  have e : μ.real (Iic x) = (P01.map (EqUniformLaw.quantile μ)).real (Iic x) := by
    rw [h]
  rw [cdf_eq_real, e, measureReal_def, measureReal_def, Measure.map_apply hm measurableSet_Iic]
  rfl

/-- The quantile coupling: a coupling of μ and ν whose expected |X - Y| is W_1(μ,ν). -/
theorem coupling_W1 (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧
      γ.map Prod.snd = ν ∧ ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂γ = W1 μ ν := by
  have hm := EqUniformLaw.measurable_quantile μ
  have hn := EqUniformLaw.measurable_quantile ν
  have hmn : Measurable (fun ω => (EqUniformLaw.quantile μ ω, EqUniformLaw.quantile ν ω)) :=
    hm.prodMk hn
  refine ⟨P01.map (fun ω => (EqUniformLaw.quantile μ ω, EqUniformLaw.quantile ν ω)),
    (Measure.isProbabilityMeasure_map_iff hmn.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hmn]
    exact EqUniformLaw.quantile_map μ
  · rw [Measure.map_map measurable_snd hmn]
    exact EqUniformLaw.quantile_map ν
  · rw [lintegral_map (by fun_prop) hmn]
    unfold W1
    have hS : ∀ᵐ ω ∂P01, ω ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    have key := CdfTransform.comonotone_W1_ae (P := P01) (V := id) measurable_id measurableSet_Ioo
      (s0 := (1/2 : ℝ)) (by norm_num) hS (g := EqUniformLaw.quantile μ)
      (h := EqUniformLaw.quantile ν) (CdfTransform.quantile_monotoneOn μ)
      (CdfTransform.quantile_monotoneOn ν) hm hn
    simp only [id] at key
    rw [key]
    congr 1
    funext x
    rw [real_quantile_le μ x, real_quantile_le ν x]

/-- Finite means give a finite Wasserstein distance. -/
theorem W1_lt_top {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) : W1 μ ν < ⊤ := by
  obtain ⟨γ, _, h1, h2, hint⟩ := coupling_W1 μ ν
  rw [← hint]
  have hle : ∀ p : ℝ × ℝ, ENNReal.ofReal |p.1 - p.2| ≤
      ENNReal.ofReal |p.1| + ENNReal.ofReal |p.2| := by
    intro p
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    constructor <;> cases abs_cases p.1 <;> cases abs_cases p.2 <;> linarith
  have hfst : ∫⁻ p, ENNReal.ofReal |p.1| ∂γ = ∫⁻ x, ENNReal.ofReal |x| ∂μ := by
    rw [← h1, lintegral_map (by fun_prop) measurable_fst]
  have hsnd : ∫⁻ p, ENNReal.ofReal |p.2| ∂γ = ∫⁻ x, ENNReal.ofReal |x| ∂ν := by
    rw [← h2, lintegral_map (by fun_prop) measurable_snd]
  calc ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂γ
      ≤ ∫⁻ p, (ENNReal.ofReal |p.1| + ENNReal.ofReal |p.2|) ∂γ := lintegral_mono hle
    _ = ∫⁻ x, ENNReal.ofReal |x| ∂μ + ∫⁻ x, ENNReal.ofReal |x| ∂ν := by
        rw [lintegral_add_left (by fun_prop), hfst, hsnd]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hμ.abs.lintegral_lt_top, hν.abs.lintegral_lt_top⟩

#print axioms W1_comm
#print axioms coupling_W1
#print axioms W1_lt_top

end CxRest
