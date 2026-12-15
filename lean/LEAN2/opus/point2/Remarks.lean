/-
dep:point:thm (opus/point2), module 12: remarks.

* `EpsFactor` (the range enlarged by the factor `1+ε`, the form in which the ε-range result is
  quoted as known in the literature) implies `EpsRange`: `epsRange_of_epsFactor`.
* A concrete instance of `dep_point_thm_i_finite` (the hypotheses are satisfiable).
* Part (ii) of Theorem dep:point:thm as formal statements `StatementIIa`, `StatementIIb`:
  STATEMENTS ONLY, not proved and not used anywhere.
-/
import PointSol
import CumMap
import Rotation
import Pairing
import Main
import Countable
import Level
import Piece
import Sharp
import Cdf
import StdSpace

open MeasureTheory Set Filter

namespace DepPoint

/-- The ε-range version in the multiplicative form: range enlarged by the factor `1 + ε`. -/
def EpsFactor : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → (∃ C : ℝ, ∀ᵐ x ∂μ₀, |f x| ≤ C) → ∫ x, f x ∂μ₀ = 0 →
    ∀ ε : ℝ, 0 < ε → Sol μ₀ f ((1 + ε) * essInf f μ₀) ((1 + ε) * essSup f μ₀)

theorem epsRange_of_epsFactor (H : EpsFactor) : EpsRange := by
  intro f hf hbdd hint ε hε
  have hlu := ae_mem_Icc_ess hbdd
  have hfi : Integrable f μ₀ := by
    obtain ⟨C, hC⟩ := hbdd
    exact Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
      (hC.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
  have hl : essInf f μ₀ ≤ 0 := by
    have h1 := integral_mono_ae (integrable_const (essInf f μ₀)) hfi
      (hlu.mono fun x hx => hx.1)
    rwa [integral_const, probReal_univ, one_smul, hint] at h1
  have hu : 0 ≤ essSup f μ₀ := by
    have h1 := integral_mono_ae hfi (integrable_const (essSup f μ₀))
      (hlu.mono fun x hx => hx.2)
    rwa [integral_const, probReal_univ, one_smul, hint] at h1
  have hden : 0 < 1 + max |essInf f μ₀| |essSup f μ₀| := by positivity
  have hδpos : 0 < ε / (1 + max |essInf f μ₀| |essSup f μ₀|) := div_pos hε hden
  have hδeq : ε / (1 + max |essInf f μ₀| |essSup f μ₀|) *
      (1 + max |essInf f μ₀| |essSup f μ₀|) = ε := div_mul_cancel₀ ε hden.ne'
  have h1 : ε / (1 + max |essInf f μ₀| |essSup f μ₀|) * |essInf f μ₀| ≤ ε := by
    have hle : |essInf f μ₀| ≤ 1 + max |essInf f μ₀| |essSup f μ₀| := by
      linarith [le_max_left |essInf f μ₀| |essSup f μ₀|]
    exact (mul_le_mul_of_nonneg_left hle hδpos.le).trans hδeq.le
  have h2 : ε / (1 + max |essInf f μ₀| |essSup f μ₀|) * |essSup f μ₀| ≤ ε := by
    have hle : |essSup f μ₀| ≤ 1 + max |essInf f μ₀| |essSup f μ₀| := by
      linarith [le_max_right |essInf f μ₀| |essSup f μ₀|]
    exact (mul_le_mul_of_nonneg_left hle hδpos.le).trans hδeq.le
  obtain ⟨δ, hδ, h1', h2'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * |essInf f μ₀| ≤ ε ∧ δ * |essSup f μ₀| ≤ ε :=
    ⟨_, hδpos, h1, h2⟩
  rw [abs_of_nonpos hl, mul_neg] at h1'
  rw [abs_of_nonneg hu] at h2'
  refine (H f hf hbdd hint δ hδ).mono ?_ ?_
  · have he : (1 + δ) * essInf f μ₀ = essInf f μ₀ + δ * essInf f μ₀ := by ring
    rw [he]
    linarith
  · have he : (1 + δ) * essSup f μ₀ = essSup f μ₀ + δ * essSup f μ₀ := by ring
    rw [he]
    linarith

/-- Theorem dep:point:thm (i) for every bounded `g`, conditional on the factor form. -/
theorem dep_point_thm_i_of_epsFactor (H : EpsFactor) {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {g : Ω → ℝ} (hg : Measurable g) (hbdd : ∃ C : ℝ, ∀ᵐ x ∂P, |g x| ≤ C)
    (hint : ∫ x, g x ∂P = 0) :
    ∃ S : Ω → Ω, ∃ G : Ω → ℝ, InvMP P S ∧ Measurable G ∧
      (∀ x, G x ∈ Icc (essInf g P) (essSup g P)) ∧ ∀ᵐ x ∂P, g x = G x - G (S x) :=
  dep_point_thm_i_of_eps (epsRange_of_epsFactor H) P hg hbdd hint

/-- A concrete instance: on `([0,1), Leb)` the function `1` on `[0,1/2)`, `-1` elsewhere. -/
example : ∃ S : ℝ → ℝ, ∃ G : ℝ → ℝ, InvMP μ₀ S ∧ Measurable G ∧
    (∀ x, G x ∈ Icc (essInf (fun x : ℝ => if x < 1 / 2 then (1:ℝ) else -1) μ₀)
      (essSup (fun x : ℝ => if x < 1 / 2 then (1:ℝ) else -1) μ₀)) ∧
    ∀ᵐ x ∂μ₀, (fun x : ℝ => if x < 1 / 2 then (1:ℝ) else -1) x = G x - G (S x) := by
  haveI : NullSingletonClass μ₀ := by unfold μ₀; infer_instance
  have hg : Measurable (fun x : ℝ => if x < 1 / 2 then (1:ℝ) else -1) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  refine dep_point_thm_i_finite μ₀ hg (s := {1, -1}) (Eventually.of_forall fun x => ?_) ?_
  · show (if x < 1 / 2 then (1:ℝ) else -1) ∈ ({1, -1} : Finset ℝ)
    by_cases h : x < 1 / 2
    · rw [if_pos h]; simp
    · rw [if_neg h]; simp
  · have hsplit : Ico (0:ℝ) 1 = Ico 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
      (Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)).symm
    have hd : Disjoint (Ico (0:ℝ) (1 / 2)) (Ico (1 / 2) 1) := by
      rw [Set.disjoint_left]; rintro t ⟨_, h1⟩ ⟨h2, _⟩; exact absurd h1 (not_lt.2 h2)
    have e1 : ∫ x in Ico (0:ℝ) (1 / 2), (if x < 1 / 2 then (1:ℝ) else -1) = 1 / 2 := by
      have hEq : EqOn (fun x : ℝ => if x < 1 / 2 then (1:ℝ) else -1) (fun _ => 1)
          (Ico 0 (1 / 2)) := fun x hx => if_pos hx.2
      rw [setIntegral_congr_fun measurableSet_Ico hEq, setIntegral_const, measureReal_def,
        Real.volume_Ico]
      norm_num
    have e2 : ∫ x in Ico (1 / 2 : ℝ) 1, (if x < 1 / 2 then (1:ℝ) else -1) = -(1 / 2) := by
      have hEq : EqOn (fun x : ℝ => if x < 1 / 2 then (1:ℝ) else -1) (fun _ => -1)
          (Ico (1 / 2) 1) := fun x hx => if_neg (not_lt.2 hx.1)
      rw [setIntegral_congr_fun measurableSet_Ico hEq, setIntegral_const, measureReal_def,
        Real.volume_Ico]
      norm_num
    have hi1 : IntegrableOn (fun x : ℝ => if x < 1 / 2 then (1:ℝ) else -1) (Ico 0 (1 / 2))
        volume :=
      Measure.integrableOn_of_bounded (M := 1) (by simp) hg.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          show ‖(if x < 1 / 2 then (1:ℝ) else -1)‖ ≤ 1
          by_cases h : x < 1 / 2
          · rw [if_pos h]; simp
          · rw [if_neg h]; simp)
    have hi2 : IntegrableOn (fun x : ℝ => if x < 1 / 2 then (1:ℝ) else -1) (Ico (1 / 2) 1)
        volume :=
      Measure.integrableOn_of_bounded (M := 1) (by simp) hg.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          show ‖(if x < 1 / 2 then (1:ℝ) else -1)‖ ≤ 1
          by_cases h : x < 1 / 2
          · rw [if_pos h]; simp
          · rw [if_neg h]; simp)
    show ∫ x in Ico (0:ℝ) 1, (if x < 1 / 2 then (1:ℝ) else -1) = 0
    rw [hsplit, setIntegral_union hd measurableSet_Ico hi1 hi2, e1, e2]
    norm_num

/-- STATEMENT ONLY (not proved in this development, not used): Theorem dep:point:thm (ii),
first sentence. If the law of `g` has no atoms, `S` can be taken ergodic and `G` with values in
`[essinf g + c, esssup g - c]` for some `c > 0`. -/
def StatementIIa : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NullSingletonClass P] (g : Ω → ℝ),
    Measurable g → (∃ C : ℝ, ∀ᵐ x ∂P, |g x| ≤ C) → ∫ x, g x ∂P = 0 →
    (∀ y : ℝ, P (g ⁻¹' {y}) = 0) →
    ∃ S : Ω → Ω, ∃ G : Ω → ℝ, ∃ c : ℝ, 0 < c ∧ InvMP P S ∧ Ergodic S P ∧ Measurable G ∧
      (∀ x, G x ∈ Icc (essInf g P + c) (essSup g P - c)) ∧ ∀ᵐ x ∂P, g x = G x - G (S x)

/-- STATEMENT ONLY (not proved in this development, not used): Theorem dep:point:thm (ii),
second sentence. The law of `g` has finitely many atoms (all in the finite set `s`), a non-zero
atomless part, and `∫ g⁺ dP - u P(g = u) - |l| P(g = l) > 0` with `l = essinf g`,
`u = esssup g`. -/
def StatementIIb : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NullSingletonClass P] (g : Ω → ℝ) (s : Finset ℝ),
    Measurable g → (∃ C : ℝ, ∀ᵐ x ∂P, |g x| ≤ C) → ∫ x, g x ∂P = 0 →
    (∀ y : ℝ, y ∉ s → P (g ⁻¹' {y}) = 0) → P (g ⁻¹' (↑s : Set ℝ)ᶜ) ≠ 0 →
    0 < (∫ x, max (g x) 0 ∂P) - essSup g P * (P (g ⁻¹' {essSup g P})).toReal
        - |essInf g P| * (P (g ⁻¹' {essInf g P})).toReal →
    ∃ S : Ω → Ω, ∃ G : Ω → ℝ, ∃ c : ℝ, 0 < c ∧ InvMP P S ∧ Ergodic S P ∧ Measurable G ∧
      (∀ x, G x ∈ Icc (essInf g P + c) (essSup g P - c)) ∧ ∀ᵐ x ∂P, g x = G x - G (S x)

end DepPoint
