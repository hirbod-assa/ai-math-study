/-
dep:point:lp (Proposition, APPROACH/claims/dep.tex l.180-186; proof APPROACH/proofs/dep.tex, Part C,
l.3935-3991; reading of the statement at l.3178).

Statement in words. For mean-zero f ∈ L^p, p ≥ 1, there is a pair g =d g' with g - g' =d f and g ∈ L^q if and
only if q ≤ p - 1; for q > p - 1 there is f, bounded below, for which no such pair exists on any space.
The document reads the "iff" as: (a) for q ≤ p-1 and EVERY mean-zero f ∈ L^p such a pair exists; (b) for every
q > p-1 there is a mean-zero f ∈ L^p, bounded below, such that no pair g =d g' (any probability space, any
dependence) with g - g' =d f has g ∈ L^q.

Checked here: part (b), in full (`lp_fail`), and the moment inequality behind it (`moment_ineq`).
NOT checked: part (a) (the existence construction of Lemma depP:point:propkernel with a size-biased kernel);
so the universal-guarantee reading is only partially checked.
The literal per-loss biconditional is refuted by the zero loss at p=q=1.
MemLp models L^p, Bochner integral models the mean, and Measure.map models law.

Lean.
  * f is represented by its law μ (a probability measure on ℝ): "f ∈ L^p, mean zero, bounded below" is
    `Integrable (fun x => |x|^p) μ`, `Integrable id μ ∧ ∫ x dμ = 0`, `μ (Iio (-1)) = 0` (f ≥ -1 a.s.).
  * "a pair g =d g' with g - g' =d f on some space": a probability space (Ω : Type, P) and measurable
    g, g' : Ω → ℝ with `P.map g = P.map g'` and `P.map (g - g') = μ`; "g ∈ L^q" (q > p-1 ≥ 0) is
    `Integrable (fun ω => |g ω|^q) P`. The quantifier "any space" ranges over all probability spaces on
    types in `Type` (universe 0).
  * The law of the document's example: P(f > t) = c t^{-α} (t ≥ 1), c = (α-1)/(2α-1), atom α/(2α-1) at -1,
    with α = min(q+1, p+1) ∈ (p, q+1] (the document allows any α in (p, q+1]).
  * `moment_ineq`: for g =d g' and g' - g ≤ 1 a.s., E[((g-g')^+)^{s+1}] ≤ 2·4^s E[(|g|+1)^s] (in [0,∞]); this
    is the document's moment inequality (Lemma depP:point:thmmom) specialised to f^- ≤ 1, with the constant
    2·4^s in place of (s+1)2^s (the lower bound for ∫_I |y|^s uses the part of I where |y| ≥ |I|/4); the
    constant plays no role in (b). Proof: crossing balance P(g' ≤ y < g) = P(g ≤ y < g') (`crossing`),
    integrated against |y|^s dy by Tonelli (`swap_eq`).
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section
namespace DepPointLp

/-- the weight `|y|^s` -/
def wt (s : ℝ) (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|y| ^ s)

lemma wt_meas (s : ℝ) : Measurable (wt s) := by
  unfold wt; fun_prop

/-- `I(a,b) = ∫_{[a,b)} |y|^s dy` -/
def Iab (s a b : ℝ) : ℝ≥0∞ := ∫⁻ y in Ico a b, wt s y

section
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- **crossing balance** -/
lemma crossing {g g' : Ω → ℝ} (hg : Measurable g) (hg' : Measurable g') (hlaw : P.map g = P.map g')
    (y : ℝ) : P {ω | g' ω ≤ y ∧ y < g ω} = P {ω | g ω ≤ y ∧ y < g' ω} := by
  set A := {ω | y < g ω} with hA
  set B := {ω | y < g' ω} with hB
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hg
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hg'
  have hAB : P A = P B := by
    have h1 : P A = P.map g (Ioi y) := by rw [Measure.map_apply hg measurableSet_Ioi]; rfl
    have h2 : P B = P.map g' (Ioi y) := by rw [Measure.map_apply hg' measurableSet_Ioi]; rfl
    rw [h1, h2, hlaw]
  have e1 : {ω | g' ω ≤ y ∧ y < g ω} = A \ B := by
    ext ω; simp [hA, hB, and_comm]
  have e2 : {ω | g ω ≤ y ∧ y < g' ω} = B \ A := by
    ext ω; simp [hA, hB, and_comm]
  rw [e1, e2]
  have h1 : P (A ∩ B) + P (A \ B) = P A := measure_inter_add_diff A hBm
  have h2 : P (B ∩ A) + P (B \ A) = P B := measure_inter_add_diff B hAm
  rw [inter_comm B A, ← hAB] at h2
  rw [← h2] at h1
  exact (ENNReal.add_right_inj (measure_ne_top P _)).mp h1

/-- **the integrated crossing balance** (Tonelli) -/
lemma swap_eq {g g' : Ω → ℝ} (hg : Measurable g) (hg' : Measurable g') (hlaw : P.map g = P.map g')
    (s : ℝ) : ∫⁻ ω, Iab s (g' ω) (g ω) ∂P = ∫⁻ ω, Iab s (g ω) (g' ω) ∂P := by
  have key : ∀ (h h' : Ω → ℝ), Measurable h → Measurable h' →
      ∫⁻ ω, Iab s (h' ω) (h ω) ∂P = ∫⁻ y, wt s y * P {ω | h' ω ≤ y ∧ y < h ω} := by
    intro h h' hh hh'
    have hfun : ∀ ω, Iab s (h' ω) (h ω) = ∫⁻ y, (Ico (h' ω) (h ω)).indicator (wt s) y := by
      intro ω; rw [Iab, lintegral_indicator measurableSet_Ico]
    simp only [hfun]
    have hmeas : Measurable (Function.uncurry fun (ω : Ω) (y : ℝ) => (Ico (h' ω) (h ω)).indicator (wt s) y) := by
      have hset : MeasurableSet {p : Ω × ℝ | h' p.1 ≤ p.2 ∧ p.2 < h p.1} :=
        (measurableSet_le (hh'.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd (hh.comp measurable_fst))
      have : (Function.uncurry fun (ω : Ω) (y : ℝ) => (Ico (h' ω) (h ω)).indicator (wt s) y) =
          {p : Ω × ℝ | h' p.1 ≤ p.2 ∧ p.2 < h p.1}.indicator (fun p => wt s p.2) := by
        funext p; simp only [Function.uncurry, indicator, mem_Ico, mem_setOf_eq]
      rw [this]
      exact ((wt_meas s).comp measurable_snd).indicator hset
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    refine lintegral_congr (fun y => ?_)
    have : (fun ω => (Ico (h' ω) (h ω)).indicator (wt s) y) =
        {ω | h' ω ≤ y ∧ y < h ω}.indicator (fun _ => wt s y) := by
      funext ω; simp only [indicator, mem_Ico, mem_setOf_eq]
    rw [this]
    exact lintegral_indicator_const ((measurableSet_le hh' measurable_const).inter
      (measurableSet_lt measurable_const hh)) _
  rw [key g g' hg hg', key g' g hg' hg]
  refine lintegral_congr (fun y => ?_)
  rw [crossing P hg hg' hlaw y]

end

/-- lower bound for `I(a,b)` -/
lemma Iab_lower {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    ENNReal.ofReal ((max (b - a) 0) ^ (s + 1) / (2 * 4 ^ s)) ≤ Iab s a b := by
  rcases le_or_gt (b - a) 0 with h | h
  · rw [max_eq_right h, Real.zero_rpow (by linarith), zero_div, ENNReal.ofReal_zero]; exact bot_le
  · set t := b - a with ht
    rw [max_eq_left h.le]
    set J := Ico a b \ Ioo (-(t/4)) (t/4) with hJ
    have hJm : MeasurableSet J := measurableSet_Ico.diff measurableSet_Ioo
    have h1 : ∫⁻ y in J, ENNReal.ofReal ((t/4) ^ s) ≤ Iab s a b := by
      calc ∫⁻ y in J, ENNReal.ofReal ((t/4) ^ s) ≤ ∫⁻ y in J, wt s y := by
            refine setLIntegral_mono (wt_meas s) (fun y hy => ?_)
            apply ENNReal.ofReal_le_ofReal
            have hy' : t/4 ≤ |y| := by
              have := hy.2
              simp only [mem_Ioo, not_and_or, not_lt] at this
              rcases this with h | h
              · rw [abs_of_nonpos (by linarith)]; linarith
              · rw [abs_of_nonneg (by linarith)]; linarith
            exact Real.rpow_le_rpow (by linarith) hy' hs
        _ ≤ Iab s a b := lintegral_mono_set diff_subset
    have h2 : ENNReal.ofReal (t/2) ≤ volume J := by
      have := le_measure_diff (μ := volume) (s₁ := Ico a b) (s₂ := Ioo (-(t/4)) (t/4))
      rw [Real.volume_Ico, Real.volume_Ioo] at this
      have e : ENNReal.ofReal (b - a) - ENNReal.ofReal (t/4 - -(t/4)) = ENNReal.ofReal (t/2) := by
        rw [← ENNReal.ofReal_sub _ (by linarith)]; congr 1; rw [ht]; ring
      rw [e] at this; exact this
    rw [setLIntegral_const] at h1
    refine le_trans ?_ h1
    have e2 : (t ^ (s + 1) / (2 * 4 ^ s)) = (t/4) ^ s * (t/2) := by
      rw [Real.div_rpow h.le (by norm_num), Real.rpow_add_one h.ne']
      field_simp
    rw [e2, ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul_right h2 _

/-- upper bound for `I(a,b)` when `b - a ≤ 1` -/
lemma Iab_upper {s : ℝ} (hs : 0 ≤ s) {a b : ℝ} (hab : b - a ≤ 1) :
    Iab s a b ≤ ENNReal.ofReal ((|a| + 1) ^ s) := by
  rcases le_or_gt b a with h | h
  · rw [Iab, Ico_eq_empty (not_lt.mpr h), Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  · calc Iab s a b ≤ ∫⁻ y in Ico a b, ENNReal.ofReal ((|a| + 1) ^ s) := by
          refine setLIntegral_mono measurable_const (fun y hy => ?_)
          apply ENNReal.ofReal_le_ofReal
          have : |y| ≤ |a| + 1 := by
            have h1 := hy.1; have h2 := hy.2
            rw [abs_le]; constructor <;> cases abs_cases a <;> linarith
          exact Real.rpow_le_rpow (abs_nonneg _) this hs
      _ = ENNReal.ofReal ((|a| + 1) ^ s) * ENNReal.ofReal (b - a) := by
          rw [setLIntegral_const, Real.volume_Ico]
      _ ≤ ENNReal.ofReal ((|a| + 1) ^ s) * 1 := by
          gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hab
      _ = _ := mul_one _

/-- **moment inequality** (with the constant `2·4^s`) -/
theorem moment_ineq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g g' : Ω → ℝ} (hg : Measurable g) (hg' : Measurable g') (hlaw : P.map g = P.map g')
    {s : ℝ} (hs : 0 ≤ s) (hbd : ∀ᵐ ω ∂P, g' ω - g ω ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal ((max (g ω - g' ω) 0) ^ (s + 1)) ∂P ≤
      ENNReal.ofReal (2 * 4 ^ s) * ∫⁻ ω, ENNReal.ofReal ((|g ω| + 1) ^ s) ∂P := by
  have hc : 0 < 2 * (4:ℝ) ^ s := by positivity
  calc ∫⁻ ω, ENNReal.ofReal ((max (g ω - g' ω) 0) ^ (s + 1)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (2 * 4 ^ s) *
          ENNReal.ofReal ((max (g ω - g' ω) 0) ^ (s + 1) / (2 * 4 ^ s)) ∂P := by
        refine lintegral_congr (fun ω => ?_)
        rw [← ENNReal.ofReal_mul hc.le]; congr 1; field_simp
    _ = ENNReal.ofReal (2 * 4 ^ s) *
          ∫⁻ ω, ENNReal.ofReal ((max (g ω - g' ω) 0) ^ (s + 1) / (2 * 4 ^ s)) ∂P := by
        rw [lintegral_const_mul]
        exact ENNReal.measurable_ofReal.comp (by fun_prop)
    _ ≤ ENNReal.ofReal (2 * 4 ^ s) * ∫⁻ ω, Iab s (g' ω) (g ω) ∂P := by
        gcongr with ω; exact Iab_lower hs _ _
    _ = ENNReal.ofReal (2 * 4 ^ s) * ∫⁻ ω, Iab s (g ω) (g' ω) ∂P := by
        rw [swap_eq P hg hg' hlaw s]
    _ ≤ ENNReal.ofReal (2 * 4 ^ s) * ∫⁻ ω, ENNReal.ofReal ((|g ω| + 1) ^ s) ∂P := by
        gcongr 1
        exact lintegral_mono_ae (hbd.mono fun ω h => Iab_upper hs h)


/-! ### The counterexample law -/

section law
variable (α : ℝ)

def cc : ℝ := (α - 1) / (2 * α - 1)
def a0 : ℝ := α / (2 * α - 1)
def dens (t : ℝ) : ℝ≥0 := Real.toNNReal (cc α * α * t ^ (-α - 1))

lemma dens_meas : Measurable (dens α) := by unfold dens; fun_prop

/-- the law of `f` -/
def muF : Measure ℝ :=
  ENNReal.ofReal (a0 α) • Measure.dirac (-1) + (volume.restrict (Ioi 1)).withDensity (fun t => (dens α t : ℝ≥0∞))

variable {α} (hα : 1 < α)
include hα

lemma cc_pos : 0 < cc α := by unfold cc; apply div_pos <;> linarith
lemma a0_pos : 0 < a0 α := by unfold a0; apply div_pos <;> linarith
lemma a0_cc : a0 α + cc α = 1 := by
  unfold a0 cc; have h : 2 * α - 1 ≠ 0 := by linarith
  rw [← add_div, div_eq_one_iff_eq h]; ring

lemma val_nonneg {t : ℝ} (ht : 0 < t) (e : ℝ) : 0 ≤ cc α * α * t ^ e :=
  mul_nonneg (mul_nonneg (cc_pos hα).le (by linarith)) (Real.rpow_nonneg ht.le _)

lemma dens_eq {t : ℝ} (ht : t ∈ Ioi (1:ℝ)) : (dens α t : ℝ) = cc α * α * t ^ (-α - 1) := by
  unfold dens
  rw [Real.coe_toNNReal _ (val_nonneg hα (lt_trans one_pos ht) _)]

/-- integrability of `x^e` against the density, for `e < α` -/
lemma integrableOn_dens {e : ℝ} (he : e < α) :
    IntegrableOn (fun t => cc α * α * t ^ (e - α - 1)) (Ioi 1) :=
  ((integrableOn_Ioi_rpow_iff one_pos).mpr (by linarith)).const_mul _

lemma integral_dens {e : ℝ} (he : e < α) :
    ∫ t in Ioi (1:ℝ), cc α * α * t ^ (e - α - 1) = cc α * α / (α - e) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
  have : α - e ≠ 0 := by linarith
  have : e - α - 1 + 1 ≠ 0 := by linarith
  field_simp; ring

lemma muF_prob : IsProbabilityMeasure (muF α) := by
  constructor
  simp only [muF, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 : ∫⁻ t in Ioi (1:ℝ), (dens α t : ℝ≥0∞) = ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (cc α * α * t ^ (0 - α - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    show (Real.toNNReal _ : ℝ≥0∞) = _
    rw [zero_sub]; rfl
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_dens hα (by linarith))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact val_nonneg hα (lt_trans one_pos ht) _),
    integral_dens hα (by linarith),
    ← ENNReal.ofReal_add (a0_pos hα).le (div_nonneg (mul_nonneg (cc_pos hα).le (by linarith)) (by linarith))]
  have : cc α * α / (α - 0) = cc α := by
    rw [sub_zero, mul_div_assoc, div_self (by linarith : α ≠ 0), mul_one]
  rw [this, a0_cc hα, ENNReal.ofReal_one]

lemma integrable_dirac_fun (f : ℝ → ℝ) : Integrable f (ENNReal.ofReal (a0 α) • Measure.dirac (-1)) := by
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (integrable_const (f (-1))).congr (ae_eq_dirac f).symm

lemma integrable_wd {g : ℝ → ℝ} {e : ℝ} (he : e < α)
    (hg : ∀ t ∈ Ioi (1:ℝ), (dens α t : ℝ) * g t = cc α * α * t ^ (e - α - 1)) :
    Integrable g ((volume.restrict (Ioi 1)).withDensity (fun t => (dens α t : ℝ≥0∞))) := by
  rw [integrable_withDensity_iff_integrable_smul (dens_meas α)]
  refine (integrableOn_dens hα he).congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [hg t ht]

lemma muF_integrable_id : Integrable (fun x => x) (muF α) := by
  refine (integrable_add_measure).mpr ⟨integrable_dirac_fun hα _, integrable_wd hα (e := 1) (by linarith) ?_⟩
  intro t ht
  rw [dens_eq hα ht]
  have : (0:ℝ) < t := lt_trans one_pos ht
  rw [mul_assoc, ← Real.rpow_add_one this.ne']; ring_nf

lemma muF_mean : ∫ x, x ∂(muF α) = 0 := by
  rw [muF, integral_add_measure (integrable_dirac_fun hα _)
    (integrable_wd hα (e := 1) (by linarith) (fun t ht => by
      rw [dens_eq hα ht]; have : (0:ℝ) < t := lt_trans one_pos ht
      rw [mul_assoc, ← Real.rpow_add_one this.ne']; ring_nf))]
  rw [integral_smul_measure, integral_dirac, integral_withDensity_eq_integral_smul (dens_meas α)]
  have h2 : ∫ t in Ioi (1:ℝ), (dens α t) • t = ∫ t in Ioi (1:ℝ), cc α * α * t ^ (1 - α - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [NNReal.smul_def, smul_eq_mul]
    rw [dens_eq hα ht]; have : (0:ℝ) < t := lt_trans one_pos ht
    rw [mul_assoc, ← Real.rpow_add_one this.ne']; ring_nf
  rw [h2, integral_dens hα (by linarith), ENNReal.toReal_ofReal (a0_pos hα).le, smul_eq_mul]
  unfold a0 cc
  have : 2 * α - 1 ≠ 0 := by linarith
  have : α - 1 ≠ 0 := by linarith
  field_simp; ring

lemma muF_integrable_pow {p : ℝ} (hp0 : 0 ≤ p) (hpα : p < α) : Integrable (fun x => |x| ^ p) (muF α) := by
  refine (integrable_add_measure).mpr ⟨integrable_dirac_fun hα _, integrable_wd hα (e := p) hpα ?_⟩
  intro t ht
  rw [dens_eq hα ht]
  have : (0:ℝ) < t := lt_trans one_pos ht
  rw [abs_of_pos this, mul_assoc, ← Real.rpow_add this]; ring_nf

lemma muF_Iio : muF α (Iio (-1)) = 0 := by
  simp only [muF, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ measurableSet_Iio, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have : Iio (-1:ℝ) ∩ Ioi 1 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro h; linarith
  rw [this, Measure.restrict_empty, lintegral_zero_measure]
  simp [indicator]

lemma muF_moment_infinite {q : ℝ} (hαq : α ≤ q + 1) :
    ∫⁻ x, ENNReal.ofReal ((max x 0) ^ (q + 1)) ∂(muF α) = ∞ := by
  rw [muF, lintegral_add_measure]
  rw [lintegral_withDensity_eq_lintegral_mul _ (dens_meas α).coe_nnreal_ennreal (by fun_prop)]
  have hfun : ∀ t ∈ Ioi (1:ℝ), ((fun t => (dens α t : ℝ≥0∞)) * fun x => ENNReal.ofReal ((max x 0) ^ (q + 1))) t =
      ENNReal.ofReal (cc α * α * t ^ (q - α)) := by
    intro t ht
    have h0 : (0:ℝ) < t := lt_trans one_pos ht
    simp only [Pi.mul_apply]
    rw [show ((dens α t : ℝ≥0∞)) = ENNReal.ofReal (dens α t : ℝ) from (ENNReal.ofReal_coe_nnreal).symm,
      dens_eq hα ht, max_eq_left h0.le, ← ENNReal.ofReal_mul (val_nonneg hα h0 _),
      mul_assoc, ← Real.rpow_add h0]
    congr 2; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
  have hinf : ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (cc α * α * t ^ (q - α)) = ∞ := by
    by_contra hfin
    have hint : IntegrableOn (fun t => cc α * α * t ^ (q - α)) (Ioi 1) := by
      refine ⟨?_, ?_⟩
      · exact (ContinuousOn.aestronglyMeasurable (fun t ht => (continuousAt_const.mul
          (Real.continuousAt_rpow_const _ _ (Or.inl (lt_trans one_pos ht).ne'))).continuousWithinAt)
          measurableSet_Ioi)
      · rw [hasFiniteIntegral_iff_ofReal]
        · exact lt_top_iff_ne_top.mpr hfin
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact val_nonneg hα (lt_trans one_pos ht) _
    have h2 : IntegrableOn (fun t : ℝ => t ^ (q - α)) (Ioi 1) := by
      have h3 : IntegrableOn (fun t => (cc α * α)⁻¹ * (cc α * α * t ^ (q - α))) (Ioi 1) :=
        Integrable.const_mul hint _
      refine IntegrableOn.congr_fun h3 (fun t _ => ?_) measurableSet_Ioi
      have : cc α * α ≠ 0 := (mul_pos (cc_pos hα) (by linarith)).ne'
      rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
    have := (integrableOn_Ioi_rpow_iff one_pos).mp h2
    linarith
  rw [hinf]; simp

end law

/-- **Proposition dep:point:lp, part (b)**: for `q > p - 1` there is a mean-zero `f ∈ L^p`, bounded below
(`f ≥ -1`), such that no pair `g =d g'` on any probability space with `g - g' =d f` has `g ∈ L^q`. -/
theorem lp_fail {p q : ℝ} (hp : 1 ≤ p) (hq : p - 1 < q) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable (fun x => x) μ ∧ ∫ x, x ∂μ = 0 ∧
      Integrable (fun x => |x| ^ p) μ ∧ μ (Iio (-1)) = 0 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g g' : Ω → ℝ),
        Measurable g → Measurable g' → P.map g = P.map g' → P.map (fun ω => g ω - g' ω) = μ →
        ¬ Integrable (fun ω => |g ω| ^ q) P := by
  set α := min (q + 1) (p + 1) with hαdef
  have hpα : p < α := lt_min (by linarith) (by linarith)
  have hα1 : 1 < α := by linarith
  have hαq : α ≤ q + 1 := min_le_left _ _
  have hq0 : 0 ≤ q := by linarith
  haveI := muF_prob hα1
  refine ⟨muF α, muF_prob hα1, muF_integrable_id hα1, muF_mean hα1,
    muF_integrable_pow hα1 (by linarith) hpα, muF_Iio hα1, ?_⟩
  intro Ω _ P _ g g' hg hg' hlaw hdiff hint
  have hgg : Measurable (fun ω => g ω - g' ω) := hg.sub hg'
  -- `g' - g ≤ 1` almost surely
  have hbd : ∀ᵐ ω ∂P, g' ω - g ω ≤ 1 := by
    have h0 : P ((fun ω => g ω - g' ω) ⁻¹' Iio (-1)) = 0 := by
      rw [← Measure.map_apply hgg measurableSet_Iio, hdiff, muF_Iio hα1]
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [mem_setOf_eq, not_le] at hω
    show g ω - g' ω < -1; linarith
  have hm := moment_ineq P hg hg' hlaw hq0 hbd
  -- the left side is infinite
  have hL : ∫⁻ ω, ENNReal.ofReal ((max (g ω - g' ω) 0) ^ (q + 1)) ∂P = ∞ := by
    have := lintegral_map (μ := P) (f := fun x : ℝ => ENNReal.ofReal ((max x 0) ^ (q + 1)))
      (by fun_prop) hgg
    rw [hdiff, muF_moment_infinite hα1 hαq] at this
    exact this.symm
  -- the right side is finite
  have hR : ∫⁻ ω, ENNReal.ofReal ((|g ω| + 1) ^ q) ∂P < ∞ := by
    have hfin : ∫⁻ ω, ENNReal.ofReal (|g ω| ^ q) ∂P < ∞ := by
      have := hint.hasFiniteIntegral
      rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => by positivity)] at this
    have hpt : ∀ ω, ENNReal.ofReal ((|g ω| + 1) ^ q) ≤
        ENNReal.ofReal (2 ^ q) * (ENNReal.ofReal (|g ω| ^ q) + 1) := by
      intro ω
      have hm1 : |g ω| + 1 ≤ 2 * max |g ω| 1 := by
        have := le_max_left |g ω| 1; have := le_max_right |g ω| 1; linarith
      have h1 : (|g ω| + 1) ^ q ≤ (2 * max |g ω| 1) ^ q :=
        Real.rpow_le_rpow (by positivity) hm1 hq0
      have h2 : (2 * max |g ω| 1) ^ q = 2 ^ q * (max |g ω| 1) ^ q :=
        Real.mul_rpow (by norm_num) (by positivity)
      have h3 : (max |g ω| 1) ^ q ≤ |g ω| ^ q + 1 := by
        rcases le_total |g ω| 1 with h | h
        · rw [max_eq_right h, Real.one_rpow]; have := Real.rpow_nonneg (abs_nonneg (g ω)) q; linarith
        · rw [max_eq_left h]; linarith
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [h2] at h1
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 ^ q)
      linarith
    calc ∫⁻ ω, ENNReal.ofReal ((|g ω| + 1) ^ q) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ q) * (ENNReal.ofReal (|g ω| ^ q) + 1) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (2 ^ q) * (∫⁻ ω, ENNReal.ofReal (|g ω| ^ q) ∂P + 1) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right _ measurable_const]
          simp
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.one_lt_top⟩)
  rw [hL] at hm
  exact absurd (lt_of_le_of_lt hm (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)) (lt_irrefl _)

end DepPointLp

#print axioms DepPointLp.lp_fail
#print axioms DepPointLp.moment_ineq

/-- The quantifier in the universal guarantee cannot be moved inside the
biconditional. Even at p = q = 1 the zero loss has such a decomposition. -/
theorem DepPointLp.zero_loss_refutes_pointwise_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    MemLp (fun _ : Ω => (0 : ℝ)) 1 P ∧
    (∫ _ : Ω, (0 : ℝ) ∂P) = 0 ∧
    (∃ g g' : Ω → ℝ, Measurable g ∧ Measurable g' ∧
      P.map g = P.map g' ∧ P.map (fun ω => g ω - g' ω) = P.map (fun _ => 0) ∧
      MemLp g 1 P) ∧ ¬ (1 : ℝ) ≤ 1 - 1 := by
  refine ⟨memLp_const 0, by simp, ?_, by norm_num⟩
  refine ⟨fun _ => 0, fun _ => 0, measurable_const, measurable_const, rfl, ?_, memLp_const 0⟩
  simp

#print axioms DepPointLp.zero_loss_refutes_pointwise_iff
