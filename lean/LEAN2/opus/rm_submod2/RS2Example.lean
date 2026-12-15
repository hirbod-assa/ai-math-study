import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Filter Set
open scoped Topology ENNReal

set_option linter.unusedSectionVars false

namespace RmSubmodEx

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! Definitions, on `L^∞ = Lp ℝ ∞ μ` over a probability space. -/

def Atomless (μ : Measure Ω) : Prop :=
  ∀ A, MeasurableSet A → 0 < μ A → ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ μ B < μ A

def CashAdditive (f : Lp ℝ ∞ μ → ℝ) : Prop :=
  ∀ X (m : ℝ), f (X + Lp.const ∞ μ m) = f X + m

/-- Law invariance: equal laws (push-forward measures) give equal values. -/
def LawInvariant (f : Lp ℝ ∞ μ → ℝ) : Prop :=
  ∀ X Y : Lp ℝ ∞ μ, μ.map X = μ.map Y → f X = f Y

/-- `f` dominates `g`: `f ≥ g` on all of `L^∞`. -/
def Dominates (f g : Lp ℝ ∞ μ → ℝ) : Prop := ∀ X, g X ≤ f X

noncomputable def phi (u : ℝ) : ℝ := if |u| ≤ 1 then (1 - u ^ 2) ^ 3 else 0
noncomputable def sigma (y : ℝ) : ℝ := phi (2 * (y + 1))
noncomputable def kappa1 (s : ℝ) : ℝ := phi (s / (2 / 10))
noncomputable def kappa2 (s : ℝ) : ℝ := phi ((s - 1 / 2) / (2 / 10))

/-- entropic risk `ρ(X) = log E e^X` -/
noncomputable def rho (X : Lp ℝ ∞ μ) : ℝ := Real.log (∫ ω, Real.exp (X ω) ∂μ)
/-- `S(X) = E σ(X - ρ(X))` -/
noncomputable def score (X : Lp ℝ ∞ μ) : ℝ := ∫ ω, sigma (X ω - rho X) ∂μ
/-- `f_κ = ρ + 10^{-5} κ(S)` -/
noncomputable def fk (κ : ℝ → ℝ) (X : Lp ℝ ∞ μ) : ℝ := rho X + (1 / 100000) * κ (score X)

/-! Real-variable facts. -/

lemma phi_eq (u : ℝ) : phi u = (max 0 (1 - u ^ 2)) ^ 3 := by
  unfold phi
  split_ifs with h
  · rw [max_eq_right]
    have := sq_abs u
    nlinarith [abs_nonneg u]
  · rw [max_eq_left]
    · simp
    · push Not at h
      have := sq_abs u
      nlinarith [abs_nonneg u]

lemma phi_nonneg (u : ℝ) : 0 ≤ phi u := by
  rw [phi_eq]; exact pow_nonneg (le_max_left _ _) _

lemma continuous_phi : Continuous phi := by
  have : phi = fun u => (max 0 (1 - u ^ 2)) ^ 3 := funext phi_eq
  rw [this]; fun_prop

lemma continuous_sigma : Continuous sigma := by
  unfold sigma; exact continuous_phi.comp (by fun_prop)

lemma phi_of_one_lt {u : ℝ} (h : 1 < |u|) : phi u = 0 := by
  unfold phi; simp only [not_le.mpr h, ite_false]

/-- `κ₁` and `κ₂` have disjoint supports, so their maximum is their sum. -/
lemma max_kappa (s : ℝ) : max (kappa1 s) (kappa2 s) = kappa1 s + kappa2 s := by
  by_cases h : |s / (2 / 10)| ≤ 1
  · have h2 : kappa2 s = 0 := by
      apply phi_of_one_lt
      rw [abs_le] at h
      rw [lt_abs]; right; linarith
    rw [h2, add_zero]; exact max_eq_left (phi_nonneg _)
  · have h1 : kappa1 s = 0 := phi_of_one_lt (not_le.mp h)
    rw [h1, zero_add]; exact max_eq_right (phi_nonneg _)

/-! L^∞ facts. -/

lemma ae_abs_le (X : Lp ℝ ∞ μ) : ∃ C, ∀ᵐ ω ∂μ, |X ω| ≤ C := by
  have hfin : eLpNormEssSup X μ ≠ ∞ := by
    have := (Lp.memLp X).eLpNorm_lt_top
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable X)] at this
    exact lt_top_iff_ne_top.mp this
  refine ⟨(eLpNormEssSup X μ).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑X) (μ := μ)] with ω h
  rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal hfin, ofReal_norm]
  exact h

lemma integrable_exp (X : Lp ℝ ∞ μ) : Integrable (fun ω => Real.exp (X ω)) μ := by
  obtain ⟨C, hC⟩ := ae_abs_le X
  refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable X)) (Real.exp C) ?_
  filter_upwards [hC] with ω h
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans h)

lemma integral_exp_pos (X : Lp ℝ ∞ μ) : 0 < ∫ ω, Real.exp (X ω) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => (Real.exp_pos _).le) (integrable_exp X)]
  have : Function.support (fun ω => Real.exp (X ω)) = univ := by
    ext ω; simp [(Real.exp_pos _).ne']
  rw [this, measure_univ]; exact one_pos

lemma rho_add_const (X : Lp ℝ ∞ μ) (m : ℝ) : rho (X + Lp.const ∞ μ m) = rho X + m := by
  unfold rho
  have : ∫ ω, Real.exp ((X + Lp.const ∞ μ m) ω) ∂μ = Real.exp m * ∫ ω, Real.exp (X ω) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add X (Lp.const ∞ μ m), Lp.coeFn_const ∞ μ m] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Function.const_apply, Real.exp_add, mul_comm]
  rw [this, Real.log_mul (Real.exp_pos m).ne' (integral_exp_pos X).ne', Real.log_exp, add_comm]

lemma score_add_const (X : Lp ℝ ∞ μ) (m : ℝ) : score (X + Lp.const ∞ μ m) = score X := by
  unfold score
  rw [rho_add_const]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add X (Lp.const ∞ μ m), Lp.coeFn_const ∞ μ m] with ω h1 h2
  rw [h1, Pi.add_apply, h2, Function.const_apply]
  congr 1; ring

theorem fk_cashAdditive (κ : ℝ → ℝ) : CashAdditive (fk (μ := μ) κ) := by
  intro X m
  unfold fk
  rw [rho_add_const, score_add_const]; ring

theorem rho_cashAdditive : CashAdditive (rho (μ := μ)) := rho_add_const

theorem rho_monotone : Monotone (rho (μ := μ)) := by
  intro X Y h
  unfold rho
  apply Real.log_le_log (integral_exp_pos X)
  apply integral_mono_ae (integrable_exp X) (integrable_exp Y)
  filter_upwards [(Lp.coeFn_le X Y).mpr h] with ω hω
  exact Real.exp_le_exp.mpr hω

lemma integral_comp_of_map_eq {X Y : Lp ℝ ∞ μ} (h : μ.map X = μ.map Y) {g : ℝ → ℝ}
    (hg : Continuous g) : ∫ ω, g (X ω) ∂μ = ∫ ω, g (Y ω) ∂μ := by
  rw [← integral_map (Lp.aestronglyMeasurable X).aemeasurable hg.aestronglyMeasurable, h,
    integral_map (Lp.aestronglyMeasurable Y).aemeasurable hg.aestronglyMeasurable]

theorem fk_lawInvariant (κ : ℝ → ℝ) : LawInvariant (fk (μ := μ) κ) := by
  intro X Y h
  have hr : rho X = rho Y := by
    unfold rho; rw [integral_comp_of_map_eq h Real.continuous_exp]
  have hs : score X = score Y := by
    unfold score
    rw [integral_comp_of_map_eq h (g := fun x => sigma (x - rho X))
      (continuous_sigma.comp (by fun_prop)), hr]
  unfold fk; rw [hr, hs]

/-- The maximum of `f₁` and `f₂` is the single perturbation by `κ₁ + κ₂`. -/
theorem max_f_eq (X : Lp ℝ ∞ μ) :
    max (fk kappa1 X) (fk kappa2 X) = fk (fun s => kappa1 s + kappa2 s) X := by
  unfold fk
  rw [max_add_add_left, ← mul_max_of_nonneg _ _ (by norm_num), max_kappa]

/-! Neither dominates the other. -/

lemma f_zero : fk (μ := μ) kappa1 0 = 1 / 100000 ∧ fk (μ := μ) kappa2 0 = 0 := by
  have hr : rho (0 : Lp ℝ ∞ μ) = 0 := by
    unfold rho
    have : ∫ ω, Real.exp ((0 : Lp ℝ ∞ μ) ω) ∂μ = ∫ _ω, (1 : ℝ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ ∞ μ] with ω h
      rw [h]; simp
    rw [this]; simp
  have hs : score (0 : Lp ℝ ∞ μ) = 0 := by
    unfold score
    rw [hr]
    have : ∫ ω, sigma ((0 : Lp ℝ ∞ μ) ω - 0) ∂μ = ∫ _ω, sigma 0 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ ∞ μ] with ω h
      rw [h]; simp
    rw [this]
    simp only [integral_const, probReal_univ, one_smul]
    unfold sigma; apply phi_of_one_lt; norm_num
  unfold fk
  rw [hr, hs]
  constructor
  · simp [kappa1, phi]
  · have : kappa2 0 = 0 := phi_of_one_lt (by norm_num [abs_div])
    rw [this]; simp

/-- Two-valued variable: `u` on `B`, `v` off `B`. -/
noncomputable def twoVal {B : Set Ω} (hB : MeasurableSet B) (u v : ℝ) : Lp ℝ ∞ μ :=
  indicatorConstLp ∞ hB (measure_ne_top μ B) u +
    indicatorConstLp ∞ hB.compl (measure_ne_top μ Bᶜ) v

lemma integral_twoVal {B : Set Ω} (hB : MeasurableSet B) (u v : ℝ) (g : ℝ → ℝ) :
    ∫ ω, g ((twoVal (μ := μ) hB u v) ω) ∂μ = μ.real B * g u + (1 - μ.real B) * g v := by
  have : (fun ω => g ((twoVal (μ := μ) hB u v) ω)) =ᵐ[μ]
      fun ω => B.indicator (fun _ => g u) ω + Bᶜ.indicator (fun _ => g v) ω := by
    filter_upwards [Lp.coeFn_add (indicatorConstLp ∞ hB (measure_ne_top μ B) u)
      (indicatorConstLp ∞ hB.compl (measure_ne_top μ Bᶜ) v),
      indicatorConstLp_coeFn (p := ∞) (hs := hB) (hμs := measure_ne_top μ B) (c := u),
      indicatorConstLp_coeFn (p := ∞) (hs := hB.compl) (hμs := measure_ne_top μ Bᶜ) (c := v)]
      with ω h1 h2 h3
    simp only [twoVal]
    rw [h1, Pi.add_apply, h2, h3]
    by_cases hω : ω ∈ B <;> simp [hω]
  rw [integral_congr_ae this, integral_add ((integrable_const _).indicator hB)
    ((integrable_const _).indicator hB.compl), integral_indicator_const _ hB,
    integral_indicator_const _ hB.compl, probReal_compl_eq_one_sub hB, smul_eq_mul, smul_eq_mul]

lemma exists_witness (hat : Atomless μ) :
    ∃ X : Lp ℝ ∞ μ, fk kappa1 X = 0 ∧ fk kappa2 X = 1 / 100000 := by
  -- a set of probability in [1/2, 1)
  obtain ⟨A, -, hAm, hA0, hA1⟩ := hat univ MeasurableSet.univ (by simp)
  rw [measure_univ] at hA1
  have ha0 : 0 < μ.real A := ENNReal.toReal_pos hA0.ne' (measure_ne_top μ A)
  have ha1 : μ.real A < 1 := by
    have := (ENNReal.toReal_lt_toReal (measure_ne_top μ A) ENNReal.one_ne_top).mpr hA1
    simpa [measureReal_def] using this
  obtain ⟨B, hBm, hb1, hb2⟩ : ∃ B, MeasurableSet B ∧ 1 / 2 ≤ μ.real B ∧ μ.real B < 1 := by
    by_cases h : 1 / 2 ≤ μ.real A
    · exact ⟨A, hAm, h, ha1⟩
    · refine ⟨Aᶜ, hAm.compl, ?_, ?_⟩ <;> rw [probReal_compl_eq_one_sub hAm] <;> linarith
  set b := μ.real B with hb
  -- a level y in [-1,-1/2] with σ y = 1/(2b)
  have hsig1 : sigma (-1) = 1 := by simp [sigma, phi]
  have hsig2 : sigma (-1 / 2) = 0 := by norm_num [sigma, phi]
  obtain ⟨y, hyI, hy⟩ : 1 / (2 * b) ∈ sigma '' Icc (-1) (-1 / 2) := by
    apply intermediate_value_Icc' (by norm_num) continuous_sigma.continuousOn
    rw [hsig1, hsig2]
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; linarith
  have hey : Real.exp y < 1 := Real.exp_lt_one_iff.mpr (by linarith [hyI.2])
  set w := (1 - b * Real.exp y) / (1 - b) with hw
  have hw1 : 1 < w := by
    rw [hw, one_lt_div (by linarith)]
    nlinarith [Real.exp_pos y]
  set z := Real.log w with hz
  have hz0 : 0 < z := Real.log_pos hw1
  have hσz : sigma z = 0 := by
    unfold sigma; apply phi_of_one_lt
    rw [lt_abs]; left; linarith
  refine ⟨twoVal hBm y z, ?_⟩
  have hr : rho (twoVal (μ := μ) hBm y z) = 0 := by
    unfold rho
    rw [integral_twoVal hBm y z Real.exp, ← hb, hz, Real.exp_log (by linarith), hw]
    rw [mul_div_cancel₀ _ (by linarith : (1 - b) ≠ 0)]
    simp
  have hs : score (twoVal (μ := μ) hBm y z) = 1 / 2 := by
    unfold score
    rw [hr]
    simp only [sub_zero]
    rw [integral_twoVal hBm y z sigma, ← hb, hy, hσz, mul_zero, add_zero]
    field_simp
  unfold fk
  rw [hr, hs]
  constructor
  · have : kappa1 (1 / 2) = 0 := phi_of_one_lt (by norm_num [abs_div])
    rw [this]; simp
  · simp [kappa2, phi]

/-- Structural part of the example in `rm:submod:thm`. -/
theorem rm_submod_example_structural (hat : Atomless μ) :
    LawInvariant (fk (μ := μ) kappa1) ∧ LawInvariant (fk (μ := μ) kappa2) ∧
    CashAdditive (fk (μ := μ) kappa1) ∧ CashAdditive (fk (μ := μ) kappa2) ∧
    ¬ Dominates (fk (μ := μ) kappa1) (fk kappa2) ∧ ¬ Dominates (fk (μ := μ) kappa2) (fk kappa1) ∧
    (∀ X : Lp ℝ ∞ μ, max (fk kappa1 X) (fk kappa2 X) = fk (fun s => kappa1 s + kappa2 s) X) := by
  refine ⟨fk_lawInvariant _, fk_lawInvariant _, fk_cashAdditive _, fk_cashAdditive _, ?_, ?_,
    max_f_eq⟩
  · intro hd
    obtain ⟨X, h1, h2⟩ := exists_witness hat
    have := hd X
    rw [h1, h2] at this
    norm_num at this
  · intro hd
    have := hd 0
    rw [f_zero.1, f_zero.2] at this
    norm_num at this

end RmSubmodEx

#print axioms RmSubmodEx.rm_submod_example_structural
#print axioms RmSubmodEx.rho_monotone
#print axioms RmSubmodEx.rho_cashAdditive
