import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RmSubmod

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Atomless measure in the measure-theoretic sense. -/
def Atomless (μ : Measure Ω) : Prop :=
  ∀ A, MeasurableSet A → 0 < μ A → ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ μ B < μ A

def CashAdditive (f : Lp ℝ ∞ μ → ℝ) : Prop :=
  ∀ X (m : ℝ), f (X + Lp.const ∞ μ m) = f X + m

def IsRiskMeasure (f : Lp ℝ ∞ μ → ℝ) : Prop := Monotone f ∧ CashAdditive f

def Submodular (f : Lp ℝ ∞ μ → ℝ) : Prop := ∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y

def HasGateauxGradient (f : Lp ℝ ∞ μ → ℝ) (Z : Lp ℝ ∞ μ) (q : Lp ℝ 1 μ) : Prop :=
  ∀ H : Lp ℝ ∞ μ, Tendsto (fun t : ℝ => (f (Z + t • H) - f Z) / t) (𝓝[≠] 0)
    (𝓝 (∫ ω, q ω * H ω ∂μ))

lemma intL1 (q : Lp ℝ 1 μ) : Integrable (fun ω => q ω) μ :=
  memLp_one_iff_integrable.1 (Lp.memLp q)

lemma pair_add (q : Lp ℝ 1 μ) (H K : Lp ℝ ∞ μ) :
    ∫ ω, q ω * (H + K) ω ∂μ = ∫ ω, q ω * H ω ∂μ + ∫ ω, q ω * K ω ∂μ := by
  have iH : Integrable (fun ω => q ω * H ω) μ := (intL1 q).mul_of_top_left (Lp.memLp H)
  have iK : Integrable (fun ω => q ω * K ω) μ := (intL1 q).mul_of_top_left (Lp.memLp K)
  rw [← integral_add iH iK]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add H K] with ω h
  rw [h, Pi.add_apply, mul_add]

lemma pair_neg (q : Lp ℝ 1 μ) (H : Lp ℝ ∞ μ) :
    ∫ ω, q ω * (-H) ω ∂μ = -∫ ω, q ω * H ω ∂μ := by
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg H] with ω h
  rw [h, Pi.neg_apply, mul_neg]

lemma pair_indicator (q : Lp ℝ 1 μ) {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω, q ω * (indicatorConstLp ∞ hA (measure_ne_top μ A) (1 : ℝ)) ω ∂μ = ∫ ω in A, q ω ∂μ := by
  rw [← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := ∞) (hs := hA) (hμs := measure_ne_top μ A)
    (c := (1 : ℝ))] with ω h
  rw [h]
  by_cases hω : ω ∈ A <;> simp [hω]

lemma pair_const_one (q : Lp ℝ 1 μ) :
    ∫ ω, q ω * (Lp.const ∞ μ (1 : ℝ)) ω ∂μ = ∫ ω, q ω ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const ∞ μ (1 : ℝ)] with ω h
  rw [h]; simp

lemma smul_const_one (t : ℝ) : t • Lp.const ∞ μ (1 : ℝ) = Lp.const ∞ μ t := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul t (Lp.const ∞ μ (1 : ℝ)), Lp.coeFn_const ∞ μ (1 : ℝ),
    Lp.coeFn_const ∞ μ t] with ω h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]; simp

/-- Cash additivity forces a Gateaux gradient to have mean one. -/
lemma integral_gradient_eq_one {f : Lp ℝ ∞ μ → ℝ} (hc : CashAdditive f) {Z : Lp ℝ ∞ μ}
    {q : Lp ℝ 1 μ} (hq : HasGateauxGradient f Z q) : ∫ ω, q ω ∂μ = 1 := by
  have h := hq (Lp.const ∞ μ (1 : ℝ))
  rw [pair_const_one] at h
  have h1 : Tendsto (fun t : ℝ => (f (Z + t • Lp.const ∞ μ (1 : ℝ)) - f Z) / t) (𝓝[≠] 0)
      (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [smul_const_one, hc, add_sub_cancel_left, div_self ht]
  exact tendsto_nhds_unique h h1

/-- Crossings of a submodular maximum of two cash-additive functionals are tangential:
the general necessary condition of `rm:submod:thm` (only cash additivity is used). -/
theorem gradients_eq_of_max_submodular (hat : Atomless μ) {f₁ f₂ : Lp ℝ ∞ μ → ℝ}
    (hc₁ : CashAdditive f₁) (hc₂ : CashAdditive f₂)
    (hM : Submodular (fun X => max (f₁ X) (f₂ X))) {Z : Lp ℝ ∞ μ} (hZ : f₁ Z = f₂ Z)
    {q₁ q₂ : Lp ℝ 1 μ} (hq₁ : HasGateauxGradient f₁ Z q₁) (hq₂ : HasGateauxGradient f₂ Z q₂) :
    q₁ = q₂ := by
  have m₁ := integral_gradient_eq_one hc₁ hq₁
  have m₂ := integral_gradient_eq_one hc₂ hq₂
  set d : Ω → ℝ := fun ω => q₁ ω - q₂ ω with hd_def
  have hdi : Integrable d μ := (intL1 q₁).sub (intL1 q₂)
  have hdm : Measurable d :=
    ((Lp.stronglyMeasurable q₁).sub (Lp.stronglyMeasurable q₂)).measurable
  have hd0 : ∫ ω, d ω ∂μ = 0 := by
    rw [hd_def, integral_sub (intL1 q₁) (intL1 q₂), m₁, m₂, sub_self]
  set P : Set Ω := {ω | 0 < d ω} with hP_def
  have hPm : MeasurableSet P := measurableSet_lt measurable_const hdm
  by_cases hP : μ P = 0
  · -- then d ≤ 0 a.e. and has mean zero, so d = 0 a.e.
    have hle : ∀ᵐ ω ∂μ, 0 ≤ -d ω := by
      have : ∀ᵐ ω ∂μ, ω ∉ P := measure_eq_zero_iff_ae_notMem.mp hP
      filter_upwards [this] with ω hω
      simp only [hP_def, mem_ofPred_eq, not_lt] at hω
      linarith
    have hz : (fun ω => -d ω) =ᵐ[μ] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae hle hdi.neg, integral_neg, hd0, neg_zero]
    apply Lp.ext
    filter_upwards [hz] with ω h
    simp only [Pi.zero_apply, neg_eq_zero, hd_def] at h
    linarith
  exfalso
  obtain ⟨B, hBP, hBm, hB0, hBlt⟩ := hat P hPm (pos_iff_ne_zero.mpr hP)
  set A₁ := B
  set A₂ := P \ B
  have hA₂m : MeasurableSet A₂ := hPm.diff hBm
  have hA₂0 : 0 < μ A₂ := by
    rw [measure_sdiff hBP hBm.nullMeasurableSet (measure_ne_top μ B)]
    exact tsub_pos_of_lt hBlt
  have hdisj : Disjoint A₁ A₂ := disjoint_sdiff_right
  -- positive masses of d on A₁ and A₂
  have hpos : ∀ A ⊆ P, MeasurableSet A → 0 < μ A → 0 < ∫ ω in A, d ω ∂μ := by
    intro A hAP hAm hA0
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hdi.integrableOn]
    · have : Function.support d ∩ A = A := by
        apply inter_eq_right.mpr
        intro ω hω
        exact ne_of_gt (hAP hω)
      rw [this]; exact hA0
    · filter_upwards [ae_restrict_mem hAm] with ω hω
      exact le_of_lt (hAP hω)
  have δ₁ := hpos A₁ hBP hBm hB0
  have δ₂ := hpos A₂ sdiff_subset hA₂m hA₂0
  rw [hd_def, integral_sub (intL1 q₁).integrableOn (intL1 q₂).integrableOn]
    at δ₁ δ₂
  -- test directions
  set p : Lp ℝ ∞ μ := indicatorConstLp ∞ hBm (measure_ne_top μ A₁) (1 : ℝ)
  set r : Lp ℝ ∞ μ := indicatorConstLp ∞ hA₂m (measure_ne_top μ A₂) (1 : ℝ)
  set M : Lp ℝ ∞ μ → ℝ := fun X => max (f₁ X) (f₂ X)
  set a : Lp ℝ 1 μ → Lp ℝ ∞ μ → ℝ := fun q H => ∫ ω, q ω * H ω ∂μ
  have slope : ∀ H, Tendsto (fun t : ℝ => (M (Z + t • H) - M Z) / t) (𝓝[>] 0)
      (𝓝 (max (a q₁ H) (a q₂ H))) := by
    intro H
    have l₁ := tendsto_nhdsWithin_mono_left (fun x (hx : x ∈ Ioi (0:ℝ)) => ne_of_gt hx) (hq₁ H)
    have l₂ := tendsto_nhdsWithin_mono_left (fun x (hx : x ∈ Ioi (0:ℝ)) => ne_of_gt hx) (hq₂ H)
    refine (l₁.max l₂).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [M]
    rw [← hZ, max_self, max_div_div_right ht.le, max_sub_sub_right]
  -- lattice identities
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (M (Z + t • p) - M Z) / t + (M (Z + t • (-r)) - M Z) / t ≤
        (M (Z + t • (p - r)) - M Z) / t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsup : (Z + t • (p - r)) ⊔ Z = Z + t • p := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sup (Z + t • (p - r)) Z, Lp.coeFn_add Z (t • (p - r)),
        Lp.coeFn_smul t (p - r), Lp.coeFn_sub p r, Lp.coeFn_add Z (t • p), Lp.coeFn_smul t p,
        indicatorConstLp_coeFn (p := ∞) (hs := hBm) (hμs := measure_ne_top μ A₁) (c := (1:ℝ)),
        indicatorConstLp_coeFn (p := ∞) (hs := hA₂m) (hμs := measure_ne_top μ A₂) (c := (1:ℝ))]
        with ω e1 e2 e3 e4 e5 e6 e7 e8
      rw [e1, Pi.sup_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, Pi.sub_apply, e5,
        Pi.add_apply, e6, Pi.smul_apply, e7, e8]
      by_cases h1 : ω ∈ A₁
      · have h2 : ω ∉ A₂ := fun h => hdisj.ne_of_mem h1 h rfl
        simp only [indicator_of_mem h1, indicator_of_notMem h2, smul_eq_mul]
        rw [max_eq_left (by nlinarith)]; ring
      · by_cases h2 : ω ∈ A₂
        · simp only [indicator_of_mem h2, indicator_of_notMem h1, smul_eq_mul]
          rw [max_eq_right (by nlinarith)]; ring
        · simp only [indicator_of_notMem h2, indicator_of_notMem h1, smul_eq_mul]
          simp
    have hinf : (Z + t • (p - r)) ⊓ Z = Z + t • (-r) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_inf (Z + t • (p - r)) Z, Lp.coeFn_add Z (t • (p - r)),
        Lp.coeFn_smul t (p - r), Lp.coeFn_sub p r, Lp.coeFn_add Z (t • (-r)),
        Lp.coeFn_smul t (-r), Lp.coeFn_neg r,
        indicatorConstLp_coeFn (p := ∞) (hs := hBm) (hμs := measure_ne_top μ A₁) (c := (1:ℝ)),
        indicatorConstLp_coeFn (p := ∞) (hs := hA₂m) (hμs := measure_ne_top μ A₂) (c := (1:ℝ))]
        with ω e1 e2 e3 e4 e5 e6 e9 e7 e8
      rw [e1, Pi.inf_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, Pi.sub_apply, e5,
        Pi.add_apply, e6, Pi.smul_apply, e9, Pi.neg_apply, e7, e8]
      by_cases h1 : ω ∈ A₁
      · have h2 : ω ∉ A₂ := fun h => hdisj.ne_of_mem h1 h rfl
        simp only [indicator_of_mem h1, indicator_of_notMem h2, smul_eq_mul]
        rw [min_eq_right (by nlinarith)]; simp
      · by_cases h2 : ω ∈ A₂
        · simp only [indicator_of_mem h2, indicator_of_notMem h1, smul_eq_mul]
          rw [min_eq_left (by nlinarith)]; ring
        · simp only [indicator_of_notMem h2, indicator_of_notMem h1, smul_eq_mul]
          simp
    have hh := hM (Z + t • (p - r)) Z
    rw [hsup, hinf] at hh
    rw [← add_div, div_le_div_iff_of_pos_right ht]
    change M (Z + t • p) + M (Z + t • (-r)) ≤ _ at hh
    linarith
  have hlim := le_of_tendsto_of_tendsto ((slope p).add (slope (-r))) (slope (p - r)) hev
  have ep : ∀ q, a q p = ∫ ω in A₁, q ω ∂μ := fun q => pair_indicator q hBm
  have er : ∀ q, a q r = ∫ ω in A₂, q ω ∂μ := fun q => pair_indicator q hA₂m
  have eneg : ∀ q, a q (-r) = -a q r := fun q => pair_neg q r
  have esub : ∀ q, a q (p - r) = a q p - a q r := by
    intro q
    simp only [a]
    rw [show p - r = p + -r from sub_eq_add_neg p r, pair_add, pair_neg]
    ring
  rw [esub, esub, eneg, eneg, ep, ep, er, er] at hlim
  rcases le_total (∫ ω in A₁, q₁ ω ∂μ) (∫ ω in A₁, q₂ ω ∂μ) with h | h
  · linarith
  rw [max_eq_left h] at hlim
  rcases le_total (-∫ ω in A₂, q₁ ω ∂μ) (-∫ ω in A₂, q₂ ω ∂μ) with h' | h'
  · rw [max_eq_right h'] at hlim
    have := le_max_left (∫ ω in A₁, q₁ ω ∂μ - ∫ ω in A₂, q₁ ω ∂μ)
      (∫ ω in A₁, q₂ ω ∂μ - ∫ ω in A₂, q₂ ω ∂μ)
    have := le_max_right (∫ ω in A₁, q₁ ω ∂μ - ∫ ω in A₂, q₁ ω ∂μ)
      (∫ ω in A₁, q₂ ω ∂μ - ∫ ω in A₂, q₂ ω ∂μ)
    rcases max_choice (∫ ω in A₁, q₁ ω ∂μ - ∫ ω in A₂, q₁ ω ∂μ)
      (∫ ω in A₁, q₂ ω ∂μ - ∫ ω in A₂, q₂ ω ∂μ) with hm | hm <;> rw [hm] at hlim <;> linarith
  · linarith

/-- The converse part of `rm:submod:thm` for risk measures (monotone, cash-additive). -/
theorem rm_submod_converse (hat : Atomless μ) {f₁ f₂ : Lp ℝ ∞ μ → ℝ}
    (h₁ : IsRiskMeasure f₁) (h₂ : IsRiskMeasure f₂)
    (hM : Submodular (fun X => max (f₁ X) (f₂ X))) {Z : Lp ℝ ∞ μ} (hZ : f₁ Z = f₂ Z)
    {q₁ q₂ : Lp ℝ 1 μ} (hq₁ : HasGateauxGradient f₁ Z q₁) (hq₂ : HasGateauxGradient f₂ Z q₂) :
    q₁ = q₂ :=
  gradients_eq_of_max_submodular hat h₁.2 h₂.2 hM hZ hq₁ hq₂

end RmSubmod

#print axioms RmSubmod.gradients_eq_of_max_submodular
#print axioms RmSubmod.rm_submod_converse
