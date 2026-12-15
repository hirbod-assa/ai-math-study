/-
eq:rdu:cor. At the reference price, a constant demand is optimal when
the concave envelope is the identity, and a jackpot demand is optimal
when the weighting itself is concave. We check the one-agent inequalities
in (i) and (ii), normalising total wealth to 1. S is the weak survival
over unit layer time and its mean is the expected payoff. The feasible
budget cases use the constant and jackpot survival functions directly.
The equilibrium theorems use EqBase's strict survival and actual measurable
allocations at price μ, for any positive constant x. IsEquilibriumAtReference
requires market clearing, affordability and utility maximisation. The
positive H-RDU utility factor cancels from each comparison. Part (iii)
and the identification of beta=0 with the identity envelope remain open.
-/
import EqBase
import EqAtomless
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Filter EqBase
open scoped ENNReal
namespace EqRduCor

theorem identity_envelope {T : Type*} [MeasurableSpace T]
    (ν : Measure T) (w : ℝ → ℝ) (s : T → ℝ) (b : ℝ)
    (hdom : ∀ p ∈ Icc 0 1, w p ≤ p) (hS : ∀ᵐ t ∂ν, s t ∈ Icc 0 1)
    (hi : Integrable s ν) (hwi : Integrable (w ∘ s) ν)
    (hbudget : (∫ t, s t ∂ν) ≤ b) :
    (∫ t, w (s t) ∂ν) ≤ b := by
  exact (integral_mono_ae hwi hi (hS.mono fun _ ht => hdom _ ht)).trans hbudget

theorem concave_weighting {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (w : ℝ → ℝ)
    (s : T → ℝ) (b : ℝ)
    (hc : ConcaveOn ℝ (Icc 0 1) w) (hcont : ContinuousOn w (Icc 0 1))
    (hm : Monotone w) (hS : ∀ᵐ t ∂ν, s t ∈ Icc 0 1)
    (hi : Integrable s ν) (hwi : Integrable (w ∘ s) ν)
    (hbudget : (∫ t, s t ∂ν) ≤ b) :
    (∫ t, w (s t) ∂ν) ≤ ∫ _ : T, w b ∂ν := by
  have hh := hc.le_map_integral hcont isClosed_Icc hS hi hwi
  simpa using hh.trans (hm hbudget)

#print axioms identity_envelope
#print axioms concave_weighting

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {w : ℝ → ℝ} {x : ℝ}

private lemma w_nonneg (hw : IsWeight w) {s : ℝ} (hs : s ∈ Icc 0 1) : 0 ≤ w s :=
  hw.zero ▸ hw.mono (by simp) hs hs.1

private lemma w_le_one (hw : IsWeight w) {s : ℝ} (hs : s ∈ Icc 0 1) : w s ≤ 1 :=
  hw.one ▸ hw.mono hs (by simp) hs.2

def IsEquilibriumAtReference {n : ℕ} (μ : Measure Ω) (w : ℝ → ℝ) (x : ℝ)
    (xi Y : Fin n → Ω → ℝ) : Prop :=
  IsAlloc (fun _ => x) Y ∧ ∀ i,
    (∫ ω, Y i ω ∂μ) ≤ (∫ ω, xi i ω ∂μ) ∧
    ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ x) →
      (∫ ω, Z ω ∂μ) ≤ (∫ ω, xi i ω ∂μ) → rho μ w Z ≤ rho μ w (Y i)

lemma alloc_bound {n : ℕ} {xi : Fin n → Ω → ℝ}
    (hxi : IsAlloc (fun _ => x) xi) (i : Fin n) (ω : Ω) : xi i ω ≤ x := by
  change xi i ω ≤ (fun _ : Ω => x) ω
  rw [← hxi.2.2 ω]
  exact Finset.single_le_sum (fun j _ => hxi.2.1 j ω) (Finset.mem_univ _)

theorem constant_equilibrium {n : ℕ} (hw : IsWeight w)
    (hdom : ∀ p ∈ Icc 0 1, w p ≤ p) {xi : Fin n → Ω → ℝ}
    (hxi : IsAlloc (fun _ => x) xi) :
    IsEquilibriumAtReference μ w x xi (fun i _ => ∫ ω, xi i ω ∂μ) := by
  have hn (i) : 0 ≤ ∫ ω, xi i ω ∂μ := integral_nonneg (hxi.2.1 i)
  have hi (i) : Integrable (xi i) μ := integrable_of_bounded (hxi.1 i) (hxi.2.1 i)
    (alloc_bound hxi i)
  refine ⟨⟨fun _ => measurable_const, fun i _ => hn i, fun _ => ?_⟩, fun i => ⟨by simp, ?_⟩⟩
  · rw [← integral_finsetSum _ (fun i _ => hi i)]
    simp [hxi.2.2]
  · intro Z hZm hZn hZx hb
    have hx : 0 ≤ x := by
      let ω := Classical.choice (nonempty_of_isProbabilityMeasure μ)
      exact (hxi.2.1 i ω).trans (alloc_bound hxi i ω)
    rw [rho_const hw (hn i), rho_eq_interval hw.zero hx hZx]
    rw [integral_eq_surv hZm hZn hx hZx] at hb
    apply le_trans _ hb
    have hs : Integrable (surv μ Z) (volume.restrict (Ioc 0 x)) :=
      integrable_of_bounded (surv_antitone Z).measurable (fun _ => surv_nonneg _)
        (fun _ => surv_le_one _)
    have hws : Integrable (fun t => w (surv μ Z t)) (volume.restrict (Ioc 0 x)) :=
      integrable_of_bounded (wsurv_antitone hw Z).measurable
        (fun t => w_nonneg hw (surv_mem t)) (fun t => w_le_one hw (surv_mem t))
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    exact integral_mono hws hs (fun t => hdom _ (surv_mem t))

theorem concave_bound (hx : 0 < x) (hw : IsWeight w) (hc : ConcaveOn ℝ (Icc 0 1) w)
    (hcont : ContinuousOn w (Icc 0 1)) {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZn : ∀ ω, 0 ≤ Z ω) (hZx : ∀ ω, Z ω ≤ x) :
    rho μ w Z ≤ x * w ((∫ ω, Z ω ∂μ) / x) := by
  let ν := (ENNReal.ofReal x)⁻¹ • volume.restrict (Ioc 0 x)
  let : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hx) ENNReal.ofReal_ne_top⟩
  have hs : Integrable (surv μ Z) ν :=
    integrable_of_bounded (surv_antitone Z).measurable (fun _ => surv_nonneg _)
      (fun _ => surv_le_one _)
  have hws : Integrable (fun t => w (surv μ Z t)) ν :=
    integrable_of_bounded (wsurv_antitone hw Z).measurable
      (fun t => w_nonneg hw (surv_mem t)) (fun t => w_le_one hw (surv_mem t))
  have hJ := hc.le_map_integral hcont isClosed_Icc
    (Eventually.of_forall fun t => surv_mem (μ := μ) (Y := Z) t) hs hws
  have hnorm (f : ℝ → ℝ) : (∫ t, f t ∂ν) = (∫ t in Ioc 0 x, f t) / x := by
    rw [show ν = _ from rfl, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hx.le, smul_eq_mul, div_eq_inv_mul]
  rw [hnorm, hnorm, ← intervalIntegral.integral_of_le hx.le,
    ← intervalIntegral.integral_of_le hx.le, ← rho_eq_interval hw.zero hx.le hZx,
    ← integral_eq_surv hZm hZn hx.le hZx] at hJ
  exact (div_le_iff₀ hx).mp hJ |>.trans_eq (mul_comm _ _)

theorem jackpot_equilibrium {n : ℕ} (hx : 0 < x) (ha : EqAtomless.Atomless μ)
    (hw : IsWeight w) (hc : ConcaveOn ℝ (Icc 0 1) w) (hcont : ContinuousOn w (Icc 0 1))
    {xi : Fin (n+1) → Ω → ℝ} (hxi : IsAlloc (fun _ => x) xi) :
    ∃ Y, IsJackpot μ (fun _ => x) Y ∧ IsEquilibriumAtReference μ w x xi Y := by
  classical
  let p (i : Fin (n+1)) := (∫ ω, xi i ω ∂μ) / x
  have hi (i) : Integrable (xi i) μ := integrable_of_bounded (hxi.1 i) (hxi.2.1 i)
    (alloc_bound hxi i)
  have hp (i) : 0 ≤ p i := div_nonneg (integral_nonneg (hxi.2.1 i)) hx.le
  have hps : ∑ i, p i = 1 := by
    unfold p
    rw [← Finset.sum_div, ← integral_finsetSum _ (fun i _ => hi i)]
    simp [hxi.2.2, hx.ne']
  obtain ⟨A, hm, hd, hu, hA⟩ := EqAtomless.partition μ ha MeasurableSet.univ p hp (by simpa using hps)
  let Y (i : Fin (n+1)) := (A i).indicator (fun _ => x)
  have hcost (i) : (∫ ω, Y i ω ∂μ) = ∫ ω, xi i ω ∂μ := by
    rw [show Y i = _ from rfl, integral_indicator_const _ (hm i), hA]
    simp [smul_eq_mul, p, div_mul_cancel₀ _ hx.ne']
  refine ⟨Y, ⟨A, hm, hd, hu, fun i => Filter.EventuallyEq.rfl⟩,
    ⟨fun i => measurable_const.indicator (hm i), fun i => indicator_nonneg (fun _ _ => hx.le), ?_⟩,
    fun i => ⟨(hcost i).le, ?_⟩⟩
  · intro ω
    have hh : ω ∈ ⋃ i, A i := by rw [hu]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    rw [Fintype.sum_eq_single i]
    · simp [Y, hi]
    · intro j hij
      have hnj : ω ∉ A j := fun hj => disjoint_left.mp (hd hij) hj hi
      simp [Y, hnj]
  · intro Z hZm hZn hZx hb
    have hb' : (∫ ω, Z ω ∂μ) / x ≤ p i := div_le_div_of_nonneg_right hb hx.le
    have hmin : (∫ ω, Z ω ∂μ) / x ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (integral_nonneg hZn) hx.le, (div_le_one hx).2 (by
        simpa using integral_mono (integrable_of_bounded (μ := μ) hZm hZn hZx) (integrable_const x) hZx)⟩
    rw [show Y i = _ from rfl, rho_ind hw (A i) hx.le, hA]
    have hp' : p i ∈ Icc (0:ℝ) 1 := by
      rw [← hA]
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
    exact (concave_bound hx hw hc hcont hZm hZn hZx).trans
      (mul_le_mul_of_nonneg_left (hw.mono hmin hp' hb') hx.le)

#print axioms constant_equilibrium
#print axioms jackpot_equilibrium
end EqRduCor
