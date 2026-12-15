/-
# rm:pelve:thm  (which dual PELVE curves exist)

Formalisation choices (stated as the claim states them).
* The class `X` is formalised directly through the quantile function
  `f : ℝ → ℝ` at tail probabilities: `InClass f` says `f` is continuous,
  strictly decreasing and integrable on `(0,1]`.  The claim defines every
  object (`A`, `π_X`) through `f` only, so no probability space is needed.
* `F f x = ∫_0^x f`, `ES f y = F f y / y` is the Expected Shortfall `A(y)`.
* `HasPELVE f π` is the statement `π_X = π on (0,1]`, i.e.
  `A(y) = f (y / π y)` for all `y ∈ (0,1]`.  (Since `f` is strictly
  decreasing, `π_X(y)` is the unique number with `A(y) = f(y/π_X(y))`, so
  this is exactly `π_X = π`.)
* `Candidate π`: `π` continuous on `(0,1]`, `π > 1`, `y ↦ y/π y` strictly
  increasing on `(0,1]`.

Proof route for necessity (different from, but equivalent to, the paper's
Steps 1-3): we work in the variable `y` instead of `t = log(1/y)`.  With
`D = A - f` (the paper's `a'`), the PELVE identity gives the linear relation
`D(x) = ∫_x^{Y x} D(y)/y dy` with `Y` the inverse of `y ↦ y/π y` (the paper's
`b(t) = ∫_{s(t)}^t b`).  If `∫ dy/(y π y) < ∞`, we build an explicit
sub-solution `β(x) = (1/2 + Φ(Y x))/x`, `Φ(z) = ∫_0^z dy/(y π y)`, and a
first-crossing comparison gives `x D(x) ≥ m/2 > 0` near `0`, contradicting
`x D(x) = F(x) - x f(x) → 0`.  The explicit sub-solution replaces the
paper's reference solution `b*` (so no existence theorem for the delay
equation is needed for necessity).

Sufficiency follows the paper (method of steps): body `f(x) = -x` on `[ω(1),1]`,
`F(1) = f(ω(1))`, then `f(x) = A(Y x)` below `ω(1)`, implemented by iterating an operator
whose iterates stabilise on `[ω^k(1),1]`; `D > 0` by the same first-crossing comparison;
the key identity gives `C(ω z)(1 + ∫_z^{z'} dy/(yπ)) ≤ C(ω z')`, so divergence forces
`C → 0`, then `F → 0`, integrability, and `∫_0^y f = F(y)`.

Main results: `necessity`, `sufficiency`, `pelve_criterion` (iff, non-integrability form),
`pelve_criterion_lintegral` (iff, `∫⁻ = ∞` form), `delay_equation` (Lemma rmP:pelve:eq),
`key_identity` / `key_identity_gen` (Lemma rmP:pelve:key), and the examples
`attainable_of_bounded`, `attainable_of_log_le`, `not_attainable_log`, `not_attainable_pow`.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter Topology

namespace RMPelveOpus

/-- The class `X`, through the quantile function at tail probabilities. -/
structure InClass (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ioc 0 1)
  anti : StrictAntiOn f (Ioc 0 1)
  integ : IntegrableOn f (Ioc 0 1)

/-- Candidate curves. -/
structure Candidate (π : ℝ → ℝ) : Prop where
  cont : ContinuousOn π (Ioc 0 1)
  gt_one : ∀ y ∈ Ioc (0:ℝ) 1, 1 < π y
  mono : StrictMonoOn (fun y => y / π y) (Ioc 0 1)

noncomputable def F (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, f u

/-- Expected Shortfall `A(y)` at tail probability `y`. -/
noncomputable def ES (f : ℝ → ℝ) (y : ℝ) : ℝ := F f y / y

/-- `D = A - f` (in the paper's variable, `D(e^{-t}) = a'(t)`). -/
noncomputable def Dg (f : ℝ → ℝ) (y : ℝ) : ℝ := ES f y - f y

/-- `π_X = π` on `(0,1]`. -/
def HasPELVE (f π : ℝ → ℝ) : Prop := ∀ y ∈ Ioc (0:ℝ) 1, ES f y = f (y / π y)

/-- `π_X(y)` is well defined: `f` strictly decreasing makes the number `p > 1` with
`A(y) = f(y/p)` unique, so `HasPELVE f π` is exactly `π_X = π`. -/
theorem pelve_unique {f : ℝ → ℝ} (hf : InClass f) {y p q : ℝ} (hy : y ∈ Ioc (0:ℝ) 1)
    (hp : 1 < p) (hq : 1 < q) (h : f (y / p) = f (y / q)) : p = q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have mp : y / p ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hy.1 hp0, (div_le_self hy.1.le hp.le).trans hy.2⟩
  have mq : y / q ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hy.1 hq0, (div_le_self hy.1.le hq.le).trans hy.2⟩
  have := hf.anti.injOn mp mq h
  field_simp at this
  have hy0 := hy.1.ne'
  rcases mul_eq_mul_left_iff.mp (show y * q = y * p by linarith) with h1 | h1
  · exact h1.symm
  · exact absurd h1 hy0

/-! ## The model side -/
section Model
variable {f : ℝ → ℝ} (hf : InClass f)
include hf

lemma intInt {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : IntervalIntegrable f volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
  exact hf.integ.mono_set (Ioc_subset_Ioc_right hx.2)

lemma contAt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ContinuousAt f x :=
  (hf.cont.mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds hx.1 hx.2)

lemma F_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (F f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (intInt hf (Ioo_subset_Ioc_self hx))
    ((hf.cont.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (contAt hf hx)

lemma ES_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (ES f) (-(Dg f x) / x) x := by
  have h := HasDerivAt.div (F_hasDerivAt hf hx) (hasDerivAt_id x) hx.1.ne'
  have hx0 : x ≠ 0 := hx.1.ne'
  have e : (f x * id x - F f x * 1) / id x ^ 2 = -(Dg f x) / x := by
    simp only [Dg, ES, id]
    field_simp
    ring
  exact h.congr_deriv e

lemma ES_contOn : ContinuousOn (ES f) (Ioo 0 1) := fun _ hx =>
  (ES_hasDerivAt hf hx).continuousAt.continuousWithinAt

lemma Dg_contOn : ContinuousOn (Dg f) (Ioo 0 1) :=
  (ES_contOn hf).sub (hf.cont.mono Ioo_subset_Ioc_self)

lemma C_eq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    x * Dg f x = ∫ u in (0:ℝ)..x, (f u - f x) := by
  rw [intervalIntegral.integral_sub (intInt hf (Ioo_subset_Ioc_self hx)) intervalIntegrable_const,
    intervalIntegral.integral_const]
  have hx0 : x ≠ 0 := hx.1.ne'
  simp only [Dg, ES, F, smul_eq_mul, sub_zero]
  field_simp

lemma Dg_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < Dg f x := by
  have h : 0 < ∫ u in (0:ℝ)..x, (f u - f x) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (intInt hf (Ioo_subset_Ioc_self hx)).sub intervalIntegrable_const
    · intro u hu
      have := hf.anti ⟨hu.1, hu.2.le.trans hx.2.le⟩ ⟨hx.1, hx.2.le⟩ hu.2
      linarith
    · exact hx.1
  rw [← C_eq hf hx] at h
  exact pos_of_mul_pos_right h hx.1.le

/-- `A(a) - A(b) = ∫_a^b D(y)/y dy`, from `A' = -D/y`. -/
lemma Dg_identity {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫ y in a..b, Dg f y / y = ES f a - ES f b := by
  have hsub : uIcc a b ⊆ Ioo 0 1 := by
    rw [uIcc_of_le hab]; exact fun y hy => ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (ES f) (-(Dg f y) / y) y := fun y hy =>
    ES_hasDerivAt hf (hsub hy)
  have hcont : ContinuousOn (fun y => -(Dg f y) / y) (uIcc a b) :=
    ((Dg_contOn hf).mono hsub).neg.div continuousOn_id (fun y hy => (hsub hy).1.ne')
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have e : (∫ y in a..b, -(Dg f y) / y) = -∫ y in a..b, Dg f y / y := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext y; ring
  linarith

/-- The linear (delay) relation in the `y` variable. -/
lemma Dg_eq_int {π : ℝ → ℝ} (hP : HasPELVE f π) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (hx0 : 0 < z / π z) (hxz : z / π z ≤ z) :
    Dg f (z / π z) = ∫ y in (z / π z)..z, Dg f y / y := by
  rw [Dg_identity hf hx0 hxz hz.2, hP z ⟨hz.1, hz.2.le⟩]
  rfl

lemma F_tendsto_zero : Tendsto (F f) (𝓝[>] 0) (𝓝 0) := by
  have hI : IntegrableOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]; exact hf.integ
  have hc := intervalIntegral.continuousOn_primitive_interval hI
  have h0 : (0:ℝ) ∈ uIcc 0 1 := left_mem_uIcc
  have h2 : ContinuousWithinAt (F f) (Ioi 0) 0 := by
    refine (hc 0 h0).mono_of_mem_nhdsWithin ?_
    rw [uIcc_of_le zero_le_one]; exact Icc_mem_nhdsGT zero_lt_one
  have h3 := h2.tendsto
  have e : F f 0 = 0 := intervalIntegral.integral_same
  rwa [e] at h3

end Model

/-! ## The curve side: the inverse `Y` of `ω(y) = y / π y` -/
section Curve
variable {π : ℝ → ℝ} (hπ : Candidate π)
include hπ

/-- A global strictly increasing continuous extension of `ω(y) = y/π y`. -/
noncomputable def Om (π : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ 0 then y else if y ≤ 1 then y / π y else y - 1 + 1 / π 1

omit hπ in
lemma Om_of_mem {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : Om π y = y / π y := by
  simp [Om, not_le.mpr hy.1, hy.2]

lemma om_pos {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : 0 < y / π y :=
  div_pos hy.1 (zero_lt_one.trans (hπ.gt_one y hy))

lemma om_lt {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : y / π y < y :=
  div_lt_self hy.1 (hπ.gt_one y hy)

lemma om_le_one {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : y / π y ≤ 1 / π 1 :=
  hπ.mono.monotoneOn hy ⟨zero_lt_one, le_rfl⟩ hy.2

lemma Om_strictMono : StrictMono (Om π) := by
  intro a b hab
  have h1 : 0 < 1 / π 1 := om_pos hπ ⟨zero_lt_one, le_rfl⟩
  unfold Om
  by_cases ha : a ≤ 0
  · by_cases hb : b ≤ 0
    · rw [if_pos ha, if_pos hb]; exact hab
    · by_cases hb1 : b ≤ 1
      · rw [if_pos ha, if_neg hb, if_pos hb1]
        exact ha.trans_lt (om_pos hπ ⟨lt_of_not_ge hb, hb1⟩)
      · rw [if_pos ha, if_neg hb, if_neg hb1]; linarith
  · have hb : ¬ b ≤ 0 := fun h => ha (hab.le.trans h)
    by_cases ha1 : a ≤ 1
    · by_cases hb1 : b ≤ 1
      · rw [if_neg ha, if_neg hb, if_pos ha1, if_pos hb1]
        exact hπ.mono ⟨lt_of_not_ge ha, ha1⟩ ⟨lt_of_not_ge hb, hb1⟩ hab
      · rw [if_neg ha, if_neg hb, if_pos ha1, if_neg hb1]
        have := om_le_one hπ ⟨lt_of_not_ge ha, ha1⟩; linarith
    · have hb1 : ¬ b ≤ 1 := fun h => ha1 (hab.le.trans h)
      rw [if_neg ha, if_neg hb, if_neg ha1, if_neg hb1]; linarith

lemma Om_le_add (y : ℝ) : Om π y ≤ y + 1 / π 1 := by
  have h1 : 0 < 1 / π 1 := om_pos hπ ⟨zero_lt_one, le_rfl⟩
  unfold Om
  split_ifs with ha hb
  · linarith
  · have := om_lt hπ ⟨lt_of_not_ge ha, hb⟩; linarith
  · linarith

lemma Om_ge_sub (y : ℝ) : y - 1 ≤ Om π y := by
  have h1 : 0 < 1 / π 1 := om_pos hπ ⟨zero_lt_one, le_rfl⟩
  unfold Om
  split_ifs with ha hb
  · linarith
  · have := om_pos hπ ⟨lt_of_not_ge ha, hb⟩; linarith
  · linarith

lemma om_contOn : ContinuousOn (fun y => y / π y) (Ioc 0 1) :=
  continuousOn_id.div hπ.cont (fun y hy => (zero_lt_one.trans (hπ.gt_one y hy)).ne')

lemma Om_continuous : Continuous (Om π) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine continuousAt_id.congr ?_
    filter_upwards [Iio_mem_nhds hy] with x hx
    simp [Om, (show x ≤ 0 from le_of_lt hx)]
  · have h0 : Om π 0 = 0 := by simp [Om]
    show Tendsto (Om π) (𝓝 0) (𝓝 (Om π 0))
    rw [h0]
    refine squeeze_zero_norm' ?_ (continuous_norm.tendsto' 0 0 norm_zero)
    filter_upwards [Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with x hx
    by_cases hx0 : x ≤ 0
    · simp [Om, hx0]
    · have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨lt_of_not_ge hx0, hx.le⟩
      rw [Om_of_mem hx', Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (om_pos hπ hx'), abs_of_pos hx'.1]
      exact (om_lt hπ hx').le
  · rcases lt_trichotomy y 1 with hy1 | rfl | hy1
    · have hc : ContinuousAt (fun y => y / π y) y :=
        ((om_contOn hπ).mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds hy hy1)
      refine hc.congr ?_
      filter_upwards [Ioo_mem_nhds hy hy1] with x hx
      exact (Om_of_mem ⟨hx.1, hx.2.le⟩).symm
    · rw [continuousAt_iff_continuous_left_right]
      constructor
      · have hc : ContinuousWithinAt (Om π) (Ioc 0 1) 1 :=
          ((om_contOn hπ) 1 ⟨zero_lt_one, le_rfl⟩).congr (fun x hx => Om_of_mem hx)
            (Om_of_mem ⟨zero_lt_one, le_rfl⟩)
        exact hc.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE zero_lt_one)
      · have hc : ContinuousWithinAt (fun x : ℝ => x - 1 + 1 / π 1) (Ici 1) 1 :=
          ((continuous_id.sub continuous_const).add continuous_const).continuousWithinAt
        refine hc.congr (fun x hx => ?_) ?_
        · rcases eq_or_lt_of_le (show (1:ℝ) ≤ x from hx) with h | h
          · subst h; simp [Om]
          · simp [Om, not_le.mpr h, not_le.mpr (zero_lt_one.trans h)]
        · simp [Om]
    · have hc : ContinuousAt (fun x : ℝ => x - 1 + 1 / π 1) y :=
        ((continuous_id.sub continuous_const).add continuous_const).continuousAt
      refine hc.congr ?_
      filter_upwards [Ioi_mem_nhds hy1] with x hx
      simp [Om, not_le.mpr (show (1:ℝ) < x from hx),
        not_le.mpr (zero_lt_one.trans (show (1:ℝ) < x from hx))]

lemma Om_surjective : Function.Surjective (Om π) := by
  refine (Om_continuous hπ).surjective ?_ ?_
  · exact tendsto_atTop_mono (Om_ge_sub hπ) (tendsto_atTop_add_const_right _ _ tendsto_id)
  · exact tendsto_atBot_mono (Om_le_add hπ) (tendsto_atBot_add_const_right _ _ tendsto_id)

/-- The inverse `Y` of `ω` (the paper's `s`, in the variable `y = e^{-t}`). -/
noncomputable def Yinv : ℝ → ℝ :=
  fun x => (StrictMono.orderIsoOfSurjective (Om π) (Om_strictMono hπ) (Om_surjective hπ)).symm x

lemma Om_Yinv (x : ℝ) : Om π (Yinv hπ x) = x :=
  StrictMono.orderIsoOfSurjective_self_symm_apply _ _ _ x

lemma Yinv_Om (y : ℝ) : Yinv hπ (Om π y) = y :=
  StrictMono.orderIsoOfSurjective_symm_apply_self _ _ _ y

lemma Yinv_strictMono : StrictMono (Yinv hπ) :=
  (StrictMono.orderIsoOfSurjective (Om π) (Om_strictMono hπ) (Om_surjective hπ)).symm.strictMono

lemma Yinv_continuous : Continuous (Yinv hπ) :=
  (StrictMono.orderIsoOfSurjective (Om π) (Om_strictMono hπ) (Om_surjective hπ)).symm.continuous

lemma Yinv_zero : Yinv hπ 0 = 0 := by
  have h0 : Om π 0 = 0 := by simp [Om]
  have := Yinv_Om hπ 0
  rwa [h0] at this

lemma Yinv_pos {x : ℝ} (hx : 0 < x) : 0 < Yinv hπ x := by
  have := Yinv_strictMono hπ hx; rwa [Yinv_zero] at this

lemma Yinv_om {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) : Yinv hπ (z / π z) = z := by
  rw [← Om_of_mem hz, Yinv_Om]

lemma Yinv_le_one {x : ℝ} (hx : x ≤ 1 / π 1) : Yinv hπ x ≤ 1 := by
  have h := (Yinv_strictMono hπ).monotone hx
  rwa [Yinv_om hπ ⟨zero_lt_one, le_rfl⟩] at h

/-- For `Y x ∈ (0,1]`, `x = Y x / π (Y x)`. -/
lemma om_Yinv {x : ℝ} (hY : Yinv hπ x ∈ Ioc (0:ℝ) 1) :
    Yinv hπ x / π (Yinv hπ x) = x := by
  rw [← Om_of_mem hY, Om_Yinv]

end Curve

/-! ## The integral `Φ(z) = ∫_0^z dy/(y π y)` -/

/-- The integrand `1/(y π(y))` of the criterion. -/
noncomputable def gk (π : ℝ → ℝ) (y : ℝ) : ℝ := (y * π y)⁻¹

noncomputable def Phi (π : ℝ → ℝ) (z : ℝ) : ℝ := ∫ y in (0:ℝ)..z, gk π y

lemma integral_inv_sq' {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, (y ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) ((y ^ 2)⁻¹) y := by
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact (hasDerivAt_inv (ha.trans_le hy.1).ne').neg.congr_deriv (neg_neg _)
  have hc : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (uIcc a b) := by
    apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
    intro y hy; rw [uIcc_of_le hab] at hy; exact pow_ne_zero 2 (ha.trans_le hy.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

section Phi
variable {π : ℝ → ℝ} (hπ : Candidate π)
include hπ

lemma gk_contOn : ContinuousOn (gk π) (Ioc 0 1) :=
  (continuousOn_id.mul hπ.cont).inv₀
    (fun y hy => (mul_pos hy.1 (zero_lt_one.trans (hπ.gt_one y hy))).ne')

lemma gk_pos {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : 0 < gk π y :=
  inv_pos.mpr (mul_pos hy.1 (zero_lt_one.trans (hπ.gt_one y hy)))

lemma gk_eq {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : gk π y = (y / π y) * (y ^ 2)⁻¹ := by
  have h1 : π y ≠ 0 := (zero_lt_one.trans (hπ.gt_one y hy)).ne'
  have h2 : y ≠ 0 := hy.1.ne'
  simp only [gk]
  field_simp

lemma gk_intInt_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (gk π) volume a b :=
  ((gk_contOn hπ).mono (by
    rw [uIcc_of_le hab]; exact fun y hy => ⟨ha.trans_le hy.1, hy.2.trans hb⟩)).intervalIntegrable

lemma int_gk_lower {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hp : ∀ y ∈ Icc a b, p ≤ y / π y) : p * (a⁻¹ - b⁻¹) ≤ ∫ y in a..b, gk π y := by
  have hsub : Icc a b ⊆ Ioc 0 1 := fun y hy => ⟨ha.trans_le hy.1, hy.2.trans hb⟩
  have hsq : ContinuousOn (fun y : ℝ => p * (y ^ 2)⁻¹) (uIcc a b) := by
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
    intro y hy; rw [uIcc_of_le hab] at hy; exact pow_ne_zero 2 (ha.trans_le hy.1).ne'
  have h1 : ∫ y in a..b, p * (y ^ 2)⁻¹ ≤ ∫ y in a..b, gk π y := by
    apply intervalIntegral.integral_mono_on hab hsq.intervalIntegrable
      (gk_intInt_pos hπ ha hab hb)
    intro y hy
    rw [gk_eq hπ (hsub hy)]
    exact mul_le_mul_of_nonneg_right (hp y hy) (inv_nonneg.mpr (sq_nonneg y))
  rwa [intervalIntegral.integral_const_mul, integral_inv_sq' ha hab] at h1

lemma int_gk_upper {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hq : ∀ y ∈ Icc a b, y / π y ≤ q) : ∫ y in a..b, gk π y ≤ q * (a⁻¹ - b⁻¹) := by
  have hsub : Icc a b ⊆ Ioc 0 1 := fun y hy => ⟨ha.trans_le hy.1, hy.2.trans hb⟩
  have hsq : ContinuousOn (fun y : ℝ => q * (y ^ 2)⁻¹) (uIcc a b) := by
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
    intro y hy; rw [uIcc_of_le hab] at hy; exact pow_ne_zero 2 (ha.trans_le hy.1).ne'
  have h1 : ∫ y in a..b, gk π y ≤ ∫ y in a..b, q * (y ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on hab (gk_intInt_pos hπ ha hab hb)
      hsq.intervalIntegrable
    intro y hy
    rw [gk_eq hπ (hsub hy)]
    exact mul_le_mul_of_nonneg_right (hq y hy) (inv_nonneg.mpr (sq_nonneg y))
  rwa [intervalIntegral.integral_const_mul, integral_inv_sq' ha hab] at h1

variable (hint : IntegrableOn (gk π) (Ioc 0 1))
include hint

lemma gk_intInt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (gk π) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hint.mono_set (Ioc_subset_Ioc ha hb)

lemma Phi_hasDerivAt {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt (Phi π) (gk π z) z :=
  intervalIntegral.integral_hasDerivAt_right (gk_intInt hπ hint le_rfl hz.1.le hz.2.le)
    (((gk_contOn hπ).mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz)
    (((gk_contOn hπ).mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds hz.1 hz.2))

lemma Phi_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Phi π b - Phi π a = ∫ y in a..b, gk π y :=
  intervalIntegral.integral_interval_sub_left (gk_intInt hπ hint le_rfl (ha.trans hab) hb)
    (gk_intInt hπ hint le_rfl ha (hab.trans hb))

lemma Phi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : Phi π a ≤ Phi π b := by
  have h := Phi_sub hπ hint ha hab hb
  have hnn : ∀ y ∈ Icc a b, 0 ≤ gk π y := by
    intro y hy
    rcases eq_or_lt_of_le (ha.trans hy.1) with h0 | h0
    · rw [← h0]; simp [gk]
    · exact (gk_pos hπ ⟨h0, hy.2.trans hb⟩).le
  have := intervalIntegral.integral_nonneg (μ := volume) hab hnn
  linarith

lemma Phi_zero : Phi π 0 = 0 := intervalIntegral.integral_same

lemma Phi_nonneg {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ Phi π a := by
  have := Phi_mono hπ hint le_rfl ha ha1
  rwa [Phi_zero hπ hint] at this

lemma Phi_tendsto_zero : Tendsto (Phi π) (𝓝[>] 0) (𝓝 0) := by
  have hI : IntegrableOn (gk π) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]; exact hint
  have hc := intervalIntegral.continuousOn_primitive_interval hI
  have h2 : ContinuousWithinAt (Phi π) (Ioi 0) 0 := by
    refine (hc 0 left_mem_uIcc).mono_of_mem_nhdsWithin ?_
    rw [uIcc_of_le zero_le_one]; exact Icc_mem_nhdsGT zero_lt_one
  have h3 := h2.tendsto
  rwa [Phi_zero hπ hint] at h3

/-- Convergence of the integral forces `π → ∞`: `1/π(z) ≤ 2 Φ(2z)`. -/
lemma inv_pi_le {z : ℝ} (hz : 0 < z) (hz2 : 2 * z ≤ 1) : (π z)⁻¹ ≤ 2 * Phi π (2 * z) := by
  have hz1 : z ∈ Ioc (0:ℝ) 1 := ⟨hz, by linarith⟩
  have hπz : π z ≠ 0 := (zero_lt_one.trans (hπ.gt_one z hz1)).ne'
  have hlow := int_gk_lower hπ (p := z / π z) hz (by linarith) hz2
    (fun y hy => hπ.mono.monotoneOn hz1 ⟨hz.trans_le hy.1, hy.2.trans hz2⟩ hy.1)
  have hs := Phi_sub hπ hint hz.le (by linarith) hz2
  have hn := Phi_nonneg hπ hint hz.le hz1.2
  have e : z / π z * (z⁻¹ - (2 * z)⁻¹) = (π z)⁻¹ / 2 := by
    field_simp; ring
  linarith

end Phi

/-! ## The function `G` with `G' = 1/Y` and the sub-solution `β` -/
section Sub
variable {π : ℝ → ℝ} (hπ : Candidate π)

/-- `G(x) = x / Y(x) + Φ(Y x)`; `G' = 1/Y` (so `G = ∫_0^x du / Y(u)`). -/
noncomputable def Gf (x : ℝ) : ℝ := x * (Yinv hπ x)⁻¹ + Phi π (Yinv hπ x)

/-- The auxiliary Expected-Shortfall curve `A*(x) = (1/2 + G x)/x`. -/
noncomputable def Ast (x : ℝ) : ℝ := (1 / 2 + Gf hπ x) / x

/-- The explicit sub-solution `β(x) = (1/2 + Φ(Y x))/x`. -/
noncomputable def bet (x : ℝ) : ℝ := (1 / 2 + Phi π (Yinv hπ x)) / x

variable (hint : IntegrableOn (gk π) (Ioc 0 1))
include hint

lemma G_diff {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : Yinv hπ b ≤ 1) :
    (b - a) * (Yinv hπ b)⁻¹ ≤ Gf hπ b - Gf hπ a ∧ Gf hπ b - Gf hπ a ≤ (b - a) * (Yinv hπ a)⁻¹ := by
  have hA : 0 < Yinv hπ a := Yinv_pos hπ ha
  have hAB : Yinv hπ a < Yinv hπ b := Yinv_strictMono hπ hab
  have hrange : ∀ y ∈ Icc (Yinv hπ a) (Yinv hπ b), a ≤ y / π y ∧ y / π y ≤ b := by
    intro y hy
    have hy1 : y ∈ Ioc (0:ℝ) 1 := ⟨hA.trans_le hy.1, hy.2.trans hb⟩
    rw [← Om_of_mem hy1]
    have h1 := (Om_strictMono hπ).monotone hy.1
    have h2 := (Om_strictMono hπ).monotone hy.2
    rw [Om_Yinv] at h1 h2
    exact ⟨h1, h2⟩
  have hlow := int_gk_lower hπ hA hAB.le hb (fun y hy => (hrange y hy).1)
  have hup := int_gk_upper hπ hA hAB.le hb (fun y hy => (hrange y hy).2)
  have hs := Phi_sub hπ hint hA.le hAB.le hb
  have e : Gf hπ b - Gf hπ a = b * (Yinv hπ b)⁻¹ - a * (Yinv hπ a)⁻¹ +
      (Phi π (Yinv hπ b) - Phi π (Yinv hπ a)) := by
    simp only [Gf]; ring
  rw [e, hs]
  constructor <;> nlinarith

lemma G_hasDerivAt {x : ℝ} (hx : 0 < x) (hY : Yinv hπ x < 1) :
    HasDerivAt (Gf hπ) ((Yinv hπ x)⁻¹) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hYc : ContinuousAt (Yinv hπ) x := (Yinv_continuous hπ).continuousAt
  have hYx : Yinv hπ x ≠ 0 := (Yinv_pos hπ hx).ne'
  have hinv : Tendsto (fun x' => (Yinv hπ x')⁻¹) (𝓝[≠] x) (𝓝 ((Yinv hπ x)⁻¹)) :=
    ((hYc.tendsto).inv₀ hYx).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ x' in 𝓝[≠] x, 0 < x' ∧ Yinv hπ x' < 1 ∧ x' ≠ x := by
    have h1 : ∀ᶠ x' in 𝓝 x, 0 < x' ∧ Yinv hπ x' < 1 :=
      (eventually_gt_nhds hx).and (hYc.eventually_lt continuousAt_const hY)
    exact ((h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono
      fun x' h => ⟨h.1.1, h.1.2, h.2⟩
  have hlo : Tendsto (fun x' => min ((Yinv hπ x')⁻¹) ((Yinv hπ x)⁻¹)) (𝓝[≠] x)
      (𝓝 ((Yinv hπ x)⁻¹)) := by
    have := hinv.min (tendsto_const_nhds (x := (Yinv hπ x)⁻¹))
    rwa [min_self] at this
  have hhi : Tendsto (fun x' => max ((Yinv hπ x')⁻¹) ((Yinv hπ x)⁻¹)) (𝓝[≠] x)
      (𝓝 ((Yinv hπ x)⁻¹)) := by
    have := hinv.max (tendsto_const_nhds (x := (Yinv hπ x)⁻¹))
    rwa [max_self] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with x' hx'
    obtain ⟨hx'0, hY', hne⟩ := hx'
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with h | h
    · have hd := G_diff hπ hint hx'0 h hY.le
      have hp : 0 < x - x' := sub_pos.mpr h
      rw [show (Gf hπ x' - Gf hπ x) / (x' - x) = (Gf hπ x - Gf hπ x') / (x - x') by
        rw [← neg_sub (Gf hπ x) (Gf hπ x'), ← neg_sub x x', neg_div_neg_eq], le_div_iff₀ hp]
      have hm : min ((Yinv hπ x')⁻¹) ((Yinv hπ x)⁻¹) * (x - x') ≤ (Yinv hπ x)⁻¹ * (x - x') :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
      nlinarith [hd.1]
    · have hd := G_diff hπ hint hx h hY'.le
      have hp : 0 < x' - x := sub_pos.mpr h
      rw [le_div_iff₀ hp]
      have hm : min ((Yinv hπ x')⁻¹) ((Yinv hπ x)⁻¹) * (x' - x) ≤ (Yinv hπ x')⁻¹ * (x' - x) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le
      nlinarith [hd.1]
  · filter_upwards [hev] with x' hx'
    obtain ⟨hx'0, hY', hne⟩ := hx'
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with h | h
    · have hd := G_diff hπ hint hx'0 h hY.le
      have hp : 0 < x - x' := sub_pos.mpr h
      rw [show (Gf hπ x' - Gf hπ x) / (x' - x) = (Gf hπ x - Gf hπ x') / (x - x') by
        rw [← neg_sub (Gf hπ x) (Gf hπ x'), ← neg_sub x x', neg_div_neg_eq], div_le_iff₀ hp]
      have hm : (Yinv hπ x')⁻¹ * (x - x') ≤ max ((Yinv hπ x')⁻¹) ((Yinv hπ x)⁻¹) * (x - x') :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le
      nlinarith [hd.2]
    · have hd := G_diff hπ hint hx h hY'.le
      have hp : 0 < x' - x := sub_pos.mpr h
      rw [div_le_iff₀ hp]
      have hm : (Yinv hπ x)⁻¹ * (x' - x) ≤ max ((Yinv hπ x')⁻¹) ((Yinv hπ x)⁻¹) * (x' - x) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
      nlinarith [hd.2]

lemma Ast_hasDerivAt {x : ℝ} (hx : 0 < x) (hY : Yinv hπ x < 1) :
    HasDerivAt (Ast hπ) (-(bet hπ x) / x) x := by
  have h := HasDerivAt.div ((G_hasDerivAt hπ hint hx hY).const_add (1 / 2)) (hasDerivAt_id x)
    hx.ne'
  have hYx : Yinv hπ x ≠ 0 := (Yinv_pos hπ hx).ne'
  have hx0 : x ≠ 0 := hx.ne'
  have e : ((Yinv hπ x)⁻¹ * id x - (1 / 2 + Gf hπ x) * 1) / id x ^ 2 = -(bet hπ x) / x := by
    simp only [bet, Gf, id]
    field_simp
    ring
  exact h.congr_deriv e

lemma bet_contAt {x : ℝ} (hx : 0 < x) (hY : Yinv hπ x < 1) : ContinuousAt (bet hπ) x := by
  have h1 : ContinuousAt (fun x => Phi π (Yinv hπ x)) x :=
    ContinuousAt.comp (f := Yinv hπ) (g := Phi π)
      (Phi_hasDerivAt hπ hint ⟨Yinv_pos hπ hx, hY⟩).continuousAt
      (Yinv_continuous hπ).continuousAt
  exact (continuousAt_const.add h1).div continuousAt_id hx.ne'

/-- `β` is a sub-solution of the linear relation, near `0`. -/
lemma bet_sub {x : ℝ} (hx : 0 < x) (hw : 2 * Yinv hπ (Yinv hπ x) ≤ 1)
    (hΦ : Phi π (2 * Yinv hπ (Yinv hπ x)) ≤ 1 / 6) :
    bet hπ x ≤ ∫ y in x..Yinv hπ x, bet hπ y / y := by
  have hz0 : 0 < Yinv hπ x := Yinv_pos hπ hx
  have hw0 : 0 < Yinv hπ (Yinv hπ x) := Yinv_pos hπ hz0
  have hw1 : Yinv hπ (Yinv hπ x) ∈ Ioc (0:ℝ) 1 := ⟨hw0, by linarith⟩
  -- z = Y x = w / π w with w = Y z
  have hzw : Yinv hπ (Yinv hπ x) / π (Yinv hπ (Yinv hπ x)) = Yinv hπ x := om_Yinv hπ hw1
  have hzlt : Yinv hπ x < Yinv hπ (Yinv hπ x) := by
    have := om_lt hπ hw1; rwa [hzw] at this
  have hz1 : Yinv hπ x ∈ Ioc (0:ℝ) 1 := ⟨hz0, by linarith⟩
  have hxz : x < Yinv hπ x := by
    have := om_lt hπ hz1; rwa [om_Yinv hπ hz1] at this
  -- points of `[x, Y x]` are good
  have hgood : ∀ y ∈ uIcc x (Yinv hπ x), 0 < y ∧ Yinv hπ y < 1 := by
    intro y hy
    rw [uIcc_of_le hxz.le] at hy
    refine ⟨hx.trans_le hy.1, ?_⟩
    have := (Yinv_strictMono hπ).monotone hy.2
    linarith
  have hd : ∀ y ∈ uIcc x (Yinv hπ x), HasDerivAt (Ast hπ) (-(bet hπ y) / y) y := fun y hy =>
    Ast_hasDerivAt hπ hint (hgood y hy).1 (hgood y hy).2
  have hc : ContinuousOn (fun y => -(bet hπ y) / y) (uIcc x (Yinv hπ x)) := by
    intro y hy
    exact ((bet_contAt hπ hint (hgood y hy).1 (hgood y hy).2).neg.div continuousAt_id
      (hgood y hy).1.ne').continuousWithinAt
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have e1 : (∫ y in x..Yinv hπ x, -(bet hπ y) / y) = -∫ y in x..Yinv hπ x, bet hπ y / y := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext y; ring
  -- `β x = A* x - 1/Y x`
  have e2 : bet hπ x = Ast hπ x - (Yinv hπ x)⁻¹ := by
    simp only [bet, Ast, Gf]
    field_simp
    ring
  -- `A*(Y x) ≤ 1/Y x`
  have hpi := inv_pi_le hπ hint hw0 hw
  have hmono := Phi_mono hπ hint hw0.le (by linarith) hw
  have hGz : Gf hπ (Yinv hπ x) ≤ 1 / 2 := by
    have e3 : Gf hπ (Yinv hπ x) = (π (Yinv hπ (Yinv hπ x)))⁻¹ + Phi π (Yinv hπ (Yinv hπ x)) := by
      simp only [Gf]
      congr 1
      have hπw : π (Yinv hπ (Yinv hπ x)) ≠ 0 :=
        (zero_lt_one.trans (hπ.gt_one _ hw1)).ne'
      have hw0' := hw0
      obtain ⟨w, hwdef⟩ : ∃ w, w = Yinv hπ (Yinv hπ x) := ⟨_, rfl⟩
      rw [← hwdef] at hzw hπw hw0' ⊢
      rw [← hzw]
      field_simp
    rw [e3]
    linarith
  have hA : Ast hπ (Yinv hπ x) ≤ (Yinv hπ x)⁻¹ := by
    simp only [Ast]
    rw [div_le_iff₀ hz0, inv_mul_cancel₀ hz0.ne']
    linarith
  linarith

end Sub

/-! ## Comparison by first crossing -/

lemma comparison (E Y : ℝ → ℝ) {x0 : ℝ} (hx0 : 0 < x0) (hYm : StrictMono Y)
    (hYgt : ∀ x, 0 < x → x ≤ x0 → x < Y x)
    (hE : ContinuousOn E (Ioc 0 (Y x0)))
    (hwin : ∀ x ∈ Icc x0 (Y x0), 0 < E x)
    (hsub : ∀ x ∈ Ioc 0 x0, ∫ y in x..Y x, E y / y ≤ E x) :
    ∀ x ∈ Ioc 0 x0, 0 < E x := by
  by_contra hcon
  simp only [not_forall, not_lt] at hcon
  obtain ⟨x1, hx1, hE1⟩ := hcon
  set S : Set ℝ := Icc x1 x0 ∩ E ⁻¹' Iic 0 with hS
  have hSsub : Icc x1 x0 ⊆ Ioc 0 (Y x0) := fun y hy =>
    ⟨hx1.1.trans_le hy.1, hy.2.trans (hYgt x0 hx0 le_rfl).le⟩
  have hSc : IsClosed S := (hE.mono hSsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨x1, ⟨le_rfl, hx1.2⟩, hE1⟩
  have hSb : BddAbove S := ⟨x0, fun y hy => hy.1.2⟩
  have hxs : sSup S ∈ S := hSc.csSup_mem hSne hSb
  have hxs0 : 0 < sSup S := hx1.1.trans_le hxs.1.1
  have hxsx0 : sSup S ≤ x0 := hxs.1.2
  have hlt : sSup S < Y (sSup S) := hYgt _ hxs0 hxsx0
  have hYle : Y (sSup S) ≤ Y x0 := hYm.monotone hxsx0
  have hpos : ∀ y ∈ Ioo (sSup S) (Y (sSup S)), 0 < E y / y := by
    intro y hy
    have hy0 : 0 < y := hxs0.trans hy.1
    apply div_pos _ hy0
    by_cases hyx0 : y ≤ x0
    · by_contra hneg
      rw [not_lt] at hneg
      have hmem : y ∈ S := ⟨⟨hxs.1.1.trans hy.1.le, hyx0⟩, hneg⟩
      have := le_csSup hSb hmem
      linarith [hy.1]
    · exact hwin y ⟨(not_le.mp hyx0).le, hy.2.le.trans hYle⟩
  have hii : IntervalIntegrable (fun y => E y / y) volume (sSup S) (Y (sSup S)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlt.le]
    exact (hE.mono fun y hy => ⟨hxs0.trans_le hy.1, hy.2.trans hYle⟩).div continuousOn_id
      (fun y hy => (hxs0.trans_le hy.1).ne')
  have h1 := intervalIntegral.intervalIntegral_pos_of_pos_on hii hpos hlt
  have h2 := hsub (sSup S) ⟨hxs0, hxsx0⟩
  have h3 : E (sSup S) ≤ 0 := hxs.2
  linarith

/-! ## Necessity (Theorem rm:pelve:thm, "only if") -/

/-- **Necessity.** If some `X ∈ 𝒳` has `π_X = π` on `(0,1]`, then
`∫_0^1 dy/(y π(y)) = ∞`, i.e. `y ↦ 1/(y π y)` is not integrable on `(0,1]`. -/
theorem necessity {f π : ℝ → ℝ} (hf : InClass f) (hπ : Candidate π) (hP : HasPELVE f π) :
    ¬ IntegrableOn (gk π) (Ioc 0 1) := by
  intro hint
  obtain ⟨w1, hw1, hw1Φ⟩ : ∃ w1 ∈ Ioo (0:ℝ) 1, Phi π w1 < 1 / 6 := by
    have hev : ∀ᶠ w in 𝓝[>] (0:ℝ), Phi π w < 1 / 6 ∧ w ∈ Ioo 0 1 :=
      ((Phi_tendsto_zero hπ hint).eventually (eventually_lt_nhds (by norm_num))).and
        (Ioo_mem_nhdsGT zero_lt_one)
    obtain ⟨w, hw⟩ := hev.exists
    exact ⟨w, hw.2, hw.1⟩
  set w0 := w1 / 2 with hw0def
  have hw0 : 0 < w0 := half_pos hw1.1
  have hw0mem : w0 ∈ Ioc (0:ℝ) 1 := ⟨hw0, by linarith [hw1.2]⟩
  have hz0mem : w0 / π w0 ∈ Ioc (0:ℝ) 1 :=
    ⟨om_pos hπ hw0mem, ((om_lt hπ hw0mem).trans_le hw0mem.2).le⟩
  set z0 := w0 / π w0 with hz0def
  set x0 := z0 / π z0 with hx0def
  have hx0 : 0 < x0 := om_pos hπ hz0mem
  have hYx0 : Yinv hπ x0 = z0 := Yinv_om hπ hz0mem
  have hYz0 : Yinv hπ z0 = w0 := Yinv_om hπ hw0mem
  have hz0w0 : z0 < w0 := om_lt hπ hw0mem
  have hx0z0 : x0 < z0 := om_lt hπ hz0mem
  have hYle : ∀ x, x ≤ z0 → Yinv hπ x ≤ w0 := fun x hxz => by
    have := (Yinv_strictMono hπ).monotone hxz; rwa [hYz0] at this
  have hYmem : ∀ x, 0 < x → x ≤ z0 → Yinv hπ x ∈ Ioc (0:ℝ) 1 := fun x hx hxz =>
    ⟨Yinv_pos hπ hx, (hYle x hxz).trans hw0mem.2⟩
  have hYgt : ∀ x, 0 < x → x ≤ z0 → x < Yinv hπ x := fun x hx hxz => by
    have := om_lt hπ (hYmem x hx hxz); rwa [om_Yinv hπ (hYmem x hx hxz)] at this
  have hY1 : ∀ x, x ≤ z0 → Yinv hπ x < 1 := fun x hxz =>
    (hYle x hxz).trans_lt (by linarith [hw1.2])
  have hsub01 : ∀ x, 0 < x → x ≤ z0 → x ∈ Ioo (0:ℝ) 1 := fun x hx hxz =>
    ⟨hx, by linarith [hw1.2]⟩
  -- constants on the window `[x0, z0] = [x0, Y x0]`
  have hne : (Icc x0 z0).Nonempty := ⟨x0, le_rfl, hx0z0.le⟩
  have hwin_sub : ∀ y ∈ Icc x0 z0, 0 < y ∧ y ≤ z0 := fun y hy => ⟨hx0.trans_le hy.1, hy.2⟩
  have hDc : ContinuousOn (Dg f) (Icc x0 z0) :=
    (Dg_contOn hf).mono fun y hy => hsub01 y (hwin_sub y hy).1 hy.2
  have hbc : ContinuousOn (bet hπ) (Icc x0 z0) := fun y hy =>
    (bet_contAt hπ hint (hwin_sub y hy).1 (hY1 y hy.2)).continuousWithinAt
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn hne hDc
  obtain ⟨xM, hxM, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hbc
  have hδ : 0 < Dg f xm := Dg_pos hf (hsub01 xm (hwin_sub xm hxm).1 hxm.2)
  set δ := Dg f xm with hδdef
  set B := bet hπ xM with hBdef
  have hB1 : 0 < |B| + 1 := by positivity
  set m := δ / (2 * (|B| + 1)) with hmdef
  have hm : 0 < m := div_pos hδ (by positivity)
  have hmB : m * (|B| + 1) = δ / 2 := by rw [hmdef]; field_simp
  set E : ℝ → ℝ := fun x => Dg f x - m * bet hπ x with hEdef
  have hEpos := comparison E (Yinv hπ) hx0 (Yinv_strictMono hπ)
    (fun x hx hxx0 => hYgt x hx (hxx0.trans hx0z0.le))
    (by
      rw [hYx0]
      intro y hy
      have hy01 := hsub01 y hy.1 hy.2
      exact (((Dg_contOn hf).continuousAt (Ioo_mem_nhds hy01.1 hy01.2)).sub
        (continuousAt_const.mul (bet_contAt hπ hint hy.1 (hY1 y hy.2)))).continuousWithinAt)
    (by
      rw [hYx0]
      intro y hy
      have h1 : δ ≤ Dg f y := isMinOn_iff.mp hmin y hy
      have h2 : bet hπ y ≤ B := isMaxOn_iff.mp hmax y hy
      have h3 : m * bet hπ y ≤ m * (|B| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self B]) hm.le
      show 0 < Dg f y - m * bet hπ y
      linarith)
    (by
      intro x hx
      have hxz : x ≤ z0 := hx.2.trans hx0z0.le
      have hYxz : Yinv hπ x ≤ z0 := by
        have := (Yinv_strictMono hπ).monotone hx.2; rwa [hYx0] at this
      have hYm := hYmem x hx.1 hxz
      have hYpos := Yinv_pos hπ hx.1
      have hxY := hYgt x hx.1 hxz
      have hD : Dg f x = ∫ y in x..Yinv hπ x, Dg f y / y := by
        have := Dg_eq_int hf hP (z := Yinv hπ x) ⟨hYpos, hY1 x hxz⟩ (om_pos hπ hYm)
          (om_lt hπ hYm).le
        rwa [om_Yinv hπ hYm] at this
      have hww : Yinv hπ (Yinv hπ x) ≤ w0 := hYle _ hYxz
      have hww0 : 0 < Yinv hπ (Yinv hπ x) := Yinv_pos hπ hYpos
      have hb := bet_sub hπ hint hx.1 (by linarith [hw1.2]) (by
        have := Phi_mono hπ hint (by linarith)
          (show 2 * Yinv hπ (Yinv hπ x) ≤ w1 by linarith) hw1.2.le
        linarith)
      have hgood : ∀ y ∈ uIcc x (Yinv hπ x), 0 < y ∧ y ≤ z0 := by
        intro y hy; rw [uIcc_of_le hxY.le] at hy
        exact ⟨hx.1.trans_le hy.1, hy.2.trans hYxz⟩
      have hDi : IntervalIntegrable (fun y => Dg f y / y) volume x (Yinv hπ x) := by
        apply ContinuousOn.intervalIntegrable
        intro y hy
        have hy01 := hsub01 y (hgood y hy).1 (hgood y hy).2
        exact (((Dg_contOn hf).continuousAt (Ioo_mem_nhds hy01.1 hy01.2)).div continuousAt_id
          hy01.1.ne').continuousWithinAt
      have hbi : IntervalIntegrable (fun y => bet hπ y / y) volume x (Yinv hπ x) := by
        apply ContinuousOn.intervalIntegrable
        intro y hy
        exact ((bet_contAt hπ hint (hgood y hy).1 (hY1 y (hgood y hy).2)).div continuousAt_id
          (hgood y hy).1.ne').continuousWithinAt
      have e : (∫ y in x..Yinv hπ x, E y / y) =
          (∫ y in x..Yinv hπ x, Dg f y / y) - m * ∫ y in x..Yinv hπ x, bet hπ y / y := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub hDi (hbi.const_mul m)]
        congr 1; ext y; simp only [hEdef]; ring
      rw [e]
      show _ ≤ Dg f x - m * bet hπ x
      have := mul_le_mul_of_nonneg_left hb hm.le
      linarith)
  -- hence `x D(x) ≥ m/2` on `(0, x0]`
  have hlow : ∀ x ∈ Ioc 0 x0, m / 2 ≤ x * Dg f x := by
    intro x hx
    have h1 : 0 < Dg f x - m * bet hπ x := hEpos x hx
    have hxz : x ≤ z0 := hx.2.trans hx0z0.le
    have hΦ := Phi_nonneg hπ hint (Yinv_pos hπ hx.1).le (hYmem x hx.1 hxz).2
    have e : x * (m * bet hπ x) = m * (1 / 2 + Phi π (Yinv hπ x)) := by
      have hx0' : x ≠ 0 := hx.1.ne'
      simp only [bet]; field_simp
    have h2 : x * (m * bet hπ x) < x * Dg f x := mul_lt_mul_of_pos_left (by linarith) hx.1
    have h3 := mul_nonneg hm.le hΦ
    nlinarith
  -- but `x D(x) = F(x) - x f(x) ≤ F(x) - x f(x0) → 0`
  have hx0mem : x0 ∈ Ioc (0:ℝ) 1 := ⟨hx0, by linarith [hw1.2]⟩
  have hup : ∀ x ∈ Ioc 0 x0, x * Dg f x ≤ F f x - x * f x0 := by
    intro x hx
    have hx01 := hsub01 x hx.1 (hx.2.trans hx0z0.le)
    have hfx : f x0 ≤ f x := hf.anti.antitoneOn ⟨hx.1, hx01.2.le⟩ hx0mem hx.2
    have e : x * Dg f x = F f x - x * f x := by
      have hx0' : x ≠ 0 := hx.1.ne'
      simp only [Dg, ES]; field_simp
    rw [e]; nlinarith [hx.1]
  have ht : Tendsto (fun x => F f x - x * f x0) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * f x0) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => x * f x0) (𝓝 0) (𝓝 (0 * f x0)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (F_tendsto_zero hf).sub h1
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), F f x - x * f x0 < m / 2 ∧ x ∈ Ioo 0 x0 :=
    (ht.eventually (eventually_lt_nhds (by linarith))).and (Ioo_mem_nhdsGT hx0)
  obtain ⟨x, hxF, hxI⟩ := hev.exists
  have h1 := hlow x ⟨hxI.1, hxI.2.le⟩
  have h2 := hup x ⟨hxI.1, hxI.2.le⟩
  linarith

/-- Necessity, in the form `∫_0^1 dy/(y π(y)) = ∞` (lower Lebesgue integral). -/
theorem necessity_lintegral {f π : ℝ → ℝ} (hf : InClass f) (hπ : Candidate π)
    (hP : HasPELVE f π) :
    ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal ((y * π y)⁻¹) = ⊤ := by
  by_contra h
  apply necessity hf hπ hP
  refine ⟨(gk_contOn hπ).aestronglyMeasurable measurableSet_Ioc, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => (gk_pos hπ hy).le))]
  exact lt_top_iff_ne_top.mpr h

/-! ## Lemma rmP:pelve:eq (the delay equation), in the variable `t = log(1/y)` -/

/-- `a(t) = A(e^{-t})`. -/
noncomputable def aT (f : ℝ → ℝ) (t : ℝ) : ℝ := ES f (Real.exp (-t))

/-- `s(t) = log(1/Y(e^{-t}))`: the inverse of `σ ↦ σ + τ(σ) = log(1/ω(e^{-σ}))`. -/
noncomputable def sT {π : ℝ → ℝ} (hπ : Candidate π) (t : ℝ) : ℝ :=
  -Real.log (Yinv hπ (Real.exp (-t)))

lemma ES_contOn_Ioc {f : ℝ → ℝ} (hf : InClass f) : ContinuousOn (ES f) (Ioc 0 1) := by
  have hI : IntegrableOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]; exact hf.integ
  have hc := intervalIntegral.continuousOn_primitive_interval hI
  rw [uIcc_of_le zero_le_one] at hc
  exact (hc.mono Ioc_subset_Icc_self).div continuousOn_id (fun y hy => hy.1.ne')

lemma ES_strictAntiOn {f : ℝ → ℝ} (hf : InClass f) : StrictAntiOn (ES f) (Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (ES_contOn_Ioc hf)
  intro x hx
  rw [interior_Ioc] at hx
  rw [(ES_hasDerivAt hf hx).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Dg_pos hf hx)) hx.1

/-- **Lemma rmP:pelve:eq.** For `X ∈ 𝒳` with `π_X = π`: `a` is strictly increasing on
`[0,∞)`, `e^{-t} a(t) → 0`, and for every `t ≥ t₀ = log π(1) > 0` one has
`0 ≤ s(t) < t` and the delay equation `a'(t) = a(t) - a(s(t))`. -/
theorem delay_equation {f π : ℝ → ℝ} (hf : InClass f) (hπ : Candidate π) (hP : HasPELVE f π) :
    StrictMonoOn (aT f) (Ici 0) ∧
    Tendsto (fun t => Real.exp (-t) * aT f t) atTop (𝓝 0) ∧
    0 < Real.log (π 1) ∧
    ∀ t, Real.log (π 1) ≤ t →
      0 ≤ sT hπ t ∧ sT hπ t < t ∧ HasDerivAt (aT f) (aT f t - aT f (sT hπ t)) t := by
  have hπ1 : 1 < π 1 := hπ.gt_one 1 ⟨zero_lt_one, le_rfl⟩
  refine ⟨?_, ?_, Real.log_pos hπ1, ?_⟩
  · intro t1 ht1 t2 ht2 h
    have h1 : (0:ℝ) ≤ t1 := ht1
    have h2 : (0:ℝ) ≤ t2 := ht2
    have hm1 : Real.exp (-t1) ∈ Ioc (0:ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
    have hm2 : Real.exp (-t2) ∈ Ioc (0:ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
    exact ES_strictAntiOn hf hm2 hm1 (Real.exp_lt_exp.mpr (by linarith))
  · have e : ∀ t, F f (Real.exp (-t)) = Real.exp (-t) * aT f t := fun t => by
      have := (Real.exp_pos (-t)).ne'
      simp only [aT, ES]; field_simp
    have hexp : Tendsto (fun t => Real.exp (-t)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
        Eventually.of_forall fun t => Real.exp_pos _⟩
    exact ((F_tendsto_zero hf).comp hexp).congr e
  · intro t ht
    have hy0 : 0 < Real.exp (-t) := Real.exp_pos _
    have hyle : Real.exp (-t) ≤ 1 / π 1 := by
      have e1 : Real.exp (-Real.log (π 1)) = 1 / π 1 := by
        rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
      rw [← e1]; exact Real.exp_le_exp.mpr (by linarith)
    have hy1 : Real.exp (-t) < 1 := hyle.trans_lt ((div_lt_one (by linarith)).mpr hπ1)
    have hYm : Yinv hπ (Real.exp (-t)) ∈ Ioc (0:ℝ) 1 :=
      ⟨Yinv_pos hπ hy0, Yinv_le_one hπ hyle⟩
    have hyY : Real.exp (-t) < Yinv hπ (Real.exp (-t)) := by
      have := om_lt hπ hYm; rwa [om_Yinv hπ hYm] at this
    have hexp_s : Real.exp (-sT hπ t) = Yinv hπ (Real.exp (-t)) := by
      simp only [sT, neg_neg]; exact Real.exp_log (Yinv_pos hπ hy0)
    refine ⟨?_, ?_, ?_⟩
    · simp only [sT]
      exact neg_nonneg.mpr (Real.log_nonpos (Yinv_pos hπ hy0).le hYm.2)
    · have := Real.log_lt_log hy0 hyY
      rw [Real.log_exp] at this
      simp only [sT]; linarith
    · have h1 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
        HasDerivAt.exp (hasDerivAt_neg t)
      have h2 := HasDerivAt.comp t (ES_hasDerivAt hf ⟨hy0, hy1⟩) h1
      have hfy : f (Real.exp (-t)) = ES f (Yinv hπ (Real.exp (-t))) := by
        rw [hP _ hYm, om_Yinv hπ hYm]
      have e : -(Dg f (Real.exp (-t))) / Real.exp (-t) * (Real.exp (-t) * -1) =
          aT f t - aT f (sT hπ t) := by
        rw [show aT f t = ES f (Real.exp (-t)) from rfl,
          show aT f (sT hπ t) = ES f (Real.exp (-sT hπ t)) from rfl, hexp_s, ← hfy]
        simp only [Dg]
        field_simp
      exact h2.congr_deriv e

/-! ## Lemma rmP:pelve:key (the key identity)

We prove it for an arbitrary antiderivative `Fa` of `f` (this generality is used for
sufficiency).  In the variable `x = e^{-t}`, the paper's `c(t) = e^{-t} a'(t)` is
`C(x) = Fa(x) - x f(x)`, `s(t)` corresponds to `z = Y(x)`, and
`∫_{s(t₁)}^{s(t₂)} ε(σ) c(σ) dσ = ∫_{z₂}^{z₁} (y/π y) C(y) / y² dy` (substitute
`y = e^{-σ}`).  So the identity below, with `xᵢ = zᵢ/π zᵢ`, is exactly
`c(t₂) = c(t₁) - ∫_{s(t₁)}^{s(t₂)} ε c`. -/

lemma hasDerivAt_zero_of_bound {R u v : ℝ → ℝ} {z : ℝ}
    (hu : Tendsto (fun z' => u z' - u z) (𝓝 z) (𝓝 0))
    (hv : (fun z' => v z' - v z) =O[𝓝 z] (fun z' => z' - z))
    (hb : ∀ᶠ z' in 𝓝 z, |R z' - R z| ≤ |(u z' - u z) * (v z' - v z)|) :
    HasDerivAt R 0 z := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [smul_zero, sub_zero]
  have hlo : (fun z' => u z' - u z) =o[𝓝 z] (fun _ => (1:ℝ)) :=
    (Asymptotics.isLittleO_one_iff (F := ℝ)).mpr hu
  have hprod := hlo.mul_isBigO hv
  simp only [one_mul] at hprod
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hprod
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [hb] with z' hz'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  exact hz'

section Key
variable {f Fa π : ℝ → ℝ} (hπ : Candidate π) (hfc : ContinuousOn f (Ioc 0 1))
  (hfa : StrictAntiOn f (Ioc 0 1)) (hFa : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt Fa (f x) x)
include hπ hfc hfa hFa

omit hπ hfa in
lemma Fa_cont {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ContinuousAt Fa x := (hFa x hx).continuousAt

omit hπ in
lemma Fa_sub_bounds {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    (v - u) * f v ≤ Fa v - Fa u ∧ Fa v - Fa u ≤ (v - u) * f u := by
  have hsub : uIcc u v ⊆ Ioo 0 1 := by
    rw [uIcc_of_le huv]; exact fun y hy => ⟨hu.trans_le hy.1, hy.2.trans_lt hv⟩
  have hfi : IntervalIntegrable f volume u v :=
    (hfc.mono (hsub.trans Ioo_subset_Ioc_self)).intervalIntegrable
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hFa x (hsub hx)) hfi
  have hmem : ∀ x ∈ Icc u v, x ∈ Ioc (0:ℝ) 1 := fun x hx => ⟨hu.trans_le hx.1, hx.2.trans hv.le⟩
  rw [← hI]
  constructor
  · have := intervalIntegral.integral_mono_on huv intervalIntegrable_const hfi
      (fun x hx => hfa.antitoneOn (hmem x hx) (hmem v ⟨huv, le_rfl⟩) hx.2)
    simpa [intervalIntegral.integral_const] using this
  · have := intervalIntegral.integral_mono_on huv hfi intervalIntegrable_const
      (fun x hx => hfa.antitoneOn (hmem u ⟨le_rfl, huv⟩) (hmem x hx) hx.1)
    simpa [intervalIntegral.integral_const] using this

omit hπ hfa in
lemma Aa_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => Fa y / y) (-(Fa x / x - f x) / x) x := by
  have h := HasDerivAt.div (hFa x hx) (hasDerivAt_id x) hx.1.ne'
  have hx0 : x ≠ 0 := hx.1.ne'
  have e : (f x * id x - Fa x * 1) / id x ^ 2 = -(Fa x / x - f x) / x := by
    simp only [id]; field_simp; ring
  exact h.congr_deriv e

variable (hP : ∀ y ∈ Ioc (0:ℝ) 1, Fa y / y = f (y / π y))
include hP

/-- The function `H(z) = C(ω z)` is differentiable with `H'(z) = ω(z) C(z)/z²`
(written `ω(z) (A(z) - f(z))/z`), although `ω` itself need not be. -/
lemma H_hasDerivAt {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => Fa (z / π z) - z / π z * (Fa z / z))
      (z / π z * (Fa z / z - f z) / z) z := by
  have hz1 : z ∈ Ioc (0:ℝ) 1 := ⟨hz.1, hz.2.le⟩
  have hωc : ContinuousAt (fun y => y / π y) z :=
    ((om_contOn hπ).mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds hz.1 hz.2)
  have hR : HasDerivAt (fun z' => Fa (z' / π z') - z' / π z' * (Fa z' / z') +
      z / π z * (Fa z' / z')) 0 z := by
    refine hasDerivAt_zero_of_bound (u := fun y => y / π y) (v := fun y => Fa y / y)
      (tendsto_sub_nhds_zero_iff.mpr hωc) (Aa_hasDerivAt hfc hFa hz).isBigO_sub ?_
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with z' hz'
    have hz'1 : z' ∈ Ioc (0:ℝ) 1 := ⟨hz'.1, hz'.2.le⟩
    have hPz := hP z hz1
    have hPz' := hP z' hz'1
    -- abbreviations
    set w := z / π z with hw
    set w' := z' / π z' with hw'
    have hw0 : 0 < w := om_pos hπ hz1
    have hw'0 : 0 < w' := om_pos hπ hz'1
    have hw1 : w < 1 := (om_lt hπ hz1).trans hz.2
    have hw'1 : w' < 1 := (om_lt hπ hz'1).trans hz'.2
    set A := Fa z / z
    set A' := Fa z' / z'
    -- in both orders, `0 ≤ R z' - R z ≤ -(w' - w)(A' - A)`
    have key : 0 ≤ (Fa w' - Fa w) - (w' - w) * A' ∧
        (Fa w' - Fa w) - (w' - w) * A' ≤ -((w' - w) * (A' - A)) := by
      rcases le_total w w' with h | h
      · have hb := Fa_sub_bounds hfc hfa hFa hw0 h hw'1
        rw [← hPz, ← hPz'] at hb
        constructor <;> nlinarith [hb.1, hb.2]
      · have hb := Fa_sub_bounds hfc hfa hFa hw'0 h hw1
        rw [← hPz, ← hPz'] at hb
        constructor <;> nlinarith [hb.1, hb.2]
    have e : (Fa w' - w' * A' + w * A') - (Fa w - w * A + w * A) =
        (Fa w' - Fa w) - (w' - w) * A' := by ring
    rw [e, ← abs_neg ((w' - w) * (A' - A))]
    exact abs_le_abs key.2 (by linarith [key.1, abs_nonneg ((w' - w) * (A' - A))])
  have h2 := hR.sub ((Aa_hasDerivAt hfc hFa hz).const_mul (z / π z))
  have hfun : (fun z' => Fa (z' / π z') - z' / π z' * (Fa z' / z')) =
      (fun z' => Fa (z' / π z') - z' / π z' * (Fa z' / z') + z / π z * (Fa z' / z') -
        z / π z * (Fa z' / z')) := by
    funext z'; ring
  rw [hfun]
  exact h2.congr_deriv (by ring)

/-- **Lemma rmP:pelve:key**, for an arbitrary antiderivative `Fa` of `f`:
with `C(x) = Fa(x) - x f(x)` and `0 < z₁ ≤ z₂ < 1`,
`C(ω z₂) - C(ω z₁) = ∫_{z₁}^{z₂} ω(y) C(y) / y² dy`. -/
theorem key_identity_gen {z1 z2 : ℝ} (h1 : 0 < z1) (h12 : z1 ≤ z2) (h2 : z2 < 1) :
    (Fa (z2 / π z2) - z2 / π z2 * f (z2 / π z2)) - (Fa (z1 / π z1) - z1 / π z1 * f (z1 / π z1))
      = ∫ y in z1..z2, (y / π y) * (Fa y - y * f y) / y ^ 2 := by
  have hsub : uIcc z1 z2 ⊆ Ioo 0 1 := by
    rw [uIcc_of_le h12]; exact fun y hy => ⟨h1.trans_le hy.1, hy.2.trans_lt h2⟩
  have hd : ∀ y ∈ uIcc z1 z2, HasDerivAt (fun z => Fa (z / π z) - z / π z * (Fa z / z))
      (y / π y * (Fa y / y - f y) / y) y := fun y hy =>
    H_hasDerivAt hπ hfc hfa hFa hP (hsub hy)
  have hc : ContinuousOn (fun y => y / π y * (Fa y / y - f y) / y) (uIcc z1 z2) := by
    intro y hy
    have hy' := hsub hy
    have hωc : ContinuousAt (fun y => y / π y) y :=
      ((om_contOn hπ).mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds hy'.1 hy'.2)
    have hfc' : ContinuousAt f y := (hfc.mono Ioo_subset_Ioc_self).continuousAt
      (Ioo_mem_nhds hy'.1 hy'.2)
    exact ((hωc.mul (((Fa_cont hfc hFa hy').div continuousAt_id hy'.1.ne').sub hfc')).div
      continuousAt_id hy'.1.ne').continuousWithinAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hcongr : ∫ y in z1..z2, y / π y * (Fa y / y - f y) / y =
      ∫ y in z1..z2, (y / π y) * (Fa y - y * f y) / y ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 : y ≠ 0 := (hsub hy).1.ne'
    field_simp
  rw [← hcongr, hI]
  have hz1 : z1 ∈ Ioc (0:ℝ) 1 := ⟨h1, (h12.trans_lt h2).le⟩
  have hz2 : z2 ∈ Ioc (0:ℝ) 1 := ⟨h1.trans_le h12, h2.le⟩
  rw [hP z1 hz1, hP z2 hz2]

end Key

/-- **Lemma rmP:pelve:key** for `X ∈ 𝒳` with `π_X = π`: with `C(x) = x D(x) = F(x) - x f(x)`
(the paper's `c(t)` at `x = e^{-t}`), for `0 < z₁ ≤ z₂ < 1`,
`C(ω z₂) - C(ω z₁) = ∫_{z₁}^{z₂} ω(y) C(y)/y² dy`. -/
theorem key_identity {f π : ℝ → ℝ} (hf : InClass f) (hπ : Candidate π) (hP : HasPELVE f π)
    {z1 z2 : ℝ} (h1 : 0 < z1) (h12 : z1 ≤ z2) (h2 : z2 < 1) :
    (z2 / π z2) * Dg f (z2 / π z2) - (z1 / π z1) * Dg f (z1 / π z1)
      = ∫ y in z1..z2, (y / π y) * (y * Dg f y) / y ^ 2 := by
  have hk := key_identity_gen (Fa := F f) hπ hf.cont hf.anti (fun x hx => F_hasDerivAt hf hx)
    (fun y hy => hP y hy) h1 h12 h2
  have hC : ∀ x, 0 < x → x * Dg f x = F f x - x * f x := fun x hx => by
    have := hx.ne'; simp only [Dg, ES]; field_simp
  have hz1 : z1 ∈ Ioc (0:ℝ) 1 := ⟨h1, (h12.trans_lt h2).le⟩
  have hz2 : z2 ∈ Ioc (0:ℝ) 1 := ⟨h1.trans_le h12, h2.le⟩
  rw [hC _ (om_pos hπ hz1), hC _ (om_pos hπ hz2), hk]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le h12] at hy
  simp only
  rw [hC y (h1.trans_le hy.1)]

/-- Consequence of the key identity: `c` is non-increasing in `t`, i.e. `C(ω z)` is
non-decreasing in `z`. -/
theorem key_mono {f π : ℝ → ℝ} (hf : InClass f) (hπ : Candidate π) (hP : HasPELVE f π)
    {z1 z2 : ℝ} (h1 : 0 < z1) (h12 : z1 ≤ z2) (h2 : z2 < 1) :
    (z1 / π z1) * Dg f (z1 / π z1) ≤ (z2 / π z2) * Dg f (z2 / π z2) := by
  have hk := key_identity hf hπ hP h1 h12 h2
  have hnn : 0 ≤ ∫ y in z1..z2, (y / π y) * (y * Dg f y) / y ^ 2 := by
    apply intervalIntegral.integral_nonneg h12
    intro y hy
    have hy1 : y ∈ Ioc (0:ℝ) 1 := ⟨h1.trans_le hy.1, (hy.2.trans_lt h2).le⟩
    have hD := Dg_pos hf ⟨hy1.1, hy.2.trans_lt h2⟩
    have hom := om_pos hπ hy1
    exact div_nonneg (mul_nonneg hom.le (mul_nonneg hy1.1.le hD.le)) (sq_nonneg y)
  linarith

/-! ## Examples: curves that are not attainable (from necessity) -/

lemma integrable_of_le_near0 {π : ℝ → ℝ} (hπ : Candidate π) {y1 : ℝ} (hy1 : y1 ∈ Ioo (0:ℝ) 1)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Ioc 0 y1)) (hle : ∀ y ∈ Ioc 0 y1, gk π y ≤ h y) :
    IntegrableOn (gk π) (Ioc 0 1) := by
  have h1 : IntegrableOn (gk π) (Ioc 0 y1) := by
    refine hh.mono' (((gk_contOn hπ).mono (Ioc_subset_Ioc_right hy1.2.le)).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (gk_pos hπ ⟨hy.1, hy.2.trans hy1.2.le⟩)]
    exact hle y hy
  have h2 : IntegrableOn (gk π) (Ioc y1 1) :=
    (((gk_contOn hπ).mono fun y hy => ⟨hy1.1.trans_le hy.1, hy.2⟩).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  rw [← Ioc_union_Ioc_eq_Ioc hy1.1.le hy1.2.le]
  exact h1.union h2

/-- **Example (power growth).** If `π(y) ≥ c y^{-δ}` near `0` (`c, δ > 0`), no `X ∈ 𝒳` has
`π_X = π`. -/
theorem not_attainable_pow {π : ℝ → ℝ} (hπ : Candidate π) {c δ y1 : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hy1 : y1 ∈ Ioo (0:ℝ) 1) (hb : ∀ y ∈ Ioc 0 y1, c * y ^ (-δ) ≤ π y) :
    ¬ ∃ f, InClass f ∧ HasPELVE f π := by
  rintro ⟨f, hf, hP⟩
  apply necessity hf hπ hP
  refine integrable_of_le_near0 hπ hy1 (h := fun y => c⁻¹ * y ^ (δ - 1)) ?_ ?_
  · have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := y1)
      (show (-1:ℝ) < δ - 1 by linarith)).const_mul c⁻¹
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy1.1.le).mp this
  · intro y hy
    have hy0 := hy.1
    have hpos : 0 < y * (c * y ^ (-δ)) := by positivity
    have hle : y * (c * y ^ (-δ)) ≤ y * π y := mul_le_mul_of_nonneg_left (hb y hy) hy0.le
    have e : (y * (c * y ^ (-δ)))⁻¹ = c⁻¹ * y ^ (δ - 1) := by
      rw [Real.rpow_neg hy0.le, Real.rpow_sub_one hy0.ne']
      have : 0 < y ^ δ := by positivity
      field_simp
    calc gk π y = (y * π y)⁻¹ := rfl
      _ ≤ (y * (c * y ^ (-δ)))⁻¹ := inv_anti₀ hpos hle
      _ = c⁻¹ * y ^ (δ - 1) := e

/-- **Example (log growth of order `1+δ`).** If `π(y) ≥ c (log(1/y))^{1+δ}` near `0`
(`c, δ > 0`), no `X ∈ 𝒳` has `π_X = π`. (Here `log(1/y) = -log y`.) -/
theorem not_attainable_log {π : ℝ → ℝ} (hπ : Candidate π) {c δ y1 : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hy1 : y1 ∈ Ioo (0:ℝ) 1)
    (hb : ∀ y ∈ Ioc 0 y1, c * (-Real.log y) ^ (1 + δ) ≤ π y) :
    ¬ ∃ f, InClass f ∧ HasPELVE f π := by
  rintro ⟨f, hf, hP⟩
  apply necessity hf hπ hP
  have hlogpos : ∀ y ∈ Ioc (0:ℝ) y1, 0 < -Real.log y := fun y hy =>
    neg_pos.mpr (Real.log_neg hy.1 (hy.2.trans_lt hy1.2))
  -- antiderivative `G(y) = δ⁻¹ (log 1/y)^{-δ}`
  set G : ℝ → ℝ := fun y => δ⁻¹ * (-Real.log y) ^ (-δ) with hG
  set g' : ℝ → ℝ := fun y => y⁻¹ * (-Real.log y) ^ (-δ - 1) with hg'
  have hGcont : ContinuousOn G (Icc 0 y1) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h0 | h0
    · subst h0
      have hG0 : G 0 = 0 := by
        simp only [hG, Real.log_zero, neg_zero]
        rw [Real.zero_rpow (by linarith)]; ring
      have ht : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := by
        rw [hG0]
        have h1 : Tendsto (fun y => -Real.log y) (𝓝[>] (0:ℝ)) atTop :=
          tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
        have h2 := ((tendsto_rpow_neg_atTop hδ).comp h1).const_mul δ⁻¹
        rw [mul_zero] at h2
        exact h2
      have hc' : ContinuousWithinAt G (Ici 0) 0 := continuousWithinAt_Ioi_iff_Ici.mp ht
      exact hc'.mono fun y hy => hy.1
    · have hy' : y ∈ Ioc (0:ℝ) y1 := ⟨h0, hy.2⟩
      have h1 : ContinuousAt (fun y => -Real.log y) y :=
        (Real.continuousAt_log h0.ne').neg
      exact (continuousAt_const.mul (h1.rpow_const (Or.inl (hlogpos y hy').ne'))).continuousWithinAt
  have hGderiv : ∀ y ∈ Ioo 0 y1, HasDerivAt G (g' y) y := by
    intro y hy
    have hy' : y ∈ Ioc (0:ℝ) y1 := ⟨hy.1, hy.2.le⟩
    have h1 := ((Real.hasDerivAt_log hy.1.ne').neg).rpow_const (p := -δ)
      (Or.inl (hlogpos y hy').ne')
    have h2 := h1.const_mul δ⁻¹
    refine h2.congr_deriv ?_
    have hδ0 : δ ≠ 0 := hδ.ne'
    simp only [hg', Pi.neg_apply]
    field_simp
  have hg'pos : ∀ y ∈ Ioo 0 y1, 0 ≤ g' y := fun y hy => by
    have := hlogpos y ⟨hy.1, hy.2.le⟩
    have : 0 < y := hy.1
    simp only [hg']; positivity
  have hgi : IntegrableOn g' (Ioc 0 y1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hGcont hGderiv hg'pos
  refine integrable_of_le_near0 hπ hy1 (h := fun y => c⁻¹ * g' y) (hgi.const_mul c⁻¹) ?_
  intro y hy
  have hy0 := hy.1
  have hL := hlogpos y hy
  have hpos : 0 < y * (c * (-Real.log y) ^ (1 + δ)) := by positivity
  have hle : y * (c * (-Real.log y) ^ (1 + δ)) ≤ y * π y :=
    mul_le_mul_of_nonneg_left (hb y hy) hy0.le
  have e : (y * (c * (-Real.log y) ^ (1 + δ)))⁻¹ = c⁻¹ * g' y := by
    simp only [hg']
    rw [show -δ - 1 = -(1 + δ) by ring, Real.rpow_neg hL.le]
    have : 0 < (-Real.log y) ^ (1 + δ) := by positivity
    field_simp
  calc gk π y = (y * π y)⁻¹ := rfl
    _ ≤ (y * (c * (-Real.log y) ^ (1 + δ)))⁻¹ := inv_anti₀ hpos hle
    _ = c⁻¹ * g' y := e

/-! ## Sufficiency: construction by steps

Given a candidate `π`, put `w = ω(1) = 1/π(1)`.  On the body `[w,1]` take `f(x) = -x`,
and `K = F(1) = f(w) = -w`.  For `x < w` the relation `f(x) = A(Y x)` with
`A(z) = (K - ∫_z^1 f)/z` determines `f(x)` from `f` on `[Y x, 1]`, `Y x > x`: this is the
method of steps, here implemented by iterating the operator `Op` and observing that the
iterates stabilise on `[ω^k(1), 1]`. -/

/-- Helper: continuity on `(0,1]` from continuity on every `[a,1]`. -/
lemma contOn_Ioc_of_Icc {g : ℝ → ℝ} (h : ∀ a ∈ Ioo (0:ℝ) 1, ContinuousOn g (Icc a 1)) :
    ContinuousOn g (Ioc 0 1) := by
  intro x hx
  have ha : x / 2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine (h _ ha x ⟨by linarith [hx.1], hx.2⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Ioi (x / 2), isOpen_Ioi, by simp only [mem_Ioi]; linarith [hx.1],
    fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩

/-- Helper: bounded integrals of a nonnegative continuous function give integrability. -/
lemma integrableOn_Ioc_of_bounded {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg : ContinuousOn g (Ioc 0 b)) (hnn : ∀ x ∈ Ioc 0 b, 0 ≤ g x) {M : ℝ}
    (hM : ∀ a ∈ Ioo 0 b, ∫ x in a..b, g x ≤ M) : IntegrableOn g (Ioc 0 b) := by
  set a : ℕ → ℝ := fun n => b / ((n:ℝ) + 2) with hadef
  have hapos : ∀ n, 0 < a n := fun n => by simp only [hadef]; positivity
  have halt : ∀ n, a n < b := fun n => by
    simp only [hadef]
    rw [div_lt_iff₀ (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (h1.inv_tendsto_atTop).const_mul b
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [hadef, div_eq_mul_inv, Pi.inv_apply]
  have hcov : AECover (volume.restrict (Ioc 0 b)) atTop (fun n => Ioc (a n) b) :=
    aecover_Ioc_of_Ioc ha tendsto_const_nhds
  have hset : ∀ n, Ioc (a n) b ∩ Ioc 0 b = Ioc (a n) b := fun n =>
    inter_eq_left.mpr (Ioc_subset_Ioc_left (hapos n).le)
  have hsub : ∀ n, Icc (a n) b ⊆ Ioc 0 b := fun n y hy => ⟨(hapos n).trans_le hy.1, hy.2⟩
  refine hcov.integrable_of_integral_norm_bounded M (fun n => ?_) (Eventually.of_forall fun n => ?_)
  · show Integrable g (((volume : Measure ℝ).restrict (Ioc 0 b)).restrict (Ioc (a n) b))
    rw [Measure.restrict_restrict measurableSet_Ioc, hset n]
    exact ((hg.mono (hsub n)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · show ∫ x in Ioc (a n) b, ‖g x‖ ∂((volume : Measure ℝ).restrict (Ioc 0 b)) ≤ M
    rw [Measure.restrict_restrict measurableSet_Ioc, hset n]
    have e : ∫ x in Ioc (a n) b, ‖g x‖ = ∫ x in Ioc (a n) b, g x := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      exact Real.norm_of_nonneg (hnn x ⟨(hapos n).trans hx.1, hx.2⟩)
    rw [e, ← intervalIntegral.integral_of_le (halt n).le]
    exact hM (a n) ⟨hapos n, halt n⟩

section Suff
variable {π : ℝ → ℝ} (hπ : Candidate π)

/-- `w = ω(1) = 1/π(1)`. -/
noncomputable def wq (π : ℝ → ℝ) : ℝ := 1 / π 1

/-- One step of the method of steps. -/
noncomputable def Op (g : ℝ → ℝ) : ℝ → ℝ := fun x =>
  if wq π ≤ x then -x else (-wq π - ∫ u in (Yinv hπ x)..1, g u) / Yinv hπ x

/-- The iterates. -/
noncomputable def gs : ℕ → ℝ → ℝ
  | 0 => fun x => -x
  | k + 1 => Op hπ (gs k)

/-- The step points `y_k = ω^k(1)`. -/
noncomputable def yk (π : ℝ → ℝ) (k : ℕ) : ℝ := (Om π)^[k] 1

include hπ

lemma wq_mem : wq π ∈ Ioo (0:ℝ) 1 := by
  have h1 := hπ.gt_one 1 ⟨zero_lt_one, le_rfl⟩
  exact ⟨om_pos hπ ⟨zero_lt_one, le_rfl⟩, (div_lt_one (by linarith)).mpr h1⟩

lemma Yinv_wq : Yinv hπ (wq π) = 1 := Yinv_om hπ ⟨zero_lt_one, le_rfl⟩

omit hπ in
lemma yk_succ (k : ℕ) : yk π (k + 1) = Om π (yk π k) := Function.iterate_succ_apply' _ _ _

lemma yk_mem (k : ℕ) : yk π k ∈ Ioc (0:ℝ) 1 := by
  induction k with
  | zero => exact ⟨zero_lt_one, le_rfl⟩
  | succ k ih =>
    rw [yk_succ, Om_of_mem ih]
    exact ⟨om_pos hπ ih, ((om_lt hπ ih).trans_le ih.2).le⟩

lemma yk_lt (k : ℕ) : yk π (k + 1) < yk π k := by
  rw [yk_succ, Om_of_mem (yk_mem hπ k)]; exact om_lt hπ (yk_mem hπ k)

lemma yk_one : yk π 1 = wq π := by
  rw [yk_succ]; exact Om_of_mem ⟨zero_lt_one, le_rfl⟩

lemma yk_anti : Antitone (yk π) := antitone_nat_of_succ_le fun k => (yk_lt hπ k).le

lemma yk_succ_le_wq (k : ℕ) : yk π (k + 1) ≤ wq π := by
  rw [← yk_one hπ]; exact yk_anti hπ (by omega)

lemma Yinv_yk (k : ℕ) : Yinv hπ (yk π (k + 1)) = yk π k := by
  rw [yk_succ, Yinv_Om]

lemma yk_small {x : ℝ} (hx : 0 < x) : ∃ k, yk π k ≤ x := by
  by_contra hcon
  push Not at hcon
  have hbdd : BddBelow (range (yk π)) := ⟨x, by rintro _ ⟨k, rfl⟩; exact (hcon k).le⟩
  have ht := tendsto_atTop_ciInf (yk_anti hπ) hbdd
  set L := ⨅ k, yk π k with hL
  have hLx : x ≤ L := le_ciInf fun k => (hcon k).le
  have hL1 : L ≤ 1 := (ciInf_le hbdd 0).trans (yk_mem hπ 0).2
  have hLmem : L ∈ Ioc (0:ℝ) 1 := ⟨hx.trans_le hLx, hL1⟩
  have h1 : Tendsto (fun k => yk π (k + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mpr ht
  have h2 : Tendsto (fun k => yk π (k + 1)) atTop (𝓝 (Om π L)) := by
    have := ((Om_continuous hπ).tendsto L).comp ht
    refine this.congr fun k => ?_
    simp only [Function.comp, yk_succ]
  have := tendsto_nhds_unique h1 h2
  rw [Om_of_mem hLmem] at this
  have := om_lt hπ hLmem
  linarith

lemma Op_local {g g' : ℝ → ℝ} {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (h : EqOn g g' (Icc a 1)) :
    EqOn (Op hπ g) (Op hπ g') (Icc (Om π a) 1) := by
  intro x hx
  simp only [Op]
  split_ifs with hw
  · rfl
  · have hYa : a ≤ Yinv hπ x := by
      have := (Yinv_strictMono hπ).monotone hx.1; rwa [Yinv_Om] at this
    have hY1 : Yinv hπ x ≤ 1 := by
      have := (Yinv_strictMono hπ).monotone (not_le.mp hw).le; rwa [Yinv_wq hπ] at this
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hY1] at hu
    exact h ⟨hYa.trans hu.1, hu.2⟩

lemma gs_stab (k : ℕ) : ∀ j, EqOn (gs hπ (k + j)) (gs hπ k) (Icc (yk π k) 1) := by
  induction k with
  | zero =>
    intro j x hx
    have hx1 : x = 1 := le_antisymm hx.2 (by simpa [yk] using hx.1)
    subst hx1
    cases j with
    | zero => rfl
    | succ j =>
      rw [zero_add, show gs hπ (j + 1) = Op hπ (gs hπ j) from rfl]
      simp only [Op, if_pos (wq_mem hπ).2.le, gs]
  | succ k ih =>
    intro j
    rw [show k + 1 + j = (k + j) + 1 by omega, show gs hπ (k + j + 1) = Op hπ (gs hπ (k + j)) from rfl,
      show gs hπ (k + 1) = Op hπ (gs hπ k) from rfl, yk_succ]
    exact Op_local hπ (yk_mem hπ k) (ih j)

/-- The constructed quantile function. -/
noncomputable def fq (x : ℝ) : ℝ :=
  if h : 0 < x then gs hπ (Classical.choose (yk_small hπ h)) x else 0

lemma fq_eq_gs (k : ℕ) {x : ℝ} (hx : x ∈ Icc (yk π k) 1) : fq hπ x = gs hπ k x := by
  have hx0 : 0 < x := (yk_mem hπ k).1.trans_le hx.1
  simp only [fq, dif_pos hx0]
  have hk0 := Classical.choose_spec (yk_small hπ hx0)
  set k0 := Classical.choose (yk_small hπ hx0)
  have h1 := gs_stab hπ k0 k ⟨hk0, hx.2⟩
  have h2 := gs_stab hπ k k0 hx
  rw [← h1, ← h2, add_comm]

lemma fq_body {x : ℝ} (hx : x ∈ Icc (wq π) 1) : fq hπ x = -x := by
  rw [fq_eq_gs hπ 1 (by rwa [yk_one hπ]), show gs hπ 1 = Op hπ (gs hπ 0) from rfl]
  simp only [Op, if_pos hx.1]

/-- `Fs x = K - ∫_x^1 f`, the antiderivative with `Fs(1) = K = -w`. -/
noncomputable def Fs (x : ℝ) : ℝ := -wq π - ∫ u in x..1, fq hπ u

lemma fq_fix {x : ℝ} (hx : x ∈ Ioc 0 (wq π)) : fq hπ x = Fs hπ (Yinv hπ x) / Yinv hπ x := by
  rcases eq_or_lt_of_le hx.2 with h | h
  · rw [h, Yinv_wq hπ, fq_body hπ ⟨le_rfl, (wq_mem hπ).2.le⟩]
    simp [Fs]
  obtain ⟨k, hk⟩ := yk_small hπ hx.1
  have hxk : x ∈ Icc (yk π (k + 1)) 1 := ⟨(yk_lt hπ k).le.trans hk, by linarith [(wq_mem hπ).2]⟩
  rw [fq_eq_gs hπ (k + 1) hxk, show gs hπ (k + 1) = Op hπ (gs hπ k) from rfl]
  simp only [Op, if_neg (not_le.mpr h), Fs]
  have hxY : x < Yinv hπ x := by
    have hYm : Yinv hπ x ∈ Ioc (0:ℝ) 1 := ⟨Yinv_pos hπ hx.1, by
      have := (Yinv_strictMono hπ).monotone hx.2; rwa [Yinv_wq hπ] at this⟩
    have := om_lt hπ hYm; rwa [om_Yinv hπ hYm] at this
  have hY1 : Yinv hπ x ≤ 1 := by
    have := (Yinv_strictMono hπ).monotone hx.2; rwa [Yinv_wq hπ] at this
  congr 2
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hY1] at hu
  exact (fq_eq_gs hπ k ⟨hk.trans (hxY.le.trans hu.1), hu.2⟩).symm

lemma fq_contOn_yk (k : ℕ) : ContinuousOn (fq hπ) (Icc (yk π k) 1) := by
  induction k with
  | zero =>
    have : Icc (yk π 0) 1 = {1} := by simp [yk]
    rw [this]; exact continuousOn_singleton _ _
  | succ k ih =>
    have hk := yk_mem hπ k
    have hI : ContinuousOn (fun z => ∫ u in z..1, fq hπ u) (Icc (yk π k) 1) := by
      have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
        (a := yk π k) (b := 1) (by rw [uIcc_of_le hk.2]; exact ih.integrableOn_Icc)
      rwa [uIcc_of_le hk.2] at this
    have hA : ContinuousOn (fun z => Fs hπ z / z) (Icc (yk π k) 1) :=
      (continuousOn_const.sub hI).div continuousOn_id fun z hz => (hk.1.trans_le hz.1).ne'
    have hmaps : MapsTo (Yinv hπ) (Icc (yk π (k + 1)) (wq π)) (Icc (yk π k) 1) := by
      intro x hx
      constructor
      · have := (Yinv_strictMono hπ).monotone hx.1; rwa [Yinv_yk] at this
      · have := (Yinv_strictMono hπ).monotone hx.2; rwa [Yinv_wq hπ] at this
    have h1 : ContinuousOn (fq hπ) (Icc (yk π (k + 1)) (wq π)) := by
      refine (hA.comp (Yinv_continuous hπ).continuousOn hmaps).congr fun x hx => ?_
      exact fq_fix hπ ⟨(yk_mem hπ (k + 1)).1.trans_le hx.1, hx.2⟩
    have h2 : ContinuousOn (fq hπ) (Icc (wq π) 1) :=
      (continuous_neg.continuousOn).congr fun x hx => fq_body hπ hx
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (yk_succ_le_wq hπ k) (wq_mem hπ).2.le] at this

lemma fq_contOn_Icc {a : ℝ} (ha : 0 < a) : ContinuousOn (fq hπ) (Icc a 1) := by
  obtain ⟨k, hk⟩ := yk_small hπ ha
  exact (fq_contOn_yk hπ k).mono (Icc_subset_Icc_left hk)

lemma fq_contOn : ContinuousOn (fq hπ) (Ioc 0 1) :=
  contOn_Ioc_of_Icc fun a ha => fq_contOn_Icc hπ ha.1

lemma Fs_contOn_Icc {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) : ContinuousOn (Fs hπ) (Icc a 1) := by
  have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
    (a := a) (b := 1) (f := fq hπ)
    (by rw [uIcc_of_le ha.2.le]; exact (fq_contOn_Icc hπ ha.1).integrableOn_Icc)
  rw [uIcc_of_le ha.2.le] at this
  exact continuousOn_const.sub this

lemma Fs_contOn : ContinuousOn (Fs hπ) (Ioc 0 1) := contOn_Ioc_of_Icc fun a ha => Fs_contOn_Icc hπ ha

lemma Fs_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (Fs hπ) (fq hπ x) x := by
  have hi : IntervalIntegrable (fq hπ) volume x 1 :=
    ((fq_contOn_Icc hπ hx.1).mono (by rw [uIcc_of_le hx.2.le])).intervalIntegrable
  have h := intervalIntegral.integral_hasDerivAt_left hi
    (((fq_contOn hπ).mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (((fq_contOn hπ).mono Ioo_subset_Ioc_self).continuousAt (Ioo_mem_nhds hx.1 hx.2))
  exact (h.const_sub (-wq π)).congr_deriv (neg_neg _)

/-- The PELVE relation for the construction (with the antiderivative `Fs`). -/
lemma Fs_pelve {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : Fs hπ y / y = fq hπ (y / π y) := by
  have hx : y / π y ∈ Ioc 0 (wq π) := ⟨om_pos hπ hy, om_le_one hπ hy⟩
  rw [fq_fix hπ hx, Yinv_om hπ hy]

end Suff

/-- Comparison by first crossing, with the relation needed only strictly inside. -/
lemma comparison_open (E Y : ℝ → ℝ) {x0 : ℝ} (hx0 : 0 < x0) (hYm : StrictMono Y)
    (hYgt : ∀ x, 0 < x → x ≤ x0 → x < Y x)
    (hE : ContinuousOn E (Ioc 0 (Y x0)))
    (hwin : ∀ x ∈ Icc x0 (Y x0), 0 < E x)
    (hsub : ∀ x ∈ Ioo 0 x0, ∫ y in x..Y x, E y / y ≤ E x) :
    ∀ x ∈ Ioc 0 x0, 0 < E x := by
  by_contra hcon
  simp only [not_forall, not_lt] at hcon
  obtain ⟨x1, hx1, hE1⟩ := hcon
  set S : Set ℝ := Icc x1 x0 ∩ E ⁻¹' Iic 0 with hS
  have hSsub : Icc x1 x0 ⊆ Ioc 0 (Y x0) := fun y hy =>
    ⟨hx1.1.trans_le hy.1, hy.2.trans (hYgt x0 hx0 le_rfl).le⟩
  have hSc : IsClosed S := (hE.mono hSsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨x1, ⟨le_rfl, hx1.2⟩, hE1⟩
  have hSb : BddAbove S := ⟨x0, fun y hy => hy.1.2⟩
  have hxs : sSup S ∈ S := hSc.csSup_mem hSne hSb
  have hxs0 : 0 < sSup S := hx1.1.trans_le hxs.1.1
  have hxsx0 : sSup S ≤ x0 := hxs.1.2
  have h3 : E (sSup S) ≤ 0 := hxs.2
  have hlt0 : sSup S < x0 := by
    refine lt_of_le_of_ne hxsx0 fun h => ?_
    have := hwin x0 ⟨le_rfl, (hYgt x0 hx0 le_rfl).le⟩
    rw [← h] at this; linarith
  have hlt : sSup S < Y (sSup S) := hYgt _ hxs0 hxsx0
  have hYle : Y (sSup S) ≤ Y x0 := hYm.monotone hxsx0
  have hpos : ∀ y ∈ Ioo (sSup S) (Y (sSup S)), 0 < E y / y := by
    intro y hy
    have hy0 : 0 < y := hxs0.trans hy.1
    apply div_pos _ hy0
    by_cases hyx0 : y ≤ x0
    · by_contra hneg
      rw [not_lt] at hneg
      have hmem : y ∈ S := ⟨⟨hxs.1.1.trans hy.1.le, hyx0⟩, hneg⟩
      have := le_csSup hSb hmem
      linarith [hy.1]
    · exact hwin y ⟨(not_le.mp hyx0).le, hy.2.le.trans hYle⟩
  have hii : IntervalIntegrable (fun y => E y / y) volume (sSup S) (Y (sSup S)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlt.le]
    exact (hE.mono fun y hy => ⟨hxs0.trans_le hy.1, hy.2.trans hYle⟩).div continuousOn_id
      (fun y hy => (hxs0.trans_le hy.1).ne')
  have h1 := intervalIntegral.intervalIntegral_pos_of_pos_on hii hpos hlt
  have h2 := hsub (sSup S) ⟨hxs0, hlt0⟩
  linarith

section SuffB
variable {π : ℝ → ℝ} (hπ : Candidate π)
include hπ

lemma Fs_one : Fs hπ 1 = -wq π := by simp [Fs]

lemma Fs_window {y : ℝ} (hy : y ∈ Icc (wq π) 1) : Fs hπ y = -wq π + (1 - y ^ 2) / 2 := by
  have e : ∫ u in y..1, fq hπ u = ∫ u in y..1, -u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hy.2] at hu
    exact fq_body hπ ⟨hy.1.trans hu.1, hu.2⟩
  have e2 : ∫ u in y..1, -u = -((1 ^ 2 - y ^ 2) / 2) := by
    rw [intervalIntegral.integral_neg, integral_id]
  simp only [Fs, e, e2]
  ring

lemma Ds_window {y : ℝ} (hy : y ∈ Icc (wq π) 1) : 0 < Fs hπ y / y - fq hπ y := by
  have hw := wq_mem hπ
  have hy0 : 0 < y := hw.1.trans_le hy.1
  rw [Fs_window hπ hy, fq_body hπ hy]
  have e : (-wq π + (1 - y ^ 2) / 2) / y - -y =
      ((1 - wq π) ^ 2 / 2 + (y ^ 2 - wq π ^ 2) / 2) / y := by
    field_simp; ring
  rw [e]
  apply div_pos _ hy0
  have : wq π ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hw.1.le hy.1 2
  nlinarith [hw.2]

lemma Ds_contOn : ContinuousOn (fun y => Fs hπ y / y - fq hπ y) (Ioc 0 1) :=
  ((Fs_contOn hπ).div continuousOn_id fun y hy => hy.1.ne').sub (fq_contOn hπ)

/-- `∫_a^b D/u = A(a) - A(b)` for the construction. -/
lemma As_identity {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫ u in a..b, (Fs hπ u / u - fq hπ u) / u = Fs hπ a / a - Fs hπ b / b := by
  have hsub : uIcc a b ⊆ Ioo 0 1 := by
    rw [uIcc_of_le hab]; exact fun y hy => ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun y => Fs hπ y / y)
      (-(Fs hπ y / y - fq hπ y) / y) y := fun y hy =>
    Aa_hasDerivAt (fq_contOn hπ) (fun x hx => Fs_hasDerivAt hπ hx) (hsub hy)
  have hcont : ContinuousOn (fun y => -(Fs hπ y / y - fq hπ y) / y) (uIcc a b) :=
    ((Ds_contOn hπ).mono (hsub.trans Ioo_subset_Ioc_self)).neg.div continuousOn_id
      (fun y hy => (hsub hy).1.ne')
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have e : (∫ y in a..b, -(Fs hπ y / y - fq hπ y) / y) =
      -∫ y in a..b, (Fs hπ y / y - fq hπ y) / y := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext y; ring
  linarith

lemma Yinv_lt_one {x : ℝ} (hx : x < wq π) : Yinv hπ x < 1 := by
  have := Yinv_strictMono hπ hx; rwa [Yinv_wq hπ] at this

lemma Yinv_mem {x : ℝ} (hx : x ∈ Ioc 0 (wq π)) : Yinv hπ x ∈ Ioc (0:ℝ) 1 :=
  ⟨Yinv_pos hπ hx.1, by have := (Yinv_strictMono hπ).monotone hx.2; rwa [Yinv_wq hπ] at this⟩

lemma lt_Yinv {x : ℝ} (hx : x ∈ Ioc 0 (wq π)) : x < Yinv hπ x := by
  have := om_lt hπ (Yinv_mem hπ hx); rwa [om_Yinv hπ (Yinv_mem hπ hx)] at this

/-- `D > 0` on `(0,1]` for the construction (the paper's `a' > 0`). -/
lemma Ds_pos {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : 0 < Fs hπ y / y - fq hπ y := by
  rcases le_or_gt (wq π) y with h | h
  · exact Ds_window hπ ⟨h, hy.2⟩
  have hw := wq_mem hπ
  refine comparison_open (fun y => Fs hπ y / y - fq hπ y) (Yinv hπ) hw.1 (Yinv_strictMono hπ)
    (fun x hx hxw => lt_Yinv hπ ⟨hx, hxw⟩) (by rw [Yinv_wq hπ]; exact Ds_contOn hπ)
    (by rw [Yinv_wq hπ]; exact fun x hx => Ds_window hπ hx) ?_ y ⟨hy.1, h.le⟩
  intro x hx
  have hxm : x ∈ Ioc 0 (wq π) := ⟨hx.1, hx.2.le⟩
  rw [As_identity hπ hx.1 (lt_Yinv hπ hxm).le (Yinv_lt_one hπ hx.2), fq_fix hπ hxm]

lemma As_strictAntiOn : StrictAntiOn (fun y => Fs hπ y / y) (Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    ((Fs_contOn hπ).div continuousOn_id fun y hy => hy.1.ne')
  intro x hx
  rw [interior_Ioc] at hx
  show deriv (fun y => Fs hπ y / y) x < 0
  rw [(Aa_hasDerivAt (fq_contOn hπ) (fun x hx => Fs_hasDerivAt hπ hx) hx).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Ds_pos hπ ⟨hx.1, hx.2.le⟩)) hx.1

lemma fq_strictAntiOn : StrictAntiOn (fq hπ) (Ioc 0 1) := by
  intro x hx x' hx' hxx'
  have hw := wq_mem hπ
  rcases le_or_gt (wq π) x with h | h
  · rw [fq_body hπ ⟨h, hx.2⟩, fq_body hπ ⟨h.trans hxx'.le, hx'.2⟩]; linarith
  have hxm : x ∈ Ioc 0 (wq π) := ⟨hx.1, h.le⟩
  rw [fq_fix hπ hxm]
  have hYx := Yinv_mem hπ hxm
  rcases le_or_gt x' (wq π) with h' | h'
  · have hxm' : x' ∈ Ioc 0 (wq π) := ⟨hx'.1, h'⟩
    rw [fq_fix hπ hxm']
    exact As_strictAntiOn hπ hYx (Yinv_mem hπ hxm') (Yinv_strictMono hπ hxx')
  · rw [fq_body hπ ⟨h'.le, hx'.2⟩]
    have h1 := As_strictAntiOn hπ hYx ⟨zero_lt_one, le_rfl⟩ (Yinv_lt_one hπ h)
    simp only [Fs_one hπ, div_one] at h1
    linarith

/-- The key identity for the construction. -/
lemma key_suff {z1 z2 : ℝ} (h1 : 0 < z1) (h12 : z1 ≤ z2) (h2 : z2 < 1) :
    (Fs hπ (z2 / π z2) - z2 / π z2 * fq hπ (z2 / π z2)) -
      (Fs hπ (z1 / π z1) - z1 / π z1 * fq hπ (z1 / π z1))
      = ∫ y in z1..z2, (y / π y) * (Fs hπ y - y * fq hπ y) / y ^ 2 :=
  key_identity_gen hπ (fq_contOn hπ) (fq_strictAntiOn hπ) (fun x hx => Fs_hasDerivAt hπ hx)
    (fun y hy => Fs_pelve hπ hy) h1 h12 h2

lemma Cs_pos {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : 0 < Fs hπ y - y * fq hπ y := by
  have h := Ds_pos hπ hy
  have e : Fs hπ y - y * fq hπ y = y * (Fs hπ y / y - fq hπ y) := by
    have := hy.1.ne'; field_simp
  rw [e]; exact mul_pos hy.1 h

lemma Cs_mono {z1 z2 : ℝ} (h1 : 0 < z1) (h12 : z1 ≤ z2) (h2 : z2 < 1) :
    Fs hπ (z1 / π z1) - z1 / π z1 * fq hπ (z1 / π z1) ≤
      Fs hπ (z2 / π z2) - z2 / π z2 * fq hπ (z2 / π z2) := by
  have hk := key_suff hπ h1 h12 h2
  have hnn : 0 ≤ ∫ y in z1..z2, (y / π y) * (Fs hπ y - y * fq hπ y) / y ^ 2 := by
    apply intervalIntegral.integral_nonneg h12
    intro y hy
    have hy1 : y ∈ Ioc (0:ℝ) 1 := ⟨h1.trans_le hy.1, (hy.2.trans_lt h2).le⟩
    exact div_nonneg (mul_nonneg (om_pos hπ hy1).le (Cs_pos hπ hy1).le) (sq_nonneg y)
  linarith

/-- Step 3 bound: `C(ω z) (1 + ∫_z^{z'} dy/(yπ)) ≤ C(ω z')` for `0 < z ≤ z' < w`. -/
lemma Cs_bound {z z' : ℝ} (hz : 0 < z) (hzz' : z ≤ z') (hz' : z' < wq π) :
    (Fs hπ (z / π z) - z / π z * fq hπ (z / π z)) * (1 + ∫ y in z..z', gk π y) ≤
      Fs hπ (z' / π z') - z' / π z' * fq hπ (z' / π z') := by
  have hw := wq_mem hπ
  have hz'1 : z' < 1 := hz'.trans hw.2
  have hk := key_suff hπ hz hzz' hz'1
  set c := Fs hπ (z / π z) - z / π z * fq hπ (z / π z) with hc
  have hsub : Icc z z' ⊆ Ioc 0 1 := fun y hy => ⟨hz.trans_le hy.1, hy.2.trans hz'1.le⟩
  have hgi : IntervalIntegrable (gk π) volume z z' :=
    ((gk_contOn hπ).mono (by rw [uIcc_of_le hzz']; exact hsub)).intervalIntegrable
  have hCc : ContinuousOn (fun y => Fs hπ y - y * fq hπ y) (Ioc 0 1) :=
    (Fs_contOn hπ).sub (continuousOn_id.mul (fq_contOn hπ))
  have hint2 : IntervalIntegrable (fun y => (y / π y) * (Fs hπ y - y * fq hπ y) / y ^ 2)
      volume z z' := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hzz']
    exact (((om_contOn hπ).mono hsub).mul (hCc.mono hsub)).div (continuousOn_pow 2)
      fun y hy => pow_ne_zero 2 (hz.trans_le hy.1).ne'
  have hle : ∫ y in z..z', c * gk π y ≤
      ∫ y in z..z', (y / π y) * (Fs hπ y - y * fq hπ y) / y ^ 2 := by
    apply intervalIntegral.integral_mono_on hzz' (hgi.const_mul c) hint2
    intro y hy
    have hy1 := hsub hy
    have hyw : y < wq π := hy.2.trans_lt hz'
    have hym : y ∈ Ioc 0 (wq π) := ⟨hy1.1, hyw.le⟩
    -- `C(y) ≥ C(ω z)` since `y = ω(Y y)` and `Y y ≥ z`
    have hzY : z ≤ Yinv hπ y := by
      have h1 : z / π z ≤ y := ((om_lt hπ ⟨hz, (hzz'.trans hz'1.le)⟩).le).trans hy.1
      have := (Yinv_strictMono hπ).monotone h1
      rwa [Yinv_om hπ ⟨hz, hzz'.trans hz'1.le⟩] at this
    have hmono := Cs_mono hπ hz hzY (Yinv_lt_one hπ hyw)
    rw [om_Yinv hπ (Yinv_mem hπ hym)] at hmono
    rw [gk_eq hπ hy1]
    have hom := om_pos hπ hy1
    have : c * (y / π y * (y ^ 2)⁻¹) = (y / π y) * c / y ^ 2 := by
      field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ (sq_nonneg y)
    exact mul_le_mul_of_nonneg_left hmono hom.le
  rw [intervalIntegral.integral_const_mul] at hle
  linarith

end SuffB

section SuffC
variable {π : ℝ → ℝ} (hπ : Candidate π) (hdiv : ¬ IntegrableOn (gk π) (Ioc 0 1))
include hπ hdiv

/-- Divergence of `∫_z^{z'} dy/(yπ)` as `z → 0`. -/
lemma int_gk_large {z' : ℝ} (hz' : z' ∈ Ioo (0:ℝ) 1) (M : ℝ) :
    ∃ z0 ∈ Ioo 0 z', ∀ z ∈ Ioc 0 z0, M ≤ ∫ y in z..z', gk π y := by
  by_contra hcon
  push Not at hcon
  apply hdiv
  have hb : IntegrableOn (gk π) (Ioc 0 z') := by
    refine integrableOn_Ioc_of_bounded hz'.1
      ((gk_contOn hπ).mono (Ioc_subset_Ioc_right hz'.2.le))
      (fun x hx => (gk_pos hπ ⟨hx.1, hx.2.trans hz'.2.le⟩).le) (M := M) ?_
    intro a ha
    obtain ⟨z, hz, hzM⟩ := hcon a ha
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (gk_intInt_pos hπ hz.1 hz.2 (ha.2.le.trans hz'.2.le))
      (gk_intInt_pos hπ ha.1 ha.2.le hz'.2.le)
    have hnn : 0 ≤ ∫ y in z..a, gk π y := intervalIntegral.integral_nonneg hz.2
      (fun y hy => (gk_pos hπ ⟨hz.1.trans_le hy.1, hy.2.trans (ha.2.le.trans hz'.2.le)⟩).le)
    linarith
  have h2 : IntegrableOn (gk π) (Ioc z' 1) :=
    (((gk_contOn hπ).mono fun y hy => ⟨hz'.1.trans_le hy.1, hy.2⟩).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  rw [← Ioc_union_Ioc_eq_Ioc hz'.1.le hz'.2.le]
  exact hb.union h2

/-- Step 3: `C(x) → 0` (the paper's `c(t) → 0`), using divergence. -/
lemma Cs_tendsto : Tendsto (fun x => Fs hπ x - x * fq hπ x) (𝓝[>] 0) (𝓝 0) := by
  have hw := wq_mem hπ
  set z' := wq π / 2 with hz'def
  have hz' : z' ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hz'w : z' < wq π := by linarith [hw.1]
  have hz'1 : z' ∈ Ioc (0:ℝ) 1 := ⟨hz'.1, hz'.2.le⟩
  have hc'pos : 0 < Fs hπ (z' / π z') - z' / π z' * fq hπ (z' / π z') :=
    Cs_pos hπ ⟨om_pos hπ hz'1, ((om_lt hπ hz'1).trans hz'.2).le⟩
  set c' := Fs hπ (z' / π z') - z' / π z' * fq hπ (z' / π z') with hc'
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact ha.trans (Cs_pos hπ ⟨hx.1, hx.2.le⟩)
  · intro ε hε
    obtain ⟨z0, hz0, hbig⟩ := int_gk_large hπ hdiv hz' (c' / ε)
    have hz0m : z0 ∈ Ioc (0:ℝ) 1 := ⟨hz0.1, (hz0.2.trans hz'.2).le⟩
    filter_upwards [Ioo_mem_nhdsGT (om_pos hπ hz0m)] with x hx
    have hxw : x < wq π := (hx.2.trans (om_lt hπ hz0m)).trans (hz0.2.trans hz'w)
    have hxm : x ∈ Ioc 0 (wq π) := ⟨hx.1, hxw.le⟩
    have hYm := Yinv_mem hπ hxm
    have hYz0 : Yinv hπ x < z0 := by
      have := Yinv_strictMono hπ hx.2; rwa [Yinv_om hπ hz0m] at this
    have hb := Cs_bound hπ (Yinv_pos hπ hx.1) (hYz0.le.trans hz0.2.le) hz'w
    rw [om_Yinv hπ hYm] at hb
    have hI := hbig (Yinv hπ x) ⟨Yinv_pos hπ hx.1, hYz0.le⟩
    have hCx := Cs_pos hπ ⟨hx.1, hxw.le.trans hw.2.le⟩
    have h1 : (Fs hπ x - x * fq hπ x) * (1 + c' / ε) ≤ c' :=
      calc _ ≤ (Fs hπ x - x * fq hπ x) * (1 + ∫ y in Yinv hπ x..z', gk π y) :=
            mul_le_mul_of_nonneg_left (by linarith) hCx.le
        _ ≤ c' := hb
    by_contra hge
    push Not at hge
    have h3 : 1 ≤ (Fs hπ x - x * fq hπ x) / ε := (one_le_div hε).mpr hge
    have h4 := mul_le_mul_of_nonneg_right h3 hc'pos.le
    have e : (Fs hπ x - x * fq hπ x) * (1 + c' / ε) =
        (Fs hπ x - x * fq hπ x) + (Fs hπ x - x * fq hπ x) / ε * c' := by ring
    linarith

/-- `F(x) → 0` for the construction (the paper's `e^{-t} a(t) → 0`). -/
lemma Fs_tendsto : Tendsto (Fs hπ) (𝓝[>] 0) (𝓝 0) := by
  have hC := Cs_tendsto hπ hdiv
  have hlinf : ∀ c : ℝ, Tendsto (fun x : ℝ => x * c) (𝓝[>] 0) (𝓝 0) := fun c => by
    have : Tendsto (fun x : ℝ => x * c) (𝓝 0) (𝓝 (0 * c)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [(hlinf (Fs hπ (1/2) / (1/2))).eventually (eventually_gt_nhds ha),
      Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with x hx1 hx2
    have hA : Fs hπ (1/2) / (1/2) ≤ Fs hπ x / x :=
      (As_strictAntiOn hπ).antitoneOn ⟨hx2.1, by linarith [hx2.2]⟩ ⟨by norm_num, by norm_num⟩
        hx2.2.le
    have e : x * (Fs hπ x / x) = Fs hπ x := by have := hx2.1.ne'; field_simp
    have := mul_le_mul_of_nonneg_left hA hx2.1.le
    linarith
  · intro a ha
    have hev := hC.eventually (eventually_lt_nhds (half_pos ha))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    set x2 := min (u / 2) (1 / 2) with hx2def
    have hx2pos : 0 < x2 := lt_min (by linarith [show (0:ℝ) < u from hu]) (by norm_num)
    have hx2u : x2 < u := (min_le_left _ _).trans_lt (by linarith [show (0:ℝ) < u from hu])
    have hx21 : x2 < 1 := (min_le_right _ _).trans_lt (by norm_num)
    filter_upwards [(hlinf (Fs hπ x2 / x2)).eventually (eventually_lt_nhds (half_pos ha)),
      Ioo_mem_nhdsGT hx2pos] with x hx1 hx2
    have hid := As_identity hπ hx2.1 hx2.2.le hx21
    have hbound : ∫ v in x..x2, (Fs hπ v / v - fq hπ v) / v ≤ ∫ v in x..x2, a / 2 * (v ^ 2)⁻¹ := by
      apply intervalIntegral.integral_mono_on hx2.2.le
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hx2.2.le]
        exact ((Ds_contOn hπ).mono fun v hv => ⟨hx2.1.trans_le hv.1, hv.2.trans hx21.le⟩).div
          continuousOn_id fun v hv => (hx2.1.trans_le hv.1).ne'
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hx2.2.le]
        exact continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun v hv =>
          pow_ne_zero 2 (hx2.1.trans_le hv.1).ne')
      · intro v hv
        have hv0 : 0 < v := hx2.1.trans_le hv.1
        have hCv : Fs hπ v - v * fq hπ v < a / 2 := hsub ⟨hv0, hv.2.trans_lt hx2u⟩
        have e : (Fs hπ v / v - fq hπ v) / v = (Fs hπ v - v * fq hπ v) * (v ^ 2)⁻¹ := by
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right hCv.le (inv_nonneg.mpr (sq_nonneg v))
    rw [intervalIntegral.integral_const_mul, integral_inv_sq' hx2.1 hx2.2.le] at hbound
    have hx0 := hx2.1
    have e1 : x * (Fs hπ x / x) = Fs hπ x := by have := hx0.ne'; field_simp
    have e2 : x * (a / 2 * (x⁻¹ - x2⁻¹)) = a / 2 - a / 2 * (x / x2) := by
      have := hx0.ne'; have := hx2pos.ne'; field_simp
    have h3 : x * (Fs hπ x / x) ≤ x * (Fs hπ x2 / x2) + x * (a / 2 * (x⁻¹ - x2⁻¹)) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
    have h4 : 0 ≤ a / 2 * (x / x2) := by positivity
    linarith

lemma fq_integrable : IntegrableOn (fq hπ) (Ioc 0 1) := by
  have hw := wq_mem hπ
  have hg : IntegrableOn (fun x => fq hπ x + 1) (Ioc 0 1) := by
    refine integrableOn_Ioc_of_bounded zero_lt_one ((fq_contOn hπ).add continuousOn_const) ?_
      (M := 1) ?_
    · intro x hx
      have := (fq_strictAntiOn hπ).antitoneOn hx ⟨zero_lt_one, le_rfl⟩ hx.2
      rw [fq_body hπ ⟨hw.2.le, le_rfl⟩] at this
      linarith
    · intro a ha
      have hi : IntervalIntegrable (fq hπ) volume a 1 :=
        ((fq_contOn_Icc hπ ha.1).mono (by rw [uIcc_of_le ha.2.le])).intervalIntegrable
      rw [intervalIntegral.integral_add hi intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have hF : ∫ u in a..1, fq hπ u = -wq π - Fs hπ a := by simp [Fs]
      rw [hF]
      have hA : Fs hπ 1 / 1 ≤ Fs hπ a / a :=
        (As_strictAntiOn hπ).antitoneOn ⟨ha.1, ha.2.le⟩ ⟨zero_lt_one, le_rfl⟩ ha.2.le
      rw [Fs_one hπ, div_one] at hA
      have e : a * (Fs hπ a / a) = Fs hπ a := by have := ha.1.ne'; field_simp
      have h1 := mul_le_mul_of_nonneg_left hA ha.1.le
      have h2 := mul_nonneg hw.1.le (sub_nonneg.mpr ha.2.le)
      have h3 := ha.1
      linarith
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) :=
    (continuous_const.continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set
      Ioc_subset_Icc_self
  exact (hg.sub h1).congr_fun (fun x _ => by simp) measurableSet_Ioc

lemma F_fq_eq {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : F (fq hπ) y = Fs hπ y := by
  have hcls : InClass (fq hπ) := ⟨fq_contOn hπ, fq_strictAntiOn hπ, fq_integrable hπ hdiv⟩
  have h1 := F_tendsto_zero hcls
  have h2 := Fs_tendsto hπ hdiv
  have heq : ∀ᶠ a in 𝓝[>] (0:ℝ), F (fq hπ) a + (Fs hπ y - Fs hπ a) = F (fq hπ) y := by
    filter_upwards [Ioo_mem_nhdsGT hy.1] with a ha
    have hia : IntervalIntegrable (fq hπ) volume 0 a := intInt hcls ⟨ha.1, ha.2.le.trans hy.2⟩
    have hiay : IntervalIntegrable (fq hπ) volume a y :=
      ((fq_contOn_Icc hπ ha.1).mono (by
        rw [uIcc_of_le ha.2.le]; exact Icc_subset_Icc_right hy.2)).intervalIntegrable
    have hiy1 : IntervalIntegrable (fq hπ) volume y 1 :=
      ((fq_contOn_Icc hπ hy.1).mono (by rw [uIcc_of_le hy.2])).intervalIntegrable
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals hia hiay
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals hiay hiy1
    simp only [F, Fs]
    linarith
  have hlim : Tendsto (fun a => F (fq hπ) a + (Fs hπ y - Fs hπ a)) (𝓝[>] 0)
      (𝓝 (0 + (Fs hπ y - 0))) := h1.add (tendsto_const_nhds.sub h2)
  rw [zero_add, sub_zero] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (heq.mono fun a h => h.symm)) hlim

end SuffC

/-- **Sufficiency.** If `∫_0^1 dy/(y π(y)) = ∞`, some `X ∈ 𝒳` has `π_X = π`. -/
theorem sufficiency {π : ℝ → ℝ} (hπ : Candidate π) (hdiv : ¬ IntegrableOn (gk π) (Ioc 0 1)) :
    ∃ f, InClass f ∧ HasPELVE f π := by
  refine ⟨fq hπ, ⟨fq_contOn hπ, fq_strictAntiOn hπ, fq_integrable hπ hdiv⟩, ?_⟩
  intro y hy
  simp only [ES]
  rw [F_fq_eq hπ hdiv hy]
  exact Fs_pelve hπ hy

/-- **Theorem rm:pelve:thm.** For a candidate curve `π`, some `X ∈ 𝒳` has `π_X = π` on
`(0,1]` iff `y ↦ 1/(y π(y))` is not integrable on `(0,1]`. -/
theorem pelve_criterion {π : ℝ → ℝ} (hπ : Candidate π) :
    (∃ f, InClass f ∧ HasPELVE f π) ↔ ¬ IntegrableOn (fun y => (y * π y)⁻¹) (Ioc 0 1) :=
  ⟨fun ⟨_, hf, hP⟩ => necessity hf hπ hP, sufficiency hπ⟩

/-- **Theorem rm:pelve:thm**, with the integral written as a lower Lebesgue integral:
attainable iff `∫_0^1 dy/(y π(y)) = ∞`. -/
theorem pelve_criterion_lintegral {π : ℝ → ℝ} (hπ : Candidate π) :
    (∃ f, InClass f ∧ HasPELVE f π) ↔
      ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal ((y * π y)⁻¹) = ⊤ := by
  constructor
  · rintro ⟨f, hf, hP⟩; exact necessity_lintegral hf hπ hP
  · intro h
    apply sufficiency hπ
    intro hint
    have := hint.2
    rw [hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => (gk_pos hπ hy).le))] at this
    exact (lt_top_iff_ne_top.mp this) h

/-! ## Examples: attainable curves (from sufficiency) -/

/-- **Example.** Every bounded candidate curve is attainable. -/
theorem attainable_of_bounded {π : ℝ → ℝ} (hπ : Candidate π) {B : ℝ}
    (hB : ∀ y ∈ Ioc (0:ℝ) 1, π y ≤ B) : ∃ f, InClass f ∧ HasPELVE f π := by
  apply sufficiency hπ
  intro hint
  have h : IntegrableOn (fun y : ℝ => y⁻¹) (Ioc 0 1) := by
    refine (hint.const_mul B).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hπy : 0 < π y := zero_lt_one.trans (hπ.gt_one y hy)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy.1)]
    show y⁻¹ ≤ B * (y * π y)⁻¹
    rw [show B * (y * π y)⁻¹ = y⁻¹ * (B / π y) by field_simp]
    exact le_mul_of_one_le_right (inv_nonneg.mpr hy.1.le) ((one_le_div hπy).mpr (hB y hy))
  have hpow : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) := by
    refine (h.mono_set Ioo_subset_Ioc_self).congr_fun (fun y _ => ?_) measurableSet_Ioo
    exact (Real.rpow_neg_one y).symm
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hpow)

/-- **Example.** If `π(y) ≤ a log(1/y)` near `0` (in particular if `π(y) ~ a log(1/y)`),
then `π` is attainable. (Here `log(1/y) = -log y`.) -/
theorem attainable_of_log_le {π : ℝ → ℝ} (hπ : Candidate π) {a y1 : ℝ} (ha : 0 < a)
    (hy1 : y1 ∈ Ioo (0:ℝ) 1) (hb : ∀ y ∈ Ioc 0 y1, π y ≤ a * (-Real.log y)) :
    ∃ f, InClass f ∧ HasPELVE f π := by
  apply sufficiency hπ
  intro hint
  have hlogpos : ∀ y ∈ Ioc (0:ℝ) y1, 0 < -Real.log y := fun y hy =>
    neg_pos.mpr (Real.log_neg hy.1 (hy.2.trans_lt hy1.2))
  set h : ℝ → ℝ := fun y => (y * (-Real.log y))⁻¹ with hh
  -- `h ≤ a · gk` on `(0, y1]`
  have hhi : IntegrableOn h (Ioc 0 y1) := by
    refine ((hint.mono_set (Ioc_subset_Ioc_right hy1.2.le)).const_mul a).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro y hy
      exact ((continuousAt_id.mul (Real.continuousAt_log hy.1.ne').neg).inv₀
        (mul_pos hy.1 (hlogpos y hy)).ne').continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hL := hlogpos y hy
      have hπy : 0 < π y := zero_lt_one.trans (hπ.gt_one y ⟨hy.1, hy.2.trans hy1.2.le⟩)
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hy.1 hL))]
      show (y * (-Real.log y))⁻¹ ≤ a * (y * π y)⁻¹
      rw [show a * (y * π y)⁻¹ = (y * (π y / a))⁻¹ by field_simp]
      apply inv_anti₀ (mul_pos hy.1 (div_pos hπy ha))
      apply mul_le_mul_of_nonneg_left _ hy.1.le
      rw [div_le_iff₀ ha]; linarith [hb y hy]
  -- but `∫_z^{y1} h = log(log(1/z)) - log(log(1/y1)) → ∞`
  set G : ℝ → ℝ := fun y => -Real.log (-Real.log y) with hG
  have hGd : ∀ y ∈ Ioc (0:ℝ) y1, HasDerivAt G (h y) y := by
    intro y hy
    have hL := hlogpos y hy
    have h1 := ((Real.hasDerivAt_log hy.1.ne').neg).log hL.ne'
    refine h1.neg.congr_deriv ?_
    have hl : Real.log y ≠ 0 := (neg_pos.mp hL).ne
    have hy0 := hy.1.ne'
    simp only [hh, Pi.neg_apply]
    field_simp
  have hIbound : ∀ z ∈ Ioo 0 y1, G y1 - G z ≤ ∫ y in Ioc 0 y1, h y := by
    intro z hz
    have hsub : uIcc z y1 ⊆ Ioc 0 y1 := by
      rw [uIcc_of_le hz.2.le]; exact fun y hy => ⟨hz.1.trans_le hy.1, hy.2⟩
    have hcont : ContinuousOn h (uIcc z y1) := fun y hy =>
      (((continuousAt_id.mul (Real.continuousAt_log (hsub hy).1.ne').neg).inv₀
        (mul_pos (hsub hy).1 (hlogpos y (hsub hy))).ne')).continuousWithinAt
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hGd y (hsub hy))
      hcont.intervalIntegrable, intervalIntegral.integral_of_le hz.2.le]
    apply setIntegral_mono_set hhi
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun y hy =>
        (inv_pos.mpr (mul_pos hy.1 (hlogpos y hy))).le
    · exact (Ioc_subset_Ioc_left hz.1.le).eventuallyLE
  have hGlim : Tendsto (fun z => G y1 - G z) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun y => -Real.log y) (𝓝[>] (0:ℝ)) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h2 : Tendsto (fun y => Real.log (-Real.log y)) (𝓝[>] (0:ℝ)) atTop :=
      Real.tendsto_log_atTop.comp h1
    have h3 := tendsto_atTop_add_const_left _ (G y1) h2
    refine h3.congr fun z => ?_
    simp only [hG]; ring
  obtain ⟨z, hz1, hz2⟩ := ((hGlim.eventually_gt_atTop (∫ y in Ioc 0 y1, h y)).and
    (Ioo_mem_nhdsGT hy1.1)).exists
  linarith [hIbound z hz2]

end RMPelveOpus

