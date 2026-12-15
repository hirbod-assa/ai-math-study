/-
dep:gauss:thm (ii), first sentence: the integral inequality `I_∞ > (1+ρ)²` of Lemma
depP:gauss:t:asym, in the δ-truncated form needed for a finite level.

With `0 < γ < 1/2` (`γ = ρ/(1+ρ)`, `ρ ∈ (0,1)`) and the weight `(XY)^{γ-2}`:
  `Jδ γ δ = ∫∫_{δ<X≤1, δ<Y≤1, X+Y>1} (XY)^{γ-2} dY dX`.
* `J0_gt`: `Jδ γ 0 > 1/(1-γ)² (= (1+ρ)²)`, proved by the ratio substitution `Y = vX`
  (polar argument of the proof text: along each ray, `(1+v)^p > max(1,v)^p + min(1,v)^p`,
  `p = 2 - 2γ > 1`).
* `exists_delta`: there is `δ ∈ (0,1)` with `Jδ γ δ > 1/(1-γ)²` (monotone convergence).
-/
import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DepGauss

/-- The truncated triangle `Δ_δ`. -/
def Sδ (δ : ℝ) : Set (ℝ × ℝ) :=
  {pr | δ < pr.1 ∧ pr.1 ≤ 1 ∧ δ < pr.2 ∧ pr.2 ≤ 1 ∧ 1 < pr.1 + pr.2}

lemma measurableSet_Sδ (δ : ℝ) : MeasurableSet (Sδ δ) := by
  unfold Sδ
  refine (measurableSet_lt measurable_const measurable_fst).inter ?_
  refine (measurableSet_le measurable_fst measurable_const).inter ?_
  refine (measurableSet_lt measurable_const measurable_snd).inter ?_
  refine (measurableSet_le measurable_snd measurable_const).inter ?_
  exact measurableSet_lt measurable_const (measurable_fst.add measurable_snd)

/-- The weight `(XY)^{γ-2}`. -/
noncomputable def wt2 (γ : ℝ) (pr : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (pr.1 ^ (γ - 2) * pr.2 ^ (γ - 2))

lemma measurable_wt2 (γ : ℝ) : Measurable (wt2 γ) := by
  unfold wt2; fun_prop

/-- `J_δ = ∫∫_{Δ_δ} (XY)^{γ-2}`. -/
noncomputable def Jδ (γ δ : ℝ) : ℝ≥0∞ := ∫⁻ X, ∫⁻ Y, (Sδ δ).indicator (wt2 γ) (X, Y)

lemma Jδ_eq_prod (γ δ : ℝ) :
    Jδ γ δ = ∫⁻ pr, (Sδ δ).indicator (wt2 γ) pr ∂(volume.prod volume) := by
  rw [lintegral_prod _ ((measurable_wt2 γ).indicator (measurableSet_Sδ δ)).aemeasurable]
  rfl

lemma Jδ_tendsto (γ : ℝ) :
    Tendsto (fun n : ℕ => Jδ γ (1 / ((n : ℝ) + 2))) atTop (𝓝 (Jδ γ 0)) := by
  set ν := (volume.prod volume).withDensity (wt2 γ)
  have hJ : ∀ δ, Jδ γ δ = ν (Sδ δ) := fun δ => by
    rw [Jδ_eq_prod, withDensity_apply _ (measurableSet_Sδ δ), lintegral_indicator
      (measurableSet_Sδ δ)]
  have hmono : Monotone (fun n : ℕ => Sδ (1 / ((n : ℝ) + 2))) := by
    intro m n hmn pr hpr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpr
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (by omega : m + 2 ≤ n + 2)
    exact ⟨lt_of_le_of_lt hle h1, h2, lt_of_le_of_lt hle h3, h4, h5⟩
  have hU : (⋃ n : ℕ, Sδ (1 / ((n : ℝ) + 2))) = Sδ 0 := by
    ext pr
    simp only [mem_iUnion, Sδ, mem_setOf_eq]
    constructor
    · rintro ⟨n, h1, h2, h3, h4, h5⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, h2, by linarith, h4, h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / min pr.1 pr.2)
      have hm : 0 < min pr.1 pr.2 := lt_min h1 h3
      have hδ : 1 / ((n : ℝ) + 2) < min pr.1 pr.2 := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hm] at hn
        nlinarith
      exact ⟨n, lt_of_lt_of_le hδ (min_le_left _ _), h2, lt_of_lt_of_le hδ (min_le_right _ _),
        h4, h5⟩
  have := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hU] at this
  simp_rw [hJ]
  exact this

/-- The exponent `p = 2 - 2γ`. -/
lemma superadd {p : ℝ} (hp : 1 < p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ p + y ^ p < (x + y) ^ p := by
  have hs : 0 < x + y := by linarith
  have h1 : (x / (x + y)) ^ p < x / (x + y) :=
    Real.rpow_lt_self_of_lt_one (by positivity) (by rw [div_lt_one hs]; linarith) hp
  have h2 : (y / (x + y)) ^ p < y / (x + y) :=
    Real.rpow_lt_self_of_lt_one (by positivity) (by rw [div_lt_one hs]; linarith) hp
  rw [Real.div_rpow hx.le hs.le] at h1
  rw [Real.div_rpow hy.le hs.le] at h2
  have hsp : 0 < (x + y) ^ p := Real.rpow_pos_of_pos hs p
  rw [div_lt_iff₀ hsp] at h1 h2
  have : x / (x + y) * (x + y) ^ p + y / (x + y) * (x + y) ^ p = (x + y) ^ p := by
    rw [← add_mul, ← add_div, div_self hs.ne', one_mul]
  linarith

/-- `∫_a^b X^{-(p+1)} dX = (a^{-p} - b^{-p})/p` as a lintegral. -/
lemma lintegral_pow_neg {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ X in Ioc a b, ENNReal.ofReal (X ^ (-(p + 1))) =
      ENNReal.ofReal ((a ^ (-p) - b ^ (-p)) / p) := by
  have hcont : ContinuousOn (fun X : ℝ => X ^ (-(p + 1))) (Icc a b) := fun X hX =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hX.1] : (0 : ℝ) < X).ne')).continuousWithinAt
  have hint : IntegrableOn (fun X : ℝ => X ^ (-(p + 1))) (Ioc a b) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun X hX =>
      (Real.rpow_pos_of_pos (by linarith [hX.1]) _).le))]
  rw [← intervalIntegral.integral_of_le hab, integral_rpow (Or.inr ⟨fun h => by linarith, ?_⟩)]
  · congr 1
    rw [show -(p + 1) + 1 = -p by ring, div_neg, ← neg_div, neg_sub]
  · rw [uIcc_of_le hab]; exact fun h => by linarith [h.1]

/-- The comparison function `B(v) = v^{γ-2} min(1,v)^p / p`. -/
noncomputable def Bfun (γ v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (v ^ (γ - 2) * min 1 v ^ (2 - 2 * γ) / (2 - 2 * γ))

lemma lintegral_Bfun {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∫⁻ v in Ioi 0, Bfun γ v = ENNReal.ofReal (1 / (1 - γ) ^ 2) := by
  have hp : 0 < 2 - 2 * γ := by linarith
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have e1 : ∫⁻ v in Ioc 0 1, Bfun γ v = ENNReal.ofReal (1 / ((1 - γ) * (2 - 2 * γ))) := by
    have hcongr : ∀ v ∈ Ioc (0 : ℝ) 1, Bfun γ v = ENNReal.ofReal (v ^ (-γ) / (2 - 2 * γ)) :=
      fun v hv => by
        rw [Bfun, min_eq_right hv.2, ← Real.rpow_add hv.1,
          show γ - 2 + (2 - 2 * γ) = -γ by ring]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
    have hint : IntegrableOn (fun v : ℝ => v ^ (-γ) / (2 - 2 * γ)) (Ioc 0 1) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := -γ) (by linarith)).div_const (2 - 2 * γ)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun v hv =>
        div_nonneg (Real.rpow_pos_of_pos hv.1 _).le hp.le))]
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div,
      integral_rpow (Or.inl (by linarith))]
    congr 1
    rw [Real.one_rpow, Real.zero_rpow (by linarith : (0 : ℝ) < -γ + 1).ne', div_div]
    congr 1 <;> ring
  have e2 : ∫⁻ v in Ioi 1, Bfun γ v = ENNReal.ofReal (1 / ((1 - γ) * (2 - 2 * γ))) := by
    have hcongr : ∀ v ∈ Ioi (1 : ℝ), Bfun γ v = ENNReal.ofReal (v ^ (γ - 2) / (2 - 2 * γ)) :=
      fun v hv => by
        rw [Bfun, min_eq_left (le_of_lt hv), Real.one_rpow, mul_one]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have hint : IntegrableOn (fun v : ℝ => v ^ (γ - 2) / (2 - 2 * γ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv =>
        div_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one hv) _).le hp.le))]
    rw [integral_div, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    congr 1
    have : γ - 2 + 1 = -(1 - γ) := by ring
    have hne : (1 - γ) ≠ 0 := ne_of_gt (by linarith)
    have hne2 : (2 - 2 * γ) ≠ 0 := ne_of_gt hp
    rw [this]
    first | (field_simp; ring) | field_simp | ring
  have h1γ : 0 < 1 - γ := by linarith
  have hq : 0 ≤ 1 / ((1 - γ) * (2 - 2 * γ)) := (div_pos one_pos (mul_pos h1γ hp)).le
  rw [e1, e2, ← ENNReal.ofReal_add hq hq]
  congr 1
  rw [show (2 : ℝ) - 2 * γ = 2 * (1 - γ) by ring]
  field_simp
  ring

/-- The ratio substitution: `J_0 = ∫_{v>0} ∫ X 1_{Δ}(X, Xv) X (X·Xv)^{γ-2} dX dv`. -/
lemma J0_swap (γ : ℝ) :
    Jδ γ 0 = ∫⁻ v, ∫⁻ X, ENNReal.ofReal X * (Sδ 0).indicator (wt2 γ) (X, X * v) := by
  have hF : Measurable (fun pr : ℝ × ℝ => (Sδ 0).indicator (wt2 γ) pr) :=
    (measurable_wt2 γ).indicator (measurableSet_Sδ 0)
  have hinner : ∀ X, ∫⁻ Y, (Sδ 0).indicator (wt2 γ) (X, Y) =
      ∫⁻ v, ENNReal.ofReal X * (Sδ 0).indicator (wt2 γ) (X, X * v) := fun X => by
    rcases le_or_gt X 0 with hX | hX
    · have h0 : ∀ Y, (Sδ 0).indicator (wt2 γ) (X, Y) = 0 := fun Y => by
        rw [indicator_of_notMem]
        rintro ⟨h1, -⟩
        exact absurd h1 (not_lt.2 hX)
      simp [h0]
    · have hm : Measurable (fun Y => (Sδ 0).indicator (wt2 γ) (X, Y)) :=
        hF.comp measurable_prodMk_left
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have := lintegral_map (μ := volume) hm (measurable_const_mul X)
      rw [Real.map_volume_mul_left hX.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hX)]
        at this
      beta_reduce at this
      rw [← this, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hX.le, mul_inv_cancel₀ hX.ne',
        ENNReal.ofReal_one, one_mul]
  unfold Jδ
  simp_rw [hinner]
  apply lintegral_lintegral_swap
  refine Measurable.aemeasurable ?_
  exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
    (hF.comp (measurable_fst.prodMk (measurable_fst.mul measurable_snd)))

/-- The inner integral for fixed `v > 0`. -/
lemma inner_eq {γ : ℝ} (hγ : γ < 1 / 2) {v : ℝ} (hv : 0 < v) :
    ∫⁻ X, ENNReal.ofReal X * (Sδ 0).indicator (wt2 γ) (X, X * v) =
      ENNReal.ofReal (v ^ (γ - 2)) *
        ENNReal.ofReal (((1 + v) ^ (2 - 2 * γ) - max 1 v ^ (2 - 2 * γ)) / (2 - 2 * γ)) := by
  have hp : 0 < 2 - 2 * γ := by linarith
  have ha : (0 : ℝ) < 1 / (1 + v) := by positivity
  have hab : 1 / (1 + v) ≤ min 1 (1 / v) := by
    apply le_min
    · rw [div_le_one (by linarith)]; linarith
    · apply one_div_le_one_div_of_le hv; linarith
  have hset : ∀ X, ENNReal.ofReal X * (Sδ 0).indicator (wt2 γ) (X, X * v) =
      (Ioc (1 / (1 + v)) (min 1 (1 / v))).indicator (fun X => ENNReal.ofReal (v ^ (γ - 2)) *
        ENNReal.ofReal (X ^ (-((2 - 2 * γ) + 1)))) X := fun X => by
    by_cases hX : X ∈ Ioc (1 / (1 + v)) (min 1 (1 / v))
    · rw [indicator_of_mem hX]
      have hX0 : 0 < X := lt_of_lt_of_le ha (le_of_lt hX.1)
      have hmem : (X, X * v) ∈ Sδ 0 := by
        obtain ⟨h1, h2⟩ := hX
        refine ⟨hX0, le_trans h2 (min_le_left _ _), mul_pos hX0 hv, ?_, ?_⟩
        · have := le_trans h2 (min_le_right _ _)
          rw [le_div_iff₀ hv] at this; exact this
        · show 1 < X + X * v
          rw [div_lt_iff₀ (by linarith)] at h1; linarith
      rw [indicator_of_mem hmem, wt2, ← ENNReal.ofReal_mul hX0.le,
        ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hv _).le]
      congr 1
      show X * (X ^ (γ - 2) * (X * v) ^ (γ - 2)) = v ^ (γ - 2) * X ^ (-((2 - 2 * γ) + 1))
      rw [Real.mul_rpow hX0.le hv.le]
      have e : X * (X ^ (γ - 2) * (X ^ (γ - 2) * v ^ (γ - 2))) =
          (X ^ (1 : ℝ) * X ^ (γ - 2) * X ^ (γ - 2)) * v ^ (γ - 2) := by
        rw [Real.rpow_one]; ring
      rw [e, ← Real.rpow_add hX0, ← Real.rpow_add hX0,
        show (1 : ℝ) + (γ - 2) + (γ - 2) = -((2 - 2 * γ) + 1) by ring]
      ring
    · rw [indicator_of_notMem hX]
      by_cases hX0 : X ≤ 0
      · rw [indicator_of_notMem, mul_zero]
        rintro ⟨h1, -⟩
        exact absurd h1 (not_lt.2 hX0)
      · push Not at hX0
        rw [indicator_of_notMem, mul_zero]
        rintro ⟨-, h2, -, h4, h5⟩
        have h5' : 1 < X + X * v := h5
        apply hX
        refine ⟨?_, le_min h2 ?_⟩
        · show 1 / (1 + v) < X
          rw [div_lt_iff₀ (by linarith)]; linarith
        · rw [le_div_iff₀ hv]; exact h4
  simp_rw [hset]
  rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ (by fun_prop),
    lintegral_pow_neg hp ha hab]
  have ea : (1 / (1 + v)) ^ (-(2 - 2 * γ)) = (1 + v) ^ (2 - 2 * γ) := by
    rw [Real.rpow_neg ha.le, one_div, Real.inv_rpow (by linarith), inv_inv]
  have eb : (min 1 (1 / v)) ^ (-(2 - 2 * γ)) = max 1 v ^ (2 - 2 * γ) := by
    rcases le_or_gt v 1 with h | h
    · have : min 1 (1 / v) = 1 := min_eq_left (by rw [le_div_iff₀ hv]; linarith)
      rw [this, max_eq_left h, Real.one_rpow, Real.one_rpow]
    · have : min 1 (1 / v) = v⁻¹ := by
        rw [min_eq_right (by rw [div_le_one hv]; linarith), one_div]
      rw [this, max_eq_right h.le, Real.rpow_neg (by positivity), Real.inv_rpow hv.le, inv_inv]
  rw [ea, eb]

theorem J0_gt {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ENNReal.ofReal (1 / (1 - γ) ^ 2) < Jδ γ 0 := by
  have hp1 : 1 < 2 - 2 * γ := by linarith
  have hp : 0 < 2 - 2 * γ := by linarith
  rw [← lintegral_Bfun hγ0 hγ, J0_swap]
  have hmeasI : Measurable (fun v => ∫⁻ X, ENNReal.ofReal X * (Sδ 0).indicator (wt2 γ) (X, X * v)) := by
    refine Measurable.lintegral_prod_left' (μ := (volume : Measure ℝ)) (α := ℝ) (β := ℝ) (f := fun p => ENNReal.ofReal p.1 * (Sδ 0).indicator (wt2 γ) (p.1, p.1 * p.2)) ?_
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (((measurable_wt2 γ).indicator (measurableSet_Sδ 0)).comp
        (measurable_fst.prodMk (measurable_fst.mul measurable_snd)))
  calc ∫⁻ v in Ioi 0, Bfun γ v
      < ∫⁻ v in Ioi 0, ∫⁻ X, ENNReal.ofReal X * (Sδ 0).indicator (wt2 γ) (X, X * v) := by
        refine lintegral_strict_mono ?_ hmeasI.aemeasurable ?_ ?_
        · rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]; exact ENNReal.top_ne_zero
        · rw [lintegral_Bfun hγ0 hγ]; exact ENNReal.ofReal_ne_top
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => ?_)
          have hv' : 0 < v := hv
          rw [inner_eq hγ hv', Bfun, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hv' _).le]
          have hpos : 0 < v ^ (γ - 2) := Real.rpow_pos_of_pos hv' _
          rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg (mul_nonneg hpos.le
            (Real.rpow_nonneg (le_min zero_le_one hv'.le) _)) hp.le)]
          rw [mul_div_assoc]
          refine mul_lt_mul_of_pos_left ?_ hpos
          refine div_lt_div_of_pos_right ?_ hp
          have hsa := superadd hp1 (zero_lt_one) hv'
          rw [Real.one_rpow] at hsa
          rcases le_total 1 v with h | h
          · rw [max_eq_right h, min_eq_left h, Real.one_rpow]; linarith
          · rw [max_eq_left h, min_eq_right h, Real.one_rpow]; linarith
    _ ≤ ∫⁻ v, ∫⁻ X, ENNReal.ofReal X * (Sδ 0).indicator (wt2 γ) (X, X * v) :=
        setLIntegral_le_lintegral _ _

/-- **The δ-truncated inequality**: some `δ ∈ (0,1)` has `J_δ > (1+ρ)² = 1/(1-γ)²`. -/
theorem exists_delta {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ENNReal.ofReal (1 / (1 - γ) ^ 2) < Jδ γ δ := by
  obtain ⟨n, hn⟩ := ((Jδ_tendsto γ).eventually (lt_mem_nhds (J0_gt hγ0 hγ))).exists
  refine ⟨1 / ((n : ℝ) + 2), by positivity, ?_, hn⟩
  rw [div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end DepGauss

#print axioms DepGauss.J0_gt
#print axioms DepGauss.exists_delta
