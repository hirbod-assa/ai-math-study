/-
dep:gauss:thm (ii), FIRST SENTENCE, proved: for every `ρ ∈ (0,1)` and `a ∈ (0,1)` there is a
finite `t₀` with (W) at every level `t > t₀`, for `Z ∼ N(0, R2 ρ)` (Mathlib's
`multivariateGaussian 0 (R2 ρ)`), weights `(a, 1-a)`, `Φ = cdf (gaussianReal 0 1)`.

Route (Lemmas depP:gauss:t:C, depP:gauss:t:asym and depP:gauss:l:pair (iv) of the proof text,
in Gaussian coordinates):
* (W) ⇔ `O(t) < T(t)` (`W2_iff_T_gt_O`).
* `O(t) ≤ K(t) (1+ρ)²` with `K = s⁻¹ C_a C_b`, `C_a = (a/t) e^{γ q_a²/2}`:
  density bound `dens2 ≤ s⁻¹ g g` and the one-dimensional bound `upper1D`.
* `T(t) ≥ K(t) η J_δ`, where `J_δ = ∫∫_{Δ_δ} (XY)^{γ-2}` and `η ≤ e^{-κ(z₁-z₂)²}` on `Δ_δ`
  for `t` large (`penalty`, from `logPhi_slope`), via two changes of variables `subst1D`.
* `J_δ > (1+ρ)²` for some `δ` (`exists_delta`), so `η J_δ > (1+ρ)²` for `η` close to 1.
-/
import DepGaussTail1D
import DepGaussBeta

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DepGauss

lemma toLp_0 (x z : ℝ) : (WithLp.toLp 2 ![x, z] : EuclideanSpace ℝ (Fin 2)) 0 = x := rfl
lemma toLp_1 (x z : ℝ) : (WithLp.toLp 2 ![x, z] : EuclideanSpace ℝ (Fin 2)) 1 = z := rfl

lemma gρ_eq_gg (ρ x : ℝ) : gρ ρ x = gg (γρ ρ) x := rfl

lemma γρ_pos {ρ : ℝ} (h0 : 0 < ρ) : 0 < γρ ρ := div_pos h0 (by linarith)

lemma γρ_lt_half {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : γρ ρ < 1 / 2 := by
  unfold γρ; rw [div_lt_iff₀ (by linarith)]; linarith

lemma κρ_nonneg {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : 0 ≤ κρ ρ := by
  unfold κρ; apply div_nonneg h0.le; nlinarith

lemma dens2_le (ρ x z : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    dens2 ρ x z ≤ (sρ ρ)⁻¹ * gρ ρ x * gρ ρ z := by
  rw [dens2_eq ρ x z (by linarith) h1]
  have hk := κρ_nonneg h0 h1
  have he : Real.exp (-(κρ ρ * (x - z) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - z)])
  have hpos : 0 ≤ (sρ ρ)⁻¹ * gρ ρ x * gρ ρ z :=
    mul_nonneg (mul_nonneg (inv_pos.2 (sρ_pos (by linarith) h1)).le (gρ_pos ρ x).le)
      (gρ_pos ρ z).le
  nlinarith

lemma lt_div_Phi_iff {a t y : ℝ} (ht : 0 < t) : t < a * (1 / Phi y) ↔ Phi y < a / t := by
  rw [mul_one_div, lt_div_iff₀ (Phi_pos y), lt_div_iff₀ ht, mul_comm]

/-- **Orthant bound** `O(t) ≤ K(t)(1+ρ)²` (Lemma depP:gauss:t:C, second half). -/
theorem O_bound (ρ a t : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (ht : 0 < t) (qa qb : ℝ)
    (hqa : Phi qa = a / t) (hqb : Phi qb = (1 - a) / t) (hqa0 : qa ≤ 0) (hqb0 : qb ≤ 0) :
    multivariateGaussian 0 (R2 ρ)
        {z | t < a * (1 / Phi (z 0)) ∧ t < (1 - a) * (1 / Phi (z 1))} ≤
      ENNReal.ofReal (sρ ρ)⁻¹ *
        ENNReal.ofReal (Phi qa * Real.exp (γρ ρ * qa ^ 2 / 2) / (1 - γρ ρ)) *
        ENNReal.ofReal (Phi qb * Real.exp (γρ ρ * qb ^ 2 / 2) / (1 - γρ ρ)) := by
  have hγ0 := (γρ_pos h0).le
  have hγ1 : γρ ρ < 1 := by linarith [γρ_lt_half h0 h1]
  have hs := sρ_pos (by linarith) h1
  set O := {z : EuclideanSpace ℝ (Fin 2) | t < a * (1 / Phi (z 0)) ∧ t < (1 - a) * (1 / Phi (z 1))}
  have hOm : MeasurableSet O := by
    have c1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => a * (1 / Phi (z 0)) :=
      continuous_const.mul (continuous_const.div (continuous_Phi.comp (by fun_prop))
        fun z => (Phi_pos _).ne')
    have c2 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => (1 - a) * (1 / Phi (z 1)) :=
      continuous_const.mul (continuous_const.div (continuous_Phi.comp (by fun_prop))
        fun z => (Phi_pos _).ne')
    exact (measurableSet_lt measurable_const c1.measurable).inter
      (measurableSet_lt measurable_const c2.measurable)
  rw [law2_lintegral ρ (by linarith) h1 O hOm]
  set G : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (gg (γρ ρ) x)
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (continuous_gg _).measurable
  have hpt : ∀ x z, O.indicator 1 (WithLp.toLp 2 ![x, z]) * ENNReal.ofReal (dens2 ρ x z) ≤
      ENNReal.ofReal (sρ ρ)⁻¹ * ((Iio qa).indicator G x * (Iio qb).indicator G z) := by
    intro x z
    by_cases hm : WithLp.toLp 2 ![x, z] ∈ O
    · have hm' : t < a * (1 / Phi x) ∧ t < (1 - a) * (1 / Phi z) := hm
      have hx : x < qa := by
        rw [lt_div_Phi_iff ht, ← hqa] at hm'; exact Phi_strictMono.lt_iff_lt.1 hm'.1
      have hz : z < qb := by
        rw [lt_div_Phi_iff ht, lt_div_Phi_iff ht, ← hqb] at hm'
        exact Phi_strictMono.lt_iff_lt.1 hm'.2
      rw [indicator_of_mem hm, indicator_of_mem (show x ∈ Iio qa from hx),
        indicator_of_mem (show z ∈ Iio qb from hz), Pi.one_apply, one_mul]
      simp only [G]
      rw [← ENNReal.ofReal_mul (gg_pos _ _).le, ← ENNReal.ofReal_mul (inv_pos.2 hs).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := dens2_le ρ x z h0 h1
      rw [gρ_eq_gg, gρ_eq_gg] at this
      linarith
    · rw [indicator_of_notMem hm, zero_mul]; exact zero_le
  calc ∫⁻ x, ∫⁻ z, O.indicator 1 (WithLp.toLp 2 ![x, z]) * ENNReal.ofReal (dens2 ρ x z)
      ≤ ∫⁻ x, ∫⁻ z, ENNReal.ofReal (sρ ρ)⁻¹ * ((Iio qa).indicator G x * (Iio qb).indicator G z) :=
        lintegral_mono fun x => lintegral_mono fun z => hpt x z
    _ = ENNReal.ofReal (sρ ρ)⁻¹ * (∫⁻ x in Iio qa, G x) * ∫⁻ z in Iio qb, G z := by
        have e : ∀ x, ∫⁻ z, ENNReal.ofReal (sρ ρ)⁻¹ * ((Iio qa).indicator G x *
            (Iio qb).indicator G z) =
            ENNReal.ofReal (sρ ρ)⁻¹ * (Iio qa).indicator G x * ∫⁻ z in Iio qb, G z := fun x => by
          rw [← lintegral_indicator measurableSet_Iio, ← lintegral_const_mul _
            (hGm.indicator measurableSet_Iio)]
          congr 1; funext z; ring
        simp_rw [e]
        rw [lintegral_mul_const _ ((hGm.indicator measurableSet_Iio).const_mul _),
          lintegral_const_mul _ (hGm.indicator measurableSet_Iio), lintegral_indicator
            measurableSet_Iio]
    _ ≤ _ := by
        gcongr
        · exact upper1D hγ0 hγ1 hqa0
        · exact upper1D hγ0 hγ1 hqb0

/-- The two changes of variables: `C_a C_b J_δ ≤ ∫∫ 1_{Δ_δ}(p_a/Φ(x), p_b/Φ(z)) g(x) g(z)`. -/
theorem double_subst {γ : ℝ} (hγ0 : 0 ≤ γ) {pa pb qa qb δ : ℝ} (hpa : 0 < pa) (hpb : 0 < pb)
    (hqa : Phi qa = pa) (hqb : Phi qb = pb) (hδa : pa ≤ δ) (hδb : pb ≤ δ) :
    ENNReal.ofReal (pa * Real.exp (γ * qa ^ 2 / 2)) *
        ENNReal.ofReal (pb * Real.exp (γ * qb ^ 2 / 2)) * Jδ γ δ ≤
      ∫⁻ x, ∫⁻ z, (Sδ δ).indicator 1 (pa / Phi x, pb / Phi z) *
        (ENNReal.ofReal (gg γ x) * ENNReal.ofReal (gg γ z)) := by
  set Ca := ENNReal.ofReal (pa * Real.exp (γ * qa ^ 2 / 2))
  set Cb := ENNReal.ofReal (pb * Real.exp (γ * qb ^ 2 / 2))
  set H : ℝ → ℝ≥0∞ := fun X =>
    ∫⁻ Y in Ioc pb 1, (Sδ δ).indicator 1 (X, Y) * ENNReal.ofReal (Y ^ (γ - 2))
  -- `J_δ` as the restricted iterated integral
  have hJ : Jδ γ δ = ∫⁻ X in Ioc pa 1, H X * ENNReal.ofReal (X ^ (γ - 2)) := by
    have hsuppX : (fun X => ∫⁻ Y, (Sδ δ).indicator (wt2 γ) (X, Y)).support ⊆ Ioc pa 1 := by
      intro X hX
      rw [Function.mem_support] at hX
      by_contra hXn
      apply hX
      have : ∀ Y, (Sδ δ).indicator (wt2 γ) (X, Y) = 0 := fun Y => by
        rw [indicator_of_notMem]
        rintro ⟨h1, h2, -⟩
        exact hXn ⟨lt_of_le_of_lt hδa h1, h2⟩
      simp [this]
    unfold Jδ
    rw [← setLIntegral_eq_of_support_subset hsuppX]
    refine setLIntegral_congr_fun measurableSet_Ioc fun X hX => ?_
    have hX0 : 0 < X := hpa.trans hX.1
    have hsuppY : (fun Y => (Sδ δ).indicator (wt2 γ) (X, Y)).support ⊆ Ioc pb 1 := by
      intro Y hY
      rw [Function.mem_support] at hY
      by_contra hYn
      apply hY
      rw [indicator_of_notMem]
      rintro ⟨-, -, h3, h4, -⟩
      exact hYn ⟨lt_of_le_of_lt hδb h3, h4⟩
    simp only [H]
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← setLIntegral_eq_of_support_subset hsuppY]
    refine setLIntegral_congr_fun measurableSet_Ioc fun Y hY => ?_
    by_cases hm : (X, Y) ∈ Sδ δ
    · rw [indicator_of_mem hm, indicator_of_mem hm, Pi.one_apply, one_mul]
      simp only [wt2]
      rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hX0 _).le, mul_comm]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul, zero_mul]
  -- inner substitution
  have hinner : ∀ x, Cb * H (pa / Phi x) ≤
      ∫⁻ z, (Sδ δ).indicator 1 (pa / Phi x, pb / Phi z) * ENNReal.ofReal (gg γ z) := fun x =>
    subst1D hγ0 hpb hqb (fun Y => (Sδ δ).indicator 1 (pa / Phi x, Y))
  calc Ca * Cb * Jδ γ δ = Cb * (Ca * ∫⁻ X in Ioc pa 1, H X * ENNReal.ofReal (X ^ (γ - 2))) := by
        rw [hJ]; ring
    _ ≤ Cb * ∫⁻ x, H (pa / Phi x) * ENNReal.ofReal (gg γ x) := by
        gcongr; exact subst1D hγ0 hpa hqa H
    _ = ∫⁻ x, ENNReal.ofReal (gg γ x) * (Cb * H (pa / Phi x)) := by
        rw [← lintegral_const_mul']
        · congr 1; funext x; ring
        · exact ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ x, ENNReal.ofReal (gg γ x) *
          ∫⁻ z, (Sδ δ).indicator 1 (pa / Phi x, pb / Phi z) * ENNReal.ofReal (gg γ z) := by
        gcongr with x; exact hinner x
    _ = _ := by
        congr 1; funext x
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext z; ring

/-- Mean-value penalty bound: on `z ≤ -W`, `W |x - z| ≤ log Λ` when both ratios of `Φ` are `≤ Λ`. -/
lemma penalty {W Λ x z : ℝ} (hW : 0 < W) (hx : x ≤ -W) (hz : z ≤ -W)
    (h1 : Phi x / Phi z ≤ Λ) (h2 : Phi z / Phi x ≤ Λ) : W * |x - z| ≤ Real.log Λ := by
  rcases le_total x z with hxz | hxz
  · have := logPhi_slope hW hxz hz
    have hΛ : 0 < Λ := lt_of_lt_of_le (div_pos (Phi_pos z) (Phi_pos x)) h2
    rw [abs_of_nonpos (by linarith), Real.le_log_iff_exp_le hΛ]
    calc Real.exp (W * -(x - z)) = Real.exp (W * (z - x)) := by ring_nf
      _ ≤ Phi z / Phi x := this
      _ ≤ Λ := h2
  · have := logPhi_slope hW hxz hx
    have hΛ : 0 < Λ := lt_of_lt_of_le (div_pos (Phi_pos x) (Phi_pos z)) h1
    rw [abs_of_nonneg (by linarith), Real.le_log_iff_exp_le hΛ]
    exact this.trans h1

/-- **Triangle bound** `T(t) ≥ K(t) η J_δ` for large `t` (Lemmas depP:gauss:t:C and
depP:gauss:l:pair (iv)). -/
theorem T_bound (ρ a t δ W η : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (ht : 0 < t) (hδ0 : 0 < δ) (hW : 0 < W)
    (hsmall : max a (1 - a) / (t * δ) < Phi (-W))
    (hpen : ∀ d : ℝ, W * |d| ≤ Real.log (max a (1 - a) / (min a (1 - a) * δ)) →
      η ≤ Real.exp (-(κρ ρ * d ^ 2)))
    (hη : 0 ≤ η) (qa qb : ℝ) (hqa : Phi qa = a / t) (hqb : Phi qb = (1 - a) / t) :
    ENNReal.ofReal ((sρ ρ)⁻¹ * η) *
        (ENNReal.ofReal (a / t * Real.exp (γρ ρ * qa ^ 2 / 2)) *
          ENNReal.ofReal ((1 - a) / t * Real.exp (γρ ρ * qb ^ 2 / 2)) * Jδ (γρ ρ) δ) ≤
      multivariateGaussian 0 (R2 ρ)
        {z | t < a * (1 / Phi (z 0)) + (1 - a) * (1 / Phi (z 1)) ∧
          a * (1 / Phi (z 0)) ≤ t ∧ (1 - a) * (1 / Phi (z 1)) ≤ t} := by
  have hb0 : 0 < 1 - a := by linarith
  have hs := sρ_pos (by linarith) h1
  have hγ0 := (γρ_pos h0).le
  have hpa : 0 < (a / t) := div_pos ha0 ht
  have hpb : 0 < ((1 - a) / t) := div_pos hb0 ht
  have hPW : Phi (-W) < 1 := by
    have := Phi_strictMono (show -W < 0 by linarith); rw [Phi_zero] at this; linarith
  have hmaxpos : 0 < max a (1 - a) := lt_max_of_lt_left ha0
  have hminpos : 0 < min a (1 - a) := lt_min ha0 hb0
  -- `p/δ < Φ(-W)` for both weights
  have hpaδ : (a / t) / δ ≤ max a (1 - a) / (t * δ) := by
    rw [div_div]; gcongr; exact le_max_left _ _
  have hpbδ : ((1 - a) / t) / δ ≤ max a (1 - a) / (t * δ) := by
    rw [div_div]; gcongr; exact le_max_right _ _
  have hδa : (a / t) ≤ δ := by
    have : (a / t) / δ < 1 := lt_of_le_of_lt hpaδ (hsmall.trans hPW)
    rw [div_lt_one hδ0] at this; exact this.le
  have hδb : ((1 - a) / t) ≤ δ := by
    have : ((1 - a) / t) / δ < 1 := lt_of_le_of_lt hpbδ (hsmall.trans hPW)
    rw [div_lt_one hδ0] at this; exact this.le
  set Tset := {z : EuclideanSpace ℝ (Fin 2) | t < a * (1 / Phi (z 0)) + (1 - a) * (1 / Phi (z 1)) ∧
          a * (1 / Phi (z 0)) ≤ t ∧ (1 - a) * (1 / Phi (z 1)) ≤ t}
  have hTm : MeasurableSet Tset := by
    have c1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => a * (1 / Phi (z 0)) :=
      continuous_const.mul (continuous_const.div (continuous_Phi.comp (by fun_prop))
        fun z => (Phi_pos _).ne')
    have c2 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => (1 - a) * (1 / Phi (z 1)) :=
      continuous_const.mul (continuous_const.div (continuous_Phi.comp (by fun_prop))
        fun z => (Phi_pos _).ne')
    exact (measurableSet_lt measurable_const (c1.add c2).measurable).inter
      ((measurableSet_le c1.measurable measurable_const).inter
        (measurableSet_le c2.measurable measurable_const))
  rw [law2_lintegral ρ (by linarith) h1 Tset hTm]
  -- pointwise lower bound
  have hpt : ∀ x z, ENNReal.ofReal ((sρ ρ)⁻¹ * η) * ((Sδ δ).indicator 1 ((a / t) / Phi x, ((1 - a) / t) / Phi z) *
      (ENNReal.ofReal (gg (γρ ρ) x) * ENNReal.ofReal (gg (γρ ρ) z))) ≤
      Tset.indicator 1 (WithLp.toLp 2 ![x, z]) * ENNReal.ofReal (dens2 ρ x z) := by
    intro x z
    by_cases hS : ((a / t) / Phi x, ((1 - a) / t) / Phi z) ∈ Sδ δ
    · have hX1 : δ < a / t / Phi x := hS.1
      have hX2 : a / t / Phi x ≤ 1 := hS.2.1
      have hY1 : δ < (1 - a) / t / Phi z := hS.2.2.1
      have hY2 : (1 - a) / t / Phi z ≤ 1 := hS.2.2.2.1
      have hXY : 1 < a / t / Phi x + (1 - a) / t / Phi z := hS.2.2.2.2
      have hPx := Phi_pos x
      have hPz := Phi_pos z
      -- membership in `T`
      have hmem : WithLp.toLp 2 ![x, z] ∈ Tset := by
        show t < a * (1 / Phi x) + (1 - a) * (1 / Phi z) ∧ a * (1 / Phi x) ≤ t ∧
          (1 - a) * (1 / Phi z) ≤ t
        have e1 : a * (1 / Phi x) = t * ((a / t) / Phi x) := by field_simp
        have e2 : (1 - a) * (1 / Phi z) = t * (((1 - a) / t) / Phi z) := by field_simp
        rw [e1, e2]
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
      rw [indicator_of_mem hmem, indicator_of_mem (show ((a / t) / Phi x, ((1 - a) / t) / Phi z) ∈ Sδ δ from
        ⟨hX1, hX2, hY1, hY2, hXY⟩), Pi.one_apply, Pi.one_apply, one_mul, one_mul,
        ← ENNReal.ofReal_mul (gg_pos _ _).le,
        ← ENNReal.ofReal_mul (mul_nonneg (inv_pos.2 hs).le hη)]
      refine ENNReal.ofReal_le_ofReal ?_
      -- the penalty
      have hΦx : Phi x < max a (1 - a) / (t * δ) := by
        have : Phi x < (a / t) / δ := by
          rw [lt_div_iff₀ hδ0]; rw [lt_div_iff₀ hPx] at hX1; linarith
        linarith
      have hΦz : Phi z < max a (1 - a) / (t * δ) := by
        have : Phi z < ((1 - a) / t) / δ := by
          rw [lt_div_iff₀ hδ0]; rw [lt_div_iff₀ hPz] at hY1; linarith
        linarith
      have hΦx' : min a (1 - a) / t ≤ Phi x := by
        have : (a / t) ≤ Phi x := by rw [div_le_one hPx] at hX2; exact hX2
        have : min a (1 - a) / t ≤ (a / t) := by gcongr; exact min_le_left _ _
        linarith
      have hΦz' : min a (1 - a) / t ≤ Phi z := by
        have : ((1 - a) / t) ≤ Phi z := by rw [div_le_one hPz] at hY2; exact hY2
        have : min a (1 - a) / t ≤ ((1 - a) / t) := by gcongr; exact min_le_right _ _
        linarith
      have hratio : ∀ u v : ℝ, Phi u < max a (1 - a) / (t * δ) → min a (1 - a) / t ≤ Phi v →
          Phi u / Phi v ≤ max a (1 - a) / (min a (1 - a) * δ) := fun u v hu hv => by
        have hv0 := Phi_pos v
        rw [div_le_iff₀ hv0]
        calc Phi u ≤ max a (1 - a) / (t * δ) := hu.le
          _ = max a (1 - a) / (min a (1 - a) * δ) * (min a (1 - a) / t) := by
              field_simp
          _ ≤ _ := by gcongr
      have hxW : x ≤ -W := (Phi_strictMono.lt_iff_lt.1 (hΦx.trans hsmall)).le
      have hzW : z ≤ -W := (Phi_strictMono.lt_iff_lt.1 (hΦz.trans hsmall)).le
      have hpenxz := hpen (x - z) (penalty hW hxW hzW (hratio x z hΦx hΦz') (hratio z x hΦz hΦx'))
      rw [dens2_eq ρ x z (by linarith) h1, gρ_eq_gg, gρ_eq_gg]
      have hg := mul_pos (gg_pos (γρ ρ) x) (gg_pos (γρ ρ) z)
      have hsi := inv_pos.2 hs
      calc (sρ ρ)⁻¹ * η * (gg (γρ ρ) x * gg (γρ ρ) z)
          = (sρ ρ)⁻¹ * (gg (γρ ρ) x * gg (γρ ρ) z) * η := by ring
        _ ≤ (sρ ρ)⁻¹ * (gg (γρ ρ) x * gg (γρ ρ) z) * Real.exp (-(κρ ρ * (x - z) ^ 2)) := by
            gcongr
        _ = _ := by ring
    · rw [indicator_of_notMem hS, zero_mul, mul_zero]; exact zero_le
  calc ENNReal.ofReal ((sρ ρ)⁻¹ * η) *
        (ENNReal.ofReal ((a / t) * Real.exp (γρ ρ * qa ^ 2 / 2)) *
          ENNReal.ofReal (((1 - a) / t) * Real.exp (γρ ρ * qb ^ 2 / 2)) * Jδ (γρ ρ) δ)
      ≤ ENNReal.ofReal ((sρ ρ)⁻¹ * η) * ∫⁻ x, ∫⁻ z, (Sδ δ).indicator 1 ((a / t) / Phi x, ((1 - a) / t) / Phi z) *
          (ENNReal.ofReal (gg (γρ ρ) x) * ENNReal.ofReal (gg (γρ ρ) z)) := by
        gcongr; exact double_subst hγ0 hpa hpb hqa hqb hδa hδb
    _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal ((sρ ρ)⁻¹ * η) *
          ((Sδ δ).indicator 1 ((a / t) / Phi x, ((1 - a) / t) / Phi z) *
            (ENNReal.ofReal (gg (γρ ρ) x) * ENNReal.ofReal (gg (γρ ρ) z))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext x
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := lintegral_mono fun x => lintegral_mono fun z => hpt x z

/-- **dep:gauss:thm (ii), first sentence.** For every `ρ ∈ (0,1)` and `a ∈ (0,1)` there is a
finite `t₀` such that (W) holds at every level `t > t₀`:
`P(a/Φ(Z₁) + (1-a)/Φ(Z₂) > t) > 1/t` for `Z ∼ N(0, R2 ρ)`. -/
theorem dep_gauss_ii_tail (ρ a : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ < t → WAt (multivariateGaussian 0 (R2 ρ)) (w2 a) t := by
  have hb0 : 0 < 1 - a := by linarith
  have hγ0 : 0 < γρ ρ := γρ_pos h0
  have hγh : γρ ρ < 1 / 2 := γρ_lt_half h0 h1
  have hγ1 : 0 < 1 - γρ ρ := by linarith
  have hs := sρ_pos (by linarith) h1
  have hsi : 0 ≤ (sρ ρ)⁻¹ := (inv_pos.2 hs).le
  obtain ⟨δ, hδ0, hδ1, hJ⟩ := exists_delta hγ0 hγh
  -- choose `η < 1` with `η J_δ > (1+ρ)² = 1/(1-γ)²`
  have hc0 : 0 < 1 / (1 - γρ ρ) ^ 2 := by positivity
  obtain ⟨r, hr0, hc0r, hrJ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hJ
  have hcr : 1 / (1 - γρ ρ) ^ 2 < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0.le).1 hc0r
  have hrpos : 0 < r := hc0.trans hcr
  have hq1 : 1 / (1 - γρ ρ) ^ 2 / r < 1 := by rw [div_lt_one hrpos]; exact hcr
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = (1 / (1 - γρ ρ) ^ 2 / r + 1) / 2 := ⟨_, rfl⟩
  have hη1 : η < 1 := by rw [hηdef]; linarith
  have hηc : 1 / (1 - γρ ρ) ^ 2 < η * r := by
    have : 1 / (1 - γρ ρ) ^ 2 / r < η := by rw [hηdef]; linarith
    rwa [div_lt_iff₀ hrpos] at this
  have hη0 : 0 < η := by
    have : 0 < 1 / (1 - γρ ρ) ^ 2 / r := div_pos hc0 hrpos
    rw [hηdef]; linarith
  have hηJ : ENNReal.ofReal (1 / (1 - γρ ρ) ^ 2) < ENNReal.ofReal η * Jδ (γρ ρ) δ := by
    calc ENNReal.ofReal (1 / (1 - γρ ρ) ^ 2) < ENNReal.ofReal (η * r) :=
          (ENNReal.ofReal_lt_ofReal_iff (mul_pos hη0 hrpos)).2 hηc
      _ = ENNReal.ofReal η * ENNReal.ofReal r := ENNReal.ofReal_mul hη0.le
      _ ≤ ENNReal.ofReal η * Jδ (γρ ρ) δ := by gcongr
  -- choose `W` with `κ (log Λ)²/W² ≤ -log η`
  have hlam : 0 < -Real.log η := by rw [neg_pos]; exact Real.log_neg hη0 hη1
  have hκ : 0 ≤ κρ ρ := κρ_nonneg h0 h1
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = Real.sqrt (κρ ρ * Real.log
      (max a (1 - a) / (min a (1 - a) * δ)) ^ 2 / -Real.log η) + 1 := ⟨_, rfl⟩
  have hW : 0 < W := by rw [hWdef]; positivity
  have hW2 : κρ ρ * Real.log (max a (1 - a) / (min a (1 - a) * δ)) ^ 2 / -Real.log η ≤ W ^ 2 := by
    have hnn : 0 ≤ κρ ρ * Real.log (max a (1 - a) / (min a (1 - a) * δ)) ^ 2 / -Real.log η :=
      div_nonneg (mul_nonneg hκ (sq_nonneg _)) hlam.le
    have h := Real.sq_sqrt hnn
    have hsq := Real.sqrt_nonneg (κρ ρ * Real.log (max a (1 - a) / (min a (1 - a) * δ)) ^ 2 /
      -Real.log η)
    rw [hWdef]
    nlinarith
  have hpen : ∀ d : ℝ, W * |d| ≤ Real.log (max a (1 - a) / (min a (1 - a) * δ)) →
      η ≤ Real.exp (-(κρ ρ * d ^ 2)) := by
    intro d hd
    have hd2 : (W * |d|) ^ 2 ≤ Real.log (max a (1 - a) / (min a (1 - a) * δ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hW.le (abs_nonneg d)) hd 2
    have hk : κρ ρ * d ^ 2 ≤ -Real.log η := by
      rw [div_le_iff₀ hlam] at hW2
      have e : (W * |d|) ^ 2 = W ^ 2 * d ^ 2 := by rw [mul_pow, sq_abs]
      rw [e] at hd2
      have : W ^ 2 * (κρ ρ * d ^ 2) ≤ W ^ 2 * -Real.log η := by
        nlinarith [mul_le_mul_of_nonneg_left hd2 hκ]
      exact le_of_mul_le_mul_left this (pow_pos hW 2)
    calc η = Real.exp (-(-Real.log η)) := by rw [neg_neg, Real.exp_log hη0]
      _ ≤ Real.exp (-(κρ ρ * d ^ 2)) := Real.exp_le_exp.2 (by linarith)
  have hPW := Phi_pos (-W)
  refine ⟨max 2 (max a (1 - a) / (δ * Phi (-W))), fun t ht => ?_⟩
  have ht2 : 2 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htpos : 0 < t := by linarith
  have hsmall : max a (1 - a) / (t * δ) < Phi (-W) := by
    have := lt_of_le_of_lt (le_max_right _ _) ht
    rw [div_lt_iff₀ (mul_pos hδ0 hPW)] at this
    rw [div_lt_iff₀ (mul_pos htpos hδ0)]
    linarith
  -- the quantiles `q_a, q_b ≤ 0`
  have hpa1 : a / t < 1 := by rw [div_lt_one htpos]; linarith
  have hpb1 : (1 - a) / t < 1 := by rw [div_lt_one htpos]; linarith
  obtain ⟨qa, hqa⟩ := exists_Phi_eq (a / t) (div_pos ha0 htpos) hpa1
  obtain ⟨qb, hqb⟩ := exists_Phi_eq ((1 - a) / t) (div_pos hb0 htpos) hpb1
  have hq0 : ∀ q p : ℝ, Phi q = p → p ≤ 1 / 2 → q ≤ 0 := fun q p hq hp => by
    by_contra h
    push Not at h
    have := Phi_strictMono h
    rw [Phi_zero, hq] at this
    linarith
  have hqa0 : qa ≤ 0 := hq0 qa _ hqa (by rw [div_le_iff₀ htpos]; linarith)
  have hqb0 : qb ≤ 0 := hq0 qb _ hqb (by rw [div_le_iff₀ htpos]; linarith)
  -- the comparison
  have hO := O_bound ρ a t h0 h1 htpos qa qb hqa hqb hqa0 hqb0
  have hT := T_bound ρ a t δ W η h0 h1 ha0 ha1 htpos hδ0 hW hsmall hpen hη0.le qa qb hqa hqb
  rw [hqa, hqb] at hO
  have hA : 0 ≤ a / t * Real.exp (γρ ρ * qa ^ 2 / 2) :=
    mul_nonneg (div_pos ha0 htpos).le (Real.exp_pos _).le
  have hB : 0 ≤ (1 - a) / t * Real.exp (γρ ρ * qb ^ 2 / 2) :=
    mul_nonneg (div_pos hb0 htpos).le (Real.exp_pos _).le
  have hApos : 0 < a / t * Real.exp (γρ ρ * qa ^ 2 / 2) :=
    mul_pos (div_pos ha0 htpos) (Real.exp_pos _)
  have hBpos : 0 < (1 - a) / t * Real.exp (γρ ρ * qb ^ 2 / 2) :=
    mul_pos (div_pos hb0 htpos) (Real.exp_pos _)
  have hK0 : ENNReal.ofReal ((sρ ρ)⁻¹ * (a / t * Real.exp (γρ ρ * qa ^ 2 / 2)) *
      ((1 - a) / t * Real.exp (γρ ρ * qb ^ 2 / 2))) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos (mul_pos (inv_pos.2 hs) hApos) hBpos
  have e1 : ENNReal.ofReal (sρ ρ)⁻¹ *
        ENNReal.ofReal (a / t * Real.exp (γρ ρ * qa ^ 2 / 2) / (1 - γρ ρ)) *
        ENNReal.ofReal ((1 - a) / t * Real.exp (γρ ρ * qb ^ 2 / 2) / (1 - γρ ρ)) =
      ENNReal.ofReal ((sρ ρ)⁻¹ * (a / t * Real.exp (γρ ρ * qa ^ 2 / 2)) *
        ((1 - a) / t * Real.exp (γρ ρ * qb ^ 2 / 2))) * ENNReal.ofReal (1 / (1 - γρ ρ) ^ 2) := by
    rw [← ENNReal.ofReal_mul hsi, ← ENNReal.ofReal_mul (mul_nonneg hsi (div_nonneg hA hγ1.le)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hsi hA) hB)]
    congr 1
    first | (field_simp; ring) | field_simp | ring
  have e2 : ENNReal.ofReal ((sρ ρ)⁻¹ * η) *
        (ENNReal.ofReal (a / t * Real.exp (γρ ρ * qa ^ 2 / 2)) *
          ENNReal.ofReal ((1 - a) / t * Real.exp (γρ ρ * qb ^ 2 / 2)) * Jδ (γρ ρ) δ) =
      ENNReal.ofReal ((sρ ρ)⁻¹ * (a / t * Real.exp (γρ ρ * qa ^ 2 / 2)) *
        ((1 - a) / t * Real.exp (γρ ρ * qb ^ 2 / 2))) * (ENNReal.ofReal η * Jδ (γρ ρ) δ) := by
    rw [ENNReal.ofReal_mul hsi, ENNReal.ofReal_mul (mul_nonneg hsi hA), ENNReal.ofReal_mul hsi]
    ring
  rw [e1] at hO
  rw [e2] at hT
  have hlt := lt_of_le_of_lt hO (lt_of_lt_of_le
    (ENNReal.mul_lt_mul_right hK0 ENNReal.ofReal_ne_top hηJ) hT)
  rw [W2_iff_T_gt_O ρ a (by linarith) h1.le ha0 ha1 t (by linarith), measureReal_def,
    measureReal_def]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 hlt

end DepGauss

#print axioms DepGauss.O_bound
#print axioms DepGauss.T_bound
#print axioms DepGauss.dep_gauss_ii_tail
