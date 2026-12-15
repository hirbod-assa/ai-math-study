/-
dep:gauss:thm (ii), first sentence: one-dimensional analytic facts (all proved from the density).

* `kfun_pos`: `φ(z) + z Φ(z) > 0` (Lemma depP:gauss:l:facts (A2)).
* `MPhi_strictMono`: `z ↦ Φ(z) exp(z²/2)` is strictly increasing (Mills ratio `M = Φ/φ`
  increasing, Lemma depP:gauss:l:R2mills (i)).
* `upper1D`: for `0 ≤ γ < 1`, `q ≤ 0`:
  `∫⁻_{z<q} φ(z) e^{γ z²/2} ≤ Φ(q) e^{γ q²/2} / (1-γ)` (the one-dimensional factor of the
  orthant bound `O < K (1+ρ)²` of Lemma depP:gauss:t:C).
* `logPhi_slope`: for `W > 0`, `u ≤ v ≤ -W`: `exp(W (v-u)) ≤ Φ(v)/Φ(u)` (mean value bound used in
  Lemma depP:gauss:l:pair (iv)).
* `subst1D`: change of variables `X = p/Φ(z)` with the bound `E ≥ 1` (Lemma depP:gauss:l:R2fact (c),
  (d) and l:R2mono (a)): for `0 ≤ γ < 1`, `Φ(q) = p ∈ (0,1)` and measurable `F ≥ 0`,
  `p e^{γ q²/2} ∫_{(p,1]} F(X) X^{γ-2} dX ≤ ∫ F(p/Φ(z)) φ(z) e^{γ z²/2} dz`.
-/
import DepGaussLaw2

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DepGauss

/-- `k(z) = φ(z) + z Φ(z)`. -/
noncomputable def kfun (z : ℝ) : ℝ := phi z + z * Phi z

lemma hasDerivAt_kfun (z : ℝ) : HasDerivAt kfun (Phi z) z :=
  ((hasDerivAt_phi z).add ((hasDerivAt_id' z).mul (hasDerivAt_Phi z))).congr_deriv (by ring)

lemma kfun_strictMono : StrictMono kfun :=
  strictMono_of_deriv_pos fun z => by rw [(hasDerivAt_kfun z).deriv]; exact Phi_pos z

lemma tendsto_kfun_atBot : Tendsto kfun atBot (𝓝 0) := by
  have h1 : Tendsto (fun z => z * Phi z) atBot (𝓝 0) := by
    have hlo : ∀ᶠ z in atBot, -phi z ≤ z * Phi z := by
      filter_upwards [eventually_le_atBot 0] with z _
      have := mills z; linarith
    have hhi : ∀ᶠ z in atBot, z * Phi z ≤ 0 := by
      filter_upwards [eventually_le_atBot 0] with z hz
      exact mul_nonpos_of_nonpos_of_nonneg hz (Phi_pos z).le
    have hneg : Tendsto (fun z => -phi z) atBot (𝓝 0) := by
      simpa using tendsto_phi_atBot.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg tendsto_const_nhds hlo hhi
  have := tendsto_phi_atBot.add h1
  rw [add_zero] at this
  exact this

lemma kfun_pos (z : ℝ) : 0 < kfun z := by
  have h0 : 0 ≤ kfun (z - 1) :=
    kfun_strictMono.monotone.le_of_tendsto tendsto_kfun_atBot (z - 1)
  exact lt_of_le_of_lt h0 (kfun_strictMono (by linarith))

/-- `Φ(z) exp(z²/2)` (`= √(2π) M(z)`). -/
noncomputable def MPhi (z : ℝ) : ℝ := Phi z * Real.exp (z ^ 2 / 2)

lemma hasDerivAt_MPhi (z : ℝ) :
    HasDerivAt MPhi (Real.exp (z ^ 2 / 2) * kfun z) z := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (y ^ 2 / 2)) (Real.exp (z ^ 2 / 2) * z) z := by
    have := ((hasDerivAt_pow 2 z).div_const 2).exp
    convert this using 1; ring
  exact ((hasDerivAt_Phi z).mul he).congr_deriv (by unfold kfun; ring)

lemma MPhi_strictMono : StrictMono MPhi :=
  strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_MPhi z).deriv]; exact mul_pos (Real.exp_pos _) (kfun_pos z)

/-- `g_γ(z) = φ(z) e^{γ z²/2}`. -/
noncomputable def gg (γ z : ℝ) : ℝ := phi z * Real.exp (γ * z ^ 2 / 2)

lemma gg_pos (γ z : ℝ) : 0 < gg γ z := mul_pos (phi_pos z) (Real.exp_pos _)

lemma gg_eq (γ z : ℝ) :
    gg γ z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - γ) / 2) * z ^ 2) := by
  rw [gg, phi_eq, mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integrable_gg {γ : ℝ} (hγ : γ < 1) : Integrable (gg γ) := by
  have := (integrable_exp_neg_mul_sq (b := (1 - γ) / 2) (by linarith)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine this.congr (ae_of_all _ fun z => ?_)
  simp only [gg_eq, neg_mul]

lemma continuous_gg (γ : ℝ) : Continuous (gg γ) := by
  unfold gg; exact continuous_phi.mul (by fun_prop)

lemma tendsto_gg_atBot {γ : ℝ} (hγ : γ < 1) : Tendsto (gg γ) atBot (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
    have := (tendsto_pow_atTop (α := ℝ) (two_ne_zero : (2 : ℕ) ≠ 0)).comp tendsto_neg_atBot_atTop
    exact this.congr fun y => by simp
  have h2 : Tendsto (fun y : ℝ => Real.exp (-((1 - γ) / 2) * y ^ 2)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (by linarith))
  have := h2.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at this
  exact this.congr fun y => (gg_eq γ y).symm

/-- The primitive `F(z) = Φ(z) e^{γ z²/2}/(1-γ)`. -/
noncomputable def Fup (γ z : ℝ) : ℝ := Phi z * Real.exp (γ * z ^ 2 / 2) / (1 - γ)

noncomputable def Fup' (γ z : ℝ) : ℝ :=
  (phi z + γ * z * Phi z) * Real.exp (γ * z ^ 2 / 2) / (1 - γ)

lemma hasDerivAt_Fup (γ z : ℝ) : HasDerivAt (Fup γ) (Fup' γ z) z := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (γ * y ^ 2 / 2))
      (Real.exp (γ * z ^ 2 / 2) * (γ * z)) z := by
    have := (((hasDerivAt_pow 2 z).const_mul γ).div_const 2).exp
    convert this using 1; ring
  exact (((hasDerivAt_Phi z).mul he).div_const (1 - γ)).congr_deriv (by unfold Fup'; ring)

lemma tendsto_Fup_atBot {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1) :
    Tendsto (Fup γ) atBot (𝓝 0) := by
  have hlim : Tendsto (fun z => gg γ z / (1 - γ)) atBot (𝓝 0) := by
    simpa using (tendsto_gg_atBot hγ).div_const (1 - γ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with z
    exact div_nonneg (mul_nonneg (Phi_pos z).le (Real.exp_pos _).le) (by linarith)
  · filter_upwards [eventually_le_atBot (-1)] with z hz
    have hm := mills z
    have hP : Phi z ≤ phi z := by nlinarith [Phi_pos z]
    unfold Fup gg
    gcongr

/-- One-dimensional orthant factor. -/
theorem upper1D {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1) {q : ℝ} (hq : q ≤ 0) :
    ∫⁻ z in Iio q, ENNReal.ofReal (gg γ z) ≤
      ENNReal.ofReal (Phi q * Real.exp (γ * q ^ 2 / 2) / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  -- bounds on `F'` on `Iic q`
  have hF'le : ∀ z ∈ Iic q, Fup' γ z ≤ gg γ z / (1 - γ) := fun z hz => by
    have hz0 : z ≤ 0 := le_trans hz hq
    unfold Fup' gg
    have : γ * z * Phi z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ0 hz0) (Phi_pos z).le
    gcongr
    linarith
  have hgF' : ∀ z ∈ Iic q, gg γ z ≤ Fup' γ z := fun z hz => by
    have hz0 : z ≤ 0 := le_trans hz hq
    have hk := kfun_pos z
    unfold Fup' gg kfun at *
    rw [le_div_iff₀ h1γ]
    have : 0 ≤ γ * (phi z + z * Phi z) := mul_nonneg hγ0 hk.le
    have he := Real.exp_pos (γ * z ^ 2 / 2)
    nlinarith
  have hF'nn : ∀ z ∈ Iic q, 0 ≤ Fup' γ z := fun z hz => (gg_pos γ z).le.trans (hgF' z hz)
  have hint : IntegrableOn (Fup' γ) (Iic q) := by
    have hg : IntegrableOn (fun z => gg γ z / (1 - γ)) (Iic q) :=
      ((integrable_gg hγ).div_const _).integrableOn
    refine hg.mono' ?_ ?_
    · have : Continuous (Fup' γ) :=
        ((continuous_phi.add ((continuous_const.mul continuous_id).mul continuous_Phi)).mul
          (by fun_prop)).div_const _
      exact this.aestronglyMeasurable.restrict
    · refine (ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun z hz => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hF'nn z hz)]
      exact hF'le z hz
  have hFTC : ∫ z in Iic q, Fup' γ z = Fup γ q - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto (hasDerivAt_Fup γ q).continuousAt.continuousWithinAt
      (fun z _ => hasDerivAt_Fup γ z) hint (tendsto_Fup_atBot hγ0 hγ)
  calc ∫⁻ z in Iio q, ENNReal.ofReal (gg γ z)
      ≤ ∫⁻ z in Iic q, ENNReal.ofReal (gg γ z) := lintegral_mono_set Iio_subset_Iic_self
    _ ≤ ∫⁻ z in Iic q, ENNReal.ofReal (Fup' γ z) := by
        refine setLIntegral_mono' measurableSet_Iic fun z hz => ?_
        exact ENNReal.ofReal_le_ofReal (hgF' z hz)
    _ = ENNReal.ofReal (∫ z in Iic q, Fup' γ z) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ hF'nn))).symm
    _ = _ := by rw [hFTC, sub_zero, Fup]

/-- `φ(z)/Φ(z) ≥ W` on `z ≤ -W`, hence `log Φ(z) - W z` is monotone there. -/
theorem logPhi_slope {W : ℝ} (hW : 0 < W) {u v : ℝ} (huv : u ≤ v) (hv : v ≤ -W) :
    Real.exp (W * (v - u)) ≤ Phi v / Phi u := by
  have hmono : MonotoneOn (fun z => Real.log (Phi z) - W * z) (Iic (-W)) := by
    have hd : ∀ z, HasDerivAt (fun z => Real.log (Phi z) - W * z) (phi z / Phi z - W) z :=
      fun z => (((hasDerivAt_Phi z).log (Phi_pos z).ne').sub
        ((hasDerivAt_id' z).const_mul W)).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Iic _) ?_ ?_ ?_
    · exact fun z _ => (hd z).continuousAt.continuousWithinAt
    · exact fun z _ => (hd z).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Iic] at hz
      rw [(hd z).deriv, sub_nonneg, le_div_iff₀ (Phi_pos z)]
      have hm := mills z
      have hz' : z < -W := hz
      nlinarith [Phi_pos z]
  have h := hmono (show u ∈ Iic (-W) from le_trans huv hv) (show v ∈ Iic (-W) from hv) huv
  simp only at h
  rw [le_div_iff₀ (Phi_pos u)]
  have : W * (v - u) ≤ Real.log (Phi v) - Real.log (Phi u) := by linarith
  calc Real.exp (W * (v - u)) * Phi u
      ≤ Real.exp (Real.log (Phi v) - Real.log (Phi u)) * Phi u :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 this) (Phi_pos u).le
    _ = Phi v := by
        rw [Real.exp_sub, Real.exp_log (Phi_pos v), Real.exp_log (Phi_pos u),
          div_mul_cancel₀ _ (Phi_pos u).ne']

/-- Change of variables `X = p/Φ(z)` on `z ≥ q`, with `E ≥ 1`. -/
theorem subst1D {γ : ℝ} (hγ0 : 0 ≤ γ) {p q : ℝ} (hp0 : 0 < p) (hq : Phi q = p)
    (F : ℝ → ℝ≥0∞) :
    ENNReal.ofReal (p * Real.exp (γ * q ^ 2 / 2)) *
        ∫⁻ X in Ioc p 1, F X * ENNReal.ofReal (X ^ (γ - 2)) ≤
      ∫⁻ z, F (p / Phi z) * ENNReal.ofReal (gg γ z) := by
  set f : ℝ → ℝ := fun z => p / Phi z with hf
  set f' : ℝ → ℝ := fun z => (0 * Phi z - p * phi z) / Phi z ^ 2 with hf'
  have hderiv : ∀ z, HasDerivAt f (f' z) z := fun z =>
    (hasDerivAt_const z p).div (hasDerivAt_Phi z) (Phi_pos z).ne'
  have hinj : InjOn f (Ici q) := fun z1 _ z2 _ h => by
    have h' : p / Phi z1 = p / Phi z2 := h
    have hP : Phi z1 = Phi z2 := by
      rw [div_eq_div_iff (Phi_pos z1).ne' (Phi_pos z2).ne'] at h'
      exact mul_left_cancel₀ hp0.ne' h'.symm
    exact Phi_strictMono.injective hP
  have himg : Ioc p 1 ⊆ f '' Ici q := fun X hX => by
    obtain ⟨hX0, hX1⟩ := hX
    have hXpos : 0 < X := hp0.trans hX0
    obtain ⟨z, hz⟩ := exists_Phi_eq (p / X) (div_pos hp0 hXpos) (by rwa [div_lt_one hXpos])
    refine ⟨z, ?_, ?_⟩
    · show q ≤ z
      refine Phi_strictMono.le_iff_le.1 ?_
      rw [hq, hz, le_div_iff₀ hXpos]
      nlinarith
    · show p / Phi z = X
      rw [hz]; field_simp
  set G : ℝ → ℝ≥0∞ := fun X => F X * ENNReal.ofReal (X ^ (γ - 2)) with hG
  have hCV := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
    (fun z _ => (hderiv z).hasDerivWithinAt) hinj G
  set C := p * Real.exp (γ * q ^ 2 / 2) with hC
  have hpt : ∀ z ∈ Ici q, ENNReal.ofReal C * (ENNReal.ofReal |f' z| * G (f z)) ≤
      F (p / Phi z) * ENNReal.ofReal (gg γ z) := fun z hz => by
    have hz' : q ≤ z := hz
    have hPz := Phi_pos z
    simp only [hG, hf, hf']
    rw [mul_comm (F _), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_comm (F _)]
    gcongr
    -- the real inequality `C |f'| (p/Φ)^{γ-2} ≤ φ e^{γ z²/2}`
    have habs : |(0 * Phi z - p * phi z) / Phi z ^ 2| = p * phi z / Phi z ^ 2 := by
      rw [zero_mul, zero_sub, neg_div, abs_neg, abs_of_pos (by have := phi_pos z; positivity)]
    rw [habs]
    have hr : (p / Phi z) ^ (γ - 2) = (p / Phi z) ^ γ * (Phi z / p) ^ 2 := by
      rw [Real.rpow_sub (by positivity), Real.rpow_two, div_pow, div_pow]
      field_simp
    rw [hr]
    have hM : MPhi q ≤ MPhi z := MPhi_strictMono.monotone hz'
    unfold MPhi at hM
    rw [hq] at hM
    -- `(p/Φ)^γ ≤ exp((z²-q²)/2)^γ`
    have hbase : p / Phi z ≤ Real.exp ((z ^ 2 - q ^ 2) / 2) := by
      rw [div_le_iff₀ hPz, show (z ^ 2 - q ^ 2) / 2 = z ^ 2 / 2 - q ^ 2 / 2 by ring,
        Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have hpow : (p / Phi z) ^ γ ≤ Real.exp (γ * ((z ^ 2 - q ^ 2) / 2)) := by
      rw [mul_comm, Real.exp_mul]
      exact Real.rpow_le_rpow (by positivity) hbase hγ0
    have hexp : Real.exp (γ * q ^ 2 / 2) * Real.exp (γ * ((z ^ 2 - q ^ 2) / 2)) =
        Real.exp (γ * z ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
    unfold gg
    have hφ := phi_pos z
    calc p * Real.exp (γ * q ^ 2 / 2) * (p * phi z / Phi z ^ 2) *
          ((p / Phi z) ^ γ * (Phi z / p) ^ 2)
        = Real.exp (γ * q ^ 2 / 2) * phi z * (p / Phi z) ^ γ := by
          field_simp
      _ ≤ Real.exp (γ * q ^ 2 / 2) * phi z * Real.exp (γ * ((z ^ 2 - q ^ 2) / 2)) := by
          gcongr
      _ = phi z * Real.exp (γ * z ^ 2 / 2) := by rw [← hexp]; ring
  calc ENNReal.ofReal C * ∫⁻ X in Ioc p 1, G X
      ≤ ENNReal.ofReal C * ∫⁻ X in f '' Ici q, G X := by gcongr
    _ = ∫⁻ z in Ici q, ENNReal.ofReal C * (ENNReal.ofReal |f' z| * G (f z)) := by
        rw [hCV, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ z in Ici q, F (p / Phi z) * ENNReal.ofReal (gg γ z) :=
        setLIntegral_mono' measurableSet_Ici hpt
    _ ≤ ∫⁻ z, F (p / Phi z) * ENNReal.ofReal (gg γ z) := setLIntegral_le_lintegral _ _

end DepGauss

#print axioms DepGauss.kfun_pos
#print axioms DepGauss.MPhi_strictMono
#print axioms DepGauss.upper1D
#print axioms DepGauss.logPhi_slope
#print axioms DepGauss.subst1D
