/-
DecrLomax (mixdecr, 11 Dec 2026): the Lomax law with index 2, the example of the sharpness statement
in part (ii) of Theorem dep:mix:decr (APPROACH/claims/dep.tex; proof: Lemma depP:mix:decr-cor-Kinf and
Lemma depP:mix:decr-prop-closed (a) in APPROACH/proofs/dep.tex).

(a) What is proved: the law Lom with density fL(x) = 2/(1+x)^3 on (0,inf) (Lomax, index 2) is a law on
  [0,inf) with mean 1 (`Lom_loss`, `Lom_mean`), a non-increasing density (`Lom_decr`), essential infimum 0
  (`Lom_essinf`), Gbar(x) = 1/(1+x)^2 for x >= 0 (`Lom_surv`), b_n = n/(1+n) (`Lom_b`) and K_inf = 1
  (`Lom_Kinf`). (Used in DecrMain: limsup Delta_n >= limsup b_n = 1 = K_inf/mu.)

(b) Definitions: `fL x = 2/(1+x)^3` for x > 0 and 0 otherwise; `Lom = Leb.withDensity (ofReal ∘ fL)`;
  this is the document's "Lomax law with index beta = 2": Gbar(x) = (1+x)^(-2) on [0,inf), density
  2(1+x)^(-3), mean 1/(beta-1) = 1, K_inf = 1.

(c) Differences: the document shows Delta_n = 2n - 2 sqrt(n(n-1)) decreasing to 1 (closed form, needs
  the coupling and the exact formula); for the sharpness statement only limsup Delta_n >= 1 is needed,
  and it follows here from Delta_n >= b_n = n/(1+n) (MixWeakA). The closed form itself is not proved.
-/
import DecrBase

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal

namespace MixDecr
open MixWeak MixEng

noncomputable def fL (x : ℝ) : ℝ := if 0 < x then 2 / (1 + x) ^ 3 else 0

noncomputable def Lom : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (fL x))

theorem fL_meas : Measurable fL :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const

theorem fL_nonneg (x : ℝ) : 0 ≤ fL x := by
  unfold fL; split_ifs with h
  · have : 0 < 1 + x := by linarith
    positivity
  · exact le_rfl

theorem fL_pos {x : ℝ} (hx : 0 < x) : fL x = 2 / (1 + x) ^ 3 := by simp [fL, hx]

/-! ### Antiderivatives -/

theorem hd_a {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (fun t : ℝ => -1 / (1 + t) ^ 2) (2 / (1 + t) ^ 3) t := by
  have h := (((hasDerivAt_id t).const_add 1).pow 2).inv
    (by simp only [Pi.pow_apply, id]; exact pow_ne_zero 2 ht.ne')
  have h2 := h.neg
  convert h2 using 1
  · funext x; simp only [Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, id]; ring
  · simp only [Pi.pow_apply, id]; field_simp; ring

theorem hd_b {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (fun t : ℝ => -1 / (1 + t)) (1 / (1 + t) ^ 2) t := by
  have h := ((hasDerivAt_id t).const_add 1).inv (by simp only [id]; exact ht.ne')
  have h2 := h.neg
  convert h2 using 1
  · funext x; simp only [Pi.neg_apply, Pi.inv_apply, id]; ring
  · simp only [id]; field_simp

theorem hd_c {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (fun t : ℝ => -2 / (1 + t) + 1 / (1 + t) ^ 2) (2 * t / (1 + t) ^ 3) t := by
  have h1 := ((hasDerivAt_id t).const_add 1).inv (by simp only [id]; exact ht.ne')
  have h2 := (((hasDerivAt_id t).const_add 1).pow 2).inv
    (by simp only [Pi.pow_apply, id]; exact pow_ne_zero 2 ht.ne')
  have h := (h1.const_mul (-2)).add h2
  convert h using 1
  · funext x; simp only [Pi.add_apply, Pi.inv_apply, Pi.pow_apply, id]; ring
  · simp only [Pi.pow_apply, id]; field_simp; ring

theorem tendsto_inv_pow (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ => 1 / (1 + t) ^ k) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (1 + t) ^ k) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  exact h.inv_tendsto_atTop.congr fun t => by simp [one_div]

theorem int_a {x : ℝ} (hx : -1 < x) :
    IntegrableOn (fun t : ℝ => 2 / (1 + t) ^ 3) (Ioi x) ∧
      ∫ t in Ioi x, 2 / (1 + t) ^ 3 = 1 / (1 + x) ^ 2 := by
  have hc : ContinuousWithinAt (fun t : ℝ => -1 / (1 + t) ^ 2) (Ici x) x :=
    (hd_a (by linarith)).continuousAt.continuousWithinAt
  have hd : ∀ t ∈ Ioi x, HasDerivAt (fun t : ℝ => -1 / (1 + t) ^ 2) (2 / (1 + t) ^ 3) t :=
    fun t ht => hd_a (by linarith [mem_Ioi.1 ht])
  have hl : Tendsto (fun t : ℝ => -1 / (1 + t) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_inv_pow 2 (by norm_num)).neg
    simp only [neg_zero] at this
    refine this.congr fun t => ?_; ring
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd (fun t ht => by
    have : 0 < 1 + t := by linarith [mem_Ioi.1 ht]
    positivity) hl
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi hl]; ring

theorem int_b {x : ℝ} (hx : -1 < x) :
    IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 2) (Ioi x) ∧
      ∫ t in Ioi x, 1 / (1 + t) ^ 2 = 1 / (1 + x) := by
  have hc : ContinuousWithinAt (fun t : ℝ => -1 / (1 + t)) (Ici x) x :=
    (hd_b (by linarith)).continuousAt.continuousWithinAt
  have hd : ∀ t ∈ Ioi x, HasDerivAt (fun t : ℝ => -1 / (1 + t)) (1 / (1 + t) ^ 2) t :=
    fun t ht => hd_b (by linarith [mem_Ioi.1 ht])
  have hl : Tendsto (fun t : ℝ => -1 / (1 + t)) atTop (𝓝 0) := by
    have := (tendsto_inv_pow 1 le_rfl).neg
    simp only [neg_zero] at this
    refine this.congr fun t => ?_; ring
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd (fun t ht => by
    have : 0 < 1 + t := by linarith [mem_Ioi.1 ht]
    positivity) hl
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi hl]; ring

theorem int_c :
    IntegrableOn (fun t : ℝ => 2 * t / (1 + t) ^ 3) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), 2 * t / (1 + t) ^ 3 = 1 := by
  have hc : ContinuousWithinAt (fun t : ℝ => -2 / (1 + t) + 1 / (1 + t) ^ 2) (Ici 0) 0 :=
    (hd_c (by norm_num)).continuousAt.continuousWithinAt
  have hd : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -2 / (1 + t) + 1 / (1 + t) ^ 2) (2 * t / (1 + t) ^ 3) t :=
    fun t ht => hd_c (by linarith [mem_Ioi.1 ht])
  have hl : Tendsto (fun t : ℝ => -2 / (1 + t) + 1 / (1 + t) ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_inv_pow 1 le_rfl).const_mul (-2)).add (tendsto_inv_pow 2 (by norm_num))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun t => ?_; ring
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd (fun t ht => by
    have : 0 < t := ht
    positivity) hl
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi hl]; norm_num

/-! ### The law -/

theorem Lom_Ioi {x : ℝ} (hx : 0 ≤ x) : Lom (Ioi x) = ENNReal.ofReal (1 / (1 + x) ^ 2) := by
  obtain ⟨hi, he⟩ := int_a (x := x) (by linarith)
  rw [Lom, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_congr_fun measurableSet_Ioi (g := fun t => ENNReal.ofReal (2 / (1 + t) ^ 3))
      (fun t ht => by rw [fL_pos (lt_of_le_of_lt hx ht)]),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => by
        have : 0 < 1 + t := by linarith [mem_Ioi.1 ht]
        positivity)), he]

theorem Lom_Iic : Lom (Iic 0) = 0 := by
  rw [Lom, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic (g := fun _ => (0 : ℝ≥0∞))
      (fun t ht => by simp [fL, not_lt.2 (mem_Iic.1 ht)])]
  simp

theorem Lom_prob : IsProbabilityMeasure Lom := by
  constructor
  rw [← Iic_union_Ioi (a := (0 : ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    Lom_Iic, Lom_Ioi le_rfl]
  simp

theorem Lom_eq_nnreal : Lom = volume.withDensity (fun x => ((fL x).toNNReal : ℝ≥0∞)) := rfl

theorem fL_mul_eq : (fun x => (fL x).toNNReal • x) =
    (Ioi (0 : ℝ)).indicator (fun t : ℝ => 2 * t / (1 + t) ^ 3) := by
  funext x
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (fL_nonneg x)]
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.2 hx), fL_pos hx]; ring
  · rw [indicator_of_notMem (by simpa using hx)]; simp [fL, hx]

theorem Lom_integrable : Integrable (fun x : ℝ => x) Lom := by
  rw [Lom_eq_nnreal, integrable_withDensity_iff_integrable_smul fL_meas.real_toNNReal, fL_mul_eq]
  exact (integrable_indicator_iff measurableSet_Ioi).2 int_c.1

theorem Lom_mean : mean Lom = 1 := by
  rw [mean, Lom_eq_nnreal, integral_withDensity_eq_integral_smul fL_meas.real_toNNReal, fL_mul_eq,
    integral_indicator measurableSet_Ioi, int_c.2]

theorem Lom_loss : LossLaw Lom where
  prob := Lom_prob
  nonneg := measure_mono_null Iio_subset_Iic_self Lom_Iic
  integrable := Lom_integrable
  pos := by rw [Lom_mean]; norm_num

theorem Lom_decr : DecrDensity Lom fL where
  nonneg := fL_nonneg
  meas := fL_meas
  zero := fun x hx => by simp [fL, not_lt.2 hx]
  anti := fun x hx y hy hxy => by
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    rw [fL_pos hx', fL_pos hy']
    have : (0 : ℝ) < (1 + x) ^ 3 := by positivity
    exact div_le_div_of_nonneg_left (by norm_num) this (pow_le_pow_left₀ (by linarith) (by linarith) 3)
  eq := rfl

theorem Lom_surv {x : ℝ} (hx : 0 ≤ x) : surv Lom x = 1 / (1 + x) ^ 2 := by
  rw [surv, measureReal_def, Lom_Ioi hx, ENNReal.toReal_ofReal (by positivity)]

theorem Lom_b (n : ℕ) : b Lom n = n / (1 + n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [b, Lom_mean, mul_one, stop_eq Lom_loss,
    setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ => 1 / (1 + t) ^ 2)
      (fun t ht => Lom_surv (hn.trans (le_of_lt ht))), (int_b (x := (n : ℝ)) (by linarith)).2]
  ring

theorem Lom_Kinf : Kinf Lom = 1 := by
  rw [Kinf]
  have h : Tendsto (fun x : ℝ => ENNReal.ofReal (x ^ 2 * surv Lom x)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => (1 - 1 / (1 + x)) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
      ((tendsto_const_nhds.sub (tendsto_inv_pow 1 le_rfl)).pow 2).congr fun x => by simp
    rw [sub_zero, one_pow] at h1
    have h2 : Tendsto (fun x : ℝ => x ^ 2 * surv Lom x) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with x hx
      rw [Lom_surv hx]
      have : 0 < 1 + x := by linarith
      field_simp; ring
    have h3 := (ENNReal.continuous_ofReal.tendsto 1).comp h2
    rw [ENNReal.ofReal_one] at h3
    exact h3
  exact h.limsup_eq

theorem Lom_essinf {η : ℝ} (hη : 0 < η) : 0 < Lom (Icc 0 η) := by
  by_contra h
  have h0 : Lom (Icc 0 η) = 0 := le_antisymm (not_lt.1 h) zero_le
  have hsub : Ioi (0 : ℝ) ⊆ Icc 0 η ∪ Ioi η := fun x hx => by
    by_cases hxη : x ≤ η
    · exact Or.inl ⟨le_of_lt hx, hxη⟩
    · exact Or.inr (not_le.1 hxη)
  have h1 := (measure_mono hsub).trans (measure_union_le (μ := Lom) (Icc 0 η) (Ioi η))
  rw [h0, zero_add, Lom_Ioi le_rfl, Lom_Ioi hη.le] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  rw [show (1 : ℝ) + 0 = 1 by ring, one_pow, div_one, le_div_iff₀ (by positivity)] at h2
  nlinarith

end MixDecr

#print axioms MixDecr.Lom_loss
#print axioms MixDecr.Lom_decr
#print axioms MixDecr.Lom_b
#print axioms MixDecr.Lom_Kinf
#print axioms MixDecr.Lom_essinf
