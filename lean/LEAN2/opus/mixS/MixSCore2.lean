/-
MixSCore2 (opus/mixS, 12 Dec 2026): proof of the core lemma (APPROACH/proofs/dep.tex,
Lemma depP:mix:sharp-lem-T3) for the explicit configuration `coreCfg` of MixSCore.lean:
intensity `m B_θ` (`core_intensity`) and floor `m mean(B_θ) - ε` (`core_floor`); `core_lemma`
bundles them with the joint measurability.
-/
import MixSCore

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

theorem BLaw.mean_nonneg {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) : 0 ≤ ∫ x, x ∂D := by
  have := hD.prob
  have h1 : ∀ᵐ x ∂D, x ∉ Iio 0 := measure_eq_zero_iff_ae_notMem.1 hD.nonneg
  exact integral_nonneg_of_ae (h1.mono fun x hx => by simpa using hx)

theorem BLaw.mean_le {D : Measure ℝ} {L : ℝ} (hD : BLaw D L) : ∫ x, x ∂D ≤ L := by
  have := hD.prob
  have h2 : ∀ᵐ x ∂D, x ∉ Ioi L := measure_eq_zero_iff_ae_notMem.1 hD.le
  have : ∫ x, x ∂D ≤ ∫ _x, L ∂D :=
    integral_mono_ae hD.integrable (integrable_const L) (h2.mono fun x hx => by simpa using hx)
  simpa using this

section main
variable {Θ : Type*} [MeasurableSpace Θ] {J : ℕ} {hJ : 2 ≤ J} {ε R dinv : ℝ} {m : ℕ}
  {B : Θ → Measure ℝ} {L : Θ → ℝ} {α a : Θ → Fin J → ℝ}

/-- facts at a point of the box `(v, U) ∈ (0,1)²` -/
theorem CoreHyp.box (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) {v U : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) (hU : U ∈ Ioo (0 : ℝ) 1) :
    cN m a θ v ≤ m ∧
    |cS m B α a θ v U - cN m a θ v * ∫ x, x ∂(cD B α a θ)| ≤ L θ ∧
    (∑ j, cy hJ m B α a θ v U j = ((m - cN m a θ v : ℕ) : ℝ)) ∧
    Valid ε (α θ) (cy hJ m B α a θ v U) (lam ε (α θ) (cy hJ m B α a θ v U) : Kt J m → ℝ) := by
  have has0 := H.asum_pos θ
  have has1 := H.a1 θ
  have hD := H.Dblaw θ
  have hL := hD.L_nonneg
  have hN : cN m a θ v ≤ m := NDf_le has0.le has1 hv
  have hdev : |(cN m a θ v : ℝ) - m * (1 - asum (a θ))| ≤ 1 := NDf_dev has1 hv
  have he : |cS m B α a θ v U - cN m a θ v * ∫ x, x ∂(cD B α a θ)| ≤ L θ := by
    by_cases h0 : cN m a θ v = 0
    · simp only [cS, h0, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, sub_zero,
        abs_zero]
      exact hL
    · exact sys_bound hD (Nat.one_le_iff_ne_zero.2 h0) hU
  have hmD0 := hD.mean_nonneg
  have hmDL := hD.mean_le
  have hab0 : 0 ≤ cab α a θ := div_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (H.a0 θ j).le (H.α0 θ j)) has0.le
  have habL : cab α a θ ≤ L θ := by
    unfold cab
    rw [div_le_iff₀ has0, asum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm (L θ)]; exact mul_le_mul_of_nonneg_left (H.αL θ j) (H.a0 θ j).le
  have hw : |(∫ x, x ∂(cD B α a θ)) - cab α a θ| ≤ L θ := by
    rw [abs_le]; constructor <;> linarith
  have hz : |cz m B α a θ v U| ≤ 2 * L θ := by
    unfold cz
    calc _ ≤ |((cN m a θ v : ℝ) - m * (1 - asum (a θ))) *
          ((∫ x, x ∂(cD B α a θ)) - cab α a θ)| +
          |cS m B α a θ v U - cN m a θ v * ∫ x, x ∂(cD B α a θ)| := abs_add_le _ _
      _ ≤ 1 * L θ + L θ := by
          rw [abs_mul]
          gcongr
      _ = 2 * L θ := by ring
  have hNlow : (m : ℝ) * asum (a θ) - 1 ≤ m - cN m a θ v := by
    have := NDf_upper (m := m) has1 hv
    unfold cN; nlinarith [hv.2]
  have hdabs : ∀ j, |dvec hJ (α θ) j| ≤ dinv := fun j =>
    (abs_dvec hJ (H.spread θ) j).trans (H.dinv_ge θ)
  have hy : ∀ j, R ≤ cy hJ m B α a θ v U j := fun j =>
    (H.big θ j).trans (y_lower (H.a0 θ) hNlow hz hdabs (H.dinv_nonneg θ) j)
  have hsum : ∑ j, cy hJ m B α a θ v U j = ((m - cN m a θ v : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN]
    exact sum_yv _ has0.ne' (sum_dvec hJ (α θ))
  refine ⟨hN, he, hsum, ?_⟩
  exact lam_valid (Nat.sub_le m _) hsum (H.absorb θ _ _ hsum hy)

/-- the configuration at a good point -/
theorem CoreHyp.good (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) {v U v3 : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) (hU : U ∈ Ioo (0 : ℝ) 1) {κ : Kt J m}
    (hκ0 : (lam ε (α θ) (cy hJ m B α a θ v U) : Kt J m → ℝ) κ ≠ 0)
    (hκ : kvec (m := m) (lam ε (α θ) (cy hJ m B α a θ v U)) v3 = vec κ) :
    (m * ∫ x, x ∂(B θ) - ε ≤ ∑ i, coreCfg hJ ε m B α a (θ, ((v, U), v3)) i) ∧
    ∀ f : ℝ → ℝ≥0∞, ∑ i, f (coreCfg hJ ε m B α a (θ, ((v, U), v3)) i) =
      ∑ k ∈ Finset.range (cN m a θ v), f (qf (cD B α a θ) ((U + k) / (cN m a θ v))) +
      ∑ j, ENNReal.ofReal (kvec (m := m) (lam ε (α θ) (cy hJ m B α a θ v U)) v3 j) * f (α θ j) := by
  obtain ⟨hN, -, hsum, hval⟩ := H.box θ hv hU
  have hadm := hval.2.2.2 κ hκ0
  have hκsum : ∑ j, (κ j : ℕ) = m - cN m a θ v := by
    have h1 : ∑ j, vec κ j = ∑ j, cy hJ m B α a θ v U j := hadm.1
    rw [hsum] at h1
    have h2 : ∑ j, vec κ j = ((∑ j, (κ j : ℕ) : ℕ) : ℝ) := by simp [vec]
    rw [h2] at h1
    exact_mod_cast h1
  have hcfg : coreCfg hJ ε m B α a (θ, ((v, U), v3)) =
      coreZ m (cD B α a θ) (α θ) (cN m a θ v) U (vec κ) := by
    simp only [coreCfg]; rw [hκ]
  rw [hcfg]
  constructor
  · have hs := sum_coreZ id (cD B α a θ) (α θ) U κ hN hκsum
    simp only [id] at hs
    rw [hs]
    have hφ := hadm.2
    have hfl := floor_identity (m := m) (N := cN m a θ v) (α := α θ) (a := a θ)
      (d := dvec hJ (α θ)) (S := cS m B α a θ v U) (mD := ∫ x, x ∂(cD B α a θ))
      (H.asum_pos θ).ne' (H.meanB θ) (phi_dvec hJ (H.spread θ).ne')
    have e1 : ∑ j, (κ j : ℕ) • (α θ j) = ∑ j, α θ j * vec κ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [vec, nsmul_eq_mul, mul_comm]
    rw [e1]
    have e2 : ∑ k ∈ Finset.range (cN m a θ v), (qf (cD B α a θ) ((U + k) / (cN m a θ v))) =
        cS m B α a θ v U := rfl
    rw [e2]
    have e3 : cy hJ m B α a θ v U = yv m (cN m a θ v) (a θ)
        (((cN m a θ v : ℝ) - m * (1 - asum (a θ))) *
          ((∫ x, x ∂(cD B α a θ)) - (∑ j, a θ j * α θ j) / asum (a θ)) +
          (cS m B α a θ v U - cN m a θ v * ∫ x, x ∂(cD B α a θ))) (dvec hJ (α θ)) := rfl
    rw [e3] at hφ
    linarith
  · intro f
    rw [sum_coreZ f (cD B α a θ) (α θ) U κ hN hκsum, hκ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [vec, nsmul_eq_mul, ENNReal.ofReal_natCast]

theorem measurable_comp_nat' {X γ : Type*} [MeasurableSpace X] [MeasurableSpace γ] {N : X → ℕ}
    (hN : Measurable N) {G : X → ℕ → γ} (hG : ∀ n, Measurable fun x => G x n) :
    Measurable fun x => G x (N x) := by
  have h : Measurable fun q : X × ℕ => G q.1 q.2 := measurable_from_prod_countable_left hG
  exact Measurable.comp (g := fun q : X × ℕ => G q.1 q.2) (f := fun x => (x, N x)) h
    (measurable_id.prodMk hN)

theorem CoreHyp.m_slice (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) :
    Measurable fun ω : (ℝ × ℝ) × ℝ => coreCfg hJ ε m B α a (θ, ω) :=
  Measurable.comp (g := coreCfg hJ ε m B α a) (f := fun ω : (ℝ × ℝ) × ℝ => (θ, ω))
    H.m_coreCfg (measurable_const.prodMk measurable_id)

/-- **floor** of the core configuration -/
theorem CoreHyp.floor (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) :
    ∀ᵐ ω ∂ρ3, m * ∫ x, x ∂(B θ) - ε ≤ ∑ i, coreCfg hJ ε m B α a (θ, ω) i := by
  have hS : MeasurableSet {ω : (ℝ × ℝ) × ℝ |
      m * ∫ x, x ∂(B θ) - ε ≤ ∑ i, coreCfg hJ ε m B α a (θ, ω) i} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp (H.m_slice θ))
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 ?_
  filter_upwards [ae_pair'] with ⟨v, U⟩ hq
  obtain ⟨-, -, -, hval⟩ := H.box θ hq.1 hq.2
  filter_upwards [ae_kvec hval.1 hval.2.1] with v3 hv3
  obtain ⟨κ, hκ0, hκ⟩ := hv3
  exact (H.good θ hq.1 hq.2 hκ0 hκ).1

theorem CoreHyp.m_N1 (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) :
    Measurable fun v : ℝ => cN m a θ v :=
  H.m_cN2 (f := fun _ : ℝ => θ) (g := fun v => v) measurable_const measurable_id

/-- `E y_j = m a_j` -/
theorem CoreHyp.lint_y (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) (j : Fin J) :
    ∫⁻ q, ENNReal.ofReal (cy hJ m B α a θ q.1 q.2 j) ∂(Lu.prod Lu) = ENNReal.ofReal (m * a θ j) := by
  have hD := H.Dblaw θ
  have := hD.prob
  have has0 := H.asum_pos θ
  set mD := ∫ x, x ∂(cD B α a θ) with hmD
  set c := a θ j / asum (a θ) with hc
  set w := mD - cab α a θ with hw
  set dj := dvec hJ (α θ) j with hdj
  set e : ℝ × ℝ → ℝ := fun q => cS m B α a θ q.1 q.2 - cN m a θ q.1 * mD with he
  have hy_eq : ∀ q : ℝ × ℝ, cy hJ m B α a θ q.1 q.2 j =
      ((m : ℝ) * c - m * (1 - asum (a θ)) * w * dj) + (w * dj - c) * (cN m a θ q.1 : ℝ) +
        dj * e q := by
    intro q; simp only [cy, yv, cz, he, hc, hw, hdj, hmD]; ring
  have hNm : Measurable fun q : ℝ × ℝ => (cN m a θ q.1 : ℝ) :=
    H.m_cNr (f := fun _ : ℝ × ℝ => θ) (g := fun q => q.1) measurable_const measurable_fst
  have hem : Measurable e :=
    (H.m_cS2 (f := fun _ : ℝ × ℝ => θ) (g := fun q => q.1) (h := fun q => q.2) measurable_const
      measurable_fst measurable_snd).sub (hNm.mul measurable_const)
  have hNint : Integrable (fun q : ℝ × ℝ => (cN m a θ q.1 : ℝ)) (Lu.prod Lu) := by
    refine Integrable.of_bound hNm.aestronglyMeasurable m ?_
    filter_upwards [ae_pair'] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (H.box θ hq.1 hq.2).1
  have heint : Integrable e (Lu.prod Lu) := by
    refine Integrable.of_bound hem.aestronglyMeasurable (L θ) ?_
    filter_upwards [ae_pair'] with q hq
    rw [Real.norm_eq_abs]
    exact (H.box θ hq.1 hq.2).2.1
  have hyint : Integrable (fun q : ℝ × ℝ => cy hJ m B α a θ q.1 q.2 j) (Lu.prod Lu) := by
    simp_rw [hy_eq]
    exact ((integrable_const _).add (hNint.const_mul _)).add (heint.const_mul _)
  have hENr : ∫ q, (cN m a θ q.1 : ℝ) ∂(Lu.prod Lu) = m * (1 - asum (a θ)) := by
    rw [integral_fun_fst (f := fun v => (cN m a θ v : ℝ)), probReal_univ, one_smul]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => Nat.cast_nonneg _)
      (measurable_from_nat.comp (H.m_N1 θ)).aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_natCast]
    rw [show (∫⁻ v, ((cN m a θ v : ℕ) : ℝ≥0∞) ∂Lu) =
      ∫⁻ v in Ioo (0 : ℝ) 1, ((⌊(m : ℝ) * (1 - asum (a θ)) + v⌋₊ : ℕ) : ℝ≥0∞) from rfl,
      floor_avg (mul_nonneg (Nat.cast_nonneg _) (one_sub_pos (H.a1 θ)).le),
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (one_sub_pos (H.a1 θ)).le)]
  have hE0 : ∫ q, e q ∂(Lu.prod Lu) = 0 := by
    rw [integral_prod _ heint]
    have : ∀ v : ℝ, ∫ U, e (v, U) ∂Lu = 0 := by
      intro v
      have hs := sys_integral hD (cN m a θ v)
      have he' : (fun U => e (v, U)) = fun U => (∑ k ∈ Finset.range (cN m a θ v),
          qf (cD B α a θ) ((U + k) / (cN m a θ v))) - cN m a θ v * mD := rfl
      rw [show (∫ U, e (v, U) ∂Lu) = ∫ U, (fun U => e (v, U)) U ∂Lu from rfl, he',
        integral_sub hs.1 (integrable_const _), integral_const, probReal_univ, one_smul, hs.2,
        sub_self]
    simp_rw [this, integral_zero]
  have hint : ∫ q, cy hJ m B α a θ q.1 q.2 j ∂(Lu.prod Lu) = m * a θ j := by
    simp_rw [hy_eq]
    set K0 : ℝ := (m : ℝ) * c - m * (1 - asum (a θ)) * w * dj
    set K1 : ℝ := w * dj - c
    have i1 := integral_add (μ := Lu.prod Lu) (f := fun q : ℝ × ℝ => K0 + K1 * (cN m a θ q.1 : ℝ))
      (g := fun q => dj * e q) ((integrable_const _).add (hNint.const_mul _)) (heint.const_mul _)
    have i2 := integral_add (μ := Lu.prod Lu) (f := fun _ : ℝ × ℝ => K0)
      (g := fun q => K1 * (cN m a θ q.1 : ℝ)) (integrable_const _) (hNint.const_mul _)
    rw [i1, i2, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      hENr, hE0]
    simp only [K0, K1, hc]
    field_simp
    ring
  have hnn : 0 ≤ᵐ[Lu.prod Lu] fun q => cy hJ m B α a θ q.1 q.2 j := by
    filter_upwards [ae_pair'] with q hq
    have hval := (H.box θ hq.1 hq.2).2.2.2
    rw [← hval.2.2.1 j]
    exact Finset.sum_nonneg fun κ _ => mul_nonneg (hval.1 κ) (vec_nonneg κ j)
  rw [← ofReal_integral_eq_lintegral_ofReal hyint hnn, hint]

/-- **intensity** of the core configuration -/
theorem CoreHyp.intensity (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, ∑ i, f (coreCfg hJ ε m B α a (θ, ω) i) ∂ρ3 = m * ∫⁻ x, f x ∂(B θ) := by
  have hD := H.Dblaw θ
  have := hD.prob
  set D := cD B α a θ with hDdef
  set C : ℝ × ℝ → ℝ≥0∞ := fun q => ∑ k ∈ Finset.range (cN m a θ q.1),
    f (qf D ((q.2 + k) / (cN m a θ q.1))) with hC
  have hF : Measurable fun ω : (ℝ × ℝ) × ℝ => ∑ i, f (coreCfg hJ ε m B α a (θ, ω) i) :=
    Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp (H.m_slice θ))
  have hCm : Measurable C := by
    refine measurable_comp_nat' (G := fun q n => ∑ k ∈ Finset.range n, f (qf D ((q.2 + k) / n)))
      ((H.m_N1 θ).comp measurable_fst) fun n => ?_
    exact Finset.measurable_sum _ fun k _ => hf.comp
      (H.m_qf2 (f := fun _ : ℝ × ℝ => θ) measurable_const
        ((measurable_snd.add measurable_const).div measurable_const))
  have hym : ∀ j, Measurable fun q : ℝ × ℝ => ENNReal.ofReal (cy hJ m B α a θ q.1 q.2 j) :=
    fun j => ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp
      (H.m_cy2 (f := fun _ : ℝ × ℝ => θ) (g := fun q => q.1) (h := fun q => q.2) measurable_const
        measurable_fst measurable_snd))
  have inner : ∀ᵐ q ∂(Lu.prod Lu), ∫⁻ v3, ∑ i, f (coreCfg hJ ε m B α a (θ, (q, v3)) i) ∂Lu =
      C q + ∑ j, ENNReal.ofReal (cy hJ m B α a θ q.1 q.2 j) * f (α θ j) := by
    filter_upwards [ae_pair'] with ⟨v, U⟩ hq
    obtain ⟨-, -, -, hval⟩ := H.box θ hq.1 hq.2
    set l : Kt J m → ℝ := lam ε (α θ) (cy hJ m B α a θ v U) with hl
    have hae : ∀ᵐ v3 ∂Lu, ∑ i, f (coreCfg hJ ε m B α a (θ, ((v, U), v3)) i) =
        C (v, U) + ∑ j, ENNReal.ofReal (kvec l v3 j) * f (α θ j) := by
      filter_upwards [ae_kvec hval.1 hval.2.1] with v3 hv3
      obtain ⟨κ, hκ0, hκ⟩ := hv3
      exact (H.good θ hq.1 hq.2 hκ0 hκ).2 f
    have hkm : ∀ j, Measurable fun v3 : ℝ => ENNReal.ofReal (kvec l v3 j) :=
      fun j => ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp
        (Measurable.comp (g := fun q : (Kt J m → ℝ) × ℝ => kvec q.1 q.2)
          (f := fun v3 : ℝ => (l, v3)) measurable_kvec (measurable_const.prodMk measurable_id)))
    rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, lintegral_const, measure_univ,
      mul_one, lintegral_finsetSum _ (fun j _ => (hkm j).mul_const _)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_mul_const _ (hkm j)]
    congr 1
    have hk := lintegral_kvec hval.1 hval.2.1 (fun x => ENNReal.ofReal (x j))
    rw [hk]
    simp_rw [← ENNReal.ofReal_mul (hval.1 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun κ _ => mul_nonneg (hval.1 κ) (vec_nonneg κ j)),
      hval.2.2.1 j]
  rw [lintegral_prod _ hF.aemeasurable, lintegral_congr_ae inner, lintegral_add_left hCm,
    lintegral_finsetSum _ (fun j _ => (hym j).mul_const _)]
  simp_rw [lintegral_mul_const _ (hym _), H.lint_y θ]
  have hCint : ∫⁻ q, C q ∂(Lu.prod Lu) = ENNReal.ofReal (m * (1 - asum (a θ))) * ∫⁻ x, f x ∂D := by
    rw [lintegral_prod _ hCm.aemeasurable]
    have h1 : ∀ v : ℝ, ∫⁻ U, C (v, U) ∂Lu = (cN m a θ v : ℝ≥0∞) * ∫⁻ x, f x ∂D :=
      fun v => sys_intensity_qf (cN m a θ v) hf
    simp_rw [h1]
    have hNe : Measurable fun v : ℝ => (cN m a θ v : ℝ≥0∞) := measurable_from_nat.comp (H.m_N1 θ)
    rw [lintegral_mul_const _ hNe]
    congr 1
    exact floor_avg (mul_nonneg (Nat.cast_nonneg _) (one_sub_pos (H.a1 θ)).le)
  rw [hCint, lintegral_B (H.blaw θ) (H.a0 θ) (H.a1 θ) (H.dom θ) f, mul_add, Finset.mul_sum]
  have hm : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (m * x) = (m : ℝ≥0∞) * ENNReal.ofReal x := fun x _ => by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hm _ (one_sub_pos (H.a1 θ)).le, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm _ (H.a0 θ j).le, mul_assoc]

/-- **Lemma depP:mix:sharp-lem-T3 (core lemma), parametric form.** -/
theorem core_lemma (H : CoreHyp hJ ε R dinv m B L α a) :
    Measurable (coreCfg hJ ε m B α a) ∧ ∀ θ, IsConf ρ3 m (fun ω => coreCfg hJ ε m B α a (θ, ω))
      (B θ) (m * ∫ x, x ∂(B θ) - ε) :=
  ⟨H.m_coreCfg, fun θ => ⟨H.m_slice θ, fun f hf => H.intensity θ hf, H.floor θ⟩⟩

end main

end MixSO

#print axioms MixSO.core_lemma
