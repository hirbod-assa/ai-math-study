/-
MixSMainD (opus/mixS, 12 Dec 2026): **the main estimate** (APPROACH/proofs/dep.tex,
Lemma depP:mix:sharp-propM), Steps 3, 7, 8, 9: the jackpot laws, the mixture over the jackpot value,
the waste bound and the conclusion

  `n μ - b_n - ε - 4K/(n μ² (1 - K/C²)) (b_n + (n-1)η + R_1) ∈ floors` (`MEH.main_floor`).

The core lemma enters through the abstract property `CoreProp A ε Rs amin dinv L0` of the absorber
measure `A ≤ G` (concentrated on `[0, L_0]`): every measurable family of laws `B_x` on `[0, L_x]`,
`L_x ≥ L_0`, with `B_x ≥ t_x A` (`0 < t_x ≤ 1`) and `Rs ≤ m t_x amin - 1 - 2 L_x dinv` has a jointly
measurable family of configurations of `m` points with intensity `m B_x` and floor `m mean(B_x) - ε`.
It is proved from the core lemma for an atomic absorber (case N1, MixSN1.lean) and for the
averaged two-atom absorbers of case N2 (MixSN2.lean).  The capping identity is not used: the jackpot
value `x > nμ` is kept and its rest law is that of `x = nμ` (this only raises the sum).
-/
import MixSMainC

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

/-- the abstract core lemma for an absorber measure `A` -/
def CoreProp (A : Measure ℝ) (ε Rs amin dinv L0 : ℝ) : Prop :=
  ∀ (B : ℝ → Measure ℝ) (L t : ℝ → ℝ) (m : ℕ),
    (∀ x, BLaw (B x) (L x)) → (∀ x, L0 ≤ L x) → Measurable L → Measurable t →
    (∀ s, Measurable fun x => B x (Iic s)) → Measurable (fun x => ∫ y, y ∂(B x)) →
    (∀ x, 0 < t x) → (∀ x, t x ≤ 1) → (∀ x, ENNReal.ofReal (t x) • A ≤ B x) →
    (∀ x, Rs ≤ m * t x * amin - 1 - 2 * L x * dinv) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ρ : Measure Ω'), IsProbabilityMeasure ρ ∧
      ∃ Z : ℝ × Ω' → Fin m → ℝ, Measurable Z ∧
        ∀ x, IsConf ρ m (fun ω => Z (x, ω)) (B x) (m * ∫ y, y ∂(B x) - ε)

/-- continuum mixture with an almost-sure floor -/
theorem conf_param' {Θ Ω' : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω'] (ν : Measure Θ)
    [SFinite ν] {ρ : Measure Ω'} [IsProbabilityMeasure ρ] {m : ℕ} {Z : Θ × Ω' → Fin m → ℝ}
    (hZ : Measurable Z) {I : Θ → (ℝ → ℝ≥0∞) → ℝ≥0∞} {s : Θ → ℝ} {s0 : ℝ}
    (h : ∀ θ, IsConfI ρ m (fun ω => Z (θ, ω)) (I θ) (s θ)) (hs : ∀ᵐ θ ∂ν, s0 ≤ s θ) :
    IsConfI (ν.prod ρ) m Z (fun f => ∫⁻ θ, I θ f ∂ν) s0 := by
  refine ⟨hZ, fun f hf => ?_, ?_⟩
  · have hF : Measurable fun q : Θ × Ω' => ∑ i, f (Z q i) :=
      Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp hZ)
    rw [lintegral_prod _ hF.aemeasurable]
    exact lintegral_congr fun θ => (h θ).2.1 f hf
  · have hS : MeasurableSet {q : Θ × Ω' | s0 ≤ ∑ i, Z q i} :=
      measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).comp hZ)
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 ?_
    filter_upwards [hs] with θ hθ
    exact (h θ).2.2.mono fun ω hω => hθ.trans hω

theorem measurable_cons {X : Type*} [MeasurableSpace X] {m : ℕ} {f : X → ℝ} {g : X → Fin m → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => (Fin.cons (f x) (g x) : Fin (m + 1) → ℝ) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact hf
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp hg

theorem floors_mono {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {G : Measure ℝ} {n : ℕ}
    {s s' : ℝ} (hs : s ∈ floors Pr G n) (h : s' ≤ s) : s' ∈ floors Pr G n := by
  obtain ⟨X, hX, hsum⟩ := hs
  exact ⟨X, hX, hsum.mono fun ω hω => h.trans hω⟩

namespace MEP
variable (P : MEP)
open Classical in
/-- the law of the jackpot value: `G` given `Y > L_1` -/
noncomputable def jν : Measure ℝ :=
  if P.G (Ioi P.L1) = 0 then Measure.dirac (P.L1 + 1) else (P.G (Ioi P.L1))⁻¹ • P.G.restrict (Ioi P.L1)
end MEP

namespace MEH
variable {P : MEP} (H : MEH P)
include H

theorem jν_prob : IsProbabilityMeasure P.jν := by
  have := H.hG.prob
  unfold MEP.jν
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem jν_ae : ∀ᵐ x ∂P.jν, P.L1 < x := by
  unfold MEP.jν
  split_ifs with h
  · show ∀ᵐ x ∂Measure.dirac (P.L1 + 1), x ∈ Ioi P.L1
    exact (ae_dirac_iff measurableSet_Ioi).2 (by simp)
  · exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioi) _

theorem lintegral_jν (g : ℝ → ℝ≥0∞) :
    ENNReal.ofReal P.lamJ * ∫⁻ x, g x ∂P.jν = P.n * ∫⁻ x in Ioi P.L1, g x ∂P.G := by
  have := H.hG.prob
  unfold MEP.jν MEP.lamJ MEP.gbar
  have hG1 : P.G (Ioi P.L1) = ENNReal.ofReal (P.G.real (Ioi P.L1)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  split_ifs with h
  · have h0 : P.G.restrict (Ioi P.L1) = 0 := Measure.restrict_eq_zero.2 h
    rw [h0, lintegral_zero_measure, mul_zero, measureReal_def, h]
    simp
  · rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ← hG1, mul_assoc (P.n : ℝ≥0∞),
      ENNReal.mul_inv_cancel h (measure_ne_top _ _), mul_one]

/-- the threshold condition for the rest laws -/
theorem rest_thresh (x : ℝ) : P.Rs ≤ P.m * P.w x * P.amin - 1 - 2 * P.Lx x * P.dinv := by
  have hm := H.mpos
  have ha := H.hamin
  unfold MEP.w MEP.Lx
  split_ifs with h
  · obtain ⟨e, h1, h2⟩ := H.case1 h
    have hw : P.mref / (2 * P.μ) ≤ (P.τ' x - P.η') / (P.mB - P.η') := by
      have hμ := H.μpos
      have h3 := H.mB_le
      have h4 := H.η'_nonneg
      have h5 := H.η'_le
      have h6 := H.hηm
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    have := H.n3
    have : P.m * (P.mref / (2 * P.μ)) * P.amin ≤ P.m * ((P.τ' x - P.η') / (P.mB - P.η')) * P.amin := by
      gcongr
    linarith
  · obtain ⟨h1, h2⟩ := H.case2 h
    have hr := H.hmref
    have h4 := H.η'_nonneg
    have h5 := H.η'_lt
    have hw : P.R1 / P.m / P.mref ≤ (P.τ' x - P.η') / (P.mref - P.η') := by
      have e : P.R1 / P.m ≤ P.τ' x - P.η' := by unfold MEP.τ0 at h1; linarith
      calc P.R1 / P.m / P.mref ≤ P.R1 / P.m / (P.mref - P.η') :=
            div_le_div_of_nonneg_left (div_pos H.hR1 hm).le (by linarith) (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right e (by linarith)
    have h6 : P.m * (P.R1 / P.m / P.mref) * P.amin = P.R1 * P.amin / P.mref := by
      field_simp
    have h7 : P.m * (P.R1 / P.m / P.mref) * P.amin ≤
        P.m * ((P.τ' x - P.η') / (P.mref - P.η')) * P.amin := by gcongr
    have := H.hR1a
    linarith

/-- `∫_{x > L_1} waste ≤ 4K/(n²μ²) (b_n + (n-1)η + R_1)` -/
theorem waste_int_le :
    ∫ x in Ioi P.L1, P.waste x ∂P.G ≤
      4 * P.K / (P.n ^ 2 * P.μ ^ 2) * (b P.G P.n + P.m * P.η + P.R1) := by
  have := H.hG.prob
  set c := b P.G P.n + P.m * P.η + P.R1 with hc
  have hc0 : 0 ≤ c := by
    have := b_nonneg (G := P.G) P.n; have := mul_nonneg H.mpos.le H.hη0.le; have := H.hR1; linarith
  have hnμ : 0 < P.n * P.μ / 2 := by have := H.npos; have := H.μpos; positivity
  have hpt : ∀ x, P.waste x ≤ (Ioi (P.n * P.μ / 2)).indicator (fun _ => c) x := by
    intro x
    by_cases hx : x ∈ Ioi (P.n * P.μ / 2)
    · rw [indicator_of_mem hx]; exact H.waste_le x
    · rw [indicator_of_notMem hx, H.waste_zero (not_lt.1 hx)]
  have hwm : Measurable P.waste := by
    unfold MEP.waste; exact measurable_const.mul (H.m_τp.sub H.m_τ)
  have hint : Integrable ((Ioi (P.n * P.μ / 2)).indicator (fun _ => c)) P.G :=
    (integrable_const c).indicator measurableSet_Ioi
  have hwi : IntegrableOn P.waste (Ioi P.L1) P.G := by
    refine Integrable.of_bound hwm.aestronglyMeasurable c (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (H.waste_nonneg x)]
    exact H.waste_le x
  calc ∫ x in Ioi P.L1, P.waste x ∂P.G
      ≤ ∫ x in Ioi P.L1, (Ioi (P.n * P.μ / 2)).indicator (fun _ => c) x ∂P.G :=
        setIntegral_mono_on hwi hint.integrableOn measurableSet_Ioi fun x _ => hpt x
    _ ≤ ∫ x, (Ioi (P.n * P.μ / 2)).indicator (fun _ => c) x ∂P.G := by
        apply setIntegral_le_integral hint
        exact ae_of_all _ fun x => by
          simp only [Pi.zero_apply]; exact indicator_nonneg (fun _ _ => hc0) x
    _ = c * surv P.G (P.n * P.μ / 2) := by
        rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]; rfl
    _ ≤ c * (P.K / (P.n * P.μ / 2) ^ 2) := mul_le_mul_of_nonneg_left (surv_le H.hK hnμ) hc0
    _ = 4 * P.K / (P.n ^ 2 * P.μ ^ 2) * c := by field_simp; ring

/-- the mean of the core: `mean(Core) = μ_n - (∫_{x>L_1} waste)/(1 - λ_J)` -/
theorem Core_mean_eq :
    (1 - P.lamJ) * ∫ y, y ∂P.Core = (1 - P.lamJ) * P.μn - ∫ x in Ioi P.L1, P.waste x ∂P.G := by
  have := H.hG.prob
  have h1 := H.Core_mean
  rw [H.Mcons_mean] at h1
  -- m ∫ τ' = ∫ (n μn - min(x, nμ) + waste)
  have hτb : ∀ x, P.L1 < x → P.m * P.τ' x = P.n * P.μn - min x (P.n * P.μ) + P.waste x := by
    intro x hx; rw [H.m_τ' x, max_eq_left hx.le]
  have hwm : Measurable P.waste := by
    unfold MEP.waste; exact measurable_const.mul (H.m_τp.sub H.m_τ)
  have hwi : IntegrableOn P.waste (Ioi P.L1) P.G := by
    refine Integrable.of_bound hwm.aestronglyMeasurable (b P.G P.n + P.m * P.η + P.R1)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (H.waste_nonneg x)]
    exact H.waste_le x
  have hmin : Integrable (fun x => min x (P.n * P.μ)) P.G := H.hG.integrable.inf (integrable_const _)
  have e1 : P.m * ∫ x in Ioi P.L1, P.τ' x ∂P.G =
      ∫ x in Ioi P.L1, (P.n * P.μn - min x (P.n * P.μ) + P.waste x) ∂P.G := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => hτb x hx
  have e2 : ∫ x in Ioi P.L1, (P.n * P.μn - min x (P.n * P.μ) + P.waste x) ∂P.G =
      P.n * P.μn * P.gbar - (∫ x in Ioi P.L1, min x (P.n * P.μ) ∂P.G) +
        ∫ x in Ioi P.L1, P.waste x ∂P.G := by
    have i1 : IntegrableOn (fun _ : ℝ => (P.n : ℝ) * P.μn) (Ioi P.L1) P.G := integrableOn_const (measure_ne_top _ _)
    have i2 : IntegrableOn (fun x : ℝ => min x (P.n * P.μ)) (Ioi P.L1) P.G := hmin.integrableOn
    rw [integral_add (f := fun x => (P.n : ℝ) * P.μn - min x (P.n * P.μ)) (g := P.waste)
      (i1.sub i2) hwi, integral_sub i1 i2, setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  -- ∫_{≤L1} y + ∫_{>L1} min(y,nμ) = μ_n
  have e3 : (∫ y in Iic P.L1, y ∂P.G) + ∫ x in Ioi P.L1, min x (P.n * P.μ) ∂P.G = P.μn := by
    have : ∫ y in Iic P.L1, y ∂P.G = ∫ y in Iic P.L1, min y (P.n * P.μ) ∂P.G := by
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      have : y ≤ P.n * P.μ := (mem_Iic.1 hy).trans (H.n1b.trans (by
        have := H.μpos; have := H.npos; nlinarith))
      rw [min_eq_left this]
    rw [this, ← compl_Iic, integral_add_compl measurableSet_Iic hmin]
    rfl
  have e4 : P.lamJ = P.n * P.gbar := rfl
  rw [e1, e2] at h1
  linear_combination h1 + e3 + P.μn * e4

/-- **Main estimate (Lemma depP:mix:sharp-propM)**, for the data `P` satisfying `MEH P`. -/
theorem main_floor {A : Measure ℝ} (hAG : A ≤ P.G) (hAL : A (Ioi P.L0) = 0) {ε : ℝ}
    (hcore : CoreProp A ε P.Rs P.amin P.dinv P.L0) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] (ha : EqAtomless.Atomless Pr) :
    P.n * P.μ - b P.G P.n - ε - 4 * P.K / (P.n * P.μ ^ 2 * (1 - P.K / P.C ^ 2)) *
      (b P.G P.n + ((P.n : ℝ) - 1) * P.η + P.R1) ∈ floors Pr P.G P.n := by
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, P.n = m' + 1 := ⟨P.n - 1, by have := H.hn; omega⟩
  have hmm : (m' : ℝ) = P.m := by unfold MEP.m; rw [hm']; push_cast; ring
  -- the rest configurations
  obtain ⟨ΩR, iR, ρR, hρR, ZR, hZR, hconfR⟩ := hcore P.Rest P.Lx P.w m' H.Rest_blaw H.Lx_ge H.m_Lx
    H.m_w H.m_Rest_Iic H.m_Rest_mean H.w_pos H.w_le (H.Rest_ge hAG hAL)
    (fun x => by rw [hmm]; exact H.rest_thresh x)
  -- the core configuration
  obtain ⟨ΩC, iC, ρC, hρC, ZC, hZC, hconfC⟩ := hcore (fun _ => P.Core) (fun _ => P.L1)
    (fun _ => 1 / 2) (m' + 1) (fun _ => H.Core_blaw) (fun _ => H.n1a) measurable_const measurable_const
    (fun _ => measurable_const) measurable_const (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => H.Core_ge hAG hAL) (fun _ => by have := H.n4; rw [hm'] at this; exact this)
  have hjν := H.jν_prob
  -- the jackpot configurations
  set ZJ : ℝ × ΩR → Fin (m' + 1) → ℝ := fun p => Fin.cons p.1 (ZR p) with hZJ
  have hZJm : Measurable ZJ := measurable_cons measurable_fst hZR
  have hJ := conf_param' (ν := P.jν) (ρ := ρR) (Z := ZJ) hZJm
    (I := fun x f => f x + (m' : ℝ≥0∞) * ∫⁻ y, f y ∂(P.Rest x))
    (s := fun x => x + ((m' : ℝ) * ∫ y, y ∂(P.Rest x) - ε)) (s0 := P.n * P.μn - ε)
    (fun x => conf_cons (hconfR x) x) (by
      filter_upwards [H.jν_ae] with x hx
      rw [H.Rest_mean, hmm, H.m_τ' x, max_eq_left hx.le]
      have := H.waste_nonneg x
      have : min x (P.n * P.μ) ≤ x := min_le_left _ _
      linarith)
  -- the core floor
  set sC : ℝ := ((m' + 1 : ℕ) : ℝ) * ∫ y, y ∂P.Core - ε with hsC
  have hnn : ((m' + 1 : ℕ) : ℝ) = P.n := by rw [hm']
  have hCm := H.Core_mean_eq
  have hlc := H.lamc_pos
  have hwi0 : 0 ≤ ∫ x in Ioi P.L1, P.waste x ∂P.G :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => H.waste_nonneg x
  have hCmean : ∫ y, y ∂P.Core = P.μn - (∫ x in Ioi P.L1, P.waste x ∂P.G) / (1 - P.lamJ) := by
    field_simp; linarith
  have hsC_le : sC ≤ P.n * P.μn - ε := by
    rw [hsC, hCmean, hnn]
    have : 0 ≤ (∫ x in Ioi P.L1, P.waste x ∂P.G) / (1 - P.lamJ) := div_nonneg hwi0 hlc.le
    have := H.npos
    nlinarith
  have hC0 : IsConfI ρC (m' + 1) (fun ω => ZC (0, ω))
      (fun f => ((m' + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y, f y ∂P.Core) sC := hconfC 0
  have hlamJ0 : 0 ≤ P.lamJ := mul_nonneg (Nat.cast_nonneg _) H.gbar_nonneg
  have hlamJ1 : P.lamJ ≤ 1 := by linarith [H.lamJ_le, H.KC_le]
  have hmix := conf_mix2 (hJ.mono_floor (s' := sC) hsC_le) hC0 hlamJ0 hlamJ1
  -- the intensity is n G
  have hconf : IsConf (Lu.prod ((P.jν.prod ρR).prod ρC)) (m' + 1)
      (fun q => if q.1 < P.lamJ then ZJ q.2.1 else ZC (0, q.2.2)) P.G sC := by
    refine hmix.congr fun f hf => ?_
    rw [H.lintegral_jν, ← hm']
    -- ∫_{>L1} (f x + m ∫ f dRest_x) = ∫_{>L1} f + ∫ f dMcons
    have hR : ∀ x, ∫⁻ y, f y ∂(P.Rest x) = ENNReal.ofReal (P.cS x) * ∫⁻ y, f y ∂(nrm P.G P.η) +
        ENNReal.ofReal (P.cB x) * ∫⁻ y, f y ∂(nrm P.G P.L1) +
        ENNReal.ofReal (P.cR x) * ∫⁻ y, f y ∂(nrm P.G P.L0) := fun x => H.lintegral_Rest x f
    have hRm : Measurable fun x => (m' : ℝ≥0∞) * ∫⁻ y, f y ∂(P.Rest x) := by
      simp_rw [hR]
      exact measurable_const.mul ((((ENNReal.measurable_ofReal.comp H.m_cS).mul_const _).add
        ((ENNReal.measurable_ofReal.comp H.m_cB).mul_const _)).add
        ((ENNReal.measurable_ofReal.comp H.m_cR).mul_const _))
    rw [lintegral_add_left hf, lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    have hM := H.lintegral_Mcons f
    rw [← hmm, ENNReal.ofReal_natCast] at hM
    rw [← hM]
    have hCo := H.lintegral_Core f
    have e1 : ENNReal.ofReal (1 - P.lamJ) * ((P.n : ℝ≥0∞) * ∫⁻ y, f y ∂P.Core) =
        P.n * (ENNReal.ofReal (1 - P.lamJ) * ∫⁻ y, f y ∂P.Core) := by ring
    rw [e1, ← mul_add, add_assoc, add_comm (∫⁻ y, f y ∂P.Mcons), hCo, add_comm, ← compl_Iic,
      lintegral_add_compl _ measurableSet_Iic]
  -- conclusion
  have hfl := mem_floors_of_conf ha (by omega) hconf
  rw [← hm'] at hfl
  refine floors_mono hfl ?_
  -- the target is at most the core floor
  have hw := H.waste_int_le
  have hnμ := H.nμn
  have hK1 := H.one_sub_lamJ
  have hKC := H.KC_le
  have hn := H.npos
  have hμ := H.μpos
  rw [hsC, hCmean, hnn]
  set W := ∫ x in Ioi P.L1, P.waste x ∂P.G
  set c := b P.G P.n + ((P.n : ℝ) - 1) * P.η + P.R1
  have hcm : c = b P.G P.n + P.m * P.η + P.R1 := rfl
  have hc0 : 0 ≤ c := by
    have h1 := b_nonneg (G := P.G) P.n; have h2 := mul_nonneg H.mpos.le H.hη0.le; have h3 := H.hR1
    rw [hcm]; linarith
  rw [← hcm] at hw
  have hK0 := H.hK0
  have hl0 : 0 < 1 - P.K / P.C ^ 2 := by linarith
  -- n W/(1-λ) ≤ 4K/(nμ²(1 - K/C²)) c
  have key : P.n * (W / (1 - P.lamJ)) ≤ 4 * P.K / (P.n * P.μ ^ 2 * (1 - P.K / P.C ^ 2)) * c := by
    have s1 : P.n * (W / (1 - P.lamJ)) ≤ P.n * (W / (1 - P.K / P.C ^ 2)) := by
      gcongr
    have s2 : P.n * (W / (1 - P.K / P.C ^ 2)) ≤
        P.n * (4 * P.K / (P.n ^ 2 * P.μ ^ 2) * c / (1 - P.K / P.C ^ 2)) := by gcongr
    have s3 : P.n * (4 * P.K / (P.n ^ 2 * P.μ ^ 2) * c / (1 - P.K / P.C ^ 2)) =
        4 * P.K / (P.n * P.μ ^ 2 * (1 - P.K / P.C ^ 2)) * c := by
      field_simp
    linarith
  have e : (P.n : ℝ) * (P.μn - W / (1 - P.lamJ)) - ε = P.n * P.μn - ε - P.n * (W / (1 - P.lamJ)) := by
    ring
  rw [e, hnμ]
  linarith

end MEH

end MixSO

#print axioms MixSO.MEH.main_floor
