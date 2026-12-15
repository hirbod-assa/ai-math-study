/-
MixSMainC (opus/mixS, 12 Dec 2026): the rest laws as measures, the consumed mass and the core law of
the main estimate (APPROACH/proofs/dep.tex, Lemma depP:mix:sharp-propM, Steps 2, 4, 5, 6).

* `Rest x` is a probability law on `[0, Lx x]` with mean `τ'(x)` (`MEH.Rest_blaw`, `MEH.Rest_mean`),
  dominated by `c_dom G|_{[0,L_1]}`, `c_dom = max(1/p_η, 2)` (`MEH.Rest_le`), and it contains
  `w(x)·A` (`MEH.Rest_ge`) for every measure `A ≤ G` concentrated on `[0,L_0]`;
  `x ↦ Rest x` is measurable (`MEH.m_Rest_Iic`, `MEH.m_Rest_mean`).
* `Mcons = (n-1) ∫_{x > L_1} Rest_x G(dx)` (document: `M_cons`), `Mcons ≤ G|_{[0,L_1]}/2`
  (`MEH.Mcons_le`), its mass `(n-1)Ḡ(L_1)` and first moment `(n-1)∫_{x>L_1} τ'(x) G(dx)`.
* `Core = (G|_{[0,L_1]} - Mcons)/λ_core`, `λ_core = 1 - nḠ(L_1) ≥ 3/4`: a probability law on
  `[0,L_1]` with `Core ≥ A/2` and `λ_core mean(Core) = ∫_{[0,L_1]} y dG - ∫ y dMcons`.
-/
import MixSMainB

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

namespace MEP
variable (P : MEP)
/-- `Ḡ(L_1)` -/
noncomputable def gbar : ℝ := P.G.real (Ioi P.L1)
/-- `λ_J = n Ḡ(L_1)` -/
noncomputable def lamJ : ℝ := P.n * P.gbar
/-- `c_dom` -/
noncomputable def cdom : ℝ := max (1 / P.G.real (Iic P.η)) 2
noncomputable def CS : ℝ≥0∞ := ∫⁻ x in Ioi P.L1, ENNReal.ofReal (P.cS x) ∂P.G
noncomputable def CB : ℝ≥0∞ := ∫⁻ x in Ioi P.L1, ENNReal.ofReal (P.cB x) ∂P.G
noncomputable def CR : ℝ≥0∞ := ∫⁻ x in Ioi P.L1, ENNReal.ofReal (P.cR x) ∂P.G
/-- the consumed mass -/
noncomputable def Mcons : Measure ℝ :=
  ENNReal.ofReal P.m • (P.CS • nrm P.G P.η + P.CB • nrm P.G P.L1 + P.CR • nrm P.G P.L0)
/-- the core law -/
noncomputable def Core : Measure ℝ :=
  (ENNReal.ofReal (1 - P.lamJ))⁻¹ • (P.G.restrict (Iic P.L1) - P.Mcons)
end MEP

namespace MEH
variable {P : MEP} (H : MEH P)
include H

theorem lintegral_Rest (x : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂(P.Rest x) = ENNReal.ofReal (P.cS x) * ∫⁻ y, f y ∂(nrm P.G P.η) +
      ENNReal.ofReal (P.cB x) * ∫⁻ y, f y ∂(nrm P.G P.L1) +
      ENNReal.ofReal (P.cR x) * ∫⁻ y, f y ∂(nrm P.G P.L0) := by
  simp only [MEP.Rest, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]

theorem Rest_apply (x : ℝ) (s : Set ℝ) :
    P.Rest x s = ENNReal.ofReal (P.cS x) * nrm P.G P.η s + ENNReal.ofReal (P.cB x) * nrm P.G P.L1 s +
      ENNReal.ofReal (P.cR x) * nrm P.G P.L0 s := by
  simp only [MEP.Rest, Measure.add_apply, Measure.smul_apply, smul_eq_mul]

theorem nrm_Ioi_zero {t s : ℝ} (hp : 0 < P.G.real (Iic t)) (hts : t ≤ s) : nrm P.G t (Ioi s) = 0 :=
  measure_mono_null (Ioi_subset_Ioi hts) (nrm_blaw H.hG hp).le

theorem Rest_blaw (x : ℝ) : BLaw (P.Rest x) (P.Lx x) := by
  have := H.blawS.prob; have := H.blawB.prob; have := H.blawR.prob
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [H.Rest_apply, measure_univ, measure_univ, measure_univ, mul_one, mul_one, mul_one,
      ← ENNReal.ofReal_add (H.cS_nonneg x) (H.cB_nonneg x),
      ← ENNReal.ofReal_add (by linarith [H.cS_nonneg x, H.cB_nonneg x]) (H.cR_nonneg x), H.c_sum x,
      ENNReal.ofReal_one]
  · rw [H.Rest_apply, H.blawS.nonneg, H.blawB.nonneg, H.blawR.nonneg]; simp
  · have hLx0 : P.L0 ≤ P.Lx x := by unfold MEP.Lx; split_ifs; exacts [H.n1a, le_rfl]
    rw [H.Rest_apply, H.nrm_Ioi_zero H.hpη (H.L0η.trans hLx0),
      H.nrm_Ioi_zero H.hpL0 hLx0]
    have : ENNReal.ofReal (P.cB x) * nrm P.G P.L1 (Ioi (P.Lx x)) = 0 := by
      unfold MEP.Lx MEP.cB
      split_ifs with h
      · rw [H.nrm_Ioi_zero H.pL1 le_rfl, mul_zero]
      · simp
    rw [this]; simp

theorem Lx_ge (x : ℝ) : P.L0 ≤ P.Lx x := by unfold MEP.Lx; split_ifs; exacts [H.n1a, le_rfl]

theorem Rest_mean (x : ℝ) : ∫ y, y ∂(P.Rest x) = P.τ' x := by
  have hS := H.blawS; have hB := H.blawB; have hR := H.blawR
  have := hS.prob; have := hB.prob; have := hR.prob
  have iS := hS.integrable.smul_measure (ENNReal.ofReal_ne_top (r := P.cS x))
  have iB := hB.integrable.smul_measure (ENNReal.ofReal_ne_top (r := P.cB x))
  have iR := hR.integrable.smul_measure (ENNReal.ofReal_ne_top (r := P.cR x))
  rw [MEP.Rest, integral_add_measure (iS.add_measure iB) iR, integral_add_measure iS iB,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (H.cS_nonneg x), ENNReal.toReal_ofReal (H.cB_nonneg x),
    ENNReal.toReal_ofReal (H.cR_nonneg x), ← H.c_mean x]
  simp only [smul_eq_mul, MEP.η', MEP.mB, MEP.mref]

theorem m_τ : Measurable P.τ := by
  unfold MEP.τ
  exact (measurable_const.sub ((measurable_id.max measurable_const).min measurable_const)).div_const _

theorem m_τp : Measurable P.τ' := H.m_τ.max measurable_const

theorem m_case : MeasurableSet {x | P.mref < P.τ' x} := measurableSet_lt measurable_const H.m_τp

theorem m_w : Measurable P.w := by
  have h := H.m_case
  unfold MEP.w
  exact Measurable.ite h ((H.m_τp.sub measurable_const).div_const _)
    ((H.m_τp.sub measurable_const).div_const _)

theorem m_cS : Measurable P.cS := measurable_const.sub H.m_w
theorem m_cB : Measurable P.cB := Measurable.ite H.m_case H.m_w measurable_const
theorem m_cR : Measurable P.cR := Measurable.ite H.m_case measurable_const H.m_w
theorem m_Lx : Measurable P.Lx := Measurable.ite H.m_case measurable_const measurable_const

theorem m_Rest_Iic (t : ℝ) : Measurable fun x => P.Rest x (Iic t) := by
  simp_rw [H.Rest_apply]
  exact (((ENNReal.measurable_ofReal.comp H.m_cS).mul_const _).add
    ((ENNReal.measurable_ofReal.comp H.m_cB).mul_const _)).add
    ((ENNReal.measurable_ofReal.comp H.m_cR).mul_const _)

theorem m_Rest_mean : Measurable fun x => ∫ y, y ∂(P.Rest x) := by
  simp_rw [H.Rest_mean]; exact H.m_τp

theorem A_le_restrict {A : Measure ℝ} (hAG : A ≤ P.G) (hAL : A (Ioi P.L0) = 0) {t : ℝ}
    (ht : P.L0 ≤ t) : A ≤ P.G.restrict (Iic t) := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.restrict_apply hs]
  calc A s ≤ A (s ∩ Iic t) + A (s ∩ (Iic t)ᶜ) := measure_le_inter_add_sdiff _ _ _
    _ = A (s ∩ Iic t) := by
        rw [compl_Iic, measure_mono_null (inter_subset_right.trans (Ioi_subset_Ioi ht)) hAL,
          add_zero]
    _ ≤ P.G (s ∩ Iic t) := Measure.le_iff'.1 hAG _

theorem smul_mono {c : ℝ≥0∞} {μ ν : Measure ℝ} (h : μ ≤ ν) : c • μ ≤ c • ν := by
  rw [Measure.le_iff]; intro s _
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  gcongr

/-- `w(x) A ≤ Rest x` -/
theorem Rest_ge {A : Measure ℝ} (hAG : A ≤ P.G) (hAL : A (Ioi P.L0) = 0) (x : ℝ) :
    ENNReal.ofReal (P.w x) • A ≤ P.Rest x := by
  unfold MEP.Rest
  by_cases h : P.mref < P.τ' x
  · have e : P.cB x = P.w x := by unfold MEP.cB; rw [if_pos h]
    rw [e]
    have hle : ENNReal.ofReal (P.w x) • A ≤ ENNReal.ofReal (P.w x) • nrm P.G P.L1 :=
      smul_mono H ((H.A_le_restrict hAG hAL H.n1a).trans (restrict_le_nrm H.hG _))
    exact Measure.le_add_right (Measure.le_add_left hle)
  · have e : P.cR x = P.w x := by unfold MEP.cR; rw [if_neg h]
    rw [e]
    have hle : ENNReal.ofReal (P.w x) • A ≤ ENNReal.ofReal (P.w x) • nrm P.G P.L0 :=
      smul_mono H ((H.A_le_restrict hAG hAL le_rfl).trans (restrict_le_nrm H.hG _))
    exact Measure.le_add_left hle

theorem L1sq : P.L1 ^ 2 = P.C ^ 2 * P.n := by
  unfold MEP.L1; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem gbar_nonneg : 0 ≤ P.gbar := measureReal_nonneg

/-- `n Ḡ(L_1) ≤ K/C²` -/
theorem lamJ_le : P.lamJ ≤ P.K / P.C ^ 2 := by
  have h := surv_le H.hK H.L1pos
  rw [H.L1sq] at h
  unfold MEP.lamJ MEP.gbar
  rw [show P.G.real (Ioi P.L1) = surv P.G P.L1 from rfl]
  have hn := H.npos
  have hC := pow_pos H.hC 2
  calc (P.n : ℝ) * surv P.G P.L1 ≤ P.n * (P.K / (P.C ^ 2 * P.n)) :=
        mul_le_mul_of_nonneg_left h hn.le
    _ = P.K / P.C ^ 2 := by field_simp

theorem KC_le : P.K / P.C ^ 2 ≤ 1 / 4 := by
  rw [div_le_iff₀ (pow_pos H.hC 2)]; linarith [H.hC2]

theorem KC_pη : P.K / P.C ^ 2 * (1 / P.G.real (Iic P.η)) ≤ 1 / 2 := by
  have hp := H.hpη
  have hC := pow_pos H.hC 2
  have h1 := H.hC1
  rw [div_le_iff₀ hp] at h1
  rw [div_mul_div_comm, mul_one, div_le_iff₀ (mul_pos hC hp)]
  linarith

theorem m_gbar_le : P.m * P.gbar ≤ P.K / P.C ^ 2 :=
  (mul_le_mul_of_nonneg_right H.m_le_n H.gbar_nonneg).trans H.lamJ_le

theorem one_sub_lamJ : 1 - P.K / P.C ^ 2 ≤ 1 - P.lamJ := by linarith [H.lamJ_le]

theorem lamc_pos : 0 < 1 - P.lamJ := by linarith [H.one_sub_lamJ, H.KC_le]

theorem pL1_ge : 1 / 2 ≤ P.G.real (Iic P.L1) := by
  have h1 := real_Iic_add_Ioi H.hG P.L1
  have h2 : P.gbar ≤ P.lamJ := by
    unfold MEP.lamJ; have := H.gbar_nonneg
    have : (1 : ℝ) ≤ P.n := by have := H.hn; exact_mod_cast (by omega : 1 ≤ P.n)
    nlinarith
  have := H.lamJ_le; have := H.KC_le
  unfold MEP.gbar at h2
  linarith

theorem cdom_ge1 : 1 / P.G.real (Iic P.η) ≤ P.cdom := le_max_left _ _
theorem cdom_ge2 : (2 : ℝ) ≤ P.cdom := le_max_right _ _
theorem cdom_pos : 0 < P.cdom := by linarith [H.cdom_ge2]

theorem nrm_le_cdom {t : ℝ} (hp : 0 < P.G.real (Iic t)) (hc : 1 / P.G.real (Iic t) ≤ P.cdom)
    (ht : t ≤ P.L1) : nrm P.G t ≤ ENNReal.ofReal P.cdom • P.G.restrict (Iic P.L1) := by
  refine (nrm_le H.hG hp).trans ?_
  rw [Measure.le_iff]; intro s hs
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  gcongr

/-- `Rest x ≤ c_dom G|_{[0,L_1]}` -/
theorem Rest_le (x : ℝ) : P.Rest x ≤ ENNReal.ofReal P.cdom • P.G.restrict (Iic P.L1) := by
  have hS := H.nrm_le_cdom H.hpη H.cdom_ge1 (H.L0η.trans H.n1a)
  have hR := H.nrm_le_cdom H.hpL0 ((one_div_le_one_div_of_le H.hpη H.pη_le_pL0).trans H.cdom_ge1)
    H.n1a
  have hB := H.nrm_le_cdom H.pL1 (by
    have := H.pL1_ge
    rw [div_le_iff₀ H.pL1]; nlinarith [H.cdom_ge2]) le_rfl
  rw [Measure.le_iff]; intro s hs
  rw [H.Rest_apply]
  have e1 := Measure.le_iff'.1 hS s
  have e2 := Measure.le_iff'.1 hB s
  have e3 := Measure.le_iff'.1 hR s
  set c := (ENNReal.ofReal P.cdom • P.G.restrict (Iic P.L1)) s
  calc _ ≤ ENNReal.ofReal (P.cS x) * c + ENNReal.ofReal (P.cB x) * c +
        ENNReal.ofReal (P.cR x) * c := by gcongr
    _ = (ENNReal.ofReal (P.cS x + P.cB x + P.cR x)) * c := by
        rw [ENNReal.ofReal_add (by linarith [H.cS_nonneg x, H.cB_nonneg x]) (H.cR_nonneg x),
          ENNReal.ofReal_add (H.cS_nonneg x) (H.cB_nonneg x)]; ring
    _ = c := by rw [H.c_sum, ENNReal.ofReal_one, one_mul]

/-! ### the consumed mass -/

theorem lintegral_Mcons (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂P.Mcons = ENNReal.ofReal P.m * ∫⁻ x in Ioi P.L1, ∫⁻ y, f y ∂(P.Rest x) ∂P.G := by
  simp_rw [H.lintegral_Rest]
  set IS := ∫⁻ y, f y ∂(nrm P.G P.η)
  set IB := ∫⁻ y, f y ∂(nrm P.G P.L1)
  set IR := ∫⁻ y, f y ∂(nrm P.G P.L0)
  have m1 : Measurable fun x => ENNReal.ofReal (P.cS x) := ENNReal.measurable_ofReal.comp H.m_cS
  have m2 : Measurable fun x => ENNReal.ofReal (P.cB x) := ENNReal.measurable_ofReal.comp H.m_cB
  have m3 : Measurable fun x => ENNReal.ofReal (P.cR x) := ENNReal.measurable_ofReal.comp H.m_cR
  have m12 : Measurable fun x => ENNReal.ofReal (P.cS x) * IS + ENNReal.ofReal (P.cB x) * IB :=
    (m1.mul_const _).add (m2.mul_const _)
  have m1' : Measurable fun x => ENNReal.ofReal (P.cS x) * IS := m1.mul_const _
  rw [lintegral_add_left m12, lintegral_add_left m1', lintegral_mul_const _ m1,
    lintegral_mul_const _ m2, lintegral_mul_const _ m3]
  simp only [MEP.Mcons, lintegral_smul_measure, lintegral_add_measure, smul_eq_mul, MEP.CS, MEP.CB,
    MEP.CR, IS, IB, IR]

theorem Mcons_apply {s : Set ℝ} (hs : MeasurableSet s) :
    P.Mcons s = ENNReal.ofReal P.m * ∫⁻ x in Ioi P.L1, P.Rest x s ∂P.G := by
  have h := H.lintegral_Mcons (s.indicator 1)
  simp only [lintegral_indicator_one hs] at h
  exact h

theorem Mcons_le : P.Mcons ≤ ENNReal.ofReal (1 / 2) • P.G.restrict (Iic P.L1) := by
  have := H.hG.prob
  rw [Measure.le_iff]; intro s hs
  rw [H.Mcons_apply hs, Measure.smul_apply, smul_eq_mul]
  have h1 : ∫⁻ x in Ioi P.L1, P.Rest x s ∂P.G ≤
      ∫⁻ _x in Ioi P.L1, ENNReal.ofReal P.cdom * P.G.restrict (Iic P.L1) s ∂P.G :=
    lintegral_mono fun x => by
      have := Measure.le_iff'.1 (H.Rest_le x) s
      rwa [Measure.smul_apply, smul_eq_mul] at this
  rw [setLIntegral_const] at h1
  have hG1 : P.G (Ioi P.L1) = ENNReal.ofReal P.gbar := by
    rw [MEP.gbar, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hG1] at h1
  calc ENNReal.ofReal P.m * ∫⁻ x in Ioi P.L1, P.Rest x s ∂P.G
      ≤ ENNReal.ofReal P.m * (ENNReal.ofReal P.cdom * P.G.restrict (Iic P.L1) s *
        ENNReal.ofReal P.gbar) := by gcongr
    _ = ENNReal.ofReal (P.m * P.gbar * P.cdom) * P.G.restrict (Iic P.L1) s := by
        rw [ENNReal.ofReal_mul (mul_nonneg H.mpos.le H.gbar_nonneg),
          ENNReal.ofReal_mul H.mpos.le]; ring
    _ ≤ ENNReal.ofReal (1 / 2) * P.G.restrict (Iic P.L1) s := by
        gcongr
        -- m Ḡ c_dom ≤ 1/2
        have h2 := H.m_gbar_le
        have h3 := H.KC_pη
        have h4 := H.KC_le
        have hc0 := H.cdom_pos
        have hmg : 0 ≤ P.m * P.gbar := mul_nonneg H.mpos.le H.gbar_nonneg
        unfold MEP.cdom
        rcases le_total (1 / P.G.real (Iic P.η)) 2 with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]
          calc P.m * P.gbar * (1 / P.G.real (Iic P.η))
              ≤ P.K / P.C ^ 2 * (1 / P.G.real (Iic P.η)) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ ≤ 1 / 2 := h3

theorem Mcons_univ : P.Mcons univ = ENNReal.ofReal (P.m * P.gbar) := by
  have := H.hG.prob
  rw [H.Mcons_apply MeasurableSet.univ]
  have : ∀ x, P.Rest x univ = 1 := fun x => by
    have := (H.Rest_blaw x).prob; exact measure_univ
  simp_rw [this]
  rw [setLIntegral_const, one_mul, MEP.gbar, measureReal_def, ENNReal.ofReal_mul H.mpos.le,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem Mcons_finite : IsFiniteMeasure P.Mcons := ⟨by rw [H.Mcons_univ]; exact ENNReal.ofReal_lt_top⟩

theorem Mcons_le_restrict : P.Mcons ≤ P.G.restrict (Iic P.L1) := by
  refine H.Mcons_le.trans ?_
  rw [Measure.le_iff]; intro s _
  rw [Measure.smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (1 / 2) * _ ≤ 1 * P.G.restrict (Iic P.L1) s := by
        gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ = _ := one_mul _

theorem C_toReal {c : ℝ → ℝ} (hc : Measurable c) (h0 : ∀ x, 0 ≤ c x) (h1 : ∀ x, c x ≤ 1) :
    (∫⁻ x in Ioi P.L1, ENNReal.ofReal (c x) ∂P.G).toReal = ∫ x in Ioi P.L1, c x ∂P.G := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hc.aestronglyMeasurable]

theorem C_ne_top {c : ℝ → ℝ} (h1 : ∀ x, c x ≤ 1) :
    ∫⁻ x in Ioi P.L1, ENNReal.ofReal (c x) ∂P.G ≠ ⊤ := by
  have := H.hG.prob
  refine ne_top_of_le_ne_top (b := ∫⁻ _x in Ioi P.L1, 1 ∂P.G) ?_ (lintegral_mono fun x => ?_)
  · rw [setLIntegral_const, one_mul]; exact measure_ne_top _ _
  · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (h1 x)

theorem cB_le (x : ℝ) : P.cB x ≤ 1 := by unfold MEP.cB; split_ifs; exacts [H.w_le x, zero_le_one]
theorem cR_le (x : ℝ) : P.cR x ≤ 1 := by unfold MEP.cR; split_ifs; exacts [zero_le_one, H.w_le x]
theorem cS_le (x : ℝ) : P.cS x ≤ 1 := by unfold MEP.cS; linarith [H.w_pos x]

theorem integrableOn_c {c : ℝ → ℝ} (hc : Measurable c) (h0 : ∀ x, 0 ≤ c x) (h1 : ∀ x, c x ≤ 1) :
    IntegrableOn c (Ioi P.L1) P.G := by
  have := H.hG.prob
  refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x

/-- the first moment of the consumed mass -/
theorem Mcons_mean : ∫ y, y ∂P.Mcons = P.m * ∫ x in Ioi P.L1, P.τ' x ∂P.G := by
  have hS := H.blawS; have hB := H.blawB; have hR := H.blawR
  have := hS.prob; have := hB.prob; have := hR.prob
  have nS : P.CS ≠ ⊤ := H.C_ne_top (H.cS_le)
  have nB : P.CB ≠ ⊤ := H.C_ne_top (H.cB_le)
  have nR : P.CR ≠ ⊤ := H.C_ne_top (H.cR_le)
  have iS := hS.integrable.smul_measure nS
  have iB := hB.integrable.smul_measure nB
  have iR := hR.integrable.smul_measure nR
  rw [MEP.Mcons, integral_smul_measure, integral_add_measure (iS.add_measure iB) iR,
    integral_add_measure iS iB, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal H.mpos.le, MEP.CS, MEP.CB, MEP.CR,
    H.C_toReal H.m_cS H.cS_nonneg H.cS_le, H.C_toReal H.m_cB H.cB_nonneg H.cB_le,
    H.C_toReal H.m_cR H.cR_nonneg H.cR_le]
  have jS := H.integrableOn_c H.m_cS H.cS_nonneg H.cS_le
  have jB := H.integrableOn_c H.m_cB H.cB_nonneg H.cB_le
  have jR := H.integrableOn_c H.m_cR H.cR_nonneg H.cR_le
  have e : ∫ x in Ioi P.L1, P.τ' x ∂P.G = ∫ x in Ioi P.L1,
      (P.cS x * P.η' + P.cB x * P.mB + P.cR x * P.mref) ∂P.G := by
    simp_rw [H.c_mean]
  have jS' : IntegrableOn (fun x => P.cS x * P.η') (Ioi P.L1) P.G := jS.mul_const _
  have jB' : IntegrableOn (fun x => P.cB x * P.mB) (Ioi P.L1) P.G := jB.mul_const _
  have jR' : IntegrableOn (fun x => P.cR x * P.mref) (Ioi P.L1) P.G := jR.mul_const _
  have j12 : IntegrableOn (fun x => P.cS x * P.η' + P.cB x * P.mB) (Ioi P.L1) P.G := jS'.add jB'
  rw [e, integral_add j12 jR', integral_add jS' jB', integral_mul_const, integral_mul_const,
    integral_mul_const]
  simp only [smul_eq_mul, MEP.η', MEP.mB, MEP.mref]

/-! ### the core law -/

theorem sub_univ' : (P.G.restrict (Iic P.L1) - P.Mcons) univ = ENNReal.ofReal (1 - P.lamJ) := by
  have := H.Mcons_finite
  have := H.hG.prob
  rw [Measure.sub_apply MeasurableSet.univ H.Mcons_le_restrict, H.Mcons_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, real_Iic_eq H.hG,
    ← ENNReal.ofReal_sub _ (mul_nonneg H.mpos.le H.gbar_nonneg)]
  congr 1
  have h := real_Iic_add_Ioi H.hG P.L1
  unfold MEP.lamJ MEP.gbar MEP.m at *
  linarith

theorem smul_Core : ENNReal.ofReal (1 - P.lamJ) • P.Core = P.G.restrict (Iic P.L1) - P.Mcons := by
  have := H.Mcons_finite
  rw [MEP.Core, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 H.lamc_pos).ne'
    ENNReal.ofReal_ne_top, one_smul]

theorem Core_prob : IsProbabilityMeasure P.Core := by
  have := H.Mcons_finite
  constructor
  rw [MEP.Core, Measure.smul_apply, H.sub_univ', smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 H.lamc_pos).ne' ENNReal.ofReal_ne_top]

theorem Core_blaw : BLaw P.Core P.L1 := by
  have := H.Mcons_finite
  have := H.hG.prob
  refine ⟨H.Core_prob, ?_, ?_⟩
  · rw [MEP.Core, Measure.smul_apply, Measure.sub_apply measurableSet_Iio H.Mcons_le_restrict,
      Measure.restrict_apply measurableSet_Iio, measure_mono_null inter_subset_left H.hG.nonneg,
      zero_tsub, smul_zero]
  · rw [MEP.Core, Measure.smul_apply, Measure.sub_apply measurableSet_Ioi H.Mcons_le_restrict,
      Measure.restrict_apply measurableSet_Ioi]
    have : Ioi P.L1 ∩ Iic P.L1 = ∅ := by ext x; simp
    rw [this, measure_empty, zero_tsub, smul_zero]

theorem Core_ge {A : Measure ℝ} (hAG : A ≤ P.G) (hAL : A (Ioi P.L0) = 0) :
    ENNReal.ofReal (1 / 2) • A ≤ P.Core := by
  have := H.Mcons_finite
  have hA := H.A_le_restrict hAG hAL H.n1a
  have := H.hG.prob
  rw [Measure.le_iff]; intro s hs
  rw [Measure.smul_apply, smul_eq_mul, MEP.Core, Measure.smul_apply, smul_eq_mul,
    Measure.sub_apply hs H.Mcons_le_restrict]
  have h1 := Measure.le_iff'.1 H.Mcons_le s
  rw [Measure.smul_apply, smul_eq_mul] at h1
  have h2 : A s ≤ P.G.restrict (Iic P.L1) s := Measure.le_iff'.1 hA s
  have hfin : P.G.restrict (Iic P.L1) s ≠ ⊤ := measure_ne_top _ _
  have h3 : ENNReal.ofReal (1 / 2) * P.G.restrict (Iic P.L1) s ≤
      P.G.restrict (Iic P.L1) s - P.Mcons s := by
    rw [ENNReal.le_sub_iff_add_le_left (ne_top_of_le_ne_top hfin (h1.trans (by
      calc _ ≤ 1 * P.G.restrict (Iic P.L1) s := by
            gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
        _ = _ := one_mul _))) (h1.trans (by
      calc _ ≤ 1 * P.G.restrict (Iic P.L1) s := by
            gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
        _ = _ := one_mul _))]
    calc P.Mcons s + ENNReal.ofReal (1 / 2) * P.G.restrict (Iic P.L1) s ≤
        ENNReal.ofReal (1 / 2) * P.G.restrict (Iic P.L1) s +
          ENNReal.ofReal (1 / 2) * P.G.restrict (Iic P.L1) s := by gcongr
      _ = P.G.restrict (Iic P.L1) s := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h4 : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (1 - P.lamJ))⁻¹ := by
    rw [ENNReal.one_le_inv, ← ENNReal.ofReal_one]
    have hl : P.lamJ = P.n * P.gbar := rfl
    have := mul_nonneg H.npos.le H.gbar_nonneg
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ENNReal.ofReal (1 / 2) * A s ≤ ENNReal.ofReal (1 / 2) * P.G.restrict (Iic P.L1) s := by
        gcongr
    _ ≤ P.G.restrict (Iic P.L1) s - P.Mcons s := h3
    _ = 1 * (P.G.restrict (Iic P.L1) s - P.Mcons s) := (one_mul _).symm
    _ ≤ _ := by gcongr

theorem lintegral_Core (f : ℝ → ℝ≥0∞) :
    ENNReal.ofReal (1 - P.lamJ) * ∫⁻ y, f y ∂P.Core + ∫⁻ y, f y ∂P.Mcons =
      ∫⁻ y in Iic P.L1, f y ∂P.G := by
  have := H.Mcons_finite
  rw [← smul_eq_mul, ← lintegral_smul_measure, H.smul_Core, ← lintegral_add_measure,
    Measure.sub_add_cancel_of_le H.Mcons_le_restrict]

theorem Core_mean : (1 - P.lamJ) * ∫ y, y ∂P.Core + ∫ y, y ∂P.Mcons = ∫ y in Iic P.L1, y ∂P.G := by
  have := H.Mcons_finite
  have hC := H.Core_blaw
  have := hC.prob
  have hiC := hC.integrable
  have hiM : Integrable (fun y : ℝ => y) P.Mcons :=
    (H.hG.integrable.restrict (s := Iic P.L1)).mono_measure H.Mcons_le_restrict
  have e : (1 - P.lamJ) * ∫ y, y ∂P.Core = ∫ y, y ∂(ENNReal.ofReal (1 - P.lamJ) • P.Core) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal H.lamc_pos.le, smul_eq_mul]
  rw [e, ← integral_add_measure (hiC.smul_measure ENNReal.ofReal_ne_top) hiM, H.smul_Core,
    Measure.sub_add_cancel_of_le H.Mcons_le_restrict]

end MEH

end MixSO
