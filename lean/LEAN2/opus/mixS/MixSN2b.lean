/-
MixSN2b (opus/mixS, 12 Dec 2026): case (N2) of Lemma depP:mix:sharp-thmS (APPROACH/proofs/dep.tex,
"Proof of Lemma depP:mix:sharp-thmS, case (N2)").

If `G` has a non-zero absolutely continuous part, `MixS.n2_reduction` (haiku/mixS2/N2Density.lean)
gives `ρ, c, r, δ ≤ ε, Ξ` and `A = Ameas ρ E c r δ ≤ G`.  The absorber data are `A`, `L_0 = c + 2r`,
`R* = 0` (two atoms at distance `δ ≤ ε`, Lemma depP:mix:sharp-lem-two = `MixS.absorber_two`),
`a_min = a = ρ Leb(Ξ)/4`, `|d|_∞ = 1/δ`.  The abstract core property is proved by the core lemma
applied to the family indexed by `(x, ξ)`

  `B_{x,ξ} = (B_x - t_x A) + t_x A_ξ`,  absorber atoms `c + ξ, c + ξ + δ` with masses `t_x a`,

followed by the mixture over `ξ ~ ν` (uniform on `Ξ`), which returns `B_x` because `A = ∫ A_ξ ν(dξ)`
(`lintegral_Ameas`) and every `B_{x,ξ}` has the mean of `B_x` (part (ii)).

Difference from the document: the document applies the main estimate to each `G_ξ = G - A + A_ξ`
and mixes the resulting couplings over `ξ`; here the mixture over `ξ` is done inside the core
lemma, for every rest law and for the core law, and the main estimate is applied once, to `G`.
Both routes use the same lemmas (sharp-lem-four (i)-(v), sharp-lem-two, sharp-lem-T3, the mixture
lemma); this one needs no uniformity of the thresholds in `ξ` and no `x_0`, and the constraint
`η < c - 2r` of the document is not needed.
-/
import MixSN2a
import MixSN1

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

theorem finite_smul {μ : Measure ℝ} [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsFiniteMeasure (c • μ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩

/-- **absorber data in case (N2)** -/
theorem absorberData_N2 {G : Measure ℝ} (hG : LossLaw G) (hN2 : ¬ (G.rnDeriv volume =ᵐ[volume] 0))
    {ε : ℝ} (hε : 0 < ε) : Nonempty (AbsorberData G ε) := by
  have := hG.prob
  obtain ⟨ρ, hρ0, hρt, E, hEm, hEpos, c, r, δ, hc, hr, hrc, hδ0, hδr, hδε, hvol, -, -, -, hAG⟩ :=
    n2_reduction G hG.nonneg hN2 hε
  set Ξ := xiSet E c r δ with hΞ
  set v := volume Ξ with hv
  have hv0 : v ≠ 0 := by
    intro h; rw [h] at hvol
    exact absurd hvol (not_le.2 (ENNReal.ofReal_pos.2 (by positivity)))
  have hvt : v ≠ ⊤ := ne_top_of_le_ne_top (b := volume (Ioo (0 : ℝ) r)) (by simp)
    (measure_mono xiSet_sub)
  set lv := v.toReal with hlvdef
  have hlv : 0 < lv := ENNReal.toReal_pos hv0 hvt
  set a := ρ.toReal * lv / 4 with hadef
  have ha : 0 < a := by have := ENNReal.toReal_pos hρ0.ne' hρt; positivity
  set ν : Measure ℝ := v⁻¹ • volume.restrict Ξ with hνdef
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [hνdef, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hv0 hvt]⟩
  have hνΞ : ∀ᵐ ξ ∂ν, ξ ∈ Ioo 0 r :=
    Measure.ae_smul_measure ((ae_restrict_mem (measurableSet_xiSet hEm)).mono
      fun ξ h => xiSet_sub h) _
  set A := Ameas ρ E c r δ with hAdef
  have hK1 : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂A = ∫⁻ ξ, ∫⁻ y, f y ∂(A4 a c δ (clr r ξ)) ∂ν := by
    intro f hf
    rw [hAdef, lintegral_Ameas hρt hEm hv0 hvt hf]
    exact lintegral_congr_ae (hνΞ.mono fun ξ h => by simp only [clr_eq h]; rfl)
  have hAuniv : A univ = ENNReal.ofReal (4 * a) := by
    have h := hK1 (fun _ => (1 : ℝ≥0∞)) measurable_const
    simp only [lintegral_const, one_mul, measure_univ, A4_univ ha.le, mul_one] at h
    exact h
  have hAfin : IsFiniteMeasure A := ⟨by rw [hAuniv]; exact ENNReal.ofReal_lt_top⟩
  have hAI : ∀ s, MeasurableSet s → Disjoint s (Icc (c - 2 * r) (c + 2 * r)) → A s = 0 := by
    intro s hs hd
    have h := hK1 (s.indicator 1) (measurable_const.indicator hs)
    simp only [lintegral_indicator_one hs] at h
    rw [h]
    have : ∀ ξ, A4 a c δ (clr r ξ) s = 0 := fun ξ =>
      A4_out (clr_nonneg r ξ) (clr_le hr.le ξ) hδ0 hδr hs hd
    simp [this]
  set L0 := c + 2 * r with hL0
  have hAL : A (Ioi L0) = 0 := hAI _ measurableSet_Ioi
    (Set.disjoint_left.2 fun y hy hy' => absurd hy'.2 (not_le.2 hy))
  have hAc : A (Iic (c / 2)) = 0 := hAI _ measurableSet_Iic
    (Set.disjoint_left.2 fun y hy hy' => by
      have := hy'.1; have : y ≤ c / 2 := hy; linarith)
  have hAmid : A (Ioc (c / 2) L0) = ENNReal.ofReal (4 * a) := by
    refine le_antisymm (hAuniv ▸ measure_mono (subset_univ _)) ?_
    rw [← hAuniv]
    calc A univ ≤ A (Iic (c / 2) ∪ Ioc (c / 2) L0 ∪ Ioi L0) := measure_mono (by
          intro y _
          by_cases h1 : y ≤ c / 2
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : y ≤ L0
            · exact Or.inl (Or.inr ⟨not_le.1 h1, h2⟩)
            · exact Or.inr (not_le.1 h2))
      _ ≤ A (Iic (c / 2)) + A (Ioc (c / 2) L0) + A (Ioi L0) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ = A (Ioc (c / 2) L0) := by rw [hAc, hAL]; simp
  have hGmid : 0 < G.real (Ioc (c / 2) L0) := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    have h1 : A (Ioc (c / 2) L0) ≤ G (Ioc (c / 2) L0) := Measure.le_iff'.1 hAG _
    rw [hAmid] at h1
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) h1).ne'
  have hpL0 : 0 < G.real (Iic L0) :=
    hGmid.trans_le (measureReal_mono Ioc_subset_Iic_self (measure_ne_top _ _))
  have hmref := mref_pos hG (u := c / 2) (by positivity) (by linarith) hGmid hpL0
  have h4a : 4 * a ≤ 1 := by
    have h1 : A univ ≤ G univ := Measure.le_iff'.1 hAG _
    rw [hAuniv, measure_univ] at h1
    exact (ENNReal.ofReal_le_one).1 h1
  -- the first moment of `A`
  have hAnn : ∀ᵐ y ∂A, 0 ≤ y := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hAc
    have : y < 0 := by simpa using hy
    show y ≤ c / 2; linarith
  have hAbd : ∀ᵐ y ∂A, y ≤ L0 := by
    rw [ae_iff]; refine measure_mono_null (fun y hy => ?_) hAL; simpa using hy
  have hAint : Integrable (fun y : ℝ => y) A := by
    refine Integrable.of_bound (by fun_prop) L0 ?_
    filter_upwards [hAnn, hAbd] with y h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2
  have hAmean : ∫ y, y ∂A = 4 * a * c := by
    rw [integral_eq_lintegral_of_nonneg_ae hAnn (by fun_prop),
      hK1 _ ENNReal.measurable_ofReal]
    have : ∀ ξ, ∫⁻ y, ENNReal.ofReal y ∂(A4 a c δ (clr r ξ)) = ENNReal.ofReal (4 * a * c) := by
      intro ξ
      have h0 := clr_nonneg r ξ
      have h1 := clr_le hr.le ξ
      rw [lintegral_A4 _ _ _ _ ENNReal.measurable_ofReal,
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_mul ha.le]
      congr 1; ring
    simp_rw [this]
    rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨⟨A, L0, 0, a, 1 / δ, hAG, hAL, ?_, by positivity, hpL0, hmref, ha, by positivity⟩⟩
  ------------------------------------------------------------------
  -- the core property
  intro B L t m hB hLL hLm htm hBI hBm ht0 ht1 hdom hthr
  have hJ2 : (2 : ℕ) ≤ 2 := le_rfl
  have htE : ∀ x, ENNReal.ofReal (t x) ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  have hfin : ∀ x, IsFiniteMeasure (ENNReal.ofReal (t x) • A) := fun x => finite_smul (htE x)
  set B' : ℝ × ℝ → Measure ℝ := fun p => (B p.1 - ENNReal.ofReal (t p.1) • A) +
    ENNReal.ofReal (t p.1) • A4 a c δ (clr r p.2) with hB'
  set α' : ℝ × ℝ → Fin 2 → ℝ := fun p => ![c + clr r p.2, c + clr r p.2 + δ] with hα'
  set a' : ℝ × ℝ → Fin 2 → ℝ := fun p => ![t p.1 * a, t p.1 * a] with ha'
  have hsub : ∀ x, B x - ENNReal.ofReal (t x) • A + ENNReal.ofReal (t x) • A = B x := fun x => by
    have := hfin x; exact Measure.sub_add_cancel_of_le (hdom x)
  have hlB' : ∀ p : ℝ × ℝ, ∀ f : ℝ → ℝ≥0∞, ∫⁻ y, f y ∂(B' p) =
      ∫⁻ y, f y ∂(B p.1 - ENNReal.ofReal (t p.1) • A) +
        ENNReal.ofReal (t p.1) * ∫⁻ y, f y ∂(A4 a c δ (clr r p.2)) := fun p f => by
    simp only [hB', lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  have hA4out : ∀ ξ s, MeasurableSet s → Disjoint s (Icc (c - 2 * r) (c + 2 * r)) →
      A4 a c δ (clr r ξ) s = 0 := fun ξ s hs hd =>
    A4_out (clr_nonneg r ξ) (clr_le hr.le ξ) hδ0 hδr hs hd
  have hsub_le : ∀ x s, (B x - ENNReal.ofReal (t x) • A) s ≤ B x s := fun x s =>
    Measure.le_iff'.1 Measure.sub_le s
  have hmeanB' : ∀ p : ℝ × ℝ, ∫ y, y ∂(B' p) = ∫ y, y ∂(B p.1) := by
    intro p
    have hb := hB p.1
    have := hb.prob
    have := hfin p.1
    have hi1 : Integrable (fun y : ℝ => y) (B p.1 - ENNReal.ofReal (t p.1) • A) :=
      hb.integrable.mono_measure Measure.sub_le
    have hi2 : Integrable (fun y : ℝ => y) (ENNReal.ofReal (t p.1) • A) :=
      hAint.smul_measure (htE p.1)
    have hi3 : Integrable (fun y : ℝ => y) (ENNReal.ofReal (t p.1) • A4 a c δ (clr r p.2)) := by
      refine Integrable.smul_measure ?_ (htE p.1)
      have i : ∀ z : ℝ, Integrable (fun y : ℝ => y) (Measure.dirac z) := fun z =>
        integrable_dirac enorm_lt_top
      exact (((i _).add_measure (i _)).add_measure (i _)).add_measure (i _) |>.smul_measure
        ENNReal.ofReal_ne_top
    have e1 := integral_add_measure hi1 hi2
    rw [hsub p.1] at e1
    simp only [hB']
    rw [integral_add_measure hi1 hi3, integral_smul_measure, integral_A4 ha.le, e1,
      integral_smul_measure, hAmean]
  have hα'0 : ∀ p : ℝ × ℝ, α' p 0 = c + clr r p.2 := fun p => rfl
  have hα'1 : ∀ p : ℝ × ℝ, α' p 1 = c + clr r p.2 + δ := fun p => rfl
  have hi0 : i0 hJ2 = 0 := rfl
  have hi1 : i1 hJ2 = 1 := rfl
  have H : CoreHyp (Θ := ℝ × ℝ) hJ2 ε 0 (1 / δ) m B' (fun p => L p.1) α' a' := {
    blaw := fun p => by
      have hb := hB p.1
      have := hb.prob
      have := hfin p.1
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · simp only [hB', Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        rw [A4_univ ha.le, ← hAuniv, ← smul_eq_mul, ← Measure.smul_apply, ← Measure.add_apply,
          hsub p.1, measure_univ]
      · simp only [hB', Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        rw [hA4out p.2 _ measurableSet_Iio (Set.disjoint_left.2 fun y hy hy' => by
          have := hy'.1; have : y < 0 := hy; linarith), mul_zero, add_zero]
        exact le_antisymm ((hsub_le p.1 _).trans hb.nonneg.le) zero_le
      · simp only [hB', Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        rw [hA4out p.2 _ measurableSet_Ioi (Set.disjoint_left.2 fun y hy hy' => by
          have := hy'.2; have : L p.1 < y := hy; have := hLL p.1; linarith), mul_zero, add_zero]
        exact le_antisymm ((hsub_le p.1 _).trans hb.le.le) zero_le
    mB := fun s0 => by
      have e : ∀ p : ℝ × ℝ, B' p (Iic s0) = (B p.1 (Iic s0) - ENNReal.ofReal (t p.1) * A (Iic s0)) +
          ENNReal.ofReal (t p.1) * (ENNReal.ofReal a * ((Iic s0).indicator 1 (c - clr r p.2 - δ) +
            (Iic s0).indicator 1 (c - clr r p.2) + (Iic s0).indicator 1 (c + clr r p.2) +
            (Iic s0).indicator 1 (c + clr r p.2 + δ))) := by
        intro p
        have := hfin p.1
        simp only [hB', Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        rw [Measure.sub_apply measurableSet_Iic (hdom p.1), Measure.smul_apply, smul_eq_mul,
          A4_apply _ _ _ _ measurableSet_Iic]
      simp_rw [e]
      have hcl : Measurable fun p : ℝ × ℝ => clr r p.2 := (measurable_clr r).comp measurable_snd
      have hind : ∀ g : ℝ × ℝ → ℝ, Measurable g →
          Measurable fun p => (Iic s0).indicator (1 : ℝ → ℝ≥0∞) (g p) := fun g hg =>
        (measurable_const.indicator measurableSet_Iic).comp hg
      have ht' : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (t p.1) :=
        ENNReal.measurable_ofReal.comp (htm.comp measurable_fst)
      have h1 : Measurable fun p : ℝ × ℝ => B p.1 (Iic s0) := (hBI s0).comp measurable_fst
      exact (h1.sub (ht'.mul_const _)).add (ht'.mul (measurable_const.mul
        ((((hind _ ((measurable_const.sub hcl).sub_const _)).add (hind _ (measurable_const.sub hcl))).add
          (hind _ (measurable_const.add hcl))).add (hind _ ((measurable_const.add hcl).add_const _)))))
    mmean := by simp_rw [hmeanB']; exact hBm.comp measurable_fst
    mα := by
      have hcl : Measurable fun p : ℝ × ℝ => clr r p.2 := (measurable_clr r).comp measurable_snd
      rw [measurable_pi_iff]; intro j
      fin_cases j
      · exact (measurable_const.add hcl : Measurable fun p : ℝ × ℝ => c + clr r p.2)
      · exact ((measurable_const.add hcl).add_const δ : Measurable fun p : ℝ × ℝ => c + clr r p.2 + δ)
    ma := by
      rw [measurable_pi_iff]; intro j
      fin_cases j
      · exact ((htm.comp measurable_fst).mul_const a : Measurable fun p : ℝ × ℝ => t p.1 * a)
      · exact ((htm.comp measurable_fst).mul_const a : Measurable fun p : ℝ × ℝ => t p.1 * a)
    α0 := fun p j => by
      have := clr_nonneg r p.2
      fin_cases j
      · show 0 ≤ c + clr r p.2; linarith
      · show 0 ≤ c + clr r p.2 + δ; linarith
    αL := fun p j => by
      have := clr_le hr.le p.2
      have := hLL p.1
      fin_cases j
      · show c + clr r p.2 ≤ L p.1; linarith
      · show c + clr r p.2 + δ ≤ L p.1; linarith
    spread := fun p => by
      rw [hi1, hi0]; show 0 < c + clr r p.2 + δ - (c + clr r p.2); linarith
    dinv_ge := fun p => by
      rw [hi1, hi0]; show 1 / (c + clr r p.2 + δ - (c + clr r p.2)) ≤ 1 / δ
      rw [show c + clr r p.2 + δ - (c + clr r p.2) = δ by ring]
    a0 := fun p j => by
      have := mul_pos (ht0 p.1) ha
      fin_cases j <;> exact this
    a1 := fun p => by
      show ∑ j : Fin 2, a' p j < 1
      rw [Fin.sum_univ_two]
      show t p.1 * a + t p.1 * a < 1
      nlinarith [ht1 p.1, ht0 p.1]
    dom := fun p => by
      rw [Measure.le_iff]; intro s hs
      rw [Aat_apply _ _ hs, Fin.sum_univ_two]
      simp only [hB', Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [A4_apply _ _ _ _ hs]
      show ENNReal.ofReal (t p.1 * a) * s.indicator 1 (c + clr r p.2) +
          ENNReal.ofReal (t p.1 * a) * s.indicator 1 (c + clr r p.2 + δ) ≤ _
      rw [ENNReal.ofReal_mul (ht0 p.1).le]
      calc ENNReal.ofReal (t p.1) * ENNReal.ofReal a * s.indicator 1 (c + clr r p.2) +
            ENNReal.ofReal (t p.1) * ENNReal.ofReal a * s.indicator 1 (c + clr r p.2 + δ)
          = ENNReal.ofReal (t p.1) * (ENNReal.ofReal a * (s.indicator 1 (c + clr r p.2) +
              s.indicator 1 (c + clr r p.2 + δ))) := by ring
        _ ≤ ENNReal.ofReal (t p.1) * (ENNReal.ofReal a * (s.indicator 1 (c - clr r p.2 - δ) +
              s.indicator 1 (c - clr r p.2) + s.indicator 1 (c + clr r p.2) +
              s.indicator 1 (c + clr r p.2 + δ))) := by
            gcongr
            exact le_add_self
        _ ≤ _ := le_add_self
    absorb := fun p m' y hy hy0 => by
      have h01 : α' p 0 < α' p 1 := by rw [hα'0, hα'1]; linarith
      have h01' : α' p 1 - α' p 0 ≤ ε := by rw [hα'0, hα'1]; linarith
      exact absorber_two (α' p) ε h01 h01' m' y hy hy0
    big := fun p j => by
      have h := hthr p.1
      have e : a' p j = t p.1 * a := by fin_cases j <;> rfl
      rw [e]
      have : (m : ℝ) * (t p.1 * a) = m * t p.1 * a := by ring
      rw [this]; exact h }
  obtain ⟨hZ, hcf⟩ := core_lemma H
  set Zc := coreCfg hJ2 ε m B' α' a' with hZc
  have hZm : Measurable fun q : ℝ × (ℝ × ((ℝ × ℝ) × ℝ)) => Zc ((q.1, q.2.1), q.2.2) :=
    Measurable.comp (g := Zc) (f := fun q : ℝ × (ℝ × ((ℝ × ℝ) × ℝ)) => ((q.1, q.2.1), q.2.2)) hZ
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  refine ⟨ℝ × ((ℝ × ℝ) × ℝ), inferInstance, ν.prod ρ3, inferInstance,
    fun q => Zc ((q.1, q.2.1), q.2.2), hZm, fun x => ?_⟩
  have hZx : Measurable fun q : ℝ × ((ℝ × ℝ) × ℝ) => Zc ((x, q.1), q.2) :=
    Measurable.comp (g := Zc) (f := fun q : ℝ × ((ℝ × ℝ) × ℝ) => ((x, q.1), q.2)) hZ
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hc := conf_param ν (ρ := ρ3) (Z := fun q : ℝ × ((ℝ × ℝ) × ℝ) => Zc ((x, q.1), q.2)) hZx
    (I := fun ξ f => (m : ℝ≥0∞) * ∫⁻ y, f y ∂(B' (x, ξ))) (s := m * ∫ y, y ∂(B x) - ε)
    (fun ξ => by have := hcf (x, ξ); rw [hmeanB'] at this; exact this)
  refine hc.congr fun f hf => ?_
  simp_rw [hlB']
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m)]
  congr 1
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ (htE x), ← hK1 f hf, ← smul_eq_mul, ← lintegral_smul_measure,
    ← lintegral_add_measure, hsub x]

end MixSO

#print axioms MixSO.absorberData_N2
