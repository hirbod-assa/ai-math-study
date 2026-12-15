/-
StackBlock: the three kinds of pieces of the stacking construction (proof of eq:ups:stack,
APPROACH/proofs/eq.tex, label eqP:ups, paragraph "Stacking" and Lemma "middle pieces").

Objects from EqBase: `surv μ Y t = P(Y > t)`, `rho μ f Y = ∫_0^∞ f(S_Y)`.
Levels `s` run over `(0,1]` with Lebesgue measure `ν = volume.restrict (Ioc 0 1)`.

* bottom piece `[0, Y)`: coverage `P(s < Y) = S_Y(s)`, exact (`bottom_exact`);
* top piece `[1 - T, 1)`: coverage `P(1 - T ≤ s)`, exact after `s ↦ 1 - s` (`top_exact`; the
  difference between `P(T ≥ u)` and `P(T > u)` lives on the countable set of atoms of `T`);
* middle block `[A, B)`, shared by several agents: an agent with payoff `W ≤ B - A` gets the
  share `W/(B-A)` of the block (this is the deterministic consecutive placement of the document,
  averaged over an independent uniform rotation inside the block; only the coverage function
  matters), coverage `bc μ A B W s = E[(W/(B-A)) 1{A ≤ s < B}]`.
  `block_major`: for every `g` concave on `[0,1]`, `∫_0^1 g(S_W) ≤ ∫_0^1 g(bc)` (the middle-piece
  majorisation).  Proof: Fubini gives `∫_C bc ≤ E min(|C|, W)` for every level set `C`, hence the
  stop-loss dominance `∫ (bc - t)_+ ≤ ∫ (S_W - t)_+` and equal means; then `StackMajor.concave_major`.
-/
import EqBase
import StackMajor

open MeasureTheory Set Filter Topology EqBase StackMajor

namespace StackBlock

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Lebesgue measure on the levels `(0,1]` -/
noncomputable abbrev lev : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance : IsFiniteMeasure lev := isFiniteMeasure_restrict.2 (by simp)

/-- the integrand of the block coverage -/
noncomputable def bcF (A B W : Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  if A ω ≤ s ∧ s < B ω then W ω / (B ω - A ω) else 0

/-- coverage of level `s` by an agent with payoff `W` sharing the block `[A, B)` -/
noncomputable def bc (A B W : Ω → ℝ) (s : ℝ) : ℝ := ∫ ω, bcF A B W s ω ∂μ

/-- hypotheses on a block -/
structure BlockHyp (A B W : Ω → ℝ) : Prop where
  mA : Measurable A
  mB : Measurable B
  mW : Measurable W
  A0 : ∀ ω, 0 ≤ A ω
  AB : ∀ ω, A ω ≤ B ω
  B1 : ∀ ω, B ω ≤ 1
  W0 : ∀ ω, 0 ≤ W ω
  WAB : ∀ ω, W ω ≤ B ω - A ω

variable {μ}
variable {A B W : Ω → ℝ}

lemma ratio_mem (h : BlockHyp A B W) (ω : Ω) : W ω / (B ω - A ω) ∈ Icc (0:ℝ) 1 := by
  rcases eq_or_lt_of_le (sub_nonneg.2 (h.AB ω)) with e | e
  · rw [← e, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (h.W0 ω) e.le, (div_le_one e).2 (h.WAB ω)⟩

lemma ratio_mul (h : BlockHyp A B W) (ω : Ω) : W ω / (B ω - A ω) * (B ω - A ω) = W ω := by
  rcases eq_or_lt_of_le (sub_nonneg.2 (h.AB ω)) with e | e
  · have : W ω = 0 := le_antisymm (by have := h.WAB ω; rw [← e] at this; exact this) (h.W0 ω)
    rw [← e, this]; simp
  · exact div_mul_cancel₀ _ e.ne'

lemma bcF_mem (h : BlockHyp A B W) (s : ℝ) (ω : Ω) : bcF A B W s ω ∈ Icc (0:ℝ) 1 := by
  unfold bcF; split_ifs
  · exact ratio_mem h ω
  · exact ⟨le_rfl, zero_le_one⟩

lemma measurable_bcF_uncurry (h : BlockHyp A B W) :
    Measurable (Function.uncurry fun (s : ℝ) (ω : Ω) => bcF A B W s ω) := by
  have hset : MeasurableSet {p : ℝ × Ω | A p.2 ≤ p.1 ∧ p.1 < B p.2} :=
    (measurableSet_le (h.mA.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (h.mB.comp measurable_snd))
  have hr : Measurable fun p : ℝ × Ω => W p.2 / (B p.2 - A p.2) :=
    (h.mW.comp measurable_snd).div ((h.mB.comp measurable_snd).sub (h.mA.comp measurable_snd))
  exact Measurable.ite hset hr measurable_const

lemma measurable_bcF (h : BlockHyp A B W) (s : ℝ) : Measurable (bcF A B W s) :=
  (measurable_bcF_uncurry h).comp (measurable_const.prodMk measurable_id)

lemma bc_mem (h : BlockHyp A B W) (s : ℝ) : bc μ A B W s ∈ Icc (0:ℝ) 1 := by
  have hint : Integrable (bcF A B W s) μ :=
    Integrable.of_bound (measurable_bcF h s).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bcF_mem h s ω).1]; exact (bcF_mem h s ω).2)
  refine ⟨integral_nonneg fun ω => (bcF_mem h s ω).1, ?_⟩
  calc bc μ A B W s ≤ ∫ _ : Ω, (1:ℝ) ∂μ :=
        integral_mono hint (integrable_const _) fun ω => (bcF_mem h s ω).2
    _ = 1 := by simp

lemma measurable_bc (h : BlockHyp A B W) : Measurable (bc μ A B W) :=
  (StronglyMeasurable.integral_prod_right (f := fun (s : ℝ) (ω : Ω) => bcF A B W s ω)
    (measurable_bcF_uncurry h).stronglyMeasurable).measurable

/-- Fubini: integrating the coverage against a finite measure `ρ` on the levels -/
lemma integral_bc (h : BlockHyp A B W) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    ∫ s, bc μ A B W s ∂ρ = ∫ ω, W ω / (B ω - A ω) * ρ.real (Ico (A ω) (B ω)) ∂μ := by
  unfold bc
  have hint : Integrable (Function.uncurry fun (s : ℝ) (ω : Ω) => bcF A B W s ω) (ρ.prod μ) :=
    Integrable.of_bound (measurable_bcF_uncurry h).aestronglyMeasurable 1
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        show |bcF A B W p.1 p.2| ≤ 1
        rw [abs_of_nonneg (bcF_mem h p.1 p.2).1]; exact (bcF_mem h p.1 p.2).2)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have e : (fun s => bcF A B W s ω) = (Ico (A ω) (B ω)).indicator (fun _ => W ω / (B ω - A ω)) := by
    ext s; simp [bcF, Set.indicator, mem_Ico]
  simp only
  rw [e, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_comm]

lemma lev_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    lev.real (Ico a b) = b - a := by
  have e1 : lev.real (Ico a b) = volume.real (Ico a b ∩ Ioc 0 1) := by
    simp [Measure.real, Measure.restrict_apply measurableSet_Ico]
  rw [e1]
  apply le_antisymm
  · calc volume.real (Ico a b ∩ Ioc 0 1) ≤ volume.real (Ico a b) :=
          measureReal_mono inter_subset_left (by simp)
      _ = b - a := Real.volume_real_Ico_of_le hab
  · calc b - a = volume.real (Ioo a b) := (Real.volume_real_Ioo_of_le hab).symm
      _ ≤ volume.real (Ico a b ∩ Ioc 0 1) := by
          refine measureReal_mono (fun x hx => ⟨⟨hx.1.le, hx.2⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩)
            (measure_ne_top_of_subset inter_subset_left (by simp))

/-- equal means: `∫_0^1 bc = E W = ∫_0^1 S_W` -/
lemma mean_bc (h : BlockHyp A B W) :
    ∫ s, bc μ A B W s ∂lev = ∫ s, surv μ W s ∂lev := by
  rw [integral_bc h lev]
  have e : ∀ ω, W ω / (B ω - A ω) * lev.real (Ico (A ω) (B ω)) = W ω := fun ω => by
    rw [lev_real_Ico (h.A0 ω) (h.AB ω) (h.B1 ω), ratio_mul h]
  simp only [e]
  have hW1 : ∀ ω, W ω ≤ 1 := fun ω => by linarith [h.WAB ω, h.A0 ω, h.B1 ω]
  rw [integral_eq_surv h.mW h.W0 zero_le_one hW1, intervalIntegral.integral_of_le zero_le_one]

/-- `E min(c, W) - t c ≤ ∫_0^1 (S_W - t)_+` for `c ∈ [0,1]` -/
lemma min_bound (h : BlockHyp A B W) {c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ ω, min c (W ω) ∂μ - t * c ≤ ∫ s, pp (surv μ W s - t) ∂lev := by
  have hm : Measurable fun ω => min c (W ω) := measurable_const.min h.mW
  have e1 : ∫ ω, min c (W ω) ∂μ = ∫ s, (if s < c then surv μ W s else 0) ∂lev := by
    rw [integral_eq_surv hm (fun ω => le_min hc0 (h.W0 ω)) zero_le_one (fun ω => (min_le_left _ _).trans hc1),
      intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [surv]
    split_ifs with hs
    · congr 1; ext ω; simp only [mem_ofPred_eq, lt_min_iff]; exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
    · have : {ω | s < min c (W ω)} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (min_le_left _ _).trans (not_lt.1 hs)
      rw [this]; simp
  have e2 : t * c = ∫ s, (if s < c then t else 0) ∂lev := by
    have : (fun s : ℝ => if s < c then t else 0) = (Iio c).indicator (fun _ => t) := by
      ext s; simp [Set.indicator, mem_Iio]
    rw [this, integral_indicator_const _ measurableSet_Iio, smul_eq_mul]
    have : lev.real (Iio c) = c := by
      have e : lev.real (Iio c) = volume.real (Iio c ∩ Ioc 0 1) := by
        simp [Measure.real, Measure.restrict_apply measurableSet_Iio]
      rw [e]
      apply le_antisymm
      · calc volume.real (Iio c ∩ Ioc 0 1) ≤ volume.real (Icc 0 c) :=
              measureReal_mono (fun x hx => ⟨hx.2.1.le, hx.1.le⟩) (by simp)
          _ = c := by rw [Real.volume_real_Icc_of_le hc0, sub_zero]
      · calc c = volume.real (Ioo 0 c) := by rw [Real.volume_real_Ioo_of_le hc0, sub_zero]
          _ ≤ volume.real (Iio c ∩ Ioc 0 1) :=
              measureReal_mono (fun x hx => ⟨hx.2, hx.1, by linarith [hx.2]⟩)
                (measure_ne_top_of_subset inter_subset_right (by simp))
    rw [this]; ring
  have hS : Measurable (surv μ W) := (surv_antitone W).measurable
  have i1 : Integrable (fun s => if s < c then surv μ W s else 0) lev :=
    Integrable.of_bound (Measurable.ite measurableSet_Iio hS measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs]; split_ifs
        · rw [abs_of_nonneg (surv_nonneg s)]; exact surv_le_one s
        · simp)
  have i2 : Integrable (fun s : ℝ => if s < c then t else 0) lev :=
    Integrable.of_bound (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable |t|
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; split_ifs <;> simp)
  have i3 : Integrable (fun s => pp (surv μ W s - t)) lev :=
    integrable_pp lev hS (fun s => surv_mem s) t
  rw [e1, e2, ← integral_sub i1 i2]
  refine integral_mono (i1.sub i2) i3 fun s => ?_
  simp only
  split_ifs
  · exact le_max_left _ _
  · simp only [sub_zero]; exact pp_nonneg _

/-- stop-loss dominance of the block coverage by the survival function -/
lemma stoploss_bc (h : BlockHyp A B W) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∫ s, pp (bc μ A B W s - t) ∂lev ≤ ∫ s, pp (surv μ W s - t) ∂lev := by
  set C := {s : ℝ | t < bc μ A B W s}
  have hC : MeasurableSet C := measurableSet_lt measurable_const (measurable_bc h)
  have e1 : (fun s => pp (bc μ A B W s - t)) = C.indicator (fun s => bc μ A B W s - t) := by
    ext s; simp only [Set.indicator, C, mem_ofPred_eq]
    split_ifs with hs
    · exact pp_of_nonneg (by linarith)
    · exact pp_of_nonpos (by linarith [not_lt.1 hs])
  set ρ := lev.restrict C
  have hbci : Integrable (bc μ A B W) ρ :=
    Integrable.of_bound (measurable_bc h).aestronglyMeasurable 1
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bc_mem h s).1]; exact (bc_mem h s).2)
  have e2 : ∫ s, pp (bc μ A B W s - t) ∂lev = ∫ s, bc μ A B W s ∂ρ - t * ρ.real univ := by
    rw [e1, integral_indicator hC, integral_sub hbci (integrable_const t), integral_const,
      smul_eq_mul, mul_comm]
  set c := ρ.real univ
  have hc0 : 0 ≤ c := measureReal_nonneg
  have hc1 : c ≤ 1 := by
    have : c = lev.real C := by simp [c, ρ, Measure.real, Measure.restrict_apply MeasurableSet.univ]
    rw [this]
    calc lev.real C ≤ lev.real univ := measureReal_mono (subset_univ _) (by simp)
      _ = 1 := by simp [Measure.real]
  have e3 : ∫ s, bc μ A B W s ∂ρ ≤ ∫ ω, min c (W ω) ∂μ := by
    rw [integral_bc h ρ]
    have hr : Measurable fun ω => W ω / (B ω - A ω) := h.mW.div (h.mB.sub h.mA)
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω =>
      mul_nonneg (ratio_mem h ω).1 measureReal_nonneg)
      (Integrable.of_bound (measurable_const.min h.mW).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min hc0 (h.W0 ω))]
          exact (min_le_left _ _).trans hc1))
      (Eventually.of_forall fun ω => ?_)
    have r := ratio_mem h ω
    have m1 : ρ.real (Ico (A ω) (B ω)) ≤ c := measureReal_mono (subset_univ _) (by simp)
    have m2 : ρ.real (Ico (A ω) (B ω)) ≤ B ω - A ω := by
      calc ρ.real (Ico (A ω) (B ω)) ≤ lev.real (Ico (A ω) (B ω)) := by
            simp only [ρ, Measure.real]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
        _ = B ω - A ω := lev_real_Ico (h.A0 ω) (h.AB ω) (h.B1 ω)
    have m0 : 0 ≤ ρ.real (Ico (A ω) (B ω)) := measureReal_nonneg
    apply le_min
    · calc W ω / (B ω - A ω) * ρ.real (Ico (A ω) (B ω)) ≤ 1 * c :=
            mul_le_mul r.2 m1 m0 zero_le_one
        _ = c := one_mul c
    · calc W ω / (B ω - A ω) * ρ.real (Ico (A ω) (B ω))
          ≤ W ω / (B ω - A ω) * (B ω - A ω) := mul_le_mul_of_nonneg_left m2 r.1
        _ = W ω := ratio_mul h ω
  rw [e2]
  linarith [min_bound (μ := μ) (t := t) h hc0 hc1]

/-- **Middle-piece majorisation.** -/
theorem block_major (h : BlockHyp A B W) {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) :
    Integrable (fun s => g (bc μ A B W s)) lev ∧ Integrable (fun s => g (surv μ W s)) lev ∧
      ∫ s, g (surv μ W s) ∂lev ≤ ∫ s, g (bc μ A B W s) ∂lev :=
  concave_major lev hg (measurable_bc h) (surv_antitone W).measurable (bc_mem h)
    (fun s => surv_mem s) (mean_bc h) (fun t ht => stoploss_bc h ht)

/-! Bottom and top pieces. -/

/-- `rho` as an integral over the levels `(0,1]` -/
lemma rho_eq_lev {f : ℝ → ℝ} (hf0 : f 0 = 0) {Y : Ω → ℝ} (hY1 : ∀ ω, Y ω ≤ 1) :
    rho μ f Y = ∫ s, f (surv μ Y s) ∂lev := by
  rw [rho_eq_interval hf0 zero_le_one hY1, intervalIntegral.integral_of_le zero_le_one]

/-- clamp to `[0,1]`; a function on `[0,1]` is Borel iff `f ∘ clamp01` is measurable -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

lemma clamp01_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : clamp01 x = x := by
  unfold clamp01; rw [min_eq_left hx.2, max_eq_right hx.1]

/-- top piece: `∫_0^1 f(P(1 - T ≤ s)) ds = ρ_f(T)` -/
theorem top_exact {f : ℝ → ℝ} (hf0 : f 0 = 0) {T : Ω → ℝ} (hT : Measurable T)
    (hT1 : ∀ ω, T ω ≤ 1) :
    ∫ s, f (μ.real {ω | 1 - T ω ≤ s}) ∂lev = rho μ f T := by
  rw [rho_eq_interval hf0 zero_le_one hT1, ← intervalIntegral.integral_of_le zero_le_one]
  have e : ∀ s, μ.real {ω | 1 - T ω ≤ s} = μ.real {ω | 1 - s ≤ T ω} := fun s => by
    congr 1; ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  simp only [e]
  have sub := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun u => f (μ.real {ω | u ≤ T ω})) 1
  simp only [sub_zero, sub_self] at sub
  rw [sub]
  refine intervalIntegral.integral_congr_ae ?_
  have hcount := Measure.countable_meas_level_set_pos (μ := μ) hT
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {t : ℝ | 0 < μ {a | T a = t}} :=
    (measure_eq_zero_iff_ae_notMem).1 (hcount.measure_zero volume)
  filter_upwards [hnull] with u hu _
  simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hu
  congr 1
  have hun : {ω | u ≤ T ω} = {ω | u < T ω} ∪ {ω | T ω = u} := by
    ext ω; simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro h; rcases eq_or_lt_of_le h with h | h
      · exact Or.inr h.symm
      · exact Or.inl h
    · rintro (h | h)
      · exact h.le
      · exact h.symm.le
  have hd : Disjoint {ω | u < T ω} {ω | T ω = u} := by
    rw [Set.disjoint_left]; intro ω h1 h2; simp only [mem_ofPred_eq] at h1 h2; linarith
  rw [hun, measureReal_union hd (measurableSet_eq_fun hT measurable_const)]
  simp [surv, Measure.real, hu]

end StackBlock

#print axioms StackBlock.block_major
#print axioms StackBlock.top_exact
