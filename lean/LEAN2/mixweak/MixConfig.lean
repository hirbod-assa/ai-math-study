/-
MixConfig (mixweak, 11 Dec 2026): Steps 4-6 of the proof of Lemma depP:mix:weak-engine
(APPROACH/proofs/dep.tex): the configuration of n points in (0,1) built from four independent
uniform phases theta = ((V_0, V_1), (V_2, V_3)), its intensity, and the lower bound of the sum.

* slots j >= mlow(V_0) carry the kept tail points (V_0 + j)/n (document: tail block);
* slots j < N_hi carry the systematic points of the high band (alpha, g) with phase V_2, where
  N_hi = floor(h(V_0) + V_1) (document: randomised rounding of h);
* the remaining N_lo = mlow - N_hi slots carry the systematic points of the low band (0, alpha)
  with phase V_3.
The configuration is on the uniform (quantile) scale; the losses are Q(Z_j). `intensity` says that
the n points have intensity n·Lebesgue on (0,1) (document: "intensity nG", Lemma depP:mix:sym), and
`sum_bound` says that Σ_j Q(Z_j) >= n mu - (t + delta + A + mu) for every theta in (0,1)^4
(document: Step 6, S > n mu - t - delta - A, here with the cruder error A + mu for the body blocks).
`Good B n` collects the conditions on n used (document: (C1), (C2) with M = n Gamma/2).
-/
import MixTail

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixEng
open MixWeak MixSys

variable {G : Measure ℝ} (B : Bands G) (n : ℕ)

noncomputable abbrev Lu : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance Lu_prob : IsProbabilityMeasure Lu := ⟨by simp [Lu, Real.volume_Ioo]⟩

noncomputable def ν4 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (Lu.prod Lu).prod (Lu.prod Lu)

instance ν4_prob : IsProbabilityMeasure ν4 := by unfold ν4; infer_instance

noncomputable def Nhi (a : ℝ × ℝ) : ℕ := ⌊hc B n a.1 + a.2⌋₊

noncomputable def Nlo (a : ℝ × ℝ) : ℕ := mlow B n a.1 - Nhi B n a

noncomputable def hiPt (N : ℕ) (v : ℝ) (k : ℕ) : ℝ := B.α + (B.g - B.α) * (v + k) / N

noncomputable def loPt (N : ℕ) (v : ℝ) (k : ℕ) : ℝ := 0 + B.α * (v + k) / N

noncomputable def Z (j : ℕ) (θ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if mlow B n θ.1.1 ≤ j then (θ.1.1 + j) / n
  else if j < Nhi B n θ.1 then hiPt B (Nhi B n θ.1) θ.2.1 j
  else loPt B (Nlo B n θ.1) θ.2.2 (j - Nhi B n θ.1)

/-- the conditions on `n` (document: (C1) and (C2) with `M = nΓ/2`) -/
structure Good : Prop where
  one_le : 1 ≤ n
  hM : B.mlo ≤ Mc B n
  hT : n * ∫ x, max (x - (Mc B n - B.mlo)) 0 ∂G ≤ Mc B n
  hlow : (n * B.eT + B.mlo) / B.δ + 2 ≤ n * B.α

variable {B n}

theorem measurable_phi : Measurable (phi B n) := by
  unfold phi
  exact ((measurable_Y.sub_const _).min measurable_const).add_const _

theorem measurable_hc : Measurable (hc B n) := by
  unfold hc
  exact measurable_const.sub (measurable_phi.div_const _)

theorem measurable_Nhi : Measurable (Nhi B n) :=
  ((measurable_hc.comp measurable_fst).add measurable_snd).nat_floor

theorem measurable_Nlo : Measurable (Nlo B n) :=
  (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp
    ((measurable_mlow.comp measurable_fst).prodMk measurable_Nhi)

theorem Mc_nonneg (hG : LossLaw G) : 0 ≤ Mc B n := by
  unfold Mc; have := B.Γ_pos hG; positivity

theorem hc_nonneg (hG : LossLaw G) (hgood : Good B n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 ≤ hc B n v := by
  have h1 := phi_upper (B := B) (n := n) v
  have h2 := tc_le (B := B) hG hgood.one_le
  have h3 := hgood.hT
  have hδ := B.δ_pos hG
  have hφ : phi B n v ≤ n * (B.g - B.α) * B.δ := by
    have : Mc B n * 2 = n * (B.g - B.α) * B.δ := by unfold Mc Bands.Γ; ring
    linarith
  unfold hc
  rw [sub_nonneg, div_le_iff₀ hδ]
  exact hφ

theorem Nhi_le (hG : LossLaw G) (hgood : Good B n) {a : ℝ × ℝ} (h0 : a.1 ∈ Ioo (0 : ℝ) 1)
    (h1 : a.2 ∈ Ioo (0 : ℝ) 1) : Nhi B n a ≤ mlow B n a.1 := by
  have hn := hgood.one_le
  have hδ := B.δ_pos hG
  have hφ := phi_lower (B := B) hG hn (Mc_nonneg hG) h0
  have hhc : hc B n a.1 ≤ n * B.g - 2 := by
    have : -(phi B n a.1 / B.δ) ≤ (n * B.eT + B.mlo) / B.δ := by
      rw [← neg_div, div_le_div_iff_of_pos_right hδ]; linarith
    have h2 := hgood.hlow
    unfold hc; linarith
  have hfl : (Nhi B n a : ℝ) ≤ hc B n a.1 + a.2 :=
    Nat.floor_le (by linarith [hc_nonneg hG hgood h0, h1.1])
  have hm := mlow_gt (B := B) (n := n) a.1
  have : (Nhi B n a : ℝ) < mlow B n a.1 := by linarith [h0.2, h1.2]
  exact_mod_cast this.le

theorem Nhi_gt {a : ℝ × ℝ} (h1 : a.2 ∈ Ioo (0 : ℝ) 1) : hc B n a.1 - 1 < (Nhi B n a : ℝ) := by
  have := Nat.lt_floor_add_one (hc B n a.1 + a.2)
  rw [Nhi]; linarith [h1.1]

/-- the slot sum splits into the three blocks -/
theorem sum_Z {β : Type*} [AddCommMonoid β] (F : ℝ → β) (θ : (ℝ × ℝ) × (ℝ × ℝ))
    (h1 : mlow B n θ.1.1 ≤ n) (h2 : Nhi B n θ.1 ≤ mlow B n θ.1.1) :
    ∑ j ∈ Finset.range n, F (Z B n j θ) =
      (∑ j ∈ Finset.range n, if mlow B n θ.1.1 ≤ j then F ((θ.1.1 + j) / n) else 0) +
      (∑ k ∈ Finset.range (Nhi B n θ.1), F (hiPt B (Nhi B n θ.1) θ.2.1 k)) +
      ∑ k ∈ Finset.range (Nlo B n θ.1), F (loPt B (Nlo B n θ.1) θ.2.2 k) := by
  set m := mlow B n θ.1.1 with hm
  set N := Nhi B n θ.1 with hN
  rw [← Finset.sum_range_add_sum_Ico _ h1,
    ← Finset.sum_range_add_sum_Ico (fun j => if m ≤ j then F ((θ.1.1 + j) / n) else 0) h1]
  have e1 : ∑ j ∈ Finset.Ico m n, F (Z B n j θ) =
      ∑ j ∈ Finset.Ico m n, (if m ≤ j then F ((θ.1.1 + j) / n) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : m ≤ j := (Finset.mem_Ico.1 hj).1
    rw [if_pos h]
    simp only [Z, ← hm, if_pos h]
  have e2 : ∑ j ∈ Finset.range m, (if m ≤ j then F ((θ.1.1 + j) / n) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.1 hj; omega)
  have e3 : ∑ j ∈ Finset.range m, F (Z B n j θ) =
      (∑ k ∈ Finset.range N, F (hiPt B N θ.2.1 k)) +
      ∑ k ∈ Finset.range (Nlo B n θ.1), F (loPt B (Nlo B n θ.1) θ.2.2 k) := by
    rw [← Finset.sum_range_add_sum_Ico _ h2]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      simp only [Z, ← hm, ← hN, if_neg (show ¬ m ≤ j by omega), if_pos hj']
    · rw [Finset.sum_Ico_eq_sum_range]
      have hlo : Nlo B n θ.1 = m - N := rfl
      rw [hlo]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      simp only [Z, ← hm, ← hN, if_neg (show ¬ m ≤ N + k by omega),
        if_neg (show ¬ N + k < N by omega), Nat.add_sub_cancel_left, hlo]
  rw [e1, e2, e3, zero_add]
  abel

/-- **Step 6: the sum of the configuration.** -/
theorem sum_bound (hG : LossLaw G) (hgood : Good B n) {θ : (ℝ × ℝ) × (ℝ × ℝ)}
    (h0 : θ.1.1 ∈ Ioo (0 : ℝ) 1) (h1 : θ.1.2 ∈ Ioo (0 : ℝ) 1) (h2 : θ.2.1 ∈ Ioo (0 : ℝ) 1)
    (h3 : θ.2.2 ∈ Ioo (0 : ℝ) 1) :
    n * mean G - (tc B n + B.δ + B.A + mean G) ≤ ∑ j ∈ Finset.range n, Q G (Z B n j θ) := by
  have hn := hgood.one_le
  have hm := mlow_le (B := B) hn h0
  have hN := Nhi_le hG hgood h0 h1
  rw [sum_Z (Q G) θ hm hN]
  have hδ := B.δ_pos hG
  have hw : 0 < B.g - B.α := by linarith [B.hαg]
  have hgα : B.α + (B.g - B.α) = B.g := by ring
  -- high block
  have hhi := sys_lower (Q := Q G) (l := B.α) (w := B.g - B.α) (H := B.A) hw h2 (Nhi B n θ.1)
    (Q_mono.mono (by rw [hgα]; exact fun u hu => B.mem01 (B.hα0.trans hu.1) hu.2))
    (fun x _ => Q_nonneg hG x)
    (by rw [hgα]; exact fun u hu => B.hhiA u (B.mem01 (B.hα0.trans hu.1) hu.2) hu.2.le)
    B.hA0 (Q_ii hG _ _)
  rw [hgα] at hhi
  -- low block
  have hlo := sys_lower (Q := Q G) (l := 0) (w := B.α) (H := mean G) B.hα0 h3 (Nlo B n θ.1)
    (Q_mono.mono (by rw [zero_add]; exact fun u hu =>
      ⟨hu.1, lt_of_lt_of_le (hu.2.trans B.hαg) B.hg1⟩))
    (fun x _ => Q_nonneg hG x)
    (by rw [zero_add]; exact fun u hu =>
      B.hlo u ⟨hu.1, lt_of_lt_of_le (hu.2.trans B.hαg) B.hg1⟩ hu.2.le)
    hG.pos.le (Q_ii hG _ _)
  rw [zero_add] at hlo
  have ehi : (Nhi B n θ.1 : ℝ) / (B.g - B.α) * ∫ x in B.α..B.g, Q G x =
      (Nhi B n θ.1 : ℝ) * B.mhi := by unfold Bands.mhi; ring
  have elo : (Nlo B n θ.1 : ℝ) / B.α * ∫ x in (0 : ℝ)..B.α, Q G x =
      (Nlo B n θ.1 : ℝ) * B.mlo := by unfold Bands.mlo; ring
  rw [ehi] at hhi
  rw [elo] at hlo
  change (Nhi B n θ.1 : ℝ) * B.mhi - B.A ≤
    ∑ k ∈ Finset.range (Nhi B n θ.1), Q G (hiPt B (Nhi B n θ.1) θ.2.1 k) at hhi
  change (Nlo B n θ.1 : ℝ) * B.mlo - mean G ≤
    ∑ k ∈ Finset.range (Nlo B n θ.1), Q G (loPt B (Nlo B n θ.1) θ.2.2 k) at hlo
  change n * mean G - (tc B n + B.δ + B.A + mean G) ≤ T B n θ.1.1 + _ + _
  -- bookkeeping
  have hNlo : (Nlo B n θ.1 : ℝ) = n - NT B n θ.1.1 - Nhi B n θ.1 := by
    rw [Nlo, Nat.cast_sub hN, NT_cast hn h0]; ring
  have hY : Y B n θ.1.1 = T B n θ.1.1 - B.mlo * NT B n θ.1.1 := rfl
  have key : T B n θ.1.1 + (Nhi B n θ.1 : ℝ) * B.mhi + (Nlo B n θ.1 : ℝ) * B.mlo =
      Y B n θ.1.1 + (Nhi B n θ.1 : ℝ) * B.δ + n * B.mlo := by
    rw [hNlo, hY]; unfold Bands.δ; ring
  have hhc : hc B n θ.1.1 * B.δ = n * (B.g - B.α) * B.δ - phi B n θ.1.1 := by
    unfold hc; field_simp
  have hNδ : (hc B n θ.1.1 - 1) * B.δ ≤ (Nhi B n θ.1 : ℝ) * B.δ :=
    mul_le_mul_of_nonneg_right (Nhi_gt h1).le hδ.le
  have hφ : phi B n θ.1.1 ≤ Y B n θ.1.1 - EY B n + tc B n := by
    unfold phi; linarith [min_le_left (Y B n θ.1.1 - EY B n) (Mc B n)]
  have hid : EY B n + n * ((B.g - B.α) * B.δ) + n * B.mlo = n * mean G := by
    rw [B.split hG]; unfold EY Bands.δ; ring
  nlinarith

/-! ### Intensity -/

theorem lintegral_fst_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] {F : α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z.1 ∂(μ.prod ν) = ∫⁻ x, F x ∂μ := by
  rw [← lintegral_map hF measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem lintegral_snd_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] {F : β → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ z, F z.2 ∂(μ.prod ν) = ∫⁻ y, F y ∂ν := by
  rw [← lintegral_map hF measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

theorem ae_pair : ∀ᵐ a ∂(Lu.prod Lu), a.1 ∈ Ioo (0 : ℝ) 1 ∧ a.2 ∈ Ioo (0 : ℝ) 1 := by
  have hL : ∀ᵐ v ∂Lu, v ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  exact (Measure.quasiMeasurePreserving_fst.ae hL).and (Measure.quasiMeasurePreserving_snd.ae hL)

theorem ae_box : ∀ᵐ θ ∂ν4, θ.1.1 ∈ Ioo (0 : ℝ) 1 ∧ θ.1.2 ∈ Ioo (0 : ℝ) 1 ∧
    θ.2.1 ∈ Ioo (0 : ℝ) 1 ∧ θ.2.2 ∈ Ioo (0 : ℝ) 1 := by
  unfold ν4
  exact ((Measure.quasiMeasurePreserving_fst.ae ae_pair).and
    (Measure.quasiMeasurePreserving_snd.ae ae_pair)).mono fun θ h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem ofReal_nat_div (N : ℕ) {w : ℝ} (_hw : 0 < w) :
    ENNReal.ofReal ((N : ℝ) / w) = (N : ℝ≥0∞) * ENNReal.ofReal (1 / w) := by
  rw [div_eq_mul_one_div, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem hc_integral (hG : LossLaw G) (hn : 1 ≤ n) :
    Integrable (hc B n) Lu ∧ ∫ v, hc B n v ∂Lu = n * (B.g - B.α) := by
  have hφ := integral_phi (B := B) hG hn
  have hi : Integrable (fun v => phi B n v / B.δ) Lu := hφ.1.div_const _
  refine ⟨(integrable_const _).sub hi, ?_⟩
  unfold hc
  rw [integral_sub (integrable_const _) hi, integral_div, hφ.2]
  simp

theorem lint_Nhi (hG : LossLaw G) (hgood : Good B n) :
    ∫⁻ a, (Nhi B n a : ℝ≥0∞) ∂(Lu.prod Lu) = ENNReal.ofReal (n * (B.g - B.α)) := by
  rw [lintegral_prod (fun a => (Nhi B n a : ℝ≥0∞))
    (measurable_from_nat.comp measurable_Nhi).aemeasurable]
  have h1 : (fun v0 => ∫⁻ v1, (Nhi B n (v0, v1) : ℝ≥0∞) ∂Lu) =ᵐ[Lu]
      fun v0 => ENNReal.ofReal (hc B n v0) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun v0 hv0 => floor_avg (hc_nonneg hG hgood hv0)
  rw [lintegral_congr_ae h1, ← ofReal_integral_eq_lintegral_ofReal (hc_integral hG hgood.one_le).1
    ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => hc_nonneg hG hgood hv),
    (hc_integral hG hgood.one_le).2]

theorem lint_NT (hn : 1 ≤ n) :
    ∫⁻ a, (NT B n a.1 : ℝ≥0∞) ∂(Lu.prod Lu) = ENNReal.ofReal (n * (1 - B.g)) := by
  rw [lintegral_fst_prob Lu Lu (F := fun v => (NT B n v : ℝ≥0∞))
    (measurable_from_nat.comp measurable_NT)]
  have := ofReal_integral_eq_lintegral_ofReal (NT_integral (B := B) hn).1
    (ae_of_all _ fun v => Nat.cast_nonneg _)
  rw [(NT_integral hn).2] at this
  rw [this]
  congr 1; funext v; rw [ENNReal.ofReal_natCast]

theorem lint_Nlo (hG : LossLaw G) (hgood : Good B n) :
    ∫⁻ a, (Nlo B n a : ℝ≥0∞) ∂(Lu.prod Lu) = ENNReal.ofReal (n * B.α) := by
  have hn := hgood.one_le
  have hsum : (fun a => (Nlo B n a : ℝ≥0∞) + Nhi B n a + NT B n a.1) =ᵐ[Lu.prod Lu]
      fun _ => (n : ℝ≥0∞) := by
    refine ae_pair.mono fun a ha => ?_
    have h1 := mlow_le (B := B) hn ha.1
    have h2 := Nhi_le hG hgood ha.1 ha.2
    have : Nlo B n a + Nhi B n a + NT B n a.1 = n := by
      unfold Nlo NT; omega
    simp only
    exact_mod_cast this
  have hmlo : Measurable fun a => (Nlo B n a : ℝ≥0∞) := measurable_from_nat.comp measurable_Nlo
  have hmhi : Measurable fun a => (Nhi B n a : ℝ≥0∞) := measurable_from_nat.comp measurable_Nhi
  have htot := lintegral_congr_ae hsum
  have hmlohi : Measurable fun a => (Nlo B n a : ℝ≥0∞) + Nhi B n a := hmlo.add hmhi
  rw [lintegral_add_left hmlohi, lintegral_add_left hmlo, lint_Nhi hG hgood, lint_NT hn,
    lintegral_const, measure_univ, mul_one] at htot
  have hw : 0 ≤ B.g - B.α := by linarith [B.hαg]
  have hg : 0 ≤ 1 - B.g := by linarith [B.hg1]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hrhs : ENNReal.ofReal (n * B.α) + ENNReal.ofReal (n * (B.g - B.α)) +
      ENNReal.ofReal (n * (1 - B.g)) = (n : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_add (by have := B.hα0; positivity) (by positivity),
      ← ENNReal.ofReal_add (by have := B.hα0; positivity) (by positivity),
      ← ENNReal.ofReal_natCast]
    congr 1; ring
  rw [← hrhs, add_assoc, add_assoc] at htot
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top⟩)).1 htot

theorem lintegral_split3 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo 0 a, f u) + (∫⁻ u in Ioo a b, f u) + (∫⁻ u in Ioo b 1, f u) =
      ∫⁻ u in Ioo (0 : ℝ) 1, f u := by
  simp only [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
  rw [← lintegral_union measurableSet_Ioc (Set.disjoint_left.2 fun t h1 h2 => absurd h1.2
      (not_le.2 h2.1)), Ioc_union_Ioc_eq_Ioc ha hab,
    ← lintegral_union measurableSet_Ioc (Set.disjoint_left.2 fun t h1 h2 => absurd h1.2
      (not_le.2 h2.1)), Ioc_union_Ioc_eq_Ioc (ha.trans hab) hb]

/-- **Intensity of the configuration.** -/
theorem intensity (hG : LossLaw G) (hgood : Good B n) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, ∑ j ∈ Finset.range n, f (Z B n j θ) ∂ν4 = n * ∫⁻ u in Ioo (0 : ℝ) 1, f u := by
  have hn := hgood.one_le
  set A1 : ℝ → ℝ≥0∞ := fun v => ∑ j ∈ Finset.range n, if mlow B n v ≤ j then f ((v + j) / n) else 0
  set Φ2 : ℝ × ℕ → ℝ≥0∞ := fun p => ∑ k ∈ Finset.range p.2, f (hiPt B p.2 p.1 k)
  set Φ3 : ℝ × ℕ → ℝ≥0∞ := fun p => ∑ k ∈ Finset.range p.2, f (loPt B p.2 p.1 k)
  have hA1 : Measurable A1 := by
    show Measurable fun v : ℝ =>
      ∑ j ∈ Finset.range n, if mlow B n v ≤ j then f ((v + j) / n) else 0
    exact Finset.measurable_sum (f := fun (j : ℕ) (v : ℝ) =>
      if mlow B n v ≤ j then f ((v + j) / n) else 0) _ fun j _ => Measurable.ite
      (measurableSet_le measurable_mlow measurable_const) (hf.comp (by fun_prop)) measurable_const
  have hΦ2 : Measurable Φ2 := measurable_from_prod_countable_left fun N => by
    show Measurable fun v : ℝ => ∑ k ∈ Finset.range N, f (hiPt B N v k)
    exact Finset.measurable_sum (f := fun (k : ℕ) (v : ℝ) => f (hiPt B N v k)) _
      fun k _ => hf.comp (by simp only [hiPt]; fun_prop)
  have hΦ3 : Measurable Φ3 := measurable_from_prod_countable_left fun N => by
    show Measurable fun v : ℝ => ∑ k ∈ Finset.range N, f (loPt B N v k)
    exact Finset.measurable_sum (f := fun (k : ℕ) (v : ℝ) => f (loPt B N v k)) _
      fun k _ => hf.comp (by simp only [loPt]; fun_prop)
  have hB2 : Measurable fun θ : (ℝ × ℝ) × (ℝ × ℝ) => Φ2 (θ.2.1, Nhi B n θ.1) :=
    hΦ2.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_Nhi.comp measurable_fst))
  have hB3 : Measurable fun θ : (ℝ × ℝ) × (ℝ × ℝ) => Φ3 (θ.2.2, Nlo B n θ.1) :=
    hΦ3.comp ((measurable_snd.comp measurable_snd).prodMk (measurable_Nlo.comp measurable_fst))
  have hB1 : Measurable fun θ : (ℝ × ℝ) × (ℝ × ℝ) => A1 θ.1.1 :=
    hA1.comp (measurable_fst.comp measurable_fst)
  have hdec : (fun θ => ∑ j ∈ Finset.range n, f (Z B n j θ)) =ᵐ[ν4]
      fun θ => A1 θ.1.1 + Φ2 (θ.2.1, Nhi B n θ.1) + Φ3 (θ.2.2, Nlo B n θ.1) :=
    ae_box.mono fun θ h => sum_Z f θ (mlow_le hn h.1) (Nhi_le hG hgood h.1 h.2.1)
  have hB12 : Measurable fun θ : (ℝ × ℝ) × (ℝ × ℝ) => A1 θ.1.1 + Φ2 (θ.2.1, Nhi B n θ.1) :=
    hB1.add hB2
  rw [lintegral_congr_ae hdec, lintegral_add_left hB12, lintegral_add_left hB1]
  -- the tail block
  have I1 : ∫⁻ θ, A1 θ.1.1 ∂ν4 = n * ∫⁻ u in Ioo B.g 1, f u := by
    unfold ν4
    rw [lintegral_fst_prob _ _ (F := fun a : ℝ × ℝ => A1 a.1) (hA1.comp measurable_fst),
      lintegral_fst_prob _ _ hA1]
    have hae : A1 =ᵐ[Lu] fun v => ∑ j ∈ Finset.range n, (Ioi B.g).indicator f ((v + j) / n) := by
      refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv => Finset.sum_congr rfl
        fun i _ => ?_
      by_cases h : mlow B n v ≤ i
      · rw [if_pos h, indicator_of_mem (show (v + i) / n ∈ Ioi B.g from (mlow_iff hn hv i).1 h)]
      · rw [if_neg h, indicator_of_notMem
          (show (v + i) / n ∉ Ioi B.g from fun h' => h ((mlow_iff hn hv i).2 h'))]
    have hset : Ioi B.g ∩ Ioo (0 : ℝ) 1 = Ioo B.g 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨h3, _, h2⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (g_pos (B := B)).trans h1, h2⟩
    rw [lintegral_congr_ae hae, sys_intensity01 n (hf.indicator measurableSet_Ioi),
      lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hset]
  -- the high block
  have hw : 0 < B.g - B.α := by linarith [B.hαg]
  have I2 : ∫⁻ θ, Φ2 (θ.2.1, Nhi B n θ.1) ∂ν4 = n * ∫⁻ u in Ioo B.α B.g, f u := by
    unfold ν4
    rw [lintegral_prod _ hB2.aemeasurable]
    have hin : ∀ a : ℝ × ℝ, ∫⁻ b, Φ2 (b.1, Nhi B n a) ∂(Lu.prod Lu) =
        (Nhi B n a : ℝ≥0∞) * ENNReal.ofReal (1 / (B.g - B.α)) * ∫⁻ u in Ioo B.α B.g, f u := by
      intro a
      rw [lintegral_fst_prob _ _ (F := fun v => Φ2 (v, Nhi B n a))
        (hΦ2.comp (measurable_id.prodMk measurable_const))]
      have := sys_intensity (l := B.α) (w := B.g - B.α) hw (Nhi B n a) hf
      rw [show B.α + (B.g - B.α) = B.g by ring, ofReal_nat_div _ hw] at this
      exact this
    simp_rw [hin]
    have hN1 : Measurable fun a : ℝ × ℝ => (Nhi B n a : ℝ≥0∞) :=
      measurable_from_nat.comp measurable_Nhi
    have hN2 : Measurable fun a : ℝ × ℝ =>
        (Nhi B n a : ℝ≥0∞) * ENNReal.ofReal (1 / (B.g - B.α)) := hN1.mul_const _
    rw [lintegral_mul_const _ hN2, lintegral_mul_const _ hN1, lint_Nhi hG hgood,
      ← ENNReal.ofReal_mul (by have := B.hα0; positivity)]
    congr 1
    rw [show (n : ℝ) * (B.g - B.α) * (1 / (B.g - B.α)) = n by field_simp, ENNReal.ofReal_natCast]
  -- the low block
  have I3 : ∫⁻ θ, Φ3 (θ.2.2, Nlo B n θ.1) ∂ν4 = n * ∫⁻ u in Ioo 0 B.α, f u := by
    unfold ν4
    rw [lintegral_prod _ hB3.aemeasurable]
    have hin : ∀ a : ℝ × ℝ, ∫⁻ b, Φ3 (b.2, Nlo B n a) ∂(Lu.prod Lu) =
        (Nlo B n a : ℝ≥0∞) * ENNReal.ofReal (1 / B.α) * ∫⁻ u in Ioo 0 B.α, f u := by
      intro a
      rw [lintegral_snd_prob _ _ (F := fun v => Φ3 (v, Nlo B n a))
        (hΦ3.comp (measurable_id.prodMk measurable_const))]
      have := sys_intensity (l := 0) (w := B.α) B.hα0 (Nlo B n a) hf
      rw [zero_add, ofReal_nat_div _ B.hα0] at this
      exact this
    simp_rw [hin]
    have hN1 : Measurable fun a : ℝ × ℝ => (Nlo B n a : ℝ≥0∞) :=
      measurable_from_nat.comp measurable_Nlo
    have hN2 : Measurable fun a : ℝ × ℝ =>
        (Nlo B n a : ℝ≥0∞) * ENNReal.ofReal (1 / B.α) := hN1.mul_const _
    rw [lintegral_mul_const _ hN2, lintegral_mul_const _ hN1, lint_Nlo hG hgood,
      ← ENNReal.ofReal_mul (by have := B.hα0; positivity)]
    congr 1
    rw [show (n : ℝ) * B.α * (1 / B.α) = n by field_simp [B.hα0.ne'], ENNReal.ofReal_natCast]
  rw [I1, I2, I3, ← lintegral_split3 B.hα0.le B.hαg.le B.hg1 f]
  ring

end MixEng

#print axioms MixEng.sum_bound
#print axioms MixEng.intensity
