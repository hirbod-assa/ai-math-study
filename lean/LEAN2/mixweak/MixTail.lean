/-
MixTail (mixweak, 11 Dec 2026): Steps 1-4 of the proof of Lemma depP:mix:weak-engine
(APPROACH/proofs/dep.tex) as functions of the tail phase v = V_0 in (0,1).

* tail block: the systematic points (v+i)/n (i < n) above g; `mlow v` = number of points <= g,
  so the kept points are the indices i >= mlow v (`mlow_iff`); `NT` = their number, `T` = the sum of
  their Q-values (document: N_T, S_T).
* `Y = T - mu_lo NT`, `EY = E Y`, `t = E (Y - EY - M)_+`, `phi = min(Y - EY, M) + t`, with M = n Gamma/2
  (the document's choice M = n Gamma/2 in Lemma depP:mix:weak-cor), and `h = n p_hi - phi/delta`
  (document: Steps 2-4).
Main facts: E phi = 0 (`integral_phi`), the bounds on phi, and t <= n E(X - (M - mu_lo))_+
(`t_le`, document (weak-tbound)).
-/
import MixQuant

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixEng
open MixWeak MixSys

variable {G : Measure ℝ} (B : Bands G) (n : ℕ)

/-- number of tail-phase points `(v+i)/n` that are `≤ g` -/
noncomputable def mlow (v : ℝ) : ℕ := ⌊(n : ℝ) * B.g + 1 - v⌋₊

noncomputable def NT (v : ℝ) : ℕ := n - mlow B n v

noncomputable def T (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, if mlow B n v ≤ i then Q G ((v + i) / n) else 0

noncomputable def Y (v : ℝ) : ℝ := T B n v - B.mlo * NT B n v

noncomputable def EY : ℝ := n * B.eT - B.mlo * (n * (1 - B.g))

noncomputable def Mc : ℝ := n * B.Γ / 2

noncomputable def tc : ℝ := ∫ v in Ioo (0 : ℝ) 1, max (Y B n v - EY B n - Mc B n) 0

noncomputable def phi (v : ℝ) : ℝ := min (Y B n v - EY B n) (Mc B n) + tc B n

noncomputable def hc (v : ℝ) : ℝ := n * (B.g - B.α) - phi B n v / B.δ

variable {B n}

theorem g_pos : 0 < B.g := B.hα0.trans B.hαg

theorem mlow_iff (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (i : ℕ) :
    mlow B n v ≤ i ↔ B.g < (v + i) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have ha : 0 ≤ (n : ℝ) * B.g + 1 - v := by
    have := mul_nonneg hn'.le (g_pos (B := B)).le; linarith [hv.2]
  rw [mlow, ← Nat.lt_succ_iff, Nat.floor_lt ha, lt_div_iff₀ hn']
  push_cast
  constructor <;> intro h <;> linarith

theorem mlow_le (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : mlow B n v ≤ n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have ha : 0 ≤ (n : ℝ) * B.g + 1 - v := by
    have := mul_nonneg hn'.le (g_pos (B := B)).le; linarith [hv.2]
  rw [mlow, ← Nat.lt_succ_iff, Nat.floor_lt ha]
  push_cast
  have := mul_le_mul_of_nonneg_left B.hg1 hn'.le
  linarith [hv.1]

theorem mlow_gt (v : ℝ) : (n : ℝ) * B.g - v < mlow B n v := by
  have := Nat.lt_floor_add_one ((n : ℝ) * B.g + 1 - v)
  rw [mlow]; linarith

theorem mlow_le' {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : (mlow B n v : ℝ) ≤ n * B.g + 1 - v := by
  apply Nat.floor_le
  have := mul_nonneg (Nat.cast_nonneg n) (g_pos (B := B)).le; linarith [hv.2]

theorem NT_cast (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    (NT B n v : ℝ) = n - mlow B n v := by
  rw [NT, Nat.cast_sub (mlow_le hn hv)]

theorem NT_lt (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    (NT B n v : ℝ) < n * (1 - B.g) + 1 := by
  rw [NT_cast hn hv]; have := mlow_gt (B := B) (n := n) v; linarith [hv.2]

theorem NT_gt (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    n * (1 - B.g) - 1 < (NT B n v : ℝ) := by
  rw [NT_cast hn hv]; have := mlow_le' (B := B) (n := n) hv; linarith [hv.1]

theorem measurable_mlow : Measurable (mlow B n) :=
  (by fun_prop : Measurable fun v : ℝ => (n : ℝ) * B.g + 1 - v).nat_floor

theorem measurable_T : Measurable (T B n) := by
  unfold T
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_le measurable_mlow measurable_const) (Q_meas.comp (by fun_prop)) measurable_const

theorem measurable_NT : Measurable (NT B n) :=
  (measurable_from_nat (f := fun m : ℕ => n - m)).comp measurable_mlow

theorem measurable_Y : Measurable (Y B n) := by
  unfold Y
  exact measurable_T.sub (measurable_const.mul (measurable_from_nat.comp measurable_NT))

/-- on the phase interval, `T` and `NT` are systematic sums of indicator functions -/
theorem T_eq (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    T B n v = ∑ i ∈ Finset.range n, (Ioi B.g).indicator (Q G) ((v + i) / n) := by
  unfold T
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : mlow B n v ≤ i
  · rw [if_pos h, indicator_of_mem (show (v + i) / n ∈ Ioi B.g from (mlow_iff hn hv i).1 h)]
  · rw [if_neg h, indicator_of_notMem (show (v + i) / n ∉ Ioi B.g from fun h' => h ((mlow_iff hn hv i).2 h'))]

theorem NT_eq (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    (NT B n v : ℝ) = ∑ i ∈ Finset.range n, (Ioi B.g).indicator (fun _ => (1 : ℝ)) ((v + i) / n) := by
  have h1 : ∑ i ∈ Finset.range n, (Ioi B.g).indicator (fun _ => (1 : ℝ)) ((v + i) / n) =
      ∑ i ∈ Finset.range n, if mlow B n v ≤ i then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : mlow B n v ≤ i
    · rw [if_pos h, indicator_of_mem (show (v + i) / n ∈ Ioi B.g from (mlow_iff hn hv i).1 h)]
    · rw [if_neg h, indicator_of_notMem (show (v + i) / n ∉ Ioi B.g from fun h' => h ((mlow_iff hn hv i).2 h'))]
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.range n).filter (fun i => mlow B n v ≤ i) = Finset.Ico (mlow B n v) n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico, NT]

theorem setIntegral_tail (hG : LossLaw G) :
    ∫ x in Ioo (0 : ℝ) 1, (Ioi B.g).indicator (Q G) x = B.eT := by
  rw [setIntegral_indicator measurableSet_Ioi]
  have : Ioo (0 : ℝ) 1 ∩ Ioi B.g = Ioo B.g 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨(g_pos (B := B)).trans h1, h2⟩, h1⟩
  rw [this, Bands.eT, intervalIntegral.integral_of_le B.hg1, integral_Ioc_eq_integral_Ioo]

theorem setIntegral_tail1 :
    ∫ x in Ioo (0 : ℝ) 1, (Ioi B.g).indicator (fun _ => (1 : ℝ)) x = 1 - B.g := by
  rw [setIntegral_indicator measurableSet_Ioi]
  have : Ioo (0 : ℝ) 1 ∩ Ioi B.g = Ioo B.g 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨(g_pos (B := B)).trans h1, h2⟩, h1⟩
  rw [this, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [B.hg1])]

theorem T_integral (hG : LossLaw G) (hn : 1 ≤ n) :
    Integrable (T B n) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ∫ v in Ioo (0 : ℝ) 1, T B n v = n * B.eT := by
  have hs := sys_mean (F := (Ioi B.g).indicator (Q G))
    (fun x => indicator_nonneg (fun y _ => Q_nonneg hG y) x)
    (Q_meas.indicator measurableSet_Ioi) ((Q_integrableOn hG).indicator measurableSet_Ioi) n
  have hae : T B n =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun v => ∑ i ∈ Finset.range n, (Ioi B.g).indicator (Q G) ((v + i) / n) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun v hv => T_eq hn hv
  refine ⟨hs.1.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, hs.2, setIntegral_tail hG]

theorem NT_integral (hn : 1 ≤ n) :
    Integrable (fun v => (NT B n v : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ∫ v in Ioo (0 : ℝ) 1, (NT B n v : ℝ) = n * (1 - B.g) := by
  have hs := sys_mean (F := (Ioi B.g).indicator (fun _ => (1 : ℝ)))
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (measurable_const.indicator measurableSet_Ioi)
    ((integrableOn_const (by simp [Real.volume_Ioo])).indicator measurableSet_Ioi) n
  have hae : (fun v => (NT B n v : ℝ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun v => ∑ i ∈ Finset.range n, (Ioi B.g).indicator (fun _ => (1 : ℝ)) ((v + i) / n) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun v hv => NT_eq hn hv
  refine ⟨hs.1.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, hs.2, setIntegral_tail1]

theorem Y_integrable (hG : LossLaw G) (hn : 1 ≤ n) :
    Integrable (Y B n) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (T_integral hG hn).1.sub ((NT_integral hn).1.const_mul _)

theorem Y_integral (hG : LossLaw G) (hn : 1 ≤ n) :
    ∫ v in Ioo (0 : ℝ) 1, Y B n v = EY B n := by
  unfold Y EY
  rw [integral_sub (T_integral hG hn).1 ((NT_integral hn).1.const_mul _), integral_const_mul,
    (T_integral hG hn).2, (NT_integral hn).2]

theorem tc_nonneg : 0 ≤ tc B n := integral_nonneg fun _ => le_max_right _ _

theorem integral_phi (hG : LossLaw G) (hn : 1 ≤ n) :
    Integrable (phi B n) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ∫ v in Ioo (0 : ℝ) 1, phi B n v = 0 := by
  have hY := Y_integrable (B := B) hG hn
  have h1 : Integrable (fun v => Y B n v - EY B n) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hY.sub (integrable_const _)
  have h2 : Integrable (fun v => max (Y B n v - EY B n - Mc B n) 0)
      (volume.restrict (Ioo (0 : ℝ) 1)) := (h1.sub (integrable_const _)).pos_part
  have he : phi B n = fun v => (Y B n v - EY B n) - max (Y B n v - EY B n - Mc B n) 0 + tc B n := by
    funext v; unfold phi
    rcases le_total (Y B n v - EY B n) (Mc B n) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have h12 : Integrable (fun v => (Y B n v - EY B n) - max (Y B n v - EY B n - Mc B n) 0)
      (volume.restrict (Ioo (0 : ℝ) 1)) := h1.sub h2
  have i1 := integral_add h12 (integrable_const (tc B n))
  have i2 := integral_sub h1 h2
  have i3 := integral_sub hY (integrable_const (EY B n))
  rw [he]
  refine ⟨h12.add (integrable_const _), ?_⟩
  show ∫ v in Ioo (0 : ℝ) 1, ((Y B n v - EY B n) - max (Y B n v - EY B n - Mc B n) 0 + tc B n) = 0
  rw [i1, i2, i3, Y_integral hG hn]
  simp [tc, Real.volume_Ioo]

/-- `Y - EY ≥ -(n e_T + μ_lo)` -/
theorem Y_lower (hG : LossLaw G) (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    -(n * B.eT + B.mlo) ≤ Y B n v - EY B n := by
  have hT : 0 ≤ T B n v :=
    Finset.sum_nonneg fun i _ => by split_ifs; exacts [Q_nonneg hG _, le_rfl]
  have hN := NT_lt (B := B) hn hv
  have hm := B.mlo_nonneg hG
  unfold Y EY
  nlinarith

/-- `Y - EY ≤ Q(top point) + μ_lo` -/
theorem Y_upper (hG : LossLaw G) (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    Y B n v - EY B n ≤ Q G ((v + (n - 1 : ℕ)) / n) + B.mlo := by
  have hT := sys_tail (Q := Q G) n (mlow B n v) hn hv (g_pos (B := B)).le B.hg1
    (mlow_iff hn hv) Q_mono (Q_nonneg hG) (Q_ii hG 0 1)
  have hN := NT_gt (B := B) hn hv
  have hm := B.mlo_nonneg hG
  unfold Y EY
  rw [← T] at hT
  unfold Bands.eT
  nlinarith

theorem phi_lower (hG : LossLaw G) (hn : 1 ≤ n) (hM : 0 ≤ Mc B n) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) : -(n * B.eT + B.mlo) ≤ phi B n v := by
  have h1 := Y_lower (B := B) hG hn hv
  have h2 : 0 ≤ n * B.eT + B.mlo :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (B.eT_nonneg hG)) (B.mlo_nonneg hG)
  unfold phi
  have := tc_nonneg (B := B) (n := n)
  rcases le_total (Y B n v - EY B n) (Mc B n) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem phi_upper (v : ℝ) : phi B n v ≤ Mc B n + tc B n := by
  unfold phi; linarith [min_le_right (Y B n v - EY B n) (Mc B n)]

/-- `t ≤ n E(X - c)_+` with `c = M - μ_lo` -/
theorem tc_le (hG : LossLaw G) (hn : 1 ≤ n) :
    tc B n ≤ n * ∫ x, max (x - (Mc B n - B.mlo)) 0 ∂G := by
  set c := Mc B n - B.mlo
  set F : ℝ → ℝ := fun u => max (Q G u - c) 0
  have hF0 : ∀ x, 0 ≤ F x := fun x => le_max_right _ _
  have hFm : Measurable F := (Q_meas.sub_const c).max measurable_const
  have hFi : IntegrableOn F (Ioo (0 : ℝ) 1) := ((Q_integrableOn hG).sub (integrableOn_const
    (by simp [Real.volume_Ioo]))).pos_part
  have hs := sys_mean hF0 hFm hFi n
  have hY := Y_integrable (B := B) hG hn
  have h2 : Integrable (fun v => max (Y B n v - EY B n - Mc B n) 0)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((hY.sub (integrable_const _)).sub (integrable_const _)).pos_part
  have hle : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      max (Y B n v - EY B n - Mc B n) 0 ≤ ∑ i ∈ Finset.range n, F ((v + i) / n) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_
    have hu := Y_upper (B := B) hG hn hv
    have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.2 (by omega)
    have hsingle := Finset.single_le_sum (f := fun i : ℕ => F ((v + i) / n))
      (fun i _ => hF0 _) hmem
    refine le_trans ?_ hsingle
    exact max_le_max (by simp only [c]; linarith) le_rfl
  have := integral_mono_ae h2 hs.1 hle
  rw [hs.2] at this
  unfold tc
  have hQ : ∫ x in Ioo (0 : ℝ) 1, F x = ∫ x, max (x - c) 0 ∂G :=
    integral_Q_comp hG (f := fun x => max (x - c) 0) ((measurable_id.sub_const c).max measurable_const)
  rw [hQ] at this
  exact this

end MixEng

#print axioms MixEng.integral_phi
#print axioms MixEng.tc_le
#print axioms MixEng.phi_lower
