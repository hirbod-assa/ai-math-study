/-
MixSThresh (opus/mixS, 12 Dec 2026): from the main estimate to the quantitative form `QuantS`
(APPROACH/proofs/dep.tex, Lemma depP:mix:sharp-thmS), given an absorber.

* `eventually_lin`, `eventually_sqrt`: the conditions (n1)-(n5) hold for all large `n`
  (document: "their left sides grow linearly in n, the competing terms like √n").
* `AbsorberData G ε`: a measure `A ≤ G` concentrated on `[0, L_0]` with the abstract core property,
  `G((-∞,L_0]) > 0` and `m_ref > 0` (document: the absorber chosen in case (N1) or (N2), Remark
  depP:mix:sharp-rem-order steps (1)-(2)).
* `quantS_of_absorber`: if for every `ε > 0` there is absorber data, then `MixS.QuantS P G K` holds
  (`η_0 = min(m_ref/2, μ/4)`, `R_1 = m_ref (max(0, R* + 1 + 2 L_0 |d|_∞) + 1)/a_min`).
  The statement `MixS.QuantS` is the one of haiku/mixS/MixSMain.lean, unchanged (file MixSQuant.lean).
-/
import MixSMainD
import MixSQuant

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

theorem eventually_lin (a b c : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, b * Real.sqrt n + c ≤ a * n := by
  set T := (|b| + |c| + 1) / a with hT
  obtain ⟨N, hN⟩ := exists_nat_ge (T ^ 2 + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : T ^ 2 + 1 ≤ n := hN.trans (by exact_mod_cast hn)
  have hT0 : 0 ≤ T := div_nonneg (by positivity) ha.le
  set s := Real.sqrt n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt (by linarith [sq_nonneg T])
  have hsT : T ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hs1 : 1 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg T])
  have haT : |b| + |c| + 1 ≤ a * s := by
    have : a * T = |b| + |c| + 1 := by rw [hT]; field_simp
    nlinarith
  rw [← hs2]
  have hb : b * s ≤ |b| * s := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
  have hc : c ≤ |c| := le_abs_self c
  nlinarith [abs_nonneg b, abs_nonneg c]

theorem eventually_sqrt (a c : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, c ≤ a * Real.sqrt n := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((|c| / a) ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : |c| / a ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (hN.trans (by exact_mod_cast hn))
  have : |c| ≤ a * Real.sqrt n := by rwa [div_le_iff₀ ha, mul_comm] at h1
  exact (le_abs_self c).trans this

/-- the `n`-independent hypotheses of the main estimate -/
structure MEH0 (P : MEP) : Prop where
  hG : LossLaw P.G
  hK0 : 0 < P.K
  hK : ∀ x, 0 ≤ x → x ^ 2 * surv P.G x ≤ P.K
  hL0 : 0 < P.L0
  hpL0 : 0 < P.G.real (Iic P.L0)
  hmref : 0 < P.mref
  hR1 : 0 < P.R1
  hR1a : P.Rs + 1 + 2 * P.L0 * P.dinv ≤ P.R1 * P.amin / P.mref
  hamin : 0 < P.amin
  hdinv : 0 ≤ P.dinv
  hη0 : 0 < P.η
  hηm : P.η < P.mref / 2
  hημ : P.η < P.μ / 4
  hpη : 0 < P.G.real (Iic P.η)
  hC : 0 < P.C
  hC1 : 2 * P.K / P.G.real (Iic P.η) ≤ P.C ^ 2
  hC2 : 4 * P.K ≤ P.C ^ 2

/-- (n1)-(n5) hold for all large `n` -/
theorem MEH0.eventually {P : MEP} (H : MEH0 P) : ∀ᶠ k : ℕ in atTop, MEH { P with n := k } := by
  have hμ : 0 < mean P.G := H.hG.pos
  have hmr := H.hmref
  have ha := H.hamin
  have hC := H.hC
  have hCa : 0 < P.C - 2 * P.K / P.C := by
    have : 2 * P.K / P.C ≤ P.C / 2 := by
      rw [div_le_iff₀ hC]; nlinarith [H.hC2]
    linarith
  have e1 := eventually_sqrt P.C P.L0 hC
  have e2 := eventually_lin (mean P.G / 2) P.C 0 (by positivity)
  have e3 := eventually_sqrt (P.C - 2 * P.K / P.C) (mean P.G) hCa
  have e4 := eventually_lin (P.mref * P.amin / (2 * mean P.G)) (2 * P.C * P.dinv)
    (P.Rs + 1 + P.mref * P.amin / (2 * mean P.G)) (by positivity)
  have e5 := eventually_lin (P.amin / 2) (2 * P.C * P.dinv) (P.Rs + 1) (by positivity)
  have e6 := eventually_lin (mean P.G / 4) 0 (P.K / mean P.G + P.R1) (by positivity)
  have e7 := eventually_lin (P.mref / 2) 0 (P.R1 + P.mref / 2) (by positivity)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, eventually_ge_atTop 2] with k h1 h2 h3 h4 h5 h6 h7 hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  have hsk2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by linarith)
  refine ⟨H.hG, H.hK0, H.hK, H.hL0, H.hpL0, H.hmref, H.hR1, H.hR1a, H.hamin, H.hdinv, H.hη0, H.hηm,
    H.hημ, H.hpη, H.hC, H.hC1, H.hC2, hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show P.L0 ≤ P.C * Real.sqrt k; exact h1
  · show P.C * Real.sqrt k ≤ k * mean P.G / 2; nlinarith
  · show mean P.G + 2 * P.K * k / (P.C * Real.sqrt k) ≤ P.C * Real.sqrt k
    have e : 2 * P.K * k / (P.C * Real.sqrt k) = 2 * P.K / P.C * Real.sqrt k := by
      have hCne : P.C ≠ 0 := hC.ne'
      rw [div_eq_iff (by positivity)]
      calc 2 * P.K * k = 2 * P.K * (Real.sqrt k * Real.sqrt k) * (P.C / P.C) := by
            rw [div_self hCne, Real.mul_self_sqrt (by linarith)]; ring
        _ = 2 * P.K / P.C * Real.sqrt k * (P.C * Real.sqrt k) := by ring
    rw [e]; nlinarith
  · show P.Rs ≤ ((k : ℝ) - 1) * (P.mref / (2 * mean P.G)) * P.amin - 1 - 2 * (P.C * Real.sqrt k) * P.dinv
    have e : ((k : ℝ) - 1) * (P.mref / (2 * mean P.G)) * P.amin =
        P.mref * P.amin / (2 * mean P.G) * k - P.mref * P.amin / (2 * mean P.G) := by ring
    rw [e]; nlinarith
  · show P.Rs ≤ (k : ℝ) * (1 / 2) * P.amin - 1 - 2 * (P.C * Real.sqrt k) * P.dinv
    nlinarith
  · show P.K / mean P.G + P.R1 ≤ k * mean P.G / 4; nlinarith
  · show P.R1 ≤ ((k : ℝ) - 1) * P.mref / 2; nlinarith

/-- `K > 0` for every bound `K` of `x² Ḡ(x)` of a law with positive mean -/
theorem K_pos {G : Measure ℝ} (hG : LossLaw G) {K : ℝ} (hK : ∀ x, 0 ≤ x → x ^ 2 * surv G x ≤ K) :
    0 < K := by
  have := hG.prob
  have h0 := stop_eq hG 0
  have h1 : ∫ x, max (x - 0) 0 ∂G = mean G := by
    rw [mean]; refine integral_congr_ae ?_
    filter_upwards [hG.ae_nonneg] with x hx
    simp [max_eq_left hx]
  rw [h1] at h0
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), surv G t := h0 ▸ hG.pos
  by_contra hK0
  push Not at hK0
  have hz : ∀ t ∈ Ioi (0 : ℝ), surv G t = 0 := by
    intro t ht
    have h2 := hK t (le_of_lt ht)
    have h3 : 0 ≤ t ^ 2 * surv G t := mul_nonneg (sq_nonneg _) (surv_nonneg _)
    have h4 : t ^ 2 * surv G t = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) (ne_of_gt ht)
    · exact h
  rw [setIntegral_congr_fun measurableSet_Ioi hz, integral_zero] at hpos
  exact lt_irrefl _ hpos

/-- absorber data for `G` and `ε` -/
structure AbsorberData (G : Measure ℝ) (ε : ℝ) where
  A : Measure ℝ
  L0 : ℝ
  Rs : ℝ
  amin : ℝ
  dinv : ℝ
  hAG : A ≤ G
  hAL : A (Ioi L0) = 0
  core : CoreProp A ε Rs amin dinv L0
  hL0 : 0 < L0
  hpL0 : 0 < G.real (Iic L0)
  hmref : 0 < ∫ y, y ∂(nrm G L0)
  hamin : 0 < amin
  hdinv : 0 ≤ dinv

theorem real_Icc_eq {G : Measure ℝ} (hG : LossLaw G) (η : ℝ) : G.real (Icc 0 η) = G.real (Iic η) := by
  rw [← Ici_inter_Iic, inter_comm, measureReal_def, measureReal_def,
    measure_inter_conull (by rw [compl_Ici]; exact hG.nonneg)]

/-- **QuantS from absorbers.** -/
theorem quantS_of_absorber {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    (ha : EqAtomless.Atomless Pr) {G : Measure ℝ} (hG : LossLaw G) {K : ℝ}
    (hK : ∀ x, 0 ≤ x → x ^ 2 * surv G x ≤ K) (H1 : ∀ η : ℝ, 0 < η → 0 < G (Icc 0 η))
    (habs : ∀ ε : ℝ, 0 < ε → Nonempty (AbsorberData G ε)) : QuantS Pr G K := by
  have := hG.prob
  intro ε hε
  obtain ⟨D⟩ := habs ε hε
  set mref := ∫ y, y ∂(nrm G D.L0) with hmref
  set R1 := mref * (max 0 (D.Rs + 1 + 2 * D.L0 * D.dinv) + 1) / D.amin with hR1
  have hmr := D.hmref
  have hμ := hG.pos
  have ham := D.hamin
  have hR1pos : 0 < R1 := by
    rw [hR1]; have := le_max_left 0 (D.Rs + 1 + 2 * D.L0 * D.dinv); positivity
  refine ⟨min (mref / 2) (mean G / 4), lt_min (by positivity) (by positivity), R1, hR1pos.le, ?_⟩
  intro η hη0 hηlt C hC hCC
  have hpη : 0 < G.real (Iic η) := by
    rw [← real_Icc_eq hG, measureReal_def]
    exact ENNReal.toReal_pos (H1 η hη0).ne' (measure_ne_top _ _)
  have hCC' : max (2 * K / G.real (Iic η)) (4 * K) ≤ C ^ 2 := by rwa [real_Icc_eq hG] at hCC
  let P : MEP := ⟨G, K, D.L0, η, C, R1, D.Rs, D.amin, D.dinv, 0⟩
  have H0 : MEH0 P := by
    refine ⟨hG, K_pos hG hK, hK, D.hL0, D.hpL0, D.hmref, hR1pos, ?_, D.hamin, D.hdinv, hη0,
      lt_of_lt_of_le hηlt (min_le_left _ _), lt_of_lt_of_le hηlt (min_le_right _ _), hpη, hC,
      (le_max_left _ _).trans hCC', (le_max_right _ _).trans hCC'⟩
    show D.Rs + 1 + 2 * D.L0 * D.dinv ≤ R1 * D.amin / mref
    rw [hR1]
    have hmr' : mref ≠ 0 := ne_of_gt hmr
    have e : mref * (max 0 (D.Rs + 1 + 2 * D.L0 * D.dinv) + 1) / D.amin * D.amin / mref =
        max 0 (D.Rs + 1 + 2 * D.L0 * D.dinv) + 1 := by field_simp
    rw [e]; linarith [le_max_right 0 (D.Rs + 1 + 2 * D.L0 * D.dinv)]
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 H0.eventually
  refine ⟨n0, fun n hn => ⟨b_le_Delta ha hG n, ?_⟩⟩
  have HH := hn0 n hn
  have hfl := HH.main_floor D.hAG D.hAL D.core ha
  have hW := le_W hG n hfl
  change (n : ℝ) * mean G - b G n - ε - 4 * K / ((n : ℝ) * mean G ^ 2 * (1 - K / C ^ 2)) *
    (b G n + ((n : ℝ) - 1) * η + R1) ≤ W Pr G n at hW
  unfold Delta
  linarith

end MixSO

#print axioms MixSO.quantS_of_absorber
