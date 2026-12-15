/-
MixSMainB (opus/mixS, 12 Dec 2026): the rest laws of the main estimate (APPROACH/proofs/dep.tex,
Lemma depP:mix:sharp-propM, Step 2).

All data of one application of the main estimate are bundled in `MEP` (the law `G`, the absorber
constants `Rs, amin, dinv`, `L_0`, `R_1`, `η`, `C`, `K` and `n`), and the hypotheses (a)-(e) and
(n1)-(n5) of the document in `MEH`.  Differences from the document's (n1)-(n5): (n1) is stated with
`x_0 = 0` (the main estimate is applied to `G` itself, see MixSMainC); (n2) is stated in the
equivalent form `μ + 2Kn/L_1 ≤ L_1` (`L_1 = C√n`); (n3) and (n4) use the threshold form of the
abstract core lemma (`Rs ≤ m t a_min - 1 - 2 L dinv`), which is the document's condition (sharp-eq-T3cond)
with `a'_j ≥ t a_min`.

For a jackpot value `x` the rest law is the mixture `Rest x = cS x · S_η + cB x · Body + cR x · R_ref`
with mean `τ'(x) = max(τ(x), η' + R_1/(n-1))`, `τ(x) = (nμ_n - min(max(x, L_1), nμ))/(n-1)`
(document: `r_x/(n-1)`, cases (i), (ii), (iii); cases (ii) and (iii) are merged by the `max`; the
clamp `max(x, L_1)` only affects `x ≤ L_1`, which carries no jackpot mass).
-/
import MixSMainA

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

/-- the data of one application of the main estimate -/
structure MEP where
  G : Measure ℝ
  K : ℝ
  L0 : ℝ
  η : ℝ
  C : ℝ
  R1 : ℝ
  Rs : ℝ
  amin : ℝ
  dinv : ℝ
  n : ℕ

namespace MEP
variable (P : MEP)

noncomputable def μ : ℝ := mean P.G
noncomputable def L1 : ℝ := P.C * Real.sqrt P.n
noncomputable def m : ℝ := (P.n : ℝ) - 1
noncomputable def η' : ℝ := ∫ y, y ∂(nrm P.G P.η)
noncomputable def mref : ℝ := ∫ y, y ∂(nrm P.G P.L0)
noncomputable def mB : ℝ := ∫ y, y ∂(nrm P.G P.L1)
noncomputable def μn : ℝ := mun P.G P.n
noncomputable def τ (x : ℝ) : ℝ := ((P.n : ℝ) * P.μn - min (max x P.L1) (P.n * P.μ)) / P.m
noncomputable def τ0 : ℝ := P.η' + P.R1 / P.m
noncomputable def τ' (x : ℝ) : ℝ := max (P.τ x) P.τ0
noncomputable def w (x : ℝ) : ℝ :=
  if P.mref < P.τ' x then (P.τ' x - P.η') / (P.mB - P.η') else (P.τ' x - P.η') / (P.mref - P.η')
noncomputable def cS (x : ℝ) : ℝ := 1 - P.w x
noncomputable def cB (x : ℝ) : ℝ := if P.mref < P.τ' x then P.w x else 0
noncomputable def cR (x : ℝ) : ℝ := if P.mref < P.τ' x then 0 else P.w x
/-- the rest law for the jackpot value `x` -/
noncomputable def Rest (x : ℝ) : Measure ℝ :=
  ENNReal.ofReal (P.cS x) • nrm P.G P.η + ENNReal.ofReal (P.cB x) • nrm P.G P.L1 +
    ENNReal.ofReal (P.cR x) • nrm P.G P.L0
/-- its support bound -/
noncomputable def Lx (x : ℝ) : ℝ := if P.mref < P.τ' x then P.L1 else P.L0
/-- the waste `ρ_x` -/
noncomputable def waste (x : ℝ) : ℝ := P.m * (P.τ' x - P.τ x)

end MEP

/-- the hypotheses of the main estimate -/
structure MEH (P : MEP) : Prop where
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
  hn : 2 ≤ P.n
  n1a : P.L0 ≤ P.L1
  n1b : P.L1 ≤ P.n * P.μ / 2
  n2 : P.μ + 2 * P.K * P.n / P.L1 ≤ P.L1
  n3 : P.Rs ≤ P.m * (P.mref / (2 * P.μ)) * P.amin - 1 - 2 * P.L1 * P.dinv
  n4 : P.Rs ≤ P.n * (1 / 2) * P.amin - 1 - 2 * P.L1 * P.dinv
  n5a : P.K / P.μ + P.R1 ≤ P.n * P.μ / 4
  n5b : P.R1 ≤ P.m * P.mref / 2

namespace MEH
variable {P : MEP} (H : MEH P)
include H

theorem μpos : 0 < P.μ := H.hG.pos
theorem mpos : 0 < P.m := by
  have : (2 : ℝ) ≤ P.n := by exact_mod_cast H.hn
  unfold MEP.m; linarith
theorem npos : (0 : ℝ) < P.n := by
  have h : (2 : ℝ) ≤ P.n := (by exact_mod_cast H.hn)
  linarith
theorem m_le_n : P.m ≤ P.n := by unfold MEP.m; linarith
theorem L1pos : 0 < P.L1 := H.hL0.trans_le H.n1a
theorem L0η : P.η ≤ P.L0 := by
  have := H.hηm
  have h2 : P.mref ≤ P.L0 := (nrm_blaw H.hG H.hpL0).mean_le
  have := H.hmref
  linarith

theorem pL1 : 0 < P.G.real (Iic P.L1) := by
  have := H.hG.prob
  exact H.hpL0.trans_le (measureReal_mono (Iic_subset_Iic.2 H.n1a) (measure_ne_top _ _))

theorem pη_le_pL0 : P.G.real (Iic P.η) ≤ P.G.real (Iic P.L0) := by
  have := H.hG.prob
  exact measureReal_mono (Iic_subset_Iic.2 H.L0η) (measure_ne_top _ _)

theorem blawS : BLaw (nrm P.G P.η) P.η := nrm_blaw H.hG H.hpη
theorem blawR : BLaw (nrm P.G P.L0) P.L0 := nrm_blaw H.hG H.hpL0
theorem blawB : BLaw (nrm P.G P.L1) P.L1 := nrm_blaw H.hG H.pL1

theorem η'_nonneg : 0 ≤ P.η' := H.blawS.mean_nonneg
theorem η'_le : P.η' ≤ P.η := H.blawS.mean_le
theorem η'_lt : P.η' < P.mref := by have := H.η'_le; have := H.hηm; have := H.hmref; linarith
theorem mref_le : P.mref ≤ P.μ := nrm_mean_le H.hG H.hpL0
theorem mB_le : P.mB ≤ P.μ := nrm_mean_le H.hG H.pL1
theorem mB_ge : P.μ - 2 * P.K / P.L1 ≤ P.mB := nrm_mean_ge H.hK H.hG H.L1pos H.pL1

theorem μn_le : P.μn ≤ P.μ := by
  have := H.hG.prob
  unfold MEP.μn mun MEP.μ mean
  exact integral_mono (H.hG.integrable.inf (integrable_const _)) H.hG.integrable
    fun x => min_le_left _ _

theorem b_le' : b P.G P.n ≤ P.K / P.μ := b_le H.hK H.hG (by have := H.hn; omega)

theorem nμn : (P.n : ℝ) * P.μn = P.n * P.μ - b P.G P.n := mun_eq H.hG (by have := H.hn; omega)

theorem τ0_le : P.τ0 ≤ P.mref := by
  have h1 : P.R1 / P.m ≤ P.mref / 2 := by
    rw [div_le_iff₀ H.mpos]; have := H.n5b; linarith
  have := H.η'_le; have := H.hηm
  unfold MEP.τ0; linarith

theorem τ_le_mB (x : ℝ) : P.τ x ≤ P.mB := by
  have hm := H.mpos
  have hL1 := H.L1pos
  have hle : P.L1 ≤ min (max x P.L1) (P.n * P.μ) :=
    le_min (le_max_right _ _) (H.n1b.trans (by have := H.μpos; have := H.npos; nlinarith))
  have h1 : P.τ x ≤ (P.n * P.μ - P.L1) / P.m := by
    unfold MEP.τ
    apply div_le_div_of_nonneg_right _ hm.le
    have := H.μn_le; have := H.npos; nlinarith
  have h2 : (P.n * P.μ - P.L1) / P.m ≤ P.μ - 2 * P.K / P.L1 := by
    rw [div_le_iff₀ hm]
    have hn2 := H.n2
    have hmn := H.m_le_n
    have hK := H.hK0
    have e : P.m = P.n - 1 := rfl
    have : 2 * P.K * P.m / P.L1 ≤ 2 * P.K * P.n / P.L1 :=
      div_le_div_of_nonneg_right (by nlinarith) hL1.le
    have e2 : (P.μ - 2 * P.K / P.L1) * P.m = P.μ * P.m - 2 * P.K * P.m / P.L1 := by ring
    rw [e2]; rw [e] at this ⊢; nlinarith
  linarith [H.mB_ge]

/-- case (i): `τ' = τ ≤ m_B` and `m_B > η'` -/
theorem case1 {x : ℝ} (h : P.mref < P.τ' x) : P.τ' x = P.τ x ∧ P.τ' x ≤ P.mB ∧ P.η' < P.mB := by
  have h0 := H.τ0_le
  have e : P.τ' x = P.τ x := by
    unfold MEP.τ' at h ⊢
    rcases le_total (P.τ x) P.τ0 with h' | h'
    · rw [max_eq_right h'] at h; linarith
    · exact max_eq_left h'
  refine ⟨e, e ▸ H.τ_le_mB x, ?_⟩
  have := H.τ_le_mB x; have := H.η'_lt; rw [e] at h; linarith

/-- case (ii): `τ0 ≤ τ' ≤ m_ref` -/
theorem case2 {x : ℝ} (h : ¬ P.mref < P.τ' x) : P.τ0 ≤ P.τ' x ∧ P.τ' x ≤ P.mref :=
  ⟨le_max_right _ _, not_lt.1 h⟩

theorem τ0_gt : P.η' + P.R1 / P.m = P.τ0 := rfl

theorem w_pos (x : ℝ) : 0 < P.w x := by
  unfold MEP.w
  split_ifs with h
  · obtain ⟨e, h1, h2⟩ := H.case1 h
    exact div_pos (by have := H.η'_lt; linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := H.case2 h
    have : P.η' < P.τ0 := by
      unfold MEP.τ0; have := div_pos H.hR1 H.mpos; linarith
    exact div_pos (by linarith) (by have := H.η'_lt; linarith)

theorem w_le (x : ℝ) : P.w x ≤ 1 := by
  unfold MEP.w
  split_ifs with h
  · obtain ⟨e, h1, h2⟩ := H.case1 h
    rw [div_le_one (by linarith)]; linarith
  · obtain ⟨h1, h2⟩ := H.case2 h
    rw [div_le_one (by have := H.η'_lt; linarith)]; linarith

theorem cS_nonneg (x : ℝ) : 0 ≤ P.cS x := by unfold MEP.cS; linarith [H.w_le x]
theorem cB_nonneg (x : ℝ) : 0 ≤ P.cB x := by unfold MEP.cB; split_ifs; exacts [(H.w_pos x).le, le_rfl]
theorem cR_nonneg (x : ℝ) : 0 ≤ P.cR x := by unfold MEP.cR; split_ifs; exacts [le_rfl, (H.w_pos x).le]
theorem c_sum (x : ℝ) : P.cS x + P.cB x + P.cR x = 1 := by
  unfold MEP.cS MEP.cB MEP.cR; split_ifs <;> ring

/-- the mean of the rest law is `τ'(x)` -/
theorem c_mean (x : ℝ) : P.cS x * P.η' + P.cB x * P.mB + P.cR x * P.mref = P.τ' x := by
  unfold MEP.cS MEP.cB MEP.cR MEP.w
  split_ifs with h
  · obtain ⟨e, h1, h2⟩ := H.case1 h
    field_simp; ring
  · have := H.η'_lt
    field_simp; ring

theorem waste_nonneg (x : ℝ) : 0 ≤ P.waste x :=
  mul_nonneg H.mpos.le (by unfold MEP.τ'; linarith [le_max_left (P.τ x) P.τ0])

/-- `(n-1) mean(Rest x) = n μ_n - min(max(x,L1), nμ) + waste` -/
theorem m_τ' (x : ℝ) : P.m * P.τ' x = P.n * P.μn - min (max x P.L1) (P.n * P.μ) + P.waste x := by
  unfold MEP.waste MEP.τ
  field_simp [H.mpos.ne']
  ring

/-- the waste is at most `b_n + (n-1)η + R1` -/
theorem waste_le (x : ℝ) : P.waste x ≤ b P.G P.n + P.m * P.η + P.R1 := by
  unfold MEP.waste MEP.τ'
  have hm := H.mpos
  rcases le_total (P.τ x) P.τ0 with h | h
  · rw [max_eq_right h]
    have e1 : P.m * P.τ0 = P.m * P.η' + P.R1 := by unfold MEP.τ0; field_simp
    have e2 : P.m * P.τ x = P.n * P.μn - min (max x P.L1) (P.n * P.μ) := by
      unfold MEP.τ; field_simp
    have h3 : min (max x P.L1) (P.n * P.μ) ≤ P.n * P.μ := min_le_right _ _
    have h4 := H.nμn
    have h5 : P.m * P.η' ≤ P.m * P.η := mul_le_mul_of_nonneg_left H.η'_le hm.le
    nlinarith
  · rw [max_eq_left h, sub_self, mul_zero]
    have := b_nonneg (G := P.G) P.n
    have := mul_nonneg hm.le H.hη0.le
    linarith [H.hR1]

/-- the waste vanishes below `nμ/2` -/
theorem waste_zero {x : ℝ} (hx : x ≤ P.n * P.μ / 2) : P.waste x = 0 := by
  unfold MEP.waste MEP.τ'
  have hm := H.mpos
  have hle : P.τ0 ≤ P.τ x := by
    refine le_of_mul_le_mul_left ?_ hm
    have e1 : P.m * P.τ0 = P.m * P.η' + P.R1 := by unfold MEP.τ0; field_simp
    have e2 : P.m * P.τ x = P.n * P.μn - min (max x P.L1) (P.n * P.μ) := by
      unfold MEP.τ; field_simp
    rw [e1, e2]
    have h1 : min (max x P.L1) (P.n * P.μ) ≤ P.n * P.μ / 2 :=
      (min_le_left _ _).trans (max_le hx H.n1b)
    have h2 := H.nμn
    have h3 := H.b_le'
    have h4 : P.m * P.η' ≤ (P.μ / 4) * P.n := by
      have := H.η'_le; have := H.hημ; have := H.η'_nonneg; have := H.m_le_n
      have := H.μpos
      nlinarith
    have h5 := H.n5a
    nlinarith
  rw [max_eq_left hle, sub_self, mul_zero]

end MEH

end MixSO
