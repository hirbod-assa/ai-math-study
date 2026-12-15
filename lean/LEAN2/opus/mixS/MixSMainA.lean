/-
MixSMainA (opus/mixS, 12 Dec 2026): building blocks of the main estimate (APPROACH/proofs/dep.tex,
Lemma depP:mix:sharp-propM, Step 0 and Step 1) and the tail estimates (Lemma depP:mix:sharp-lem-tail).

* `nrm G t = G|_{(-∞,t]} / G((-∞,t])`: the law of `Y` given `Y ≤ t` (document: `S_η` for `t = η`,
  `R_ref` for `t = L_0`, `Body` for `t = L_1`; since `G` lives on `[0,∞)`, `(-∞,t]` and `[0,t]`
  carry the same mass).  `nrm_blaw`, `nrm_mean`, `lintegral_nrm`, `nrm_le` (domination by a
  multiple of `G`), `restrict_le_nrm`, `nrm_mean_le` (Lemma sharp-lem-tail (iv)).
* Tail estimates under `x² Ḡ(x) ≤ K` (`x ≥ 0`): `surv_le` (i), `tail_int_le` (ii, `E[Y; Y > L] ≤ 2K/L`),
  `b_le` (iii, `b_n ≤ K/μ`), and `nrm_mean_ge` (`mean(Body) ≥ μ - 2K/L`).
* `mun G n = E min(Y, nμ) = μ - b_n/n` (`mun_eq`).
-/
import MixSCore2

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

variable {G : Measure ℝ}

/-- the law of `Y` given `Y ≤ t` -/
noncomputable def nrm (G : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (G.real (Iic t)))⁻¹ • G.restrict (Iic t)

theorem real_Iic_eq (hG : LossLaw G) (t : ℝ) : G (Iic t) = ENNReal.ofReal (G.real (Iic t)) := by
  have := hG.prob
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem nrm_prob (hG : LossLaw G) {t : ℝ} (ht : 0 < G.real (Iic t)) : IsProbabilityMeasure (nrm G t) := by
  have := hG.prob
  constructor
  rw [nrm, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    real_Iic_eq hG, smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top]

theorem nrm_blaw (hG : LossLaw G) {t : ℝ} (ht : 0 < G.real (Iic t)) : BLaw (nrm G t) t := by
  refine ⟨nrm_prob hG ht, ?_, ?_⟩
  · rw [nrm, Measure.smul_apply, Measure.restrict_apply measurableSet_Iio,
      measure_mono_null inter_subset_left hG.nonneg, smul_zero]
  · rw [nrm, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioi]
    have : Ioi t ∩ Iic t = ∅ := by ext x; simp
    rw [this, measure_empty, smul_zero]

theorem lintegral_nrm (t : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(nrm G t) = (ENNReal.ofReal (G.real (Iic t)))⁻¹ * ∫⁻ x in Iic t, f x ∂G := by
  rw [nrm, lintegral_smul_measure, smul_eq_mul]

theorem nrm_mean (hG : LossLaw G) (t : ℝ) :
    ∫ x, x ∂(nrm G t) = (∫ x in Iic t, x ∂G) / G.real (Iic t) := by
  rw [nrm, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal measureReal_nonneg,
    smul_eq_mul, inv_mul_eq_div]

theorem nrm_le (hG : LossLaw G) {t : ℝ} (ht : 0 < G.real (Iic t)) :
    nrm G t ≤ ENNReal.ofReal (1 / G.real (Iic t)) • G.restrict (Iic t) := by
  rw [nrm, ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_one, one_div]

theorem restrict_le_nrm (hG : LossLaw G) (t : ℝ) : G.restrict (Iic t) ≤ nrm G t := by
  have := hG.prob
  rw [nrm]
  have h1 : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (G.real (Iic t)))⁻¹ := by
    rw [ENNReal.one_le_inv]
    calc ENNReal.ofReal (G.real (Iic t)) = G (Iic t) := (real_Iic_eq hG t).symm
      _ ≤ 1 := prob_le_one
  rw [Measure.le_iff]
  intro s _
  rw [Measure.smul_apply, smul_eq_mul]
  exact le_mul_of_one_le_left zero_le h1

theorem integrableOn_id (hG : LossLaw G) (s : Set ℝ) : IntegrableOn (fun x : ℝ => x) s G :=
  hG.integrable.integrableOn

theorem setIntegral_Iic_add_Ioi (hG : LossLaw G) (t : ℝ) :
    (∫ x in Iic t, x ∂G) + ∫ x in Ioi t, x ∂G = mean G := by
  rw [← compl_Iic, integral_add_compl measurableSet_Iic hG.integrable]; rfl

theorem setIntegral_Iic_nonneg (hG : LossLaw G) (t : ℝ) : 0 ≤ ∫ x in Iic t, x ∂G := by
  refine setIntegral_nonneg_ae measurableSet_Iic ?_
  filter_upwards [hG.ae_nonneg] with x hx _ using hx

theorem setIntegral_Iic_le (hG : LossLaw G) (t : ℝ) : ∫ x in Iic t, x ∂G ≤ t * G.real (Iic t) := by
  have := hG.prob
  have h : ∫ x in Iic t, x ∂G ≤ ∫ _x in Iic t, t ∂G :=
    setIntegral_mono_on (integrableOn_id hG _) (integrableOn_const (measure_ne_top _ _))
      measurableSet_Iic fun x hx => hx
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h

theorem setIntegral_Ioi_ge (hG : LossLaw G) (t : ℝ) : t * G.real (Ioi t) ≤ ∫ x in Ioi t, x ∂G := by
  have := hG.prob
  have h : ∫ _x in Ioi t, t ∂G ≤ ∫ x in Ioi t, x ∂G :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (integrableOn_id hG _)
      measurableSet_Ioi fun x hx => le_of_lt hx
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h

theorem real_Iic_add_Ioi (hG : LossLaw G) (t : ℝ) : G.real (Iic t) + G.real (Ioi t) = 1 := by
  have := hG.prob
  rw [← compl_Iic, measureReal_add_measureReal_compl measurableSet_Iic, probReal_univ]

/-- **Lemma sharp-lem-tail (iv)**: `E[Y | Y ≤ t] ≤ μ` -/
theorem nrm_mean_le (hG : LossLaw G) {t : ℝ} (ht : 0 < G.real (Iic t)) :
    ∫ x, x ∂(nrm G t) ≤ mean G := by
  rw [nrm_mean hG, div_le_iff₀ ht, ← setIntegral_Iic_add_Ioi hG t]
  have h1 := setIntegral_Iic_le hG t
  have h2 := setIntegral_Ioi_ge hG t
  have h3 := real_Iic_add_Ioi hG t
  have h4 : 0 ≤ G.real (Ioi t) := measureReal_nonneg
  have h5 := setIntegral_Iic_nonneg hG t
  -- (∫_{≤t}) ≤ (∫_{≤t} + ∫_{>t}) G(≤t)  ⟸  ∫_{≤t} G(>t) ≤ ∫_{>t} G(≤t)
  have : (∫ x in Iic t, x ∂G) * G.real (Ioi t) ≤ (∫ x in Ioi t, x ∂G) * G.real (Iic t) := by
    calc (∫ x in Iic t, x ∂G) * G.real (Ioi t) ≤ (t * G.real (Iic t)) * G.real (Ioi t) :=
          mul_le_mul_of_nonneg_right h1 h4
      _ = (t * G.real (Ioi t)) * G.real (Iic t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 ht.le
  nlinarith

/-! ### Tail estimates -/

section tail
variable {K : ℝ} (hK : ∀ x, 0 ≤ x → x ^ 2 * surv G x ≤ K)
include hK

/-- (i) -/
theorem surv_le {L : ℝ} (hL : 0 < L) : surv G L ≤ K / L ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]; exact hK L hL.le

/-- (ii) `E[Y; Y > L] ≤ 2K/L` -/
theorem tail_int_le (hG : LossLaw G) {L : ℝ} (hL : 0 < L) : ∫ x in Ioi L, x ∂G ≤ 2 * K / L := by
  have := hG.prob
  have hs := stop_le hG hL (K := K) (fun x hx => hK x (hL.le.trans (le_of_lt hx)))
  -- ∫ max(x - L, 0) = ∫_{>L} x - L G(>L)
  have he : ∫ x, max (x - L) 0 ∂G = (∫ x in Ioi L, x ∂G) - L * G.real (Ioi L) := by
    have h1 : (fun x => max (x - L) 0) = (Ioi L).indicator (fun x => x - L) := by
      funext x
      by_cases hx : x ∈ Ioi L
      · rw [indicator_of_mem hx, max_eq_left (by have : L < x := hx; linarith)]
      · rw [indicator_of_notMem hx, max_eq_right (by simp at hx; linarith)]
    rw [h1, integral_indicator measurableSet_Ioi, integral_sub (integrableOn_id hG _)
      (integrableOn_const (measure_ne_top _ _)), setIntegral_const, smul_eq_mul, mul_comm]
  have hsv := surv_le hK hL
  have : L * G.real (Ioi L) ≤ K / L := by
    rw [show G.real (Ioi L) = surv G L from rfl]
    calc L * surv G L ≤ L * (K / L ^ 2) := mul_le_mul_of_nonneg_left hsv hL.le
      _ = K / L := by field_simp
  have : 2 * K / L = K / L + K / L := by ring
  linarith

/-- (iii) `b_n ≤ K/μ` -/
theorem b_le (hG : LossLaw G) {n : ℕ} (hn : 1 ≤ n) : b G n ≤ K / mean G := by
  have hμ := hG.pos
  have hnμ : 0 < (n : ℝ) * mean G := mul_pos (by exact_mod_cast hn) hμ
  have hs := stop_le hG hnμ (K := K) (fun x hx => hK x (hnμ.le.trans (le_of_lt hx)))
  unfold b
  calc (n : ℝ) * ∫ x, max (x - n * mean G) 0 ∂G ≤ n * (K / (n * mean G)) :=
        mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    _ = K / mean G := by field_simp

/-- `mean(Body) ≥ μ - 2K/L` -/
theorem nrm_mean_ge (hG : LossLaw G) {L : ℝ} (hL : 0 < L) (hp : 0 < G.real (Iic L)) :
    mean G - 2 * K / L ≤ ∫ x, x ∂(nrm G L) := by
  have h1 := tail_int_le hK hG hL
  have h2 := setIntegral_Iic_add_Ioi hG L
  have h3 := setIntegral_Iic_nonneg hG L
  have hp1 : G.real (Iic L) ≤ 1 := by have := real_Iic_add_Ioi hG L; linarith [measureReal_nonneg (μ := G) (s := Ioi L)]
  rw [nrm_mean hG, le_div_iff₀ hp]
  have : (∫ x in Iic L, x ∂G) * G.real (Iic L) ≤ ∫ x in Iic L, x ∂G := by
    nlinarith
  nlinarith

end tail

/-- `μ_n = E min(Y, nμ)` -/
noncomputable def mun (G : Measure ℝ) (n : ℕ) : ℝ := ∫ x, min x (n * mean G) ∂G

theorem mun_eq (hG : LossLaw G) {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * mun G n = n * mean G - b G n := by
  have := hG.prob
  set c := (n : ℝ) * mean G with hc
  have h : ∫ x, min x c ∂G = (∫ x, x ∂G) - ∫ x, max (x - c) 0 ∂G := by
    rw [← integral_sub hG.integrable (integrable_stop hG _)]
    congr 1; funext x
    rcases le_total x c with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  unfold mun b; rw [← hc, h]
  show (n : ℝ) * ((∫ x, x ∂G) - ∫ x, max (x - c) 0 ∂G) = c - n * ∫ x, max (x - c) 0 ∂G
  rw [hc, mean]; ring

end MixSO
