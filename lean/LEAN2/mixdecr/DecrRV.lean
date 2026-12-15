/-
DecrRV (mixdecr, 11 Dec 2026): regular variation for part (iii) of Theorem dep:mix:decr
(APPROACH/claims/dep.tex; proof: Lemma depP:mix:decr-cor-RV in APPROACH/proofs/dep.tex).

(a) What is proved:
  * `unbdd_of_RV`: a regularly varying Gbar (any index) has unbounded support (document: "regular
    variation with beta > 0 forces Gbar > 0 everywhere").
  * `karamata`: if Gbar is regularly varying with index -beta, beta > 1, then
      E(X - y)_+ / (y Gbar(y)) -> 1/(beta - 1)   (y -> inf),
    i.e. Psi(y) = ∫_y^inf Gbar ~ y Gbar(y)/(beta-1). This is the document's use of the external result
    (E3) (Karamata's theorem) with sigma = beta, here PROVED for the monotone function Gbar (no
    external result): a dominated-convergence argument with the domination
    Gbar(l y) <= 2^gamma l^(-gamma) Gbar(y) (l >= 1, y >= y0, gamma = (1+beta)/2), obtained by
    iterating Gbar(2y) <= 2^(-gamma) Gbar(y).

(b) Definitions: `RegVar G beta`: for every l > 0, Gbar(l x)/Gbar(x) -> l^(-beta) as x -> inf
  (document: "Gbar is regularly varying with index -beta, i.e. Gbar(lambda x)/Gbar(x) -> lambda^(-beta)
  as x -> inf for every lambda > 0"); `surv` = Gbar (MixWeakA); l^(-beta) is Real.rpow.

(c) Differences: none in the statement; (E3) is not assumed but proved in the special case used
  (ell(t) = t^beta Gbar(t) with Gbar non-increasing).
-/
import DecrBase

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace MixDecr
open MixWeak MixEng

variable {G : Measure ℝ}

/-- `Ḡ` is regularly varying with index `-β` -/
def RegVar (G : Measure ℝ) (β : ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → Tendsto (fun x => surv G (l * x) / surv G x) atTop (𝓝 (l ^ (-β)))

theorem unbdd_of_RV (hG : LossLaw G) {β : ℝ} (hrv : RegVar G β) : Unbdd G := by
  have h2 := hrv 2 two_pos
  have hpos : (0 : ℝ) < 2 ^ (-β) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨x1, hx1⟩ := eventually_atTop.1 (h2.eventually (lt_mem_nhds (half_lt_self hpos)))
  intro x
  have hm : 0 < surv G (max x x1) := by
    have h := hx1 (max x x1) (le_max_right _ _)
    rcases (surv_nonneg (G := G) (max x x1)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', div_zero] at h; linarith
  exact hm.trans_le (surv_antitone hG (le_max_left _ _))

/-- the domination `Ḡ(l x) ≤ 2^γ l^(-γ) Ḡ(x)` for `1 ≤ l ≤ 2^k`, `x ≥ y0` -/
theorem dom_aux (hG : LossLaw G) {γ y0 : ℝ} (hγ : 0 ≤ γ) (hy0 : 0 ≤ y0)
    (h2 : ∀ x, y0 ≤ x → surv G (2 * x) ≤ 2 ^ (-γ) * surv G x) (k : ℕ) :
    ∀ x, y0 ≤ x → ∀ l : ℝ, 1 ≤ l → l ≤ 2 ^ k → surv G (l * x) ≤ 2 ^ γ * l ^ (-γ) * surv G x := by
  have hC : (2 : ℝ) ^ γ * 2 ^ (-γ) = 1 := by
    rw [Real.rpow_neg zero_le_two, mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne']
  -- the case `l ≤ 2`
  have base : ∀ x, y0 ≤ x → ∀ l : ℝ, 1 ≤ l → l ≤ 2 →
      surv G (l * x) ≤ 2 ^ γ * l ^ (-γ) * surv G x := by
    intro x hx l hl1 hl2
    have hx0 : 0 ≤ x := hy0.trans hx
    have h1 : surv G (l * x) ≤ surv G x := surv_antitone hG (by nlinarith)
    have h3 : (2 : ℝ) ^ (-γ) ≤ l ^ (-γ) := Real.rpow_le_rpow_of_nonpos (by linarith) hl2 (by linarith)
    have h4 : 1 ≤ 2 ^ γ * l ^ (-γ) := by
      rw [← hC]; exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two _)
    have := surv_nonneg (G := G) x
    nlinarith
  induction k with
  | zero =>
    intro x hx l hl1 hl2
    simp only [pow_zero] at hl2
    exact base x hx l hl1 (by linarith)
  | succ k ih =>
    intro x hx l hl1 hl2
    by_cases hl : l ≤ 2
    · exact base x hx l hl1 hl
    · push Not at hl
      have hx0 : 0 ≤ x := hy0.trans hx
      have hl' : 1 ≤ l / 2 := by rw [le_div_iff₀ two_pos]; linarith
      have hl'' : l / 2 ≤ 2 ^ k := by rw [div_le_iff₀ two_pos]; rw [pow_succ] at hl2; linarith
      have h := ih (2 * x) (by linarith) (l / 2) hl' hl''
      rw [show l / 2 * (2 * x) = l * x by ring] at h
      have hs := h2 x hx
      have hm : (l / 2) ^ (-γ) * 2 ^ (-γ) = l ^ (-γ) := by
        rw [← Real.mul_rpow (by linarith) zero_le_two]; congr 1; ring
      calc surv G (l * x) ≤ 2 ^ γ * (l / 2) ^ (-γ) * surv G (2 * x) := h
        _ ≤ 2 ^ γ * (l / 2) ^ (-γ) * (2 ^ (-γ) * surv G x) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 2 ^ γ * ((l / 2) ^ (-γ) * 2 ^ (-γ)) * surv G x := by ring
        _ = 2 ^ γ * l ^ (-γ) * surv G x := by rw [hm]

/-- **Karamata's theorem for the monotone tail** (document: (E3) with `σ = β`). -/
theorem karamata (hG : LossLaw G) {β : ℝ} (hβ : 1 < β) (hrv : RegVar G β) :
    Tendsto (fun y => (∫ x, max (x - y) 0 ∂G) / (y * surv G y)) atTop (𝓝 (1 / (β - 1))) := by
  have hu := unbdd_of_RV hG hrv
  set γ := (1 + β) / 2
  have hγ1 : 1 < γ := by simp only [γ]; linarith
  have hγβ : γ < β := by simp only [γ]; linarith
  -- Ḡ(2x) ≤ 2^{-γ} Ḡ(x) eventually
  have hlt : (2 : ℝ) ^ (-β) < 2 ^ (-γ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  obtain ⟨y1, hy1⟩ := eventually_atTop.1 ((hrv 2 two_pos).eventually (gt_mem_nhds hlt))
  set y0 := max y1 1
  have hy0 : 0 < y0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h2 : ∀ x, y0 ≤ x → surv G (2 * x) ≤ 2 ^ (-γ) * surv G x := by
    intro x hx
    have h := hy1 x ((le_max_left _ _).trans hx)
    rw [div_lt_iff₀ (hu x)] at h
    exact h.le
  have hdom : ∀ x, y0 ≤ x → ∀ l : ℝ, 1 ≤ l → surv G (l * x) ≤ 2 ^ γ * l ^ (-γ) * surv G x := by
    intro x hx l hl
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt l one_lt_two
    exact dom_aux hG (by linarith) hy0.le h2 k x hx l hl hk.le
  -- dominated convergence on `(1, ∞)`
  set F : ℝ → ℝ → ℝ := fun y l => surv G (y * l) / surv G y
  set bound : ℝ → ℝ := fun l => 2 ^ γ * l ^ (-γ)
  have hbint : Integrable bound (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -γ < -1) one_pos).const_mul _
  have hmeas : ∀ y, AEStronglyMeasurable (F y) (volume.restrict (Ioi 1)) := fun y =>
    (((surv_antitone hG).measurable.comp (measurable_const_mul y)).div_const _).aestronglyMeasurable
  have hbd : ∀ᶠ y in atTop, ∀ᵐ l ∂(volume.restrict (Ioi (1 : ℝ))), ‖F y l‖ ≤ bound l := by
    filter_upwards [eventually_ge_atTop y0] with y hy
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun l hl => ?_
    have hl1 : (1 : ℝ) ≤ l := le_of_lt hl
    have hF0 : 0 ≤ F y l := div_nonneg (surv_nonneg _) (surv_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hF0]
    simp only [F, bound]
    rw [div_le_iff₀ (hu y), mul_comm y l]
    exact hdom y hy l hl1
  have hlim : ∀ᵐ l ∂(volume.restrict (Ioi (1 : ℝ))),
      Tendsto (fun y => F y l) atTop (𝓝 (l ^ (-β))) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun l hl => ?_
    have hl0 : (0 : ℝ) < l := lt_trans one_pos hl
    refine (hrv l hl0).congr fun y => ?_
    simp only [F]; rw [mul_comm]
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas) hbd hbint hlim
  have hval : ∫ l in Ioi (1 : ℝ), l ^ (-β) = 1 / (β - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -β < -1) one_pos, Real.one_rpow,
      show -β + 1 = -(β - 1) by ring, div_neg, neg_div, neg_neg]
  rw [hval] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hs := hu y
  rw [stop_eq hG]
  have hsub := integral_comp_mul_left_Ioi (surv G) 1 hy
  rw [mul_one, smul_eq_mul] at hsub
  simp only [F]
  rw [integral_div, hsub]
  field_simp

end MixDecr

#print axioms MixDecr.unbdd_of_RV
#print axioms MixDecr.karamata
