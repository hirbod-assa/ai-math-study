/-
DomEnvBase: facts about the concave envelope `w̄` of a continuous weighting function `w` used by
eq:ups:dom, eq:ups:L and eq:ups:env (opus/dom).

* `wb_le_one`, `wb_one`, `wb_mono`, `wb_zero`, `wb_weight`: `w̄ ≤ 1`, `w̄(1) = 1`, `w̄` nondecreasing
  on `[0,1]`, `w̄(0) = 0` (this one uses continuity of `w` at `0`), hence `IsWeight w̄`;
* `rho_le_env`: `ρ_w(Y) ≤ ρ_{w̄}(Y)` for `0 ≤ Y ≤ M`;
* `rho_eq_env_of_small`: `ρ_w(Y) = ρ_{w̄}(Y)` when `P(Y > 0) ≤ γ(w)`;
* `rho_le_bound`: `ρ_f(Y) ≤ M` for a weighting function `f` and `Y ≤ M`;
* `slope_anti`, `slope_nonneg`: secant slopes of `w̄` from `γ` are nonnegative and nonincreasing.
-/
import eq_ups_centre_full
import QParts

open MeasureTheory Set Filter Topology EqBase

namespace DomEnvBase

variable {w wb : ℝ → ℝ}

lemma w_le_one (hw : IsWeight w) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : w s ≤ 1 := by
  have := hw.mono hs ⟨zero_le_one, le_rfl⟩ hs.2
  rwa [hw.one] at this

lemma w_nonneg (hw : IsWeight w) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ w s := by
  have := hw.mono ⟨le_rfl, zero_le_one⟩ hs hs.1
  rwa [hw.zero] at this

lemma wb_le_one (hw : IsWeight w) (hwb : IsConcEnv w wb) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    wb s ≤ 1 :=
  hwb.2.2 (fun _ => 1) (concaveOn_const _ (convex_Icc 0 1)) (fun t ht => w_le_one hw ht) s hs

lemma wb_one (hw : IsWeight w) (hwb : IsConcEnv w wb) : wb 1 = 1 := by
  refine le_antisymm (wb_le_one hw hwb ⟨zero_le_one, le_rfl⟩) ?_
  have := hwb.2.1 1 ⟨zero_le_one, le_rfl⟩
  rwa [hw.one] at this

lemma wb_mono (hw : IsWeight w) (hwb : IsConcEnv w wb) : MonotoneOn wb (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact le_rfl
  have hx1 : x < 1 := lt_of_lt_of_le hxy' hy.2
  have hc := concave_chord hwb.1 hx.1 hx1 le_rfl hxy hy.2
  rw [wb_one hw hwb] at hc
  have h1 : wb x ≤ 1 := wb_le_one hw hwb hx
  have hpos : 0 < 1 - x := by linarith
  have : (1 - x) * wb x ≤ (1 - x) * wb y := by nlinarith
  exact le_of_mul_le_mul_left this hpos

lemma wb_nonneg (hwb : IsConcEnv w wb) (hw : IsWeight w) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ wb s := (w_nonneg hw hs).trans (hwb.2.1 s hs)

/-- `w̄(0) = 0` for `w` continuous (at `0`, within `[0,1]`) -/
lemma wb_zero (hw : IsWeight w) (hwc : ContinuousOn w (Icc 0 1)) (hwb : IsConcEnv w wb) :
    wb 0 = 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine le_antisymm ?_ (wb_nonneg hwb hw h0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδw⟩ := Metric.continuousWithinAt_iff.1 (hwc 0 h0) ε hε
  set d := min (δ / 2) 1 with hd
  have hd0 : 0 < d := lt_min (by linarith) zero_lt_one
  have hdδ : d < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hconc : ConcaveOn ℝ (Icc 0 1) (fun s => ε + (1 / d) * s) := concaveOn_affine _ (convex_Icc 0 1) _ _
  have hmaj : ∀ s ∈ Icc (0:ℝ) 1, w s ≤ ε + (1 / d) * s := by
    intro s hs
    by_cases hsd : s < d
    · have hdist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith
      have := hδw hs hdist
      rw [Real.dist_eq, hw.zero, sub_zero] at this
      have : w s ≤ ε := (le_abs_self _).trans this.le
      have : 0 ≤ (1 / d) * s := mul_nonneg (by positivity) hs.1
      linarith
    · push_neg at hsd
      have h1 : 1 ≤ (1 / d) * s := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hd0]; linarith
      linarith [w_le_one hw hs]
  have := hwb.2.2 _ hconc hmaj 0 h0
  simpa using this

lemma wb_weight (hw : IsWeight w) (hwc : ContinuousOn w (Icc 0 1)) (hwb : IsConcEnv w wb) :
    IsWeight wb := ⟨wb_mono hw hwb, wb_zero hw hwc hwb, wb_one hw hwb⟩

section rho
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `ρ_w ≤ ρ_{w̄}` on `0 ≤ Y ≤ M` -/
lemma rho_le_env (hw : IsWeight w) (hwbw : IsWeight wb) (hwb : IsConcEnv w wb) {Y : Ω → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hY : ∀ ω, Y ω ≤ M) : rho μ w Y ≤ rho μ wb Y := by
  rw [rho_eq_interval hw.zero hM hY, rho_eq_interval hwbw.zero hM hY]
  exact intervalIntegral.integral_mono_on hM (wsurv_antitone hw Y).intervalIntegrable
    (wsurv_antitone hwbw Y).intervalIntegrable fun t _ => hwb.2.1 _ (surv_mem t)

/-- `ρ_f(Y) ≤ M` for a weighting function `f` and `Y ≤ M` -/
lemma rho_le_bound {f : ℝ → ℝ} (hf : IsWeight f) {Y : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hY : ∀ ω, Y ω ≤ M) : rho μ f Y ≤ M := by
  rw [rho_eq_interval hf.zero hM hY]
  have : ∫ t in (0:ℝ)..M, f (surv μ Y t) ≤ ∫ t in (0:ℝ)..M, (1:ℝ) :=
    intervalIntegral.integral_mono_on hM (wsurv_antitone hf Y).intervalIntegrable
      intervalIntegrable_const fun t _ => w_le_one hf (surv_mem t)
  simpa using this

/-- `ρ_w(Y) = ρ_{w̄}(Y)` when `P(Y > 0) ≤ γ(w)` -/
lemma rho_eq_env_of_small {γ : ℝ} (hγ : IsGreatest (gammaSet w wb) γ) {Y : Ω → ℝ}
    (hsmall : μ.real {ω | 0 < Y ω} ≤ γ) : rho μ w Y = rho μ wb Y := by
  unfold rho
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hsub : {ω | t < Y ω} ⊆ {ω | 0 < Y ω} := fun ω hω => lt_trans (mem_Ioi.1 ht) hω
  have h1 : surv μ Y t ≤ γ := (measureReal_mono hsub).trans hsmall
  exact hγ.1.2 _ ⟨surv_nonneg t, h1⟩

end rho

/-! Secant slopes of the envelope from `γ`. -/

lemma slope_anti (hwb : IsConcEnv w wb) {γ t s : ℝ} (hγ0 : 0 ≤ γ) (hγt : γ < t) (hts : t ≤ s)
    (hs1 : s ≤ 1) : (wb s - wb γ) / (s - γ) ≤ (wb t - wb γ) / (t - γ) := by
  have h := hwb.1.neg.secant_mono (a := γ) (x := t) (y := s) ⟨hγ0, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, hs1⟩ (ne_of_gt hγt) (by intro h; linarith) hts
  simp only [Pi.neg_apply] at h
  have e1 : (-wb t - -wb γ) / (t - γ) = -((wb t - wb γ) / (t - γ)) := by ring
  have e2 : (-wb s - -wb γ) / (s - γ) = -((wb s - wb γ) / (s - γ)) := by ring
  rw [e1, e2] at h
  linarith

lemma slope_nonneg (hw : IsWeight w) (hwb : IsConcEnv w wb) {γ s : ℝ} (hγ0 : 0 ≤ γ)
    (hγs : γ < s) (hs1 : s ≤ 1) : 0 ≤ (wb s - wb γ) / (s - γ) :=
  div_nonneg (sub_nonneg.2 (wb_mono hw hwb ⟨hγ0, by linarith⟩ ⟨by linarith, hs1⟩ hγs.le))
    (by linarith)

end DomEnvBase

#print axioms DomEnvBase.wb_weight
#print axioms DomEnvBase.rho_eq_env_of_small
