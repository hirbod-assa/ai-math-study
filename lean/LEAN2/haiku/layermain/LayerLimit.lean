/-
eq:layer:main, helper file C: the limit step (document: proof of Theorem eq:layer:main (i), paragraph
"For integer X <= L ... Scaling gives X with values in delta Z_+. For bounded X let X' = delta floor(X/delta)").

Setting (as in EqBase): mu a probability measure, rho_w(Y) = int_{t>0} w(P(Y>t)) dt, IsAlloc, IntBdd.
Lean hypotheses (the document's objects):
  * h : MonotoneOn h (Icc 0 1), h 0 = 0            (the distortion, nondecreasing on [0,1], h(0)=0);
  * g : MonotoneOn g (Icc 0 1), g >= 0 on [0,1], g 0 = 0   (the inf-convolution g = box^2 h; these
    properties are proved for g = box^2 h in the final file, here assumed);
  * HInt : the integer-valued lower bound  rho_g(Z) <= rho_h(Y1) + rho_h(Y2)  for every Z integer-valued
    in {0..L} and every INTEGER-valued allocation (Y1,Y2) of Z.  This is the document's peeling step
    (Lemma eqP:layer:peel + induction on L); it is NOT proved in this file (see progress.txt).

Lean statements proved here:
  * `rho_mono_bdd`  : bounded Y <= Y' pointwise => rho_h(Y) <= rho_h(Y');
  * `rho_shift`     : X <= X' + delta, X' >= 0, bounded => rho_g(X) <= delta g(1) + rho_g(X');
  * `scaled_int`    : for delta>0 and an allocation of delta*Z (real components), rho_g(delta Z) <=
                      rho_h(A1)+rho_h(A2), from HInt via the integer rounding lemma round_int and scaling;
  * `limit_lower`   : for bounded X in [0,M] and any allocation (X1,X2) of X (real, nonnegative):
                      rho_g(X) <= rho_h(X1) + rho_h(X2).  This is the lower bound (i) for bounded X.
Differences from the document: (a) the document states (i) for every X >= 0; here X is bounded
(the Lean rho is a Bochner integral, which is 0 for non-integrable functions, so the unbounded case
needs a lintegral version, not done); (b) the integer case HInt is a hypothesis (not proved here);
(c) g's properties (monotone, nonnegative, g 0 = 0) are hypotheses, to be checked for g = box^2 h.
No definitions are changed.
-/
import LayerRoundB
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set EqBase intervalIntegral EqLayerRoundA EqLayerRoundB

namespace EqLayerLimit

variable {Ω : Type*} [MeasurableSpace Ω]

/-- monotonicity of `rho_h` for bounded variables. -/
theorem rho_mono_bdd {μ : Measure Ω} [IsProbabilityMeasure μ] {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Icc 0 1)) (h0 : h 0 = 0) {B : ℝ} (hB : 0 ≤ B)
    {Y Y' : Ω → ℝ} (hY : ∀ ω, Y ω ≤ B) (hY' : ∀ ω, Y' ω ≤ B) (hle : ∀ ω, Y ω ≤ Y' ω) :
    rho μ h Y ≤ rho μ h Y' := by
  rw [rho_eq_interval h0 hB hY, rho_eq_interval h0 hB hY']
  refine intervalIntegral.integral_mono_on hB (wsurv_antitone' hmono Y).intervalIntegrable
    (wsurv_antitone' hmono Y').intervalIntegrable (fun t _ => ?_)
  exact hmono (surv_mem t) (surv_mem t)
    (measureReal_mono (fun ω (hω : t < Y ω) => lt_of_lt_of_le hω (hle ω)))

/-- shift: `rho_g(X) <= delta g(1) + rho_g(X')` when `X <= X' + delta`. -/
theorem rho_shift {μ : Measure Ω} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hgm : MonotoneOn g (Icc 0 1)) (hg0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s) (g0 : g 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) {X X' : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hX' : ∀ ω, 0 ≤ X' ω)
    (hXle : ∀ ω, X ω ≤ X' ω + δ) (hXB : ∀ ω, X ω ≤ M) (hX'B : ∀ ω, X' ω ≤ M) :
    rho μ g X ≤ δ * g 1 + rho μ g X' := by
  have hB : 0 ≤ M + δ := by linarith
  have hXB' : ∀ ω, X ω ≤ M + δ := fun ω => by linarith [hXB ω]
  have hX'B' : ∀ ω, X' ω ≤ M + δ := fun ω => by linarith [hX'B ω]
  rw [rho_eq_interval g0 hB hXB', rho_eq_interval g0 hB hX'B']
  -- step 1: pointwise comparison of the survival functions after the shift t -> t - delta
  have step1 : ∫ t in (0 : ℝ)..(M + δ), g (surv μ X t) ≤
      ∫ t in (0 : ℝ)..(M + δ), g (surv μ X' (t - δ)) := by
    refine intervalIntegral.integral_mono_on hB (wsurv_antitone' hgm X).intervalIntegrable ?_
      (fun t _ => ?_)
    · have hanti : Antitone (fun t => g (surv μ X' (t - δ))) :=
        fun a b hab => wsurv_antitone' hgm X' (by linarith : a - δ ≤ b - δ)
      exact hanti.intervalIntegrable
    · refine hgm (surv_mem t) (surv_mem _) (measureReal_mono ?_)
      intro ω (hω : t < X ω)
      show t - δ < X' ω
      linarith [hXle ω]
  have e : ∫ t in (0 : ℝ)..(M + δ), g (surv μ X' (t - δ)) =
      ∫ s in (0 - δ : ℝ)..(M + δ - δ), g (surv μ X' s) :=
    intervalIntegral.integral_comp_sub_right (fun s => g (surv μ X' s)) δ
  rw [e] at step1
  -- step 2: split at 0, bound the piece on [-delta, 0] by g(1) delta
  have hint1 : IntervalIntegrable (fun s => g (surv μ X' s)) volume (0 - δ) 0 :=
    (wsurv_antitone' hgm X').intervalIntegrable
  have hint2 : IntervalIntegrable (fun s => g (surv μ X' s)) volume 0 (M + δ - δ) :=
    (wsurv_antitone' hgm X').intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hc : (M + δ - δ) = M := by ring
  rw [hc] at step1 hsplit
  have hpiece : ∫ s in (0 - δ : ℝ)..0, g (surv μ X' s) ≤ δ * g 1 := by
    have : ∫ s in (0 - δ : ℝ)..0, g (surv μ X' s) ≤ ∫ s in (0 - δ : ℝ)..0, g 1 := by
      refine intervalIntegral.integral_mono_on (by linarith) hint1
        intervalIntegrable_const (fun s _ => ?_)
      exact hgm (surv_mem s) ⟨zero_le_one, le_rfl⟩ (surv_le_one s)
    rw [intervalIntegral.integral_const] at this
    simp only [smul_eq_mul] at this
    linarith
  -- step 3: the tail [M, M+delta] of rho_g(X') has nonnegative integrand
  have htail : ∫ s in (0 : ℝ)..M, g (surv μ X' s) ≤ ∫ s in (0 : ℝ)..(M + δ), g (surv μ X' s) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (wsurv_antitone' hgm X' |>.intervalIntegrable : IntervalIntegrable (fun s => g (surv μ X' s))
        volume 0 M)
      (wsurv_antitone' hgm X' |>.intervalIntegrable : IntervalIntegrable (fun s => g (surv μ X' s))
        volume M (M + δ))
    have h2 : 0 ≤ ∫ s in M..(M + δ), g (surv μ X' s) := by
      refine intervalIntegral.integral_nonneg (by linarith) (fun s _ => hg0 _ (surv_mem s))
    linarith
  -- combine
  have hfinal : ∫ t in (0 : ℝ)..(M + δ), g (surv μ X t) ≤
      δ * g 1 + ∫ s in (0 : ℝ)..(M + δ), g (surv μ X' s) := by
    linarith
  exact hfinal

/-- scaled integer case: for `delta > 0` and an allocation of `delta * Z` with `Z` integer-valued. -/
theorem scaled_int {μ : Measure Ω} [IsProbabilityMeasure μ] {h g : ℝ → ℝ}
    (hmono : MonotoneOn h (Icc 0 1)) (h0 : h 0 = 0)
    (HInt : ∀ (L : ℕ) (Z Y1 Y2 : Ω → ℝ), IntBdd L Z → IsAlloc Z ![Y1, Y2] → IntBdd L Y1 →
      IntBdd L Y2 → rho μ g Z ≤ rho μ h Y1 + rho μ h Y2)
    {δ : ℝ} (hδ : 0 < δ) {L : ℕ} {Z A1 A2 : Ω → ℝ} (hZ : IntBdd L Z)
    (hal : IsAlloc (fun ω => δ * Z ω) ![A1, A2]) :
    rho μ g (fun ω => δ * Z ω) ≤ rho μ h A1 + rho μ h A2 := by
  obtain ⟨hm, hnn, hs⟩ := hal
  have hsum2 : ∀ ω, A1 ω + A2 ω = δ * Z ω := fun ω => by
    have := hs ω; simpa [Fin.sum_univ_two] using this
  have hBal : IsAlloc Z ![fun ω => A1 ω / δ, fun ω => A2 ω / δ] := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact (hm 0).div_const δ
      · exact (hm 1).div_const δ
    · intro i ω; fin_cases i
      · exact div_nonneg (hnn 0 ω) hδ.le
      · exact div_nonneg (hnn 1 ω) hδ.le
    · intro ω
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [← add_div, hsum2 ω, mul_div_cancel_left₀ _ hδ.ne']
  obtain ⟨Y1, Y2, hYal, hY1, hY2, hcost⟩ := round_int (μ := μ) hmono h0 hZ hBal
  have hint := HInt L Z Y1 Y2 hZ hYal hY1 hY2
  have eA1 : rho μ h A1 = δ * rho μ h (fun ω => A1 ω / δ) := by
    have := rho_scale (μ := μ) (h := h) hδ (fun ω => A1 ω / δ)
    have e : (fun ω => δ * (A1 ω / δ)) = A1 := by funext ω; field_simp
    rw [e] at this; exact this
  have eA2 : rho μ h A2 = δ * rho μ h (fun ω => A2 ω / δ) := by
    have := rho_scale (μ := μ) (h := h) hδ (fun ω => A2 ω / δ)
    have e : (fun ω => δ * (A2 ω / δ)) = A2 := by funext ω; field_simp
    rw [e] at this; exact this
  rw [eA1, eA2, rho_scale (μ := μ) (h := g) hδ Z, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hint.trans hcost) hδ.le

/-- **Limit step**: lower bound (i) of eq:layer:main for bounded `X`, from the integer case `HInt`. -/
theorem limit_lower {μ : Measure Ω} [IsProbabilityMeasure μ] {h g : ℝ → ℝ}
    (hmono : MonotoneOn h (Icc 0 1)) (h0 : h 0 = 0)
    (hgm : MonotoneOn g (Icc 0 1)) (hg0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s) (g0 : g 0 = 0)
    (HInt : ∀ (L : ℕ) (Z Y1 Y2 : Ω → ℝ), IntBdd L Z → IsAlloc Z ![Y1, Y2] → IntBdd L Y1 →
      IntBdd L Y2 → rho μ g Z ≤ rho μ h Y1 + rho μ h Y2)
    {M : ℝ} (hM : 0 ≤ M) {X X1 X2 : Ω → ℝ} (hXM : ∀ ω, 0 ≤ X ω ∧ X ω ≤ M)
    (hal : IsAlloc X ![X1, X2]) :
    rho μ g X ≤ rho μ h X1 + rho μ h X2 := by
  obtain ⟨hm, hnn, hs⟩ := hal
  have hsum2 : ∀ ω, X1 ω + X2 ω = X ω := fun ω => by
    have := hs ω; simpa [Fin.sum_univ_two] using this
  have hX1 : Measurable X1 := hm 0
  have hX2 : Measurable X2 := hm 1
  have hn1 : ∀ ω, 0 ≤ X1 ω := fun ω => hnn 0 ω
  have hn2 : ∀ ω, 0 ≤ X2 ω := fun ω => hnn 1 ω
  have hX1M : ∀ ω, X1 ω ≤ M := fun ω => by linarith [hsum2 ω, hn2 ω, (hXM ω).2]
  have hX2M : ∀ ω, X2 ω ≤ M := fun ω => by linarith [hsum2 ω, hn1 ω, (hXM ω).2]
  have hXm : Measurable X := by
    have : X = fun ω => X1 ω + X2 ω := funext (fun ω => (hsum2 ω).symm)
    rw [this]; exact hX1.add hX2
  have hdiv : ∀ (δ : ℝ), 0 < δ → ∀ ω, δ * (X ω / δ) = X ω := fun δ hδ ω => by field_simp
  have key : ∀ δ : ℝ, 0 < δ → rho μ g X ≤ rho μ h X1 + rho μ h X2 + δ * g 1 := by
    intro δ hδ
    -- rounding down to the grid delta Z
    let Z : Ω → ℤ := fun ω => ⌊X ω / δ⌋
    let L : ℕ := ⌈M / δ⌉₊
    have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => Int.floor_nonneg.2 (div_nonneg (hXM ω).1 hδ.le)
    have hZL : ∀ ω, Z ω ≤ (L : ℤ) := fun ω => by
      have h1 : ((Z ω : ℤ) : ℝ) ≤ X ω / δ := Int.floor_le _
      have h2 : X ω / δ ≤ M / δ := div_le_div_of_nonneg_right (hXM ω).2 hδ.le
      have h3 : M / δ ≤ (L : ℝ) := Nat.le_ceil _
      have h4 : ((Z ω : ℤ) : ℝ) ≤ (L : ℝ) := by linarith
      exact_mod_cast h4
    have hZI : IntBdd L (fun ω => ((Z ω : ℤ) : ℝ)) :=
      intBdd_of_int (m := Z) hZ0 hZL (fun ω => rfl)
    have hZm : Measurable (fun ω => ((Z ω : ℤ) : ℝ)) :=
      Measurable.of_discrete.comp (Int.measurable_floor.comp (hXm.div_const δ))
    -- the rounded-down variable X' = delta Z and the allocation of X'
    have hX'le : ∀ ω, δ * ((Z ω : ℤ) : ℝ) ≤ X ω := fun ω => by
      have h1 : ((Z ω : ℤ) : ℝ) ≤ X ω / δ := Int.floor_le _
      have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
      rwa [hdiv δ hδ ω] at h2
    have hXle : ∀ ω, X ω ≤ δ * ((Z ω : ℤ) : ℝ) + δ := fun ω => by
      have h1 : X ω / δ < ((Z ω : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := mul_lt_mul_of_pos_left h1 hδ
      rw [hdiv δ hδ ω] at h2
      linarith [h2, show δ * (((Z ω : ℤ) : ℝ) + 1) = δ * ((Z ω : ℤ) : ℝ) + δ by ring]
    have hX'nn : ∀ ω, 0 ≤ δ * ((Z ω : ℤ) : ℝ) := fun ω =>
      mul_nonneg hδ.le (by exact_mod_cast hZ0 ω)
    let A1 : Ω → ℝ := fun ω => min (X1 ω) (δ * ((Z ω : ℤ) : ℝ))
    let A2 : Ω → ℝ := fun ω => δ * ((Z ω : ℤ) : ℝ) - min (X1 ω) (δ * ((Z ω : ℤ) : ℝ))
    have hA1le : ∀ ω, A1 ω ≤ X1 ω := fun ω => min_le_left _ _
    have hA2le : ∀ ω, A2 ω ≤ X2 ω := fun ω => by
      rcases le_total (X1 ω) (δ * ((Z ω : ℤ) : ℝ)) with h1 | h1
      · have : A2 ω = δ * ((Z ω : ℤ) : ℝ) - X1 ω := by simp only [A2, min_eq_left h1]
        linarith [hsum2 ω, hX'le ω]
      · have : A2 ω = 0 := by simp only [A2, min_eq_right h1]; ring
        linarith [hn2 ω]
    have hA : IsAlloc (fun ω => δ * ((Z ω : ℤ) : ℝ)) ![A1, A2] := by
      refine ⟨?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact hX1.min (measurable_const.mul hZm)
        · exact (measurable_const.mul hZm).sub (hX1.min (measurable_const.mul hZm))
      · intro i ω; fin_cases i
        · exact le_min (hnn 0 ω) (hX'nn ω)
        · exact sub_nonneg.2 (min_le_right _ _)
      · intro ω
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, A1, A2]
        ring
    have hcost1 := scaled_int hmono h0 HInt hδ hZI hA
    have hmon1 : rho μ h A1 ≤ rho μ h X1 :=
      rho_mono_bdd hmono h0 hM (fun ω => (hA1le ω).trans (hX1M ω)) hX1M hA1le
    have hmon2 : rho μ h A2 ≤ rho μ h X2 :=
      rho_mono_bdd hmono h0 hM (fun ω => (hA2le ω).trans (hX2M ω)) hX2M hA2le
    have hshift := rho_shift (μ := μ) hgm hg0 g0 hδ (X := X) (X' := fun ω => δ * ((Z ω : ℤ) : ℝ))
      hM hX'nn hXle (fun ω => (hXM ω).2) (fun ω => (hX'le ω).trans (hXM ω).2)
    linarith [hcost1, hmon1, hmon2, hshift]
  -- let delta go to 0
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hpos : 0 < |g 1| + 1 := by positivity
  have hd : 0 < ε / (|g 1| + 1) := div_pos hε hpos
  have h1 := key (ε / (|g 1| + 1)) hd
  have h2 : ε / (|g 1| + 1) * g 1 ≤ ε / (|g 1| + 1) * |g 1| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hd.le
  have h3 : ε / (|g 1| + 1) * |g 1| ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith [abs_nonneg (g 1)]
  linarith

end EqLayerLimit
