/-
eq:ups:C1 (iii) on the real definitions (EqBase `UPS`, distortion agents ρ_w, allocations of X).

Setting: a probability space, X measurable with X ω ∈ {1,2} for every ω and P(X = 2) = 4/5,
two distortion agents with the weighting function `w3` (C1W3.lean). Then
* `P2_mem`  : (105/376, 253/188) ∈ UPS(X)        (give X·1{X=1}/1 to agent 1 and the rest to agent 2)
* `P1_mem`  : (1213/1504, 1213/1504) ∈ UPS(X), given an event E ⊆ {X = 1} with P(E) = 1/10
              (under ER: E = {X = 1, U < 1/2})
* `seg_not_mem` : for 0 < θ < 1, θ P1 + (1-θ) P2 ∉ UPS(X).

Proof of `seg_not_mem` (the document's argument, made exact):
for an allocation (Z, X - Z) and s ∈ (0,1] put A(s) = P(Z > s, X = 1), B(s) = P(Z > s, X = 2),
C(s) = P(Z > 1+s, X = 2). Then (layer formula, reflection s ↦ 1-s, 2-s, and P(Z ≥ s) = P(Z > s) for
a.e. s)  811 U_1 + 793 U_2 = ∫_0^1 G3(A(s),B(s),C(s)) ds.  By `G3_core` the integrand is ≥ m with
equality only at (1/10,4/5,0) and (1/5,0,0); on the segment 811 U_1 + 793 U_2 = m, so a.e. s gives
one of the two points; A and B are nonincreasing, so only one of them occurs, and then U_1 is
1213/1504 or 420/1504, i.e. θ = 1 or θ = 0.
-/
import C1Core

open MeasureTheory Set EqBase

namespace EqUpsC1

/-- the end points of the segment in (iii) -/
noncomputable def P1 : Fin 2 → ℝ := ![1213/1504, 1213/1504]
noncomputable def P2 : Fin 2 → ℝ := ![105/376, 253/188]

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma ae_le_eq_lt (E : Set Ω) (hE : MeasurableSet E) (g : Ω → ℝ) :
    ∀ᵐ s ∂(volume : Measure ℝ), μ.real ({ω | s ≤ g ω} ∩ E) = μ.real ({ω | s < g ω} ∩ E) := by
  filter_upwards [meas_le_ae_eq_meas_lt (μ.restrict E) (volume : Measure ℝ) g] with s hs
  simp only [Measure.restrict_apply' hE] at hs
  unfold Measure.real
  rw [hs]

lemma ae_le_eq_lt' (E : Set Ω) (hE : MeasurableSet E) (g : Ω → ℝ) (c : ℝ) :
    ∀ᵐ s ∂(volume : Measure ℝ),
      μ.real ({ω | c + s ≤ g ω} ∩ E) = μ.real ({ω | c + s < g ω} ∩ E) := by
  filter_upwards [meas_le_ae_eq_meas_lt (μ.restrict E) (volume : Measure ℝ) (fun ω => g ω - c)]
    with s hs
  simp only [Measure.restrict_apply' hE] at hs
  have e1 : {ω | c + s ≤ g ω} = {ω | s ≤ g ω - c} := by
    ext ω; simp only [mem_setOf_eq]; constructor <;> intro h <;> linarith
  have e2 : {ω | c + s < g ω} = {ω | s < g ω - c} := by
    ext ω; simp only [mem_setOf_eq]; constructor <;> intro h <;> linarith
  unfold Measure.real
  rw [e1, e2, hs]

lemma real_compl_inter {S E : Set Ω} (hS : MeasurableSet S) (hE : MeasurableSet E) :
    μ.real (Sᶜ ∩ E) = μ.real E - μ.real (S ∩ E) := by
  have e : E = (S ∩ E) ∪ (Sᶜ ∩ E) := by
    ext ω; by_cases h : ω ∈ S <;> simp [h]
  have hd : Disjoint (S ∩ E) (Sᶜ ∩ E) := Set.disjoint_left.mpr (fun ω h1 h2 => h2.1 h1.1)
  have := measureReal_union (μ := μ) hd (hS.compl.inter hE)
  rw [← e] at this
  linarith

lemma real_split {E1 E2 S : Set Ω} (hE2 : MeasurableSet E2) (hS : MeasurableSet S)
    (hd : Disjoint E1 E2) (hcov : ∀ ω, ω ∈ E1 ∨ ω ∈ E2) :
    μ.real S = μ.real (S ∩ E1) + μ.real (S ∩ E2) := by
  have e : S = (S ∩ E1) ∪ (S ∩ E2) := by
    ext ω; rcases hcov ω with h | h <;> simp [h] <;> tauto
  have hd' : Disjoint (S ∩ E1) (S ∩ E2) :=
    Set.disjoint_left.mpr (fun ω h1 h2 => Set.disjoint_left.mp hd h1.2 h2.2)
  have := measureReal_union (μ := μ) hd' (hS.inter hE2)
  rw [← e] at this
  exact this

lemma inter_congr' {S T E : Set Ω} (h : ∀ ω ∈ E, (ω ∈ S ↔ ω ∈ T)) : S ∩ E = T ∩ E := by
  ext ω; constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h ω h2).mp h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(h ω h2).mpr h1, h2⟩

/-- `A(s) = P(Z > s, X = 1)` -/
noncomputable def segA (μ : Measure Ω) (X Z : Ω → ℝ) (s : ℝ) : ℝ :=
  μ.real ({ω | s < Z ω} ∩ {ω | X ω = 1})
/-- `B(s) = P(Z > s, X = 2)` -/
noncomputable def segB (μ : Measure Ω) (X Z : Ω → ℝ) (s : ℝ) : ℝ :=
  μ.real ({ω | s < Z ω} ∩ {ω | X ω = 2})
/-- `C(s) = P(Z > 1 + s, X = 2)` -/
noncomputable def segC (μ : Measure Ω) (X Z : Ω → ℝ) (s : ℝ) : ℝ :=
  μ.real ({ω | 1 + s < Z ω} ∩ {ω | X ω = 2})

variable {X Z : Ω → ℝ}

lemma mE1 (hX : Measurable X) : MeasurableSet {ω | X ω = 1} := measurableSet_eq_fun hX measurable_const
lemma mE2 (hX : Measurable X) : MeasurableSet {ω | X ω = 2} := measurableSet_eq_fun hX measurable_const

lemma dE12 : Disjoint {ω | X ω = 1} {ω | X ω = 2} :=
  Set.disjoint_left.mpr (fun ω (h1 : X ω = 1) (h2 : X ω = 2) => by rw [h1] at h2; norm_num at h2)

lemma probE1 (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) : μ.real {ω | X ω = 1} = 1/5 := by
  have : {ω | X ω = 1} = {ω | X ω = 2}ᶜ := by
    ext ω; rcases hX12 ω with h | h <;> simp [h] <;> norm_num
  rw [this, probReal_compl_eq_one_sub (mE2 hX), hP2]; norm_num

section seg
variable (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2) (hP2 : μ.real {ω | X ω = 2} = 4/5)
  (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZX : ∀ ω, Z ω ≤ X ω)
include hX hX12 hZm hZX

lemma surv_Z (s : ℝ) : surv μ Z s = segA μ X Z s + segB μ X Z s := by
  unfold surv segA segB
  exact real_split (mE2 hX) (measurableSet_lt measurable_const hZm) dE12 hX12

lemma surv_Z1 {s : ℝ} (hs : 0 ≤ s) : surv μ Z (1 + s) = segC μ X Z s := by
  unfold surv segC
  rw [real_split (μ := μ) (S := {ω | 1 + s < Z ω}) (mE2 hX)
    (measurableSet_lt measurable_const hZm) dE12 hX12]
  have : {ω | 1 + s < Z ω} ∩ {ω | X ω = 1} = ∅ := by
    ext ω; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith [hZX ω]
  rw [this]; simp

include hP2 hZ0 in
lemma surv_W1 : ∀ᵐ s ∂(volume : Measure ℝ),
    surv μ (fun ω => X ω - Z ω) (1 - s) = 1 - segA μ X Z s - segC μ X Z s := by
  filter_upwards [ae_le_eq_lt (μ := μ) _ (mE1 hX) Z, ae_le_eq_lt' (μ := μ) _ (mE2 hX) Z 1]
    with s h1 h2
  unfold surv segA segC
  have hW : Measurable fun ω => X ω - Z ω := hX.sub hZm
  rw [real_split (μ := μ) (S := {ω | 1 - s < X ω - Z ω}) (mE2 hX)
    (measurableSet_lt measurable_const hW) dE12 hX12]
  have e1 : {ω | 1 - s < X ω - Z ω} ∩ {ω | X ω = 1} = {ω | s ≤ Z ω}ᶜ ∩ {ω | X ω = 1} := by
    refine inter_congr' (fun ω (hω : X ω = 1) => ?_)
    simp only [mem_setOf_eq, mem_compl_iff, not_le, hω]
    constructor <;> intro h <;> linarith
  have e2 : {ω | 1 - s < X ω - Z ω} ∩ {ω | X ω = 2} = {ω | 1 + s ≤ Z ω}ᶜ ∩ {ω | X ω = 2} := by
    refine inter_congr' (fun ω (hω : X ω = 2) => ?_)
    simp only [mem_setOf_eq, mem_compl_iff, not_le, hω]
    constructor <;> intro h <;> linarith
  rw [e1, e2, real_compl_inter (S := {ω | s ≤ Z ω}) (measurableSet_le measurable_const hZm) (mE1 hX),
    real_compl_inter (S := {ω | 1 + s ≤ Z ω}) (measurableSet_le measurable_const hZm) (mE2 hX),
    h1, h2, probE1 hX hX12 hP2, hP2]
  ring

include hP2 hZ0 in
lemma surv_W2 : ∀ᵐ s ∂(volume : Measure ℝ), s ≤ 1 →
    surv μ (fun ω => X ω - Z ω) (2 - s) = 4/5 - segB μ X Z s := by
  filter_upwards [ae_le_eq_lt (μ := μ) _ (mE2 hX) Z] with s h1 hs1
  unfold surv segB
  have hW : Measurable fun ω => X ω - Z ω := hX.sub hZm
  rw [real_split (μ := μ) (S := {ω | 2 - s < X ω - Z ω}) (mE2 hX)
    (measurableSet_lt measurable_const hW) dE12 hX12]
  have e0 : {ω | 2 - s < X ω - Z ω} ∩ {ω | X ω = 1} = ∅ := by
    ext ω; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; rw [h2] at h1; linarith [hZ0 ω]
  have e2 : {ω | 2 - s < X ω - Z ω} ∩ {ω | X ω = 2} = {ω | s ≤ Z ω}ᶜ ∩ {ω | X ω = 2} := by
    refine inter_congr' (fun ω (hω : X ω = 2) => ?_)
    simp only [mem_setOf_eq, mem_compl_iff, not_le, hω]
    constructor <;> intro h <;> linarith
  rw [e0, e2, real_compl_inter (S := {ω | s ≤ Z ω}) (measurableSet_le measurable_const hZm) (mE2 hX),
    h1, hP2]
  simp

include hP2 hZ0 in
lemma seg_bounds (s : ℝ) : 0 ≤ segA μ X Z s ∧ segA μ X Z s ≤ 1/5 ∧ 0 ≤ segC μ X Z s ∧
    segC μ X Z s ≤ segB μ X Z s ∧ segB μ X Z s ≤ 4/5 := by
  refine ⟨measureReal_nonneg, ?_, measureReal_nonneg, ?_, ?_⟩
  · rw [← probE1 hX hX12 hP2]; exact measureReal_mono inter_subset_right
  · exact measureReal_mono (inter_subset_inter_left _ (fun ω (h : 1 + s < Z ω) =>
      show s < Z ω by linarith))
  · rw [← hP2]; exact measureReal_mono inter_subset_right

omit hX hX12 hZm hZX in
lemma segA_anti : Antitone (segA μ X Z) := fun s t hst =>
  measureReal_mono (inter_subset_inter_left _ (fun ω (h : t < Z ω) => show s < Z ω by linarith))

omit hX hX12 hZm hZX in
lemma segB_anti : Antitone (segB μ X Z) := fun s t hst =>
  measureReal_mono (inter_subset_inter_left _ (fun ω (h : t < Z ω) => show s < Z ω by linarith))

end seg

/-- `ρ_w(W) = ∫_0^1 w(S_W(s)) ds + ∫_0^1 w(S_W(1+s)) ds` for `W ≤ 2` -/
lemma rho_split_fwd {W : Ω → ℝ} (hW : ∀ ω, W ω ≤ 2) :
    rho μ w3 W = (∫ s in (0:ℝ)..1, w3 (surv μ W s)) + ∫ s in (0:ℝ)..1, w3 (surv μ W (1 + s)) := by
  rw [rho_eq_interval w3_weight.zero (by norm_num) hW]
  have hint := fun a b => (wsurv_antitone (μ := μ) w3_weight W).intervalIntegrable
    (μ := volume) (a := a) (b := b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 2)]
  congr 1
  rw [intervalIntegral.integral_comp_add_left (fun t => w3 (surv μ W t)) (1:ℝ)]
  norm_num

/-- `ρ_w(W) = ∫_0^1 w(S_W(1-s)) ds + ∫_0^1 w(S_W(2-s)) ds` for `W ≤ 2` -/
lemma rho_split_rev {W : Ω → ℝ} (hW : ∀ ω, W ω ≤ 2) :
    rho μ w3 W = (∫ s in (0:ℝ)..1, w3 (surv μ W (1 - s))) +
      ∫ s in (0:ℝ)..1, w3 (surv μ W (2 - s)) := by
  rw [rho_eq_interval w3_weight.zero (by norm_num) hW]
  have hint := fun a b => (wsurv_antitone (μ := μ) w3_weight W).intervalIntegrable
    (μ := volume) (a := a) (b := b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 2),
    intervalIntegral.integral_comp_sub_left (fun t => w3 (surv μ W t)) (1:ℝ),
    intervalIntegral.integral_comp_sub_left (fun t => w3 (surv μ W t)) (2:ℝ)]
  norm_num

/-- (iii), first end point: `(105/376, 253/188) ∈ UPS` -/
theorem P2_mem (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) : P2 ∈ UPS (n := 2) μ w3 X := by
  refine ⟨![fun ω => 2 - X ω, fun ω => 2 * X ω - 2],
    ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩, fun i => ?_⟩
  · fin_cases i
    · exact measurable_const.sub hX
    · exact (measurable_const.mul hX).sub measurable_const
  · fin_cases i <;> rcases hX12 ω with h | h <;> simp [h] <;> norm_num
  · simp [Fin.sum_univ_two]; ring
  · fin_cases i
    · show (105/376 : ℝ) = rho μ w3 (fun ω => 2 - X ω)
      rw [rho_indicator (E := {ω | X ω = 1}) w3_weight zero_le_one
        (fun ω (h : X ω = 1) => by rw [h]; norm_num)
        (fun ω h => by
          rcases hX12 ω with h' | h'
          · exact absurd h' h
          · rw [h']; norm_num), probE1 hX hX12 hP2]
      norm_num [w3]
    · show (253/188 : ℝ) = rho μ w3 (fun ω => 2 * X ω - 2)
      rw [rho_indicator (E := {ω | X ω = 2}) w3_weight (d := 2) (by norm_num)
        (fun ω (h : X ω = 2) => by rw [h]; norm_num)
        (fun ω h => by
          rcases hX12 ω with h' | h'
          · rw [h']; norm_num
          · exact absurd h' h), hP2]
      norm_num [w3]

/-- (iii), second end point: `(1213/1504, 1213/1504) ∈ UPS`, given `E ⊆ {X = 1}` with `P(E) = 1/10` -/
theorem P1_mem (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) {E : Set Ω} (hE : MeasurableSet E)
    (hE1 : E ⊆ {ω | X ω = 1}) (hPE : μ.real E = 1/10) : P1 ∈ UPS (n := 2) μ w3 X := by
  have hd : Disjoint {ω | X ω = 2} E := Set.disjoint_left.mpr (fun ω (h2 : X ω = 2) hE' => by
    have h1 : X ω = 1 := hE1 hE'
    rw [h1] at h2; norm_num at h2)
  refine ⟨![({ω | X ω = 2} ∪ E).indicator (fun _ => 1), Eᶜ.indicator (fun _ => 1)],
    ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩, fun i => ?_⟩
  · fin_cases i
    · exact measurable_const.indicator ((mE2 hX).union hE)
    · exact measurable_const.indicator hE.compl
  · fin_cases i <;> simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hω : ω ∈ E
    · have h1 : X ω = 1 := hE1 hω
      simp [Set.indicator, hω, h1]
    · rcases hX12 ω with h | h
      · simp [Set.indicator, hω, h]
      · simp [Set.indicator, hω, h]; norm_num
  · fin_cases i
    · show (1213/1504 : ℝ) = rho μ w3 (({ω | X ω = 2} ∪ E).indicator (fun _ => 1))
      rw [rho_ind w3_weight _ zero_le_one, measureReal_union hd hE, hP2, hPE]
      norm_num [w3]
    · show (1213/1504 : ℝ) = rho μ w3 (Eᶜ.indicator (fun _ => 1))
      rw [rho_ind w3_weight _ zero_le_one, probReal_compl_eq_one_sub hE, hPE]
      norm_num [w3]

/-- (iii): the open segment between the two end points misses `UPS` -/
theorem seg_not_mem (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    θ • P1 + (1 - θ) • P2 ∉ UPS (n := 2) μ w3 X := by
  rintro ⟨Y, ⟨hm, hn, hs⟩, hu⟩
  have hsum : ∀ ω, (Y 0) ω + Y 1 ω = X ω := fun ω => by simpa [Fin.sum_univ_two] using hs ω
  have hZm : Measurable (Y 0) := hm 0
  have hZ0 : ∀ ω, 0 ≤ (Y 0) ω := hn 0
  have hZX : ∀ ω, (Y 0) ω ≤ X ω := fun ω => by linarith [hn 1 ω, hsum ω]
  have hX2 : ∀ ω, X ω ≤ 2 := fun ω => by rcases hX12 ω with h | h <;> linarith
  have hY1 : Y 1 = fun ω => X ω - (Y 0) ω := funext fun ω => by linarith [hsum ω]
  have u0 : θ * (1213/1504) + (1 - θ) * (105/376) = rho μ w3 (Y 0) := by
    have := hu 0; simp [P1, P2] at this; linarith
  have u1 : θ * (1213/1504) + (1 - θ) * (253/188) = rho μ w3 (fun ω => X ω - Y 0 ω) := by
    have := hu 1; rw [hY1] at this; simp [P1, P2] at this; linarith
  -- the four layer functions
  have hW2 : ∀ ω, (fun ω => X ω - Y 0 ω) ω ≤ 2 := fun ω => by
    show X ω - (Y 0) ω ≤ 2; linarith [hX2 ω, hZ0 ω]
  have hZ2 : ∀ ω, (Y 0) ω ≤ 2 := fun ω => le_trans (hZX ω) (hX2 ω)
  have aZ := wsurv_antitone (μ := μ) w3_weight (Y 0)
  have aW := wsurv_antitone (μ := μ) w3_weight (fun ω => X ω - Y 0 ω)
  have i1 : IntervalIntegrable (fun s => w3 (surv μ (Y 0) s)) volume 0 1 := aZ.intervalIntegrable
  have m3 : Antitone (fun s : ℝ => w3 (surv μ (Y 0) (1 + s))) :=
    fun a b hab => aZ (by linarith : 1 + a ≤ 1 + b)
  have m2 : Monotone (fun s : ℝ => w3 (surv μ (fun ω => X ω - Y 0 ω) (1 - s))) :=
    fun a b hab => aW (by linarith : 1 - b ≤ 1 - a)
  have m4 : Monotone (fun s : ℝ => w3 (surv μ (fun ω => X ω - Y 0 ω) (2 - s))) :=
    fun a b hab => aW (by linarith : 2 - b ≤ 2 - a)
  have i3 : IntervalIntegrable (fun s => w3 (surv μ (Y 0) (1 + s))) volume 0 1 :=
    m3.intervalIntegrable
  have i2 : IntervalIntegrable (fun s => w3 (surv μ (fun ω => X ω - Y 0 ω) (1 - s))) volume 0 1 :=
    m2.intervalIntegrable
  have i4 : IntervalIntegrable (fun s => w3 (surv μ (fun ω => X ω - Y 0 ω) (2 - s))) volume 0 1 :=
    m4.intervalIntegrable
  have U1 := rho_split_fwd (μ := μ) (W := Y 0) hZ2
  have U2 := rho_split_rev (μ := μ) (W := fun ω => X ω - Y 0 ω) hW2
  -- the weighted integrand
  set I : ℝ → ℝ := fun s => 811 * w3 (surv μ (Y 0) s) + 811 * w3 (surv μ (Y 0) (1 + s)) +
    793 * w3 (surv μ (fun ω => X ω - Y 0 ω) (1 - s)) + 793 * w3 (surv μ (fun ω => X ω - Y 0 ω) (2 - s)) with hIdef
  have j1 : IntervalIntegrable (fun s => 811 * w3 (surv μ (Y 0) s)) volume 0 1 := i1.const_mul 811
  have j3 : IntervalIntegrable (fun s => 811 * w3 (surv μ (Y 0) (1 + s))) volume 0 1 :=
    i3.const_mul 811
  have j2 : IntervalIntegrable (fun s => 793 * w3 (surv μ (fun ω => X ω - Y 0 ω) (1 - s)))
    volume 0 1 := i2.const_mul 793
  have j4 : IntervalIntegrable (fun s => 793 * w3 (surv μ (fun ω => X ω - Y 0 ω) (2 - s)))
    volume 0 1 := i4.const_mul 793
  have j13 : IntervalIntegrable (fun s => 811 * w3 (surv μ (Y 0) s) +
    811 * w3 (surv μ (Y 0) (1 + s))) volume 0 1 := j1.add j3
  have j132 : IntervalIntegrable (fun s => 811 * w3 (surv μ (Y 0) s) +
    811 * w3 (surv μ (Y 0) (1 + s)) + 793 * w3 (surv μ (fun ω => X ω - Y 0 ω) (1 - s)))
    volume 0 1 := j13.add j2
  have iI : IntervalIntegrable I volume 0 1 := j132.add j4
  have hIint : ∫ s in (0:ℝ)..1, I s = 1604 * 1213 / 1504 := by
    simp only [hIdef]
    rw [intervalIntegral.integral_add j132 j4, intervalIntegral.integral_add j13 j2,
      intervalIntegral.integral_add j1 j3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  -- a.e. on (0,1], the integrand is G3 at (A,B,C)
  have hIG : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0:ℝ) 1 →
      I s = G3 (segA μ X (Y 0) s) (segB μ X (Y 0) s) (segC μ X (Y 0) s) := by
    filter_upwards [surv_W1 hX hX12 hP2 hZm hZ0 hZX, surv_W2 hX hX12 hP2 hZm hZ0 hZX]
      with s h1 h2 hs
    simp only [hIdef, G3]
    rw [surv_Z hX hX12 hZm hZX s, surv_Z1 hX hX12 hZm hZX hs.1.le, h1, h2 hs.2]
    ring
  have hB := seg_bounds hX hX12 hP2 hZm hZ0 hZX
  have hGm : ∀ s, (1604 * 1213 / 1504 : ℝ) ≤ G3 (segA μ X (Y 0) s) (segB μ X (Y 0) s) (segC μ X (Y 0) s) :=
    fun s => (G3_core _ _ _ (hB s).1 (hB s).2.1 (hB s).2.2.1 (hB s).2.2.2.1 (hB s).2.2.2.2).1
  -- hence I = m a.e. on (0,1]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun s => I s - 1604 * 1213 / 1504 := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hIG] with s h hs
    rw [Pi.zero_apply, h hs]; linarith [hGm s]
  have hzero : ∫ s in (0:ℝ)..1, (I s - 1604 * 1213 / 1504) = 0 := by
    rw [intervalIntegral.integral_sub iI intervalIntegrable_const, hIint]; simp
  have hint : IntegrableOn (fun s => I s - 1604 * 1213 / 1504) (Ioc (0:ℝ) 1) :=
    (iI.sub intervalIntegrable_const).1
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_eq_zero_iff_of_nonneg_ae hnn hint] at hzero
  have hpts : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0:ℝ) 1 →
      (segA μ X (Y 0) s = 1/10 ∧ segB μ X (Y 0) s = 4/5 ∧ segC μ X (Y 0) s = 0) ∨
      (segA μ X (Y 0) s = 1/5 ∧ segB μ X (Y 0) s = 0 ∧ segC μ X (Y 0) s = 0) := by
    have := (ae_restrict_iff' measurableSet_Ioc).mp hzero
    filter_upwards [this, hIG] with s h0 h hs
    have e := h0 hs
    simp only [Pi.zero_apply] at e
    exact (G3_core _ _ _ (hB s).1 (hB s).2.1 (hB s).2.2.1 (hB s).2.2.2.1 (hB s).2.2.2.2).2
      (by rw [← h hs]; linarith)
  -- U_1 as an integral of w(A+B) + w(C)
  have hU1 : rho μ w3 (Y 0) = ∫ s in (0:ℝ)..1, (w3 (surv μ (Y 0) s) + w3 (surv μ (Y 0) (1 + s))) := by
    rw [U1, intervalIntegral.integral_add i1 i3]
  have hU1' : ∀ s ∈ Ioc (0:ℝ) 1, w3 (surv μ (Y 0) s) + w3 (surv μ (Y 0) (1 + s)) =
      w3 (segA μ X (Y 0) s + segB μ X (Y 0) s) + w3 (segC μ X (Y 0) s) := fun s hs => by
    rw [surv_Z hX hX12 hZm hZX s, surv_Z1 hX hX12 hZm hZX hs.1.le]
  by_cases hex : ∃ t, segA μ X (Y 0) t = 1/10 ∧ segB μ X (Y 0) t = 4/5
  · -- only the first point occurs: U_1 = 1213/1504, so θ = 1
    obtain ⟨t, ht1, ht2⟩ := hex
    have hc : ∫ s in (0:ℝ)..1, (w3 (surv μ (Y 0) s) + w3 (surv μ (Y 0) (1 + s))) =
        ∫ s in (0:ℝ)..1, (1213/1504 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le zero_le_one]
      filter_upwards [hpts] with s h hs
      rw [hU1' s hs]
      rcases h hs with ⟨a1, b1, c1⟩ | ⟨a2, b2, c2⟩
      · rw [a1, b1, c1]; norm_num [w3]
      · exfalso
        rcases le_total t s with hts | hst
        · have := segA_anti (μ := μ) (X := X) (Z := Y 0) hts; linarith
        · have := segB_anti (μ := μ) (X := X) (Z := Y 0) hst; linarith
    rw [hU1, hc] at u0
    rw [intervalIntegral.integral_const] at u0
    simp only [smul_eq_mul, sub_zero, one_mul] at u0
    linarith
  · -- only the second point occurs: U_1 = 420/1504, so θ = 0
    have hc : ∫ s in (0:ℝ)..1, (w3 (surv μ (Y 0) s) + w3 (surv μ (Y 0) (1 + s))) =
        ∫ s in (0:ℝ)..1, (105/376 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le zero_le_one]
      filter_upwards [hpts] with s h hs
      rw [hU1' s hs]
      rcases h hs with ⟨a1, b1, c1⟩ | ⟨a2, b2, c2⟩
      · exact absurd ⟨s, a1, b1⟩ hex
      · rw [a2, b2, c2]; norm_num [w3]
    rw [hU1, hc] at u0
    rw [intervalIntegral.integral_const] at u0
    simp only [smul_eq_mul, sub_zero, one_mul] at u0
    linarith

end

end EqUpsC1

#print axioms EqUpsC1.P1_mem
#print axioms EqUpsC1.P2_mem
#print axioms EqUpsC1.seg_not_mem
