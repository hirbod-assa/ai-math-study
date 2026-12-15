/-
eq:layer:main, file LayerUpper (opus/layer): Theorem eq:layer:main (ii) and the equality.

* `upper_int`  : strictly S-shaped w, integer Z ≤ K on an atomless space: an allocation of Z with
                 cost exactly ρ_{w□w}(Z) (proof of (ii), "Strictly S-shaped h, finitely valued X":
                 splits (u*(p_m), ℓ*(p_m)), Lemma eqP:layer:sel, Lemma eqP:layer:real, eqP:tools:aff(b)).
* `upper_bdd`  : (ii) □^2ρ_h(X) ≤ ρ_{h□h}(X) for every bounded X ≥ 0 on an atomless space
                 ("General S-shaped h": h_η = h + ηq; "Bounded X": X'' = δ⌈X/δ⌉).
* `layer_identity` : the equality □^2ρ_h(X) = ρ_{h□h}(X) for bounded X ≥ 0 on an atomless space.
-/
import LayerLower
import LayerChain
import LayerSelect
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory Set EqBase EqLayerRoundA EqLayerLimit

namespace LayerOpus

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- the finite case for strictly S-shaped `w` -/
theorem upper_int (ha : EqAtomless.Atomless μ) {w : ℝ → ℝ} {t0 : ℝ}
    (hc : ContinuousOn w (Icc 0 1)) (hm : MonotoneOn w (Icc 0 1)) (hw0 : w 0 = 0)
    (ht0 : t0 ∈ Icc (0:ℝ) 1) (hscv : StrictConvexOn ℝ (Icc 0 t0) w)
    (hscc : StrictConcaveOn ℝ (Icc t0 1) w) {K : ℕ} {Z : Ω → ℕ} (hZm : Measurable Z)
    (hZK : ∀ ω, Z ω ≤ K) :
    ∃ A1 A2 : Ω → ℝ, Measurable A1 ∧ Measurable A2 ∧ (∀ ω, 0 ≤ A1 ω) ∧ (∀ ω, 0 ≤ A2 ω) ∧
      (∀ ω, A1 ω + A2 ω = Z ω) ∧ (∀ ω, A1 ω ≤ K) ∧ (∀ ω, A2 ω ≤ K) ∧
      rho μ w A1 + rho μ w A2 = rho μ (boxn 2 w) (fun ω => (Z ω : ℝ)) := by
  have hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ w x := fun x hx => by
    have := hm ⟨le_rfl, zero_le_one⟩ hx hx.1; rwa [hw0] at this
  set p : ℕ → ℝ := fun m => μ.real {ω | m < Z ω} with hpdef
  have hp : ∀ m, p m ∈ Icc (0:ℝ) 1 := fun m => ⟨measureReal_nonneg, measureReal_le_one⟩
  have hpa : ∀ m < K, p (m + 1) ≤ p m := fun m _ =>
    measureReal_mono (fun ω (h : m + 1 < Z ω) => (show m < Z ω by omega))
  have hpK : p K = 0 := by
    have : {ω | K < Z ω} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; have := hZK ω; omega
    simp only [hpdef, this, measureReal_empty]
  obtain ⟨hla, M, hMK, hinc, hdec⟩ := unimodal_sel hc hnn ht0 hscv hscc p hp hpa hpK
  have hu0 : ∀ m, 0 ≤ p m - lsel w (p m) := fun m => by
    linarith [(lsel_props hc hnn (hp m)).2.1]
  have hl0 : ∀ m, 0 ≤ lsel w (p m) := fun m => by
    linarith [(lsel_props hc hnn (hp m)).1, (hp m).1]
  obtain ⟨A1, A2, h1, h2, h3, h4, h5, h6, h7, hcost⟩ := alloc_of_splits ha hZm hZK hm hw0
    (u := fun m => p m - lsel w (p m)) (l := fun m => lsel w (p m)) hu0 hl0
    (fun m => by simp only [hpdef]; ring) hla hMK hinc hdec
  refine ⟨A1, A2, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rw [hcost, rho_nat (box2_mono hm hnn) (box2_zero hnn hw0) hZK]
  exact Finset.sum_congr rfl (fun m _ => (lsel_props hc hnn (hp m)).2.2)

/-- `ρ` is monotone in the distortion -/
lemma rho_le_of_le {w1 w2 : ℝ → ℝ} (hm1 : MonotoneOn w1 (Icc 0 1)) (hm2 : MonotoneOn w2 (Icc 0 1))
    (h10 : w1 0 = 0) (h20 : w2 0 = 0) (hle : ∀ x ∈ Icc (0:ℝ) 1, w1 x ≤ w2 x) {B : ℝ} (hB : 0 ≤ B)
    {Y : Ω → ℝ} (hY : ∀ ω, Y ω ≤ B) : rho μ w1 Y ≤ rho μ w2 Y := by
  rw [rho_eq_interval h10 hB hY, rho_eq_interval h20 hB hY]
  exact intervalIntegral.integral_mono_on hB (wsurv_antitone' hm1 Y).intervalIntegrable
    (wsurv_antitone' hm2 Y).intervalIntegrable (fun t _ => hle _ (surv_mem t))

lemma rho_nonneg {w : ℝ → ℝ} (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ w x) (Y : Ω → ℝ) : 0 ≤ rho μ w Y :=
  setIntegral_nonneg measurableSet_Ioi (fun t _ => hnn _ (surv_mem t))

lemma costs_bdd {h : ℝ → ℝ} (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) (X : Ω → ℝ) :
    BddBelow (costs μ 2 h X) :=
  ⟨0, by rintro v ⟨Y, -, rfl⟩; exact Finset.sum_nonneg (fun i _ => rho_nonneg hnn (Y i))⟩

/-- **Theorem eq:layer:main (ii)**: on an atomless space, `□^2ρ_h(X) ≤ ρ_{h□h}(X)` for bounded `X ≥ 0`. -/
theorem upper_bdd (ha : EqAtomless.Atomless μ) {h : ℝ → ℝ} (hw : IsWeight h) (hS : IsSShaped h)
    {M : ℝ} (hM : 0 ≤ M) {X : Ω → ℝ} (hXm : Measurable X) (hXM : ∀ ω, 0 ≤ X ω ∧ X ω ≤ M) :
    boxRho μ 2 h X ≤ rho μ (boxn 2 h) X := by
  obtain ⟨hc, t0, ht0, hcv, hcc⟩ := hS
  have hnn := weight_nonneg hw
  have hgm := box2_mono hw.mono hnn
  have hgnn : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ boxn 2 h s := fun s hs => box2_nonneg hnn hs
  have hg0 := box2_zero hnn hw.zero
  have hg1 : boxn 2 h 1 ≤ 1 := by
    have := box2_le_self hnn hw.zero (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ Icc (0:ℝ) 1)
    rwa [hw.one] at this
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  set η := ε / (4 * (M + ε) + 4) with hηdef
  have hη : 0 < η := by positivity
  set w := hpert h t0 η
  have hwc := hpert_cont ht0 hη hc
  have hwm := hpert_mono ht0 hη hw.mono
  have hw0 := hpert_zero ht0 hη hw.zero
  have hwnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ w x := fun x hx => (hnn x hx).trans (hpert_ge ht0 hη hx)
  -- the grid variable Z = ⌈X/δ⌉
  set Z : Ω → ℕ := fun ω => ⌈X ω / δ⌉₊
  set K : ℕ := ⌈M / δ⌉₊
  have hZm : Measurable Z := Nat.measurable_ceil.comp (hXm.div_const δ)
  have hZK : ∀ ω, Z ω ≤ K := fun ω =>
    Nat.ceil_mono (div_le_div_of_nonneg_right (hXM ω).2 hδ.le)
  have hXZ : ∀ ω, X ω ≤ δ * Z ω := fun ω => by
    have := Nat.le_ceil (X ω / δ)
    have := mul_le_mul_of_nonneg_left this hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  have hZX : ∀ ω, δ * Z ω ≤ X ω + δ := fun ω => by
    have := Nat.ceil_lt_add_one (div_nonneg (hXM ω).1 hδ.le)
    have := mul_lt_mul_of_pos_left this hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at this
    exact this.le
  have hKδ : δ * K ≤ M + δ := by
    have := Nat.ceil_lt_add_one (div_nonneg hM hδ.le)
    have := mul_lt_mul_of_pos_left this hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at this
    exact this.le
  -- the finite allocation for the strictly S-shaped w
  obtain ⟨A1, A2, hA1m, hA2m, hA10, hA20, hA12, hA1K, hA2K, hcost⟩ :=
    upper_int ha hwc hwm hw0 ht0 (hpert_strictConvex ht0 hη hcv) (hpert_strictConcave ht0 hη hcc)
      hZm hZK
  set B1 : Ω → ℝ := fun ω => δ * A1 ω
  set B2 : Ω → ℝ := fun ω => δ * A2 ω
  have hB12 : ∀ ω, B1 ω + B2 ω = δ * Z ω := fun ω => by
    simp only [B1, B2]; rw [← mul_add, hA12 ω]
  have hB1K : ∀ ω, B1 ω ≤ δ * K := fun ω => mul_le_mul_of_nonneg_left (hA1K ω) hδ.le
  have hB2K : ∀ ω, B2 ω ≤ δ * K := fun ω => mul_le_mul_of_nonneg_left (hA2K ω) hδ.le
  have hB10 : ∀ ω, 0 ≤ B1 ω := fun ω => mul_nonneg hδ.le (hA10 ω)
  have hB20 : ∀ ω, 0 ≤ B2 ω := fun ω => mul_nonneg hδ.le (hA20 ω)
  -- the allocation of X
  set X1 : Ω → ℝ := fun ω => min (B1 ω) (X ω)
  set X2 : Ω → ℝ := fun ω => X ω - min (B1 ω) (X ω)
  have hX1B : ∀ ω, X1 ω ≤ B1 ω := fun ω => min_le_left _ _
  have hX2B : ∀ ω, X2 ω ≤ B2 ω := fun ω => by
    simp only [X2]
    rcases le_total (B1 ω) (X ω) with h1 | h1
    · rw [min_eq_left h1]; linarith [hB12 ω, hXZ ω]
    · rw [min_eq_right h1]; linarith [hB20 ω]
  have hal : IsAlloc X ![X1, X2] := by
    refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
    · fin_cases i
      · exact (measurable_const.mul hA1m).min hXm
      · exact hXm.sub ((measurable_const.mul hA1m).min hXm)
    · fin_cases i
      · exact le_min (hB10 ω) (hXM ω).1
      · exact sub_nonneg.2 (min_le_right _ _)
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, X2]; ring
  have hmem : rho μ h X1 + rho μ h X2 ∈ costs μ 2 h X :=
    ⟨![X1, X2], hal, by simp [Fin.sum_univ_two]⟩
  have hDK : 0 ≤ δ * K := mul_nonneg hδ.le (Nat.cast_nonneg K)
  -- chain of inequalities
  have s1 : rho μ h X1 + rho μ h X2 ≤ rho μ h B1 + rho μ h B2 := add_le_add
    (rho_mono_bdd hw.mono hw.zero hDK (fun ω => (hX1B ω).trans (hB1K ω)) hB1K hX1B)
    (rho_mono_bdd hw.mono hw.zero hDK (fun ω => (hX2B ω).trans (hB2K ω)) hB2K hX2B)
  have s2 : rho μ h B1 + rho μ h B2 ≤ rho μ w B1 + rho μ w B2 := add_le_add
    (rho_le_of_le hw.mono hwm hw.zero hw0 (fun x hx => hpert_ge ht0 hη hx) hDK hB1K)
    (rho_le_of_le hw.mono hwm hw.zero hw0 (fun x hx => hpert_ge ht0 hη hx) hDK hB2K)
  have s3 : rho μ w B1 + rho μ w B2 = δ * rho μ (boxn 2 w) (fun ω => (Z ω : ℝ)) := by
    rw [rho_scale hδ A1, rho_scale hδ A2, ← mul_add, hcost]
  have hgwm := box2_mono hwm hwnn
  have hgw0 := box2_zero hwnn hw0
  have s4 : rho μ (boxn 2 w) (fun ω => (Z ω : ℝ)) ≤
      rho μ (boxn 2 h) (fun ω => (Z ω : ℝ)) + 2 * η * K := by
    rw [rho_nat hgwm hgw0 hZK, rho_nat hgm hg0 hZK]
    have : ∀ k ∈ Finset.range K, boxn 2 w (μ.real {ω | k < Z ω}) ≤
        boxn 2 h (μ.real {ω | k < Z ω}) + 2 * η := fun k _ =>
      box_hpert_le ht0 hη hnn ⟨measureReal_nonneg, measureReal_le_one⟩
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have s5 : δ * rho μ (boxn 2 h) (fun ω => (Z ω : ℝ)) = rho μ (boxn 2 h) (fun ω => δ * Z ω) :=
    (rho_scale hδ _).symm
  have s6 : rho μ (boxn 2 h) (fun ω => δ * Z ω) ≤ δ * boxn 2 h 1 + rho μ (boxn 2 h) X :=
    rho_shift hgm hgnn hg0 hδ (by linarith : (0:ℝ) ≤ M + δ) (fun ω => (hXM ω).1) hZX
      (fun ω => by linarith [hZX ω, (hXM ω).2]) (fun ω => by linarith [(hXM ω).2])
  -- the error terms
  have herr : δ * (2 * η * K) ≤ ε / 2 := by
    have h1 : δ * (2 * η * K) = 2 * η * (δ * K) := by ring
    rw [h1]
    have h2 : 2 * η * (δ * K) ≤ 2 * η * (M + δ) := mul_le_mul_of_nonneg_left hKδ (by positivity)
    have h3 : 2 * η * (M + δ) ≤ ε / 2 := by
      have hD : (0:ℝ) < 4 * (M + ε) + 4 := by positivity
      rw [hηdef, hδdef]
      rw [show 2 * (ε / (4 * (M + ε) + 4)) * (M + ε / 2) = ε * (2 * M + ε) / (4 * (M + ε) + 4) by
        field_simp]
      rw [div_le_div_iff₀ hD (by norm_num)]
      nlinarith
    linarith
  have hδg : δ * boxn 2 h 1 ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_left hg1 hδ.le
    linarith
  calc boxRho μ 2 h X ≤ rho μ h X1 + rho μ h X2 := csInf_le (costs_bdd hnn X) hmem
    _ ≤ δ * (rho μ (boxn 2 h) (fun ω => (Z ω : ℝ)) + 2 * η * K) := by
        have := mul_le_mul_of_nonneg_left s4 hδ.le
        linarith
    _ ≤ rho μ (boxn 2 h) X + ε := by
        rw [mul_add, s5]
        linarith

/-- the lower bound for every allocation, read on `costs` -/
lemma le_costs {h : ℝ → ℝ} (hw : IsWeight h) (hS : IsSShaped h) {M : ℝ} (hM : 0 ≤ M)
    {X : Ω → ℝ} (hXM : ∀ ω, 0 ≤ X ω ∧ X ω ≤ M) {v : ℝ} (hv : v ∈ costs μ 2 h X) :
    rho μ (boxn 2 h) X ≤ v := by
  obtain ⟨Y, hY, rfl⟩ := hv
  have e : Y = ![Y 0, Y 1] := by
    funext i; fin_cases i <;> rfl
  rw [e] at hY
  rw [Fin.sum_univ_two]
  exact lower_bdd hw hS hM hXM hY

/-- **The layer identity** `□^2ρ_h(X) = ρ_{h□h}(X)` for bounded `X ≥ 0` on an atomless space. -/
theorem layer_identity (ha : EqAtomless.Atomless μ) {h : ℝ → ℝ} (hw : IsWeight h)
    (hS : IsSShaped h) {M : ℝ} (hM : 0 ≤ M) {X : Ω → ℝ} (hXm : Measurable X)
    (hXM : ∀ ω, 0 ≤ X ω ∧ X ω ≤ M) :
    boxRho μ 2 h X = rho μ (boxn 2 h) X := by
  refine le_antisymm (upper_bdd ha hw hS hM hXm hXM) ?_
  have hne : (costs μ 2 h X).Nonempty := by
    refine ⟨_, ![X, fun _ => 0], ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩, rfl⟩
    · fin_cases i
      · exact hXm
      · exact measurable_const
    · fin_cases i
      · exact (hXM ω).1
      · exact le_rfl
    · simp [Fin.sum_univ_two]
  exact le_csInf hne (fun v hv => le_costs hw hS hM hXM hv)

end LayerOpus
