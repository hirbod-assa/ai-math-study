/-
eq:ups:Q, module 2 of 4: for a convex weighting function `w`, `ρ_w` is concave on bounded
nonnegative random variables, on ANY probability space (proof file, Lemma "concave w and convex
order" (b): superadditive and positively homogeneous).

Method (no quantiles, no atomless assumption): for `W = aA + bB` and a mesh `δ = M/N` take the
chain `D_j = {W ≥ jδ}` (`j ≤ N`), and the "core" linear functional
`Λ(V) = Σ_j c_j E[V; D_j \ D_{j+1}]`, `c_j` = chord slope of `w` over `[P D_{j+1}, P D_j]`.
Convexity of `w` gives `Λ(1_E) ≥ w(P E)` for every event (finite chord lemma), hence
`Λ(V) ≥ ρ_w(V)` for all `0 ≤ V ≤ M` (layer cake), while `Λ(1_{D_j}) = w(P D_j)` gives
`Λ(W) ≤ ρ_w(W) + δ`.  Linearity of `Λ` then yields `aρ(A) + bρ(B) ≤ ρ(W) + δ` for every `δ`.
-/
import QBase

open MeasureTheory Set Filter EqBase

namespace EqUpsQFull

/-! ### finite chord lemma -/

theorem chord_step {w : ℝ → ℝ} (hw : ConvexOn ℝ (Icc 0 1) w) {b x y e : ℝ}
    (hb : 0 ≤ b) (hbx : b ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (he0 : 0 ≤ e) (he : e ≤ y - x) :
    w (b + e) ≤ w b + (w y - w x) / (y - x) * e := by
  rcases he0.eq_or_lt with h | h
  · subst h; simp
  have hxy' : x < y := by linarith
  have hbI : b ∈ Icc (0:ℝ) 1 := ⟨hb, by linarith⟩
  have hbeI : b + e ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hyI : y ∈ Icc (0:ℝ) 1 := ⟨by linarith, hy⟩
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : (w (b+e) - w b) / (b + e - b) ≤ (w y - w b) / (y - b) :=
    hw.secant_mono hbI hbeI hyI (by linarith) (by linarith) (by linarith)
  have h2 : (w b - w y) / (b - y) ≤ (w x - w y) / (x - y) :=
    hw.secant_mono hyI hbI hxI (by linarith) (by linarith) hbx
  have e1 : (w y - w b) / (y - b) = (w b - w y) / (b - y) := by
    rw [show w y - w b = -(w b - w y) by ring, show y - b = -(b - y) by ring, neg_div_neg_eq]
  have e2 : (w x - w y) / (x - y) = (w y - w x) / (y - x) := by
    rw [show w x - w y = -(w y - w x) by ring, show x - y = -(y - x) by ring, neg_div_neg_eq]
  have e3 : b + e - b = e := by ring
  rw [e3] at h1
  have h3 : (w (b+e) - w b) / e ≤ (w y - w x) / (y - x) := by
    rw [e1] at h1; rw [e2] at h2; linarith
  rw [div_le_iff₀ h] at h3
  linarith

/-- chord slope of `w` over `[G (j+1), G j]` -/
noncomputable def slopeAt (w : ℝ → ℝ) (G : ℕ → ℝ) (j : ℕ) : ℝ :=
  (w (G j) - w (G (j+1))) / (G j - G (j+1))

theorem finite_core {w : ℝ → ℝ} (hw : ConvexOn ℝ (Icc 0 1) w) (G : ℕ → ℝ)
    (hG : ∀ j, G (j+1) ≤ G j) (hG1 : ∀ j, G j ≤ 1) (e : ℕ → ℝ)
    (he0 : ∀ j, 0 ≤ e j) (he : ∀ j, e j ≤ G j - G (j+1)) :
    ∀ K : ℕ, ∀ b, 0 ≤ b → b ≤ G K →
      w (b + ∑ j ∈ Finset.range K, e j) ≤ w b + ∑ j ∈ Finset.range K, slopeAt w G j * e j := by
  intro K
  induction K with
  | zero => intro b _ _; simp
  | succ K ih =>
    intro b hb hbK
    have hb' : b + e K ≤ G K := by linarith [he K]
    have h1 := ih (b + e K) (by linarith [he0 K]) hb'
    have h2 : w (b + e K) ≤ w b + slopeAt w G K * e K :=
      chord_step hw hb hbK (hG K) (hG1 K) (he0 K) (he K)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have : b + (∑ j ∈ Finset.range K, e j + e K) = b + e K + ∑ j ∈ Finset.range K, e j := by ring
    rw [this]
    linarith

theorem tele_if (a : ℕ → ℝ) : ∀ K m, m ≤ K →
    ∑ j ∈ Finset.range K, (if m ≤ j then a j - a (j+1) else 0) = a m - a K := by
  intro K
  induction K with
  | zero => intro m hm; simp [Nat.le_zero.mp hm]
  | succ K ih =>
    intro m hm
    rcases Nat.lt_or_eq_of_le hm with h | h
    · rw [Finset.sum_range_succ, ih m (Nat.lt_succ_iff.mp h), if_pos (Nat.lt_succ_iff.mp h)]
      ring
    · subst h
      rw [Finset.sum_eq_zero, sub_self]
      intro j hj
      rw [if_neg]
      have := Finset.mem_range.mp hj
      omega

/-! ### the core functional on a chain -/

section chain
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : ℝ → ℝ} {D : ℕ → Set Ω} {N : ℕ}

noncomputable def Gs (μ : Measure Ω) (D : ℕ → Set Ω) (j : ℕ) : ℝ := μ.real (D j)

def Lset (D : ℕ → Set Ω) (j : ℕ) : Set Ω := D j \ D (j+1)

noncomputable def Lam (μ : Measure Ω) (w : ℝ → ℝ) (D : ℕ → Set Ω) (N : ℕ) (E : Set Ω) : ℝ :=
  ∑ j ∈ Finset.range (N+1), slopeAt w (Gs μ D) j * μ.real (E ∩ Lset D j)

noncomputable def LamV (μ : Measure Ω) (w : ℝ → ℝ) (D : ℕ → Set Ω) (N : ℕ) (V : Ω → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), slopeAt w (Gs μ D) j * ∫ ω in Lset D j, V ω ∂μ

omit [IsProbabilityMeasure μ] in
lemma Lset_measurable (hDm : ∀ j, MeasurableSet (D j)) (j : ℕ) : MeasurableSet (Lset D j) :=
  (hDm j).diff (hDm (j+1))

lemma mreal_L (hDm : ∀ j, MeasurableSet (D j)) (hDa : ∀ j, D (j+1) ⊆ D j) (j : ℕ) :
    μ.real (Lset D j) = Gs μ D j - Gs μ D (j+1) :=
  measureReal_sdiff (hDa j) (hDm (j+1))

lemma slope_nonneg (hw : IsWeight w) (hDa : ∀ j, D (j+1) ⊆ D j) (j : ℕ) :
    0 ≤ slopeAt w (Gs μ D) j := by
  unfold slopeAt Gs
  have h := measureReal_mono (μ := μ) (hDa j)
  refine div_nonneg (sub_nonneg.mpr (hw.mono ⟨measureReal_nonneg, measureReal_le_one⟩
    ⟨measureReal_nonneg, measureReal_le_one⟩ h)) (sub_nonneg.mpr h)

lemma slope_mul (hDm : ∀ j, MeasurableSet (D j)) (hDa : ∀ j, D (j+1) ⊆ D j) (j : ℕ) :
    slopeAt w (Gs μ D) j * μ.real (Lset D j) = w (Gs μ D j) - w (Gs μ D (j+1)) := by
  rw [mreal_L hDm hDa j]
  unfold slopeAt
  by_cases h : Gs μ D j - Gs μ D (j+1) = 0
  · have : Gs μ D j = Gs μ D (j+1) := by linarith
    rw [h, this]; simp
  · exact div_mul_cancel₀ _ h

lemma partition_sum (hDm : ∀ j, MeasurableSet (D j)) (hDa : ∀ j, D (j+1) ⊆ D j) (E : Set Ω) :
    ∀ K, μ.real (E ∩ D 0) = ∑ j ∈ Finset.range K, μ.real (E ∩ Lset D j) + μ.real (E ∩ D K) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have h := measureReal_inter_add_sdiff (μ := μ) (s := E ∩ D K) (hDm (K+1))
    have e1 : E ∩ D K ∩ D (K+1) = E ∩ D (K+1) := by
      ext ω; constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, hDa K h3⟩, h3⟩
    have e2 : SDiff.sdiff (E ∩ D K) (D (K+1)) = E ∩ Lset D K := by
      unfold Lset; rw [Set.inter_diff_assoc]
    rw [e1, e2] at h
    linarith

/-- `Λ(1_E) ≥ w(P E)` for convex `w` -/
theorem Lam_ge (hw : IsWeight w) (hwc : ConvexOn ℝ (Icc 0 1) w)
    (hDm : ∀ j, MeasurableSet (D j)) (hDa : ∀ j, D (j+1) ⊆ D j) (hD0 : D 0 = univ)
    (hDN : D (N+1) = ∅) (E : Set Ω) : w (μ.real E) ≤ Lam μ w D N E := by
  have hsum := partition_sum (μ := μ) hDm hDa E (N+1)
  rw [hD0, inter_univ, hDN, inter_empty, measureReal_empty, add_zero] at hsum
  have hc := finite_core hwc (Gs μ D) (fun j => measureReal_mono (hDa j))
    (fun j => measureReal_le_one) (fun j => μ.real (E ∩ Lset D j))
    (fun j => measureReal_nonneg)
    (fun j => by rw [← mreal_L hDm hDa j]; exact measureReal_mono inter_subset_right)
    (N+1) 0 le_rfl measureReal_nonneg
  rw [zero_add, hw.zero, zero_add, ← hsum] at hc
  exact hc

theorem Lam_mono (hw : IsWeight w) (hDa : ∀ j, D (j+1) ⊆ D j) {E F : Set Ω} (h : E ⊆ F) :
    Lam μ w D N E ≤ Lam μ w D N F :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (measureReal_mono (inter_subset_inter_left _ h)) (slope_nonneg hw hDa j)

/-- `Λ(1_{D_m}) = w(P D_m)` -/
theorem Lam_chain (hw : IsWeight w) (hDm : ∀ j, MeasurableSet (D j)) (hDa : ∀ j, D (j+1) ⊆ D j)
    (hDN : D (N+1) = ∅) {m : ℕ} (hm : m ≤ N+1) : Lam μ w D N (D m) = w (Gs μ D m) := by
  have hanti : ∀ i j, i ≤ j → D j ⊆ D i := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact (hDa _).trans ih
  have hterm : ∀ j, slopeAt w (Gs μ D) j * μ.real (D m ∩ Lset D j) =
      if m ≤ j then w (Gs μ D j) - w (Gs μ D (j+1)) else 0 := by
    intro j
    split_ifs with h
    · have : D m ∩ Lset D j = Lset D j :=
        inter_eq_right.mpr (fun ω hω => hanti m j h hω.1)
      rw [this, slope_mul hDm hDa]
    · have : D m ∩ Lset D j = ∅ := by
        ext ω; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact h2.2 (hanti (j+1) m (by omega) h1)
      rw [this, measureReal_empty, mul_zero]
  unfold Lam
  simp_rw [hterm]
  rw [tele_if (fun j => w (Gs μ D j)) (N+1) m hm]
  simp only [Gs, hDN, measureReal_empty, hw.zero, sub_zero]

/-- layer-cake form of `Λ` -/
theorem LamV_eq (hDm : ∀ j, MeasurableSet (D j)) {V : Ω → ℝ} (hV : Measurable V)
    (hV0 : ∀ ω, 0 ≤ V ω) {M : ℝ} (hM : 0 ≤ M) (hVM : ∀ ω, V ω ≤ M) :
    LamV μ w D N V = ∫ t in (0:ℝ)..M, Lam μ w D N {ω | t < V ω} := by
  have hj : ∀ j, ∫ ω in Lset D j, V ω ∂μ = ∫ t in (0:ℝ)..M, μ.real ({ω | t < V ω} ∩ Lset D j) := by
    intro j
    rw [integral_eq_surv (μ := μ.restrict (Lset D j)) hV hV0 hM hVM]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold surv
    rw [measureReal_restrict_apply (measurableSet_lt measurable_const hV)]
  have hint : ∀ j, IntervalIntegrable (fun t => μ.real ({ω | t < V ω} ∩ Lset D j)) volume 0 M := by
    intro j
    refine Antitone.intervalIntegrable fun s t hst => measureReal_mono ?_
    exact inter_subset_inter_left _ fun ω (hω : t < V ω) => lt_of_le_of_lt hst hω
  unfold LamV Lam
  simp_rw [hj]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hint j).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul]

theorem Lam_level_antitone (hw : IsWeight w) (hDa : ∀ j, D (j+1) ⊆ D j) (V : Ω → ℝ) :
    Antitone (fun t => Lam μ w D N {ω | t < V ω}) := fun s t hst =>
  Lam_mono hw hDa fun ω (hω : t < V ω) => lt_of_le_of_lt hst hω

/-- `Λ(V) ≥ ρ_w(V)` -/
theorem LamV_ge (hw : IsWeight w) (hwc : ConvexOn ℝ (Icc 0 1) w)
    (hDm : ∀ j, MeasurableSet (D j)) (hDa : ∀ j, D (j+1) ⊆ D j) (hD0 : D 0 = univ)
    (hDN : D (N+1) = ∅) {V : Ω → ℝ} (hV : Measurable V)
    (hV0 : ∀ ω, 0 ≤ V ω) {M : ℝ} (hM : 0 ≤ M) (hVM : ∀ ω, V ω ≤ M) :
    rho μ w V ≤ LamV μ w D N V := by
  rw [rho_eq_interval hw.zero hM hVM, LamV_eq hDm hV hV0 hM hVM]
  exact intervalIntegral.integral_mono_on hM (wsurv_antitone hw V).intervalIntegrable
    (Lam_level_antitone hw hDa V).intervalIntegrable
    (fun t _ => Lam_ge hw hwc hDm hDa hD0 hDN _)

theorem LamV_lin (hDm : ∀ j, MeasurableSet (D j)) {A B : Ω → ℝ} (hA : Measurable A)
    (hB : Measurable B) (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω) {M : ℝ}
    (hAM : ∀ ω, A ω ≤ M) (hBM : ∀ ω, B ω ≤ M) (a b : ℝ) :
    LamV μ w D N (fun ω => a * A ω + b * B ω) = a * LamV μ w D N A + b * LamV μ w D N B := by
  unfold LamV
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have iA : Integrable A (μ.restrict (Lset D j)) := integrable_of_bounded hA hA0 hAM
  have iB : Integrable B (μ.restrict (Lset D j)) := integrable_of_bounded hB hB0 hBM
  rw [integral_add (iA.const_mul a) (iB.const_mul b), integral_const_mul, integral_const_mul]
  ring

end chain

/-! ### concavity of `ρ_w` for convex `w` -/

section concave
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℝ → ℝ}

/-- upper bound on the comonotone chain of `W` -/
theorem LamV_le_chain (hw : IsWeight w) {W : Ω → ℝ} (hW : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω)
    {M : ℝ} (hM : 0 < M) (hWM : ∀ ω, W ω ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    LamV μ w (fun j => {ω | (j:ℝ) * (M / N) ≤ W ω ∧ j ≤ N}) N W ≤ rho μ w W + M / N := by
  set δ := M / N with hδ
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hδpos : 0 < δ := div_pos hM hNpos
  set D : ℕ → Set Ω := fun j => {ω | (j:ℝ) * δ ≤ W ω ∧ j ≤ N} with hD
  have hDm : ∀ j, MeasurableSet (D j) := fun j =>
    (measurableSet_le measurable_const hW).inter (MeasurableSet.const _)
  have hDa : ∀ j, D (j+1) ⊆ D j := by
    intro j ω ⟨h1, h2⟩
    refine ⟨le_trans ?_ h1, by omega⟩
    push_cast; nlinarith
  have hDN : D (N+1) = ∅ := by
    ext ω; simp only [hD, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro _; omega
  have hpt : ∀ t ∈ Icc (0:ℝ) M, Lam μ w D N {ω | t < W ω} ≤ w (surv μ W (t - δ)) := by
    intro t ht
    set j := ⌊t / δ⌋₊ with hj
    have hj1 : (j:ℝ) ≤ t / δ := Nat.floor_le (div_nonneg ht.1 hδpos.le)
    have hj2 : t / δ < j + 1 := Nat.lt_floor_add_one _
    have hjN : j ≤ N := by
      apply Nat.floor_le_of_le
      rw [div_le_iff₀ hδpos, hδ, mul_div_cancel₀ _ hNpos.ne']
      exact ht.2
    have hjt : (j:ℝ) * δ ≤ t := (le_div_iff₀ hδpos).mp hj1
    have htj : t - δ < (j:ℝ) * δ := by
      have := (div_lt_iff₀ hδpos).mp hj2; linarith
    have hsub : {ω | t < W ω} ⊆ D j := fun ω (hω : t < W ω) => ⟨by linarith, hjN⟩
    calc Lam μ w D N {ω | t < W ω} ≤ Lam μ w D N (D j) := Lam_mono hw hDa hsub
      _ = w (Gs μ D j) := Lam_chain hw hDm hDa hDN (by omega)
      _ ≤ w (surv μ W (t - δ)) := by
        apply hw.mono ⟨measureReal_nonneg, measureReal_le_one⟩ (surv_mem _)
        exact measureReal_mono fun ω hω => lt_of_lt_of_le htj hω.1
  have hf : Antitone (fun s => w (surv μ W s)) := wsurv_antitone hw W
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s => w (surv μ W s)) volume a b :=
    fun a b => hf.intervalIntegrable
  have hf01 : ∀ s, w (surv μ W s) ∈ Icc (0:ℝ) 1 := fun s => w_mem hw (surv_mem s)
  rw [LamV_eq hDm hW hW0 hM.le hWM]
  calc ∫ t in (0:ℝ)..M, Lam μ w D N {ω | t < W ω}
      ≤ ∫ t in (0:ℝ)..M, w (surv μ W (t - δ)) :=
        intervalIntegral.integral_mono_on hM.le (Lam_level_antitone hw hDa W).intervalIntegrable
          (show Antitone (fun t => w (surv μ W (t - δ))) from
            fun s t hst => hf (by linarith : s - δ ≤ t - δ)).intervalIntegrable hpt
    _ = ∫ s in (0 - δ)..(M - δ), w (surv μ W s) :=
        intervalIntegral.integral_comp_sub_right (fun s => w (surv μ W s)) δ
    _ = (∫ s in (0 - δ)..0, w (surv μ W s)) + ∫ s in (0:ℝ)..(M - δ), w (surv μ W s) :=
        (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    _ ≤ δ + rho μ w W := by
        have h1 : ∫ s in (0 - δ)..0, w (surv μ W s) ≤ δ := by
          have := intervalIntegral.integral_mono_on (by linarith : 0 - δ ≤ (0:ℝ)) (hint _ _)
            (intervalIntegrable_const (c := (1:ℝ))) (fun s _ => (hf01 s).2)
          simpa using this
        have hMd : M - δ ≤ M := by linarith
        have hδM : δ ≤ M := by
          rw [hδ, div_le_iff₀ hNpos]
          have : (1:ℝ) ≤ N := by exact_mod_cast hN
          nlinarith
        have h2 : ∫ s in (0:ℝ)..(M - δ), w (surv μ W s) ≤ rho μ w W := by
          rw [rho_eq_interval hw.zero hM.le hWM,
            ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (M - δ)) (hint (M - δ) M)]
          have h0 : 0 ≤ ∫ s in (M - δ)..M, w (surv μ W s) :=
            intervalIntegral.integral_nonneg hMd (fun s _ => (hf01 s).1)
          linarith
        linarith
    _ = rho μ w W + δ := by ring

/-- **Concavity of `ρ_w` for convex `w`** (any probability space). -/
theorem rho_concave_of_convex (hw : IsWeight w) (hwc : ConvexOn ℝ (Icc 0 1) w)
    {A B : Ω → ℝ} {M a b : ℝ} (hA : Measurable A) (hB : Measurable B) (hA0 : ∀ ω, 0 ≤ A ω)
    (hB0 : ∀ ω, 0 ≤ B ω) (hAM : ∀ ω, A ω ≤ M) (hBM : ∀ ω, B ω ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * rho μ w A + b * rho μ w B ≤ rho μ w (fun ω => a * A ω + b * B ω) := by
  set M' := max M 1 with hM'
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAM' : ∀ ω, A ω ≤ M' := fun ω => (hAM ω).trans (le_max_left _ _)
  have hBM' : ∀ ω, B ω ≤ M' := fun ω => (hBM ω).trans (le_max_left _ _)
  set W := fun ω => a * A ω + b * B ω with hWdef
  have hW : Measurable W := (hA.const_mul a).add (hB.const_mul b)
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => by
    simp only [hWdef]; have := hA0 ω; have := hB0 ω; positivity
  have hWM : ∀ ω, W ω ≤ M' := fun ω => by
    simp only [hWdef]
    have := mul_le_mul_of_nonneg_left (hAM' ω) ha
    have := mul_le_mul_of_nonneg_left (hBM' ω) hb
    nlinarith
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (M' / ε)
  have hNpos : (0:ℝ) < N := lt_trans (div_pos hM'pos hε) hN
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hNpos
    · exact h
  have hsmall : M' / N < ε := by
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hε] at hN; linarith
  set δ := M' / N
  set D : ℕ → Set Ω := fun j => {ω | (j:ℝ) * δ ≤ W ω ∧ j ≤ N} with hD
  have hDm : ∀ j, MeasurableSet (D j) := fun j =>
    (measurableSet_le measurable_const hW).inter (MeasurableSet.const _)
  have hδpos : 0 < δ := div_pos hM'pos hNpos
  have hDa : ∀ j, D (j+1) ⊆ D j := by
    intro j ω ⟨h1, h2⟩
    refine ⟨le_trans ?_ h1, by omega⟩
    push_cast; nlinarith
  have hD0 : D 0 = univ := by
    ext ω; simp only [hD, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨by simpa using hW0 ω, Nat.zero_le _⟩
  have hDN : D (N+1) = ∅ := by
    ext ω; simp only [hD, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro _; omega
  have h1 := LamV_ge (μ := μ) hw hwc hDm hDa hD0 hDN hA hA0 hM'pos.le hAM'
  have h2 := LamV_ge (μ := μ) hw hwc hDm hDa hD0 hDN hB hB0 hM'pos.le hBM'
  have h3 := LamV_lin (μ := μ) (w := w) (N := N) hDm hA hB hA0 hB0 hAM' hBM' a b
  have h4 := LamV_le_chain (μ := μ) hw hW hW0 hM'pos hWM hN1
  have h5 : a * rho μ w A + b * rho μ w B ≤ a * LamV μ w D N A + b * LamV μ w D N B := by
    have := mul_le_mul_of_nonneg_left h1 ha
    have := mul_le_mul_of_nonneg_left h2 hb
    linarith
  have h6 : LamV μ w D N W = a * LamV μ w D N A + b * LamV μ w D N B := h3
  have h7 : LamV μ w D N W ≤ rho μ w W + δ := h4
  linarith

end concave

#print axioms rho_concave_of_convex

end EqUpsQFull
