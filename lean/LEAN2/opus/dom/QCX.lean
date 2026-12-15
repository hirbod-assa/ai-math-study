/-
eq:ups:Q, module 5: the strict convex-order step used in (iii) (proof file, Lemma "concave w and
convex order" (a), in the form needed for a jackpot).

`cx_le` / `cx_lt`: let `w` be a concave weighting function, `0 ≤ X ≤ M`, `0 ≤ R ≤ 1`, `A = X R`,
and let `B` (`0 ≤ B ≤ M`) have survival function `S_B(t) = E[R; X > t]` on `[0, M]`
(this is the survival function of the jackpot `X 1{agent wins}`, `P(win | X, A) = R`). Then
`ρ_w(A) ≤ ρ_w(B)`; if `w` is strictly concave and `P(X > 0, 0 < R < 1) > 0`, then `ρ_w(A) < ρ_w(B)`.

Method (no quantile functions): with `s_t(v) = P(X > t, R > v)` and
`Φ(t) = ∫_0^1 w(s_t(v)) dv`,
* `ρ_w(A) ≤ ∫_0^M Φ` : concave version of the core functional of QConvexW on the chain of `A`
  (`Λ(1_E) ≤ w(P E)`, `ρ_w(A) ≤ Λ(A) + δ`), and `Λ(A) = ∫_0^M ∫_0^1 Λ{X > t, R > v} dv dt`
  (Fubini + layer cake);
* `Φ(t) ≤ w(∫_0^1 s_t) = w(S_B(t))` : Jensen in `v` via a supporting line (no continuity of `w`
  needed); strict when `s_t` is not constant, by strict concavity.
-/
import QConvexW
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter EqBase

namespace EqUpsQFull

/-- supporting line of a concave function at an interior point (copied from
opus/half/eq_ups_half_full.lean, `EqUpsHalf.concave_tangent`, with `n = 1`) -/
theorem concave_tangent1 {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc (0:ℝ) 1) F)
    {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    ∃ m : ℝ, ∀ x ∈ Icc (0:ℝ) 1, F x ≤ F c + m * (x - c) := by
  obtain ⟨hc0, hcn⟩ := hc
  have hLR : ∀ y ∈ Ico (0:ℝ) c, ∀ x ∈ Ioc c 1,
      (F x - F c) / (x - c) ≤ (F c - F y) / (c - y) := by
    intro y hy x hx
    have hyI : y ∈ Icc (0:ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
    have hxI : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have := hF.slope_anti_adjacent hyI hxI hy.2 hx.1
    simpa using this
  set R : Set ℝ := {q | ∃ x ∈ Ioc c 1, q = (F x - F c) / (x - c)} with hR
  have hRne : R.Nonempty := ⟨_, 1, ⟨hcn, le_rfl⟩, rfl⟩
  have hRbdd : BddAbove R := by
    refine ⟨(F c - F 0) / (c - 0), ?_⟩
    rintro q ⟨x, hx, rfl⟩
    exact hLR 0 ⟨le_rfl, hc0⟩ x hx
  refine ⟨sSup R, fun x hx => ?_⟩
  rcases lt_trichotomy x c with hxc | hxc | hxc
  · have hle : sSup R ≤ (F c - F x) / (c - x) := by
      apply csSup_le hRne
      rintro q ⟨z, hz, rfl⟩
      exact hLR x ⟨hx.1, hxc⟩ z hz
    have hpos : 0 < c - x := by linarith
    have h2 := (le_div_iff₀ hpos).1 hle
    nlinarith
  · subst hxc
    simp
  · have hle : (F x - F c) / (x - c) ≤ sSup R :=
      le_csSup hRbdd ⟨x, ⟨hxc, hx.2⟩, rfl⟩
    have hpos : 0 < x - c := by linarith
    have h2 := (div_le_iff₀ hpos).1 hle
    nlinarith

/-- for a strictly concave function the supporting line is strict away from the contact point -/
theorem strict_tangent {F : ℝ → ℝ} (hF : StrictConcaveOn ℝ (Icc (0:ℝ) 1) F) {c k : ℝ}
    (hc : c ∈ Icc (0:ℝ) 1) (hk : ∀ x ∈ Icc (0:ℝ) 1, F x ≤ F c + k * (x - c))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hxc : x ≠ c) : F x < F c + k * (x - c) := by
  have hmid : (1/2:ℝ) • x + (1/2:ℝ) • c ∈ Icc (0:ℝ) 1 :=
    (convex_Icc (0:ℝ) 1) hx hc (by norm_num) (by norm_num) (by norm_num)
  have h1 := hF.2 hx hc hxc (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have h2 := hk _ hmid
  simp only [smul_eq_mul] at h1 h2
  nlinarith

/-! ### Jensen in `v` for antitone integrands -/

section jensen
variable {w : ℝ → ℝ}

lemma avg_mem {s : ℝ → ℝ} (hs : Antitone s) (hs01 : ∀ v, s v ∈ Icc (0:ℝ) 1) :
    ∫ v in (0:ℝ)..1, s v ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun v _ => (hs01 v).1)
  · have : ∫ v in (0:ℝ)..1, s v ≤ ∫ v in (0:ℝ)..1, (1:ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one hs.intervalIntegrable
        intervalIntegrable_const (fun v _ => (hs01 v).2)
    simpa using this

theorem jensen_antitone (hw : IsWeight w) (hwc : ConcaveOn ℝ (Icc 0 1) w) {s : ℝ → ℝ}
    (hs : Antitone s) (hs01 : ∀ v, s v ∈ Icc (0:ℝ) 1) :
    ∫ v in (0:ℝ)..1, w (s v) ≤ w (∫ v in (0:ℝ)..1, s v) := by
  set m := ∫ v in (0:ℝ)..1, s v with hm
  have hmI : m ∈ Icc (0:ℝ) 1 := avg_mem hs hs01
  have hws : Antitone (fun v => w (s v)) := fun a b h => hw.mono (hs01 b) (hs01 a) (hs h)
  have hwsi : IntervalIntegrable (fun v => w (s v)) volume 0 1 := hws.intervalIntegrable
  rcases hmI.1.eq_or_lt with h0 | h0
  · -- m = 0: s vanishes on (0,1]
    have hz : ∀ v ∈ Ioc (0:ℝ) 1, s v = 0 := by
      intro v hv
      by_contra hne
      have hpos : 0 < s v := lt_of_le_of_ne (hs01 v).1 (Ne.symm hne)
      have h1 : ∫ u in (0:ℝ)..v, s v ≤ ∫ u in (0:ℝ)..v, s u :=
        intervalIntegral.integral_mono_on hv.1.le intervalIntegrable_const hs.intervalIntegrable
          (fun u hu => hs hu.2)
      have h2 : ∫ u in (0:ℝ)..1, s u = (∫ u in (0:ℝ)..v, s u) + ∫ u in v..1, s u :=
        (intervalIntegral.integral_add_adjacent_intervals hs.intervalIntegrable
          hs.intervalIntegrable).symm
      have h3 : 0 ≤ ∫ u in v..1, s u :=
        intervalIntegral.integral_nonneg hv.2 (fun u _ => (hs01 u).1)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      nlinarith [hv.1]
    rw [← h0, hw.zero, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ))
        (fun v hv => by show w (s v) = 0; rw [hz v hv, hw.zero])]
    simp
  · rcases hmI.2.lt_or_eq with h1 | h1
    · obtain ⟨k, hk⟩ := concave_tangent1 hwc ⟨h0, h1⟩
      have hline : ∫ v in (0:ℝ)..1, (w m + k * (s v - m)) = w m := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hs.intervalIntegrable.sub intervalIntegrable_const).const_mul k),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          hs.intervalIntegrable intervalIntegrable_const]
        simp [← hm]
      rw [← hline]
      exact intervalIntegral.integral_mono_on zero_le_one hwsi
        (intervalIntegrable_const.add
          ((hs.intervalIntegrable.sub intervalIntegrable_const).const_mul k))
        (fun v _ => hk _ (hs01 v))
    · rw [h1, hw.one]
      have : ∫ v in (0:ℝ)..1, w (s v) ≤ ∫ v in (0:ℝ)..1, (1:ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one hwsi
          intervalIntegrable_const (fun v _ => (w_mem hw (hs01 v)).2)
      simpa using this

theorem jensen_antitone_strict (hw : IsWeight w) (hwc : StrictConcaveOn ℝ (Icc 0 1) w)
    {s : ℝ → ℝ} (hs : Antitone s) (hs01 : ∀ v, s v ∈ Icc (0:ℝ) 1) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (hsab : s b < s a) :
    ∫ v in (0:ℝ)..1, w (s v) < w (∫ v in (0:ℝ)..1, s v) := by
  set m := ∫ v in (0:ℝ)..1, s v with hm
  have hii : ∀ x y : ℝ, IntervalIntegrable s volume x y := fun x y => hs.intervalIntegrable
  have hm0 : 0 < m := by
    have h1 : ∫ u in (0:ℝ)..a, s a ≤ ∫ u in (0:ℝ)..a, s u :=
      intervalIntegral.integral_mono_on ha.le intervalIntegrable_const (hii _ _)
        (fun u hu => hs hu.2)
    have h2 : m = (∫ u in (0:ℝ)..a, s u) + ∫ u in a..1, s u :=
      (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
    have h3 : 0 ≤ ∫ u in a..1, s u :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => (hs01 u).1)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have : 0 < s a := lt_of_le_of_lt (hs01 b).1 hsab
    nlinarith
  have hm1 : m < 1 := by
    have h1 : ∫ u in b..1, s u ≤ ∫ u in b..1, s b :=
      intervalIntegral.integral_mono_on hb.le (hii _ _) intervalIntegrable_const
        (fun u hu => hs hu.1)
    have h2 : m = (∫ u in (0:ℝ)..b, s u) + ∫ u in b..1, s u :=
      (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
    have h3 : ∫ u in (0:ℝ)..b, s u ≤ ∫ u in (0:ℝ)..b, (1:ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hii _ _) intervalIntegrable_const
        (fun u _ => (hs01 u).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1 h3
    have : s b < 1 := lt_of_lt_of_le hsab (hs01 a).2
    nlinarith
  obtain ⟨k, hk⟩ := concave_tangent1 hwc.concaveOn ⟨hm0, hm1⟩
  have hmI' : m ∈ Icc (0:ℝ) 1 := ⟨hm0.le, hm1.le⟩
  set h : ℝ → ℝ := fun v => w m + k * (s v - m) - w (s v) with hhdef
  have hws : Antitone (fun v => w (s v)) := fun x y hxy => hw.mono (hs01 y) (hs01 x) (hs hxy)
  have hhi : ∀ x y : ℝ, IntervalIntegrable h volume x y := fun x y =>
    (intervalIntegrable_const.add ((hs.intervalIntegrable.sub intervalIntegrable_const).const_mul k)).sub
      hws.intervalIntegrable
  have hh0 : ∀ v, 0 ≤ h v := fun v => by simp only [hhdef]; linarith [hk _ (hs01 v)]
  have hhpos : ∀ v, s v ≠ m → 0 < h v := fun v hv => by
    simp only [hhdef]; linarith [strict_tangent hwc hmI' hk (hs01 v) hv]
  have hint : 0 < ∫ v in (0:ℝ)..1, h v := by
    by_cases hsa : m < s a
    · have h1 : 0 < ∫ v in (0:ℝ)..a, h v :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (hhi _ _)
          (fun v hv => hhpos v (ne_of_gt (lt_of_lt_of_le hsa (hs hv.2.le)))) ha
      have h2 : 0 ≤ ∫ v in a..1, h v :=
        intervalIntegral.integral_nonneg (by linarith) (fun v _ => hh0 v)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hhi 0 a) (hhi a 1)]
      linarith
    · push_neg at hsa
      have hsb : s b < m := lt_of_lt_of_le hsab hsa
      have h1 : 0 < ∫ v in b..1, h v :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (hhi _ _)
          (fun v hv => hhpos v (ne_of_lt (lt_of_le_of_lt (hs hv.1.le) hsb))) hb
      have h2 : 0 ≤ ∫ v in (0:ℝ)..b, h v :=
        intervalIntegral.integral_nonneg (by linarith) (fun v _ => hh0 v)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hhi 0 b) (hhi b 1)]
      linarith
  have hsplit : ∫ v in (0:ℝ)..1, h v = w m - ∫ v in (0:ℝ)..1, w (s v) := by
    simp only [hhdef]
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add
      ((hs.intervalIntegrable.sub intervalIntegrable_const).const_mul k)) hws.intervalIntegrable,
      intervalIntegral.integral_add intervalIntegrable_const
      ((hs.intervalIntegrable.sub intervalIntegrable_const).const_mul k),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      hs.intervalIntegrable intervalIntegrable_const]
    simp [← hm]
  linarith

end jensen

/-! ### concave version of the core functional -/

section concavecore
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : ℝ → ℝ} {D : ℕ → Set Ω} {N : ℕ}

lemma slopeAt_neg (w : ℝ → ℝ) (G : ℕ → ℝ) (j : ℕ) :
    slopeAt (fun s => -w s) G j = -slopeAt w G j := by
  unfold slopeAt; rw [← neg_div]; congr 1; ring

/-- `Λ(1_E) ≤ w(P E)` for concave `w` -/
theorem Lam_le_concave (hw0 : w 0 = 0) (hwc : ConcaveOn ℝ (Icc 0 1) w)
    (hDm : ∀ j, MeasurableSet (D j)) (hDa : ∀ j, D (j+1) ⊆ D j) (hD0 : D 0 = univ)
    (hDN : D (N+1) = ∅) (E : Set Ω) : Lam μ w D N E ≤ w (μ.real E) := by
  have hsum := partition_sum (μ := μ) hDm hDa E (N+1)
  rw [hD0, inter_univ, hDN, inter_empty, measureReal_empty, add_zero] at hsum
  have hc := finite_core (w := fun s => -w s) hwc.neg (Gs μ D) (fun j => measureReal_mono (hDa j))
    (fun j => measureReal_le_one) (fun j => μ.real (E ∩ Lset D j))
    (fun j => measureReal_nonneg)
    (fun j => by rw [← mreal_L hDm hDa j]; exact measureReal_mono inter_subset_right)
    (N+1) 0 le_rfl measureReal_nonneg
  have e : ∑ j ∈ Finset.range (N+1), slopeAt (fun s => -w s) (Gs μ D) j * μ.real (E ∩ Lset D j) =
      -Lam μ w D N E := by
    unfold Lam
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [slopeAt_neg]; ring
  rw [e, zero_add, ← hsum] at hc
  simp only [hw0, neg_zero, zero_add] at hc
  linarith

/-- `ρ_w(W) ≤ Λ(W) + δ` on the chain of `W` (any weighting function) -/
theorem LamV_ge_chain (hw : IsWeight w) {W : Ω → ℝ} (hW : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω)
    {M : ℝ} (hM : 0 < M) (hWM : ∀ ω, W ω ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    rho μ w W ≤ LamV μ w (fun j => {ω | (j:ℝ) * (M / N) ≤ W ω ∧ j ≤ N}) N W + M / N := by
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
  have hpt : ∀ t ∈ Icc (0:ℝ) M, w (surv μ W (t + δ)) ≤ Lam μ w D N {ω | t < W ω} := by
    intro t ht
    set j := ⌊t / δ⌋₊ with hj
    have hj1 : (j:ℝ) ≤ t / δ := Nat.floor_le (div_nonneg ht.1 hδpos.le)
    have hj2 : t / δ < j + 1 := Nat.lt_floor_add_one _
    have hjN : j ≤ N := by
      apply Nat.floor_le_of_le
      rw [div_le_iff₀ hδpos, hδ, mul_div_cancel₀ _ hNpos.ne']
      exact ht.2
    have hjt : (j:ℝ) * δ ≤ t := (le_div_iff₀ hδpos).mp hj1
    have htj : t < ((j:ℝ) + 1) * δ := (div_lt_iff₀ hδpos).mp hj2
    have hsub : D (j+1) ⊆ {ω | t < W ω} := fun ω hω => by
      have := hω.1; push_cast at this; show t < W ω; linarith
    have hsub2 : {ω | t + δ < W ω} ⊆ D (j+1) := by
      intro ω (hω : t + δ < W ω)
      refine ⟨by push_cast; nlinarith, ?_⟩
      have h1 : ((j:ℝ) + 1) * δ < N * δ := by
        have := hWM ω
        have e : (N:ℝ) * δ = M := by rw [hδ]; field_simp
        nlinarith
      have h2 : (j:ℝ) + 1 < N := lt_of_mul_lt_mul_right h1 hδpos.le
      exact_mod_cast h2.le
    calc w (surv μ W (t + δ)) ≤ w (Gs μ D (j+1)) :=
          hw.mono (surv_mem _) ⟨measureReal_nonneg, measureReal_le_one⟩ (measureReal_mono hsub2)
      _ = Lam μ w D N (D (j+1)) := (Lam_chain hw hDm hDa hDN (by omega)).symm
      _ ≤ Lam μ w D N {ω | t < W ω} := Lam_mono hw hDa hsub
  have hf : Antitone (fun s => w (surv μ W s)) := wsurv_antitone hw W
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s => w (surv μ W s)) volume a b :=
    fun a b => hf.intervalIntegrable
  have hf01 : ∀ s, w (surv μ W s) ∈ Icc (0:ℝ) 1 := fun s => w_mem hw (surv_mem s)
  rw [LamV_eq hDm hW hW0 hM.le hWM, rho_eq_interval hw.zero hM.le hWM]
  have hshift : ∫ t in (0:ℝ)..M, w (surv μ W (t + δ)) ≤ ∫ t in (0:ℝ)..M, Lam μ w D N {ω | t < W ω} :=
    intervalIntegral.integral_mono_on hM.le
      (show Antitone (fun t => w (surv μ W (t + δ))) from
        fun s t hst => hf (by linarith : s + δ ≤ t + δ)).intervalIntegrable
      (Lam_level_antitone hw hDa W).intervalIntegrable hpt
  rw [intervalIntegral.integral_comp_add_right (fun s => w (surv μ W s)) δ] at hshift
  have hδM : δ ≤ M := by
    rw [hδ, div_le_iff₀ hNpos]
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have e1 : ∫ s in (0:ℝ)..M, w (surv μ W s) =
      (∫ s in (0:ℝ)..δ, w (surv μ W s)) + ∫ s in δ..M, w (surv μ W s) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have e2 : ∫ s in (0 + δ)..(M + δ), w (surv μ W s) =
      (∫ s in δ..M, w (surv μ W s)) + ∫ s in M..(M + δ), w (surv μ W s) := by
    rw [zero_add]
    exact (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have h1 : ∫ s in (0:ℝ)..δ, w (surv μ W s) ≤ δ := by
    have := intervalIntegral.integral_mono_on hδpos.le (hint _ _)
      (intervalIntegrable_const (c := (1:ℝ))) (fun s _ => (hf01 s).2)
    simpa using this
  have h2 : 0 ≤ ∫ s in M..(M + δ), w (surv μ W s) :=
    intervalIntegral.integral_nonneg (by linarith) (fun s _ => (hf01 s).1)
  linarith

end concavecore

/-! ### Fubini / layer-cake identity -/

section fubini
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma ite_integral {x r M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (hr : 0 ≤ r) :
    ∫ t in (0:ℝ)..M, (if t < x then r else 0) = x * r := by
  have hanti : Antitone (fun t : ℝ => if t < x then r else 0) := by
    intro a b hab
    dsimp only
    split_ifs with h1 h2 h2 <;> linarith
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => if t < x then r else 0) volume a b :=
    fun a b => hanti.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x M),
    integral_eq_const_on_Ioo hx0 (c := r) (fun t ht => if_pos ht.2),
    integral_eq_const_on_Ioo hxM (c := 0) (fun t ht => if_neg (not_lt.mpr ht.1.le))]
  ring

/-- `E[X R; L] = ∫_0^M ∫_0^1 P(X > t, R > v, L) dv dt` -/
theorem setIntegral_mul_eq {L : Set Ω} (hL : MeasurableSet L) {X R : Ω → ℝ} (hX : Measurable X)
    (hR : Measurable R) (hX0 : ∀ ω, 0 ≤ X ω) {M : ℝ} (hM : 0 ≤ M) (hXM : ∀ ω, X ω ≤ M)
    (hR0 : ∀ ω, 0 ≤ R ω) (hR1 : ∀ ω, R ω ≤ 1) :
    ∫ ω in L, X ω * R ω ∂μ =
      ∫ t in (0:ℝ)..M, ∫ v in (0:ℝ)..1, μ.real ({ω | t < X ω ∧ v < R ω} ∩ L) := by
  have h1 : ∀ ω, X ω * R ω = ∫ t in (0:ℝ)..M, (if t < X ω then R ω else 0) :=
    fun ω => (ite_integral (hX0 ω) (hXM ω) (hR0 ω)).symm
  simp_rw [h1]
  have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) M)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Ioc_lt_top⟩
  simp_rw [intervalIntegral.integral_of_le hM]
  have hmeas : Measurable (fun p : Ω × ℝ => if p.2 < X p.1 then R p.1 else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd (hX.comp measurable_fst))
      (hR.comp measurable_fst) measurable_const
  have hint : Integrable (Function.uncurry fun (ω : Ω) (t : ℝ) => if t < X ω then R ω else 0)
      ((μ.restrict L).prod (volume.restrict (Ioc (0:ℝ) M))) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (hR0 _)]; exact hR1 _
    · simp
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  have e : (fun ω => if t < X ω then R ω else 0) = {ω | t < X ω}.indicator R := by
    funext ω; simp [Set.indicator_apply]
  have hmt : MeasurableSet {ω | t < X ω} := measurableSet_lt measurable_const hX
  have hmR : ∀ v : ℝ, MeasurableSet {ω | v < R ω} := fun v => measurableSet_lt measurable_const hR
  rw [e, setIntegral_indicator hmt,
    integral_eq_surv (μ := μ.restrict (L ∩ {ω | t < X ω})) hR hR0 zero_le_one hR1]
  refine intervalIntegral.integral_congr fun v _ => ?_
  unfold surv
  rw [measureReal_restrict_apply (hmR v)]
  congr 1
  ext ω; simp only [mem_inter_iff, mem_ofPred_eq]; tauto

end fubini

/-! ### the convex-order step -/

section cx
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℝ → ℝ}

/-- `s_t(v) = P(X > t, R > v)` -/
noncomputable def sfun (μ : Measure Ω) (X R : Ω → ℝ) (t v : ℝ) : ℝ :=
  μ.real {ω | t < X ω ∧ v < R ω}

lemma sfun_anti_v (X R : Ω → ℝ) (t : ℝ) : Antitone (fun v => sfun μ X R t v) := fun a b h =>
  measureReal_mono fun ω (hω : t < X ω ∧ b < R ω) => ⟨hω.1, lt_of_le_of_lt h hω.2⟩

lemma sfun_anti_t (X R : Ω → ℝ) (v : ℝ) : Antitone (fun t => sfun μ X R t v) := fun a b h =>
  measureReal_mono fun ω (hω : b < X ω ∧ v < R ω) => ⟨lt_of_le_of_lt h hω.1, hω.2⟩

lemma sfun_mem (X R : Ω → ℝ) (t v : ℝ) : sfun μ X R t v ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `Φ(t) = ∫_0^1 w(s_t(v)) dv` -/
noncomputable def Phi (μ : Measure Ω) (w : ℝ → ℝ) (X R : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..1, w (sfun μ X R t v)

lemma Phi_anti (hw : IsWeight w) (X R : Ω → ℝ) : Antitone (Phi μ w X R) := by
  intro a b h
  unfold Phi
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun v _ =>
    hw.mono (sfun_mem (μ := μ) X R b v) (sfun_mem (μ := μ) X R a v) (sfun_anti_t (μ := μ) X R v h)
  · exact (show Antitone (fun v => w (sfun μ X R b v)) from fun x y hxy =>
      hw.mono (sfun_mem (μ := μ) X R b y) (sfun_mem (μ := μ) X R b x) (sfun_anti_v (μ := μ) X R b hxy)).intervalIntegrable
  · exact (show Antitone (fun v => w (sfun μ X R a v)) from fun x y hxy =>
      hw.mono (sfun_mem (μ := μ) X R a y) (sfun_mem (μ := μ) X R a x) (sfun_anti_v (μ := μ) X R a hxy)).intervalIntegrable

/-- `ρ_w(X R) ≤ ∫_0^M Φ` for concave `w` -/
theorem rho_le_intPhi (hw : IsWeight w) (hwc : ConcaveOn ℝ (Icc 0 1) w)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R) (hX0 : ∀ ω, 0 ≤ X ω) {M : ℝ}
    (hM : 0 < M) (hXM : ∀ ω, X ω ≤ M) (hR0 : ∀ ω, 0 ≤ R ω) (hR1 : ∀ ω, R ω ≤ 1) :
    rho μ w (fun ω => X ω * R ω) ≤ ∫ t in (0:ℝ)..M, Phi μ w X R t := by
  set A := fun ω => X ω * R ω with hAdef
  have hA : Measurable A := hX.mul hR
  have hA0 : ∀ ω, 0 ≤ A ω := fun ω => mul_nonneg (hX0 ω) (hR0 ω)
  have hAM : ∀ ω, A ω ≤ M := fun ω => by
    simp only [hAdef]; nlinarith [hX0 ω, hR0 ω, hR1 ω, hXM ω]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  have hNpos : (0:ℝ) < N := lt_trans (div_pos hM hε) hN
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hNpos
    · exact h
  have hsmall : M / N < ε := by
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hε] at hN; linarith
  set δ := M / N
  set D : ℕ → Set Ω := fun j => {ω | (j:ℝ) * δ ≤ A ω ∧ j ≤ N} with hD
  have hDm : ∀ j, MeasurableSet (D j) := fun j =>
    (measurableSet_le measurable_const hA).inter (MeasurableSet.const _)
  have hδpos : 0 < δ := div_pos hM hNpos
  have hDa : ∀ j, D (j+1) ⊆ D j := by
    intro j ω ⟨h1, h2⟩
    refine ⟨le_trans ?_ h1, by omega⟩
    push_cast; nlinarith
  have hD0 : D 0 = univ := by
    ext ω; simp only [hD, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨by simpa using hA0 ω, Nat.zero_le _⟩
  have hDN : D (N+1) = ∅ := by
    ext ω; simp only [hD, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro _; omega
  have h1 := LamV_ge_chain (μ := μ) hw hA hA0 hM hAM hN1
  -- Λ(A) as a double integral
  set h : ℕ → ℝ → ℝ → ℝ := fun j t v => μ.real ({ω | t < X ω ∧ v < R ω} ∩ Lset D j) with hhdef
  have hv : ∀ j t, Antitone (fun v => h j t v) := fun j t a b hab =>
    measureReal_mono (inter_subset_inter_left _ fun ω (hω : t < X ω ∧ b < R ω) =>
      ⟨hω.1, lt_of_le_of_lt hab hω.2⟩)
  have ht : ∀ j, Antitone (fun t => ∫ v in (0:ℝ)..1, h j t v) := fun j a b hab =>
    intervalIntegral.integral_mono_on zero_le_one (hv j b).intervalIntegrable
      (hv j a).intervalIntegrable fun v _ =>
        measureReal_mono (inter_subset_inter_left _ fun ω (hω : b < X ω ∧ v < R ω) =>
          ⟨lt_of_le_of_lt hab hω.1, hω.2⟩)
  have hLamv : ∀ t, Antitone (fun v => Lam μ w D N {ω | t < X ω ∧ v < R ω}) := fun t a b hab =>
    Lam_mono hw hDa fun ω (hω : t < X ω ∧ b < R ω) => ⟨hω.1, lt_of_le_of_lt hab hω.2⟩
  have hLamt : Antitone (fun t => ∫ v in (0:ℝ)..1, Lam μ w D N {ω | t < X ω ∧ v < R ω}) :=
    fun a b hab => intervalIntegral.integral_mono_on zero_le_one (hLamv b).intervalIntegrable
      (hLamv a).intervalIntegrable fun v _ =>
        Lam_mono hw hDa fun ω (hω : b < X ω ∧ v < R ω) => ⟨lt_of_le_of_lt hab hω.1, hω.2⟩
  have h2 : LamV μ w D N A =
      ∫ t in (0:ℝ)..M, ∫ v in (0:ℝ)..1, Lam μ w D N {ω | t < X ω ∧ v < R ω} := by
    calc LamV μ w D N A
        = ∑ j ∈ Finset.range (N+1), slopeAt w (Gs μ D) j * ∫ t in (0:ℝ)..M, ∫ v in (0:ℝ)..1, h j t v := by
          unfold LamV
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [setIntegral_mul_eq (Lset_measurable hDm j) hX hR hX0 hM.le hXM hR0 hR1]
      _ = ∫ t in (0:ℝ)..M, ∑ j ∈ Finset.range (N+1), slopeAt w (Gs μ D) j * ∫ v in (0:ℝ)..1, h j t v := by
          rw [intervalIntegral.integral_finsetSum (fun j _ => (ht j).intervalIntegrable.const_mul _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ t in (0:ℝ)..M, ∫ v in (0:ℝ)..1, Lam μ w D N {ω | t < X ω ∧ v < R ω} := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          unfold Lam
          rw [intervalIntegral.integral_finsetSum (fun j _ => (hv j t).intervalIntegrable.const_mul _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_const_mul]
  have h3 : ∫ t in (0:ℝ)..M, ∫ v in (0:ℝ)..1, Lam μ w D N {ω | t < X ω ∧ v < R ω} ≤
      ∫ t in (0:ℝ)..M, Phi μ w X R t := by
    refine intervalIntegral.integral_mono_on hM.le hLamt.intervalIntegrable
      (Phi_anti hw X R).intervalIntegrable fun t _ => ?_
    unfold Phi
    refine intervalIntegral.integral_mono_on zero_le_one (hLamv t).intervalIntegrable
      (show Antitone (fun v => w (sfun μ X R t v)) from fun x y hxy =>
        hw.mono (sfun_mem (μ := μ) X R t y) (sfun_mem (μ := μ) X R t x) (sfun_anti_v (μ := μ) X R t hxy)).intervalIntegrable
      fun v _ => Lam_le_concave hw.zero hwc hDm hDa hD0 hDN _
  have h1' : rho μ w A ≤ LamV μ w D N A + δ := h1
  linarith

/-- `∫_0^1 s_t(v) dv = E[R; X > t]` -/
lemma int_sfun {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R) (hR0 : ∀ ω, 0 ≤ R ω)
    (hR1 : ∀ ω, R ω ≤ 1) (t : ℝ) :
    ∫ v in (0:ℝ)..1, sfun μ X R t v = ∫ ω in {ω | t < X ω}, R ω ∂μ := by
  rw [integral_eq_surv (μ := μ.restrict {ω | t < X ω}) hR hR0 zero_le_one hR1]
  refine intervalIntegral.integral_congr fun v _ => ?_
  unfold sfun surv
  have hmR : MeasurableSet {ω | v < R ω} := measurableSet_lt measurable_const hR
  rw [measureReal_restrict_apply hmR]
  congr 1; ext ω; simp only [mem_inter_iff, mem_ofPred_eq]; tauto

/-- **Convex-order step, weak form.** -/
theorem cx_le (hw : IsWeight w) (hwc : ConcaveOn ℝ (Icc 0 1) w)
    {X R B : Ω → ℝ} (hX : Measurable X) (hR : Measurable R) (hX0 : ∀ ω, 0 ≤ X ω) {M : ℝ}
    (hM : 0 < M) (hXM : ∀ ω, X ω ≤ M) (hR0 : ∀ ω, 0 ≤ R ω) (hR1 : ∀ ω, R ω ≤ 1)
    (hBM : ∀ ω, B ω ≤ M) (hSB : ∀ t ∈ Icc (0:ℝ) M, surv μ B t = ∫ ω in {ω | t < X ω}, R ω ∂μ) :
    rho μ w (fun ω => X ω * R ω) ≤ rho μ w B := by
  refine (rho_le_intPhi hw hwc hX hR hX0 hM hXM hR0 hR1).trans ?_
  rw [rho_eq_interval hw.zero hM.le hBM]
  refine intervalIntegral.integral_mono_on hM.le (Phi_anti hw X R).intervalIntegrable
    (wsurv_antitone hw B).intervalIntegrable fun t htI => ?_
  rw [hSB t htI, ← int_sfun hX hR hR0 hR1 t]
  exact jensen_antitone hw hwc (sfun_anti_v (μ := μ) X R t) (sfun_mem (μ := μ) X R t)

/-- **Convex-order step, strict form** (strictly concave `w`, `P(X > 0, 0 < R < 1) > 0`). -/
theorem cx_lt (hw : IsWeight w) (hwc : StrictConcaveOn ℝ (Icc 0 1) w)
    {X R B : Ω → ℝ} (hX : Measurable X) (hR : Measurable R) (hX0 : ∀ ω, 0 ≤ X ω) {M : ℝ}
    (hM : 0 < M) (hXM : ∀ ω, X ω ≤ M) (hR0 : ∀ ω, 0 ≤ R ω) (hR1 : ∀ ω, R ω ≤ 1)
    (hBM : ∀ ω, B ω ≤ M) (hSB : ∀ t ∈ Icc (0:ℝ) M, surv μ B t = ∫ ω in {ω | t < X ω}, R ω ∂μ)
    (hpos : 0 < μ.real {ω | 0 < X ω ∧ 0 < R ω ∧ R ω < 1}) :
    rho μ w (fun ω => X ω * R ω) < rho μ w B := by
  -- a level `τ` and two values `a < b` of `R` with `P(X > τ, a < R ≤ b) > 0`
  have hcov : {ω | 0 < X ω ∧ 0 < R ω ∧ R ω < 1} ⊆ ⋃ k : ℕ,
      {ω | 1 / ((k:ℝ) + 1) < X ω ∧ 1 / ((k:ℝ) + 2) < R ω ∧ R ω ≤ 1 - 1 / ((k:ℝ) + 2)} := by
    intro ω ⟨h1, h2, h3⟩
    obtain ⟨k1, hk1⟩ := exists_nat_one_div_lt h1
    obtain ⟨k2, hk2⟩ := exists_nat_one_div_lt h2
    obtain ⟨k3, hk3⟩ := exists_nat_one_div_lt (sub_pos.mpr h3)
    set k := k1 + k2 + k3
    have hk : ∀ k' : ℕ, k' ≤ k → 1 / ((k:ℝ) + 2) ≤ 1 / ((k':ℝ) + 1) := by
      intro k' hk'
      apply one_div_le_one_div_of_le (by positivity)
      have : (k':ℝ) ≤ k := by exact_mod_cast hk'
      linarith
    refine mem_iUnion.mpr ⟨k, ?_, ?_, ?_⟩
    · have : 1 / ((k:ℝ) + 1) ≤ 1 / ((k1:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (k1:ℝ) ≤ k := by exact_mod_cast (show k1 ≤ k by omega)
        linarith
      linarith
    · linarith [hk k2 (by omega)]
    · linarith [hk k3 (by omega)]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < μ.real
      {ω | 1 / ((k:ℝ) + 1) < X ω ∧ 1 / ((k:ℝ) + 2) < R ω ∧ R ω ≤ 1 - 1 / ((k:ℝ) + 2)} := by
    by_contra hall
    push_neg at hall
    have hz : ∀ k : ℕ, μ {ω | 1 / ((k:ℝ) + 1) < X ω ∧ 1 / ((k:ℝ) + 2) < R ω ∧
        R ω ≤ 1 - 1 / ((k:ℝ) + 2)} = 0 := fun k =>
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm (hall k) measureReal_nonneg)
    have := measure_mono_null hcov (measure_iUnion_null hz)
    have h0 : μ.real {ω | 0 < X ω ∧ 0 < R ω ∧ R ω < 1} = 0 := by
      rw [measureReal_def, this, ENNReal.toReal_zero]
    linarith
  set τ := 1 / ((k:ℝ) + 1)
  set a := 1 / ((k:ℝ) + 2)
  set b := 1 - 1 / ((k:ℝ) + 2)
  have hτ : 0 < τ := by positivity
  have ha : 0 < a := by positivity
  have hb1 : b < 1 := by simp only [b]; linarith
  have hne : {ω | τ < X ω ∧ a < R ω ∧ R ω ≤ b}.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    rw [he, measureReal_empty] at hk
    exact lt_irrefl _ hk
  obtain ⟨ω0, hω0⟩ := hne
  have hab : a < b := lt_of_lt_of_le hω0.2.1 hω0.2.2
  have hτM : τ < M := lt_of_lt_of_le hω0.1 (hXM ω0)
  -- strict Jensen for `t ∈ (0, τ)`
  have hgap : ∀ t ∈ Ioo (0:ℝ) τ, Phi μ w X R t < w (surv μ B t) := by
    intro t ht
    have htI : t ∈ Icc (0:ℝ) M := ⟨ht.1.le, by linarith [ht.2]⟩
    rw [hSB t htI, ← int_sfun hX hR hR0 hR1 t]
    refine jensen_antitone_strict hw hwc (sfun_anti_v (μ := μ) X R t) (sfun_mem (μ := μ) X R t) ha hab hb1 ?_
    -- s_t(b) < s_t(a)
    have hsplit : sfun μ X R t a = sfun μ X R t b + μ.real {ω | t < X ω ∧ a < R ω ∧ R ω ≤ b} := by
      unfold sfun
      have hm : MeasurableSet {ω | t < X ω ∧ b < R ω} :=
        (measurableSet_lt measurable_const hX).inter (measurableSet_lt measurable_const hR)
      rw [← measureReal_inter_add_sdiff (s := {ω | t < X ω ∧ a < R ω}) hm]
      congr 2
      · ext ω; simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_trans hab h2⟩, h1, h2⟩
      · ext ω; simp only [Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3 h1⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun _ => h3⟩
    have hmono : μ.real {ω | τ < X ω ∧ a < R ω ∧ R ω ≤ b} ≤
        μ.real {ω | t < X ω ∧ a < R ω ∧ R ω ≤ b} :=
      measureReal_mono fun ω hω => ⟨lt_trans ht.2 hω.1, hω.2⟩
    linarith
  have hPhi : IntervalIntegrable (Phi μ w X R) volume 0 M := (Phi_anti hw X R).intervalIntegrable
  have hWB : ∀ x y : ℝ, IntervalIntegrable (fun t => w (surv μ B t)) volume x y :=
    fun x y => (wsurv_antitone hw B).intervalIntegrable
  have hd : ∀ x y : ℝ, IntervalIntegrable (fun t => w (surv μ B t) - Phi μ w X R t) volume x y :=
    fun x y => (hWB x y).sub (Phi_anti hw X R).intervalIntegrable
  have hd0 : ∀ t ∈ Icc (0:ℝ) M, 0 ≤ w (surv μ B t) - Phi μ w X R t := by
    intro t htI
    rw [hSB t htI, ← int_sfun hX hR hR0 hR1 t]
    have := jensen_antitone hw hwc.concaveOn (sfun_anti_v (μ := μ) X R t) (sfun_mem (μ := μ) X R t)
    unfold Phi; linarith
  have hpos1 : 0 < ∫ t in (0:ℝ)..τ, (w (surv μ B t) - Phi μ w X R t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hd _ _)
      (fun t ht => sub_pos.mpr (hgap t ht)) hτ
  have hpos2 : 0 ≤ ∫ t in τ..M, (w (surv μ B t) - Phi μ w X R t) :=
    intervalIntegral.integral_nonneg hτM.le fun t ht => hd0 t ⟨by linarith [ht.1], ht.2⟩
  have htot : 0 < ∫ t in (0:ℝ)..M, (w (surv μ B t) - Phi μ w X R t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hd 0 τ) (hd τ M)]; linarith
  rw [intervalIntegral.integral_sub (hWB 0 M) hPhi] at htot
  have h1 := rho_le_intPhi (μ := μ) hw hwc.concaveOn hX hR hX0 hM hXM hR0 hR1
  rw [rho_eq_interval hw.zero hM.le hBM]
  linarith

end cx

#print axioms cx_le
#print axioms cx_lt

end EqUpsQFull
