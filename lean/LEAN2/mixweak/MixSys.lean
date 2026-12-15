/-
MixSys (mixweak, 11 Dec 2026): systematic sampling on the uniform phase space, the real-analysis
tools behind Lemma depP:mix:weak-syst (APPROACH/proofs/dep.tex) used by the coupling engine for the
"if" direction of dep:mix:weak (b).

Contents (all on Lebesgue measure; no probability-space assumptions):
* `lintegral_affine`: change of variables v ↦ c v + d (c > 0) for lintegrals over intervals.
* `sys_intensity`: for a phase v uniform on (0,1), the N systematic points l + w (v+k)/N (k < N)
  have intensity (N/w)·Lebesgue on (l, l+w)  (document: Lemma depP:mix:weak-syst (a)).
* `sys_mean`: the real-valued form for non-negative integrable F.
* `floor_avg`: randomised rounding, ∫_0^1 ⌊h + v⌋ dv = h for h ≥ 0 (document: E[N_hi | V_0] = h).
* `floor_index`: ∫_0^1 F(⌊n v⌋) dv = (1/n) Σ_{k<n} F(k) (a uniform index from a uniform phase).
* `sys_lower`: Σ_k Q(l + w(v+k)/N) ≥ (N/w)∫_l^{l+w} Q - H for Q monotone with 0 ≤ Q ≤ H on the
  interval (document: Lemma depP:mix:weak-syst (b), lower half, with the cruder error H).
* `sys_tail`: the points (v+i)/n above g have Q-sum ≤ n∫_g^1 Q + Q((v+n-1)/n)
  (document: Lemma depP:mix:weak-syst (c), upper bound).
No difference from the document beyond the cruder (still n-independent) constants noted above.
-/
import MixWeakA

open MeasureTheory Filter Set
open scoped ENNReal

namespace MixSys

theorem map_affine {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Measure.map (fun v : ℝ => c * v + d) volume = ENNReal.ofReal (1 / c) • volume := by
  have h1 : Measure.map (fun v : ℝ => c * v) volume = ENNReal.ofReal |c⁻¹| • volume :=
    Real.map_volume_mul_left hc.ne'
  have : (fun v : ℝ => c * v + d) = (fun x => x + d) ∘ (fun v => c * v) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), h1,
    Measure.map_smul _ (by fun_prop : Measurable fun x : ℝ => x + d).aemeasurable,
    map_add_right_eq_self, abs_of_pos (inv_pos.2 hc), one_div]

theorem lintegral_affine {c d p q : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v in Ioo p q, f (c * v + d) =
      ENNReal.ofReal (1 / c) * ∫⁻ x in Ioo (c * p + d) (c * q + d), f x := by
  have hg : Measurable (fun v : ℝ => c * v + d) := by fun_prop
  have hpre : (fun v : ℝ => c * v + d) ⁻¹' Ioo (c * p + d) (c * q + d) = Ioo p q := by
    ext v
    simp only [mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra h; push Not at h; nlinarith
      · by_contra h; push Not at h; nlinarith
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  rw [← hpre, ← setLIntegral_map measurableSet_Ioo hf hg, map_affine hc, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]

theorem lintegral_Ioc_telescope (x : ℕ → ℝ) (hx : Monotone x) (f : ℝ → ℝ≥0∞) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∫⁻ t in Ioc (x k) (x (k + 1)), f t =
      ∫⁻ t in Ioc (x 0) (x N), f t := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hd : Disjoint (Ioc (x 0) (x N)) (Ioc (x N) (x (N + 1))) :=
      Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_le.2 h2.1)
    rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ioc hd,
      Ioc_union_Ioc_eq_Ioc (hx (Nat.zero_le N)) (hx (Nat.le_succ N))]

/-- **Systematic sampling, intensity.** -/
theorem sys_intensity {l w : ℝ} (hw : 0 < w) (N : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v in Ioo (0 : ℝ) 1, ∑ k ∈ Finset.range N, f (l + w * (v + k) / N) =
      ENNReal.ofReal (N / w) * ∫⁻ x in Ioo l (l + w), f x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hc : 0 < w / N := div_pos hw hN'
  rw [lintegral_finsetSum _ (f := fun (k : ℕ) (v : ℝ) => f (l + w * (v + k) / N))
    (fun k _ => hf.comp (by fun_prop))]
  set x : ℕ → ℝ := fun k => l + w * k / N
  have hxm : Monotone x := by
    intro a b hab
    simp only [x]
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    gcongr
  have hk : ∀ k : ℕ, ∫⁻ v in Ioo (0 : ℝ) 1, f (l + w * (v + k) / N) =
      ENNReal.ofReal (N / w) * ∫⁻ t in Ioc (x k) (x (k + 1)), f t := by
    intro k
    have h := lintegral_affine (p := 0) (q := 1) (d := l + w * k / N) hc hf
    have b1 : w / N * 0 + (l + w * k / N) = x k := by simp only [x]; ring
    have b2 : w / N * 1 + (l + w * k / N) = x (k + 1) := by simp only [x]; push_cast; ring
    have b3 : 1 / (w / N) = N / w := one_div_div w N
    rw [b1, b2, b3, Measure.restrict_congr_set
      (Ioo_ae_eq_Ioc (μ := volume) (a := x k) (b := x (k + 1)))] at h
    rw [← h]
    congr 1
    funext v
    congr 1
    ring
  simp_rw [hk]
  rw [← Finset.mul_sum, lintegral_Ioc_telescope x hxm f N, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  congr 3
  simp only [x, Nat.cast_zero, mul_zero, zero_div, add_zero]
  rw [mul_div_cancel_right₀ _ hN'.ne']

/-- the special case `l = 0`, `w = 1` -/
theorem sys_intensity01 (N : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v in Ioo (0 : ℝ) 1, ∑ k ∈ Finset.range N, f ((v + k) / N) =
      (N : ℝ≥0∞) * ∫⁻ x in Ioo (0 : ℝ) 1, f x := by
  have h := sys_intensity (l := 0) (w := 1) one_pos N hf
  simp only [zero_add, one_mul, div_one, ENNReal.ofReal_natCast] at h
  exact h

/-- real form: `E Σ_i F((V+i)/n) = n ∫_0^1 F` for `F ≥ 0` integrable on `(0,1)` -/
theorem sys_mean {F : ℝ → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hFm : Measurable F)
    (hFi : IntegrableOn F (Ioo (0 : ℝ) 1)) (n : ℕ) :
    Integrable (fun v => ∑ i ∈ Finset.range n, F ((v + i) / n)) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ∫ v in Ioo (0 : ℝ) 1, ∑ i ∈ Finset.range n, F ((v + i) / n) =
      n * ∫ x in Ioo (0 : ℝ) 1, F x := by
  have hm : Measurable (fun v : ℝ => ∑ i ∈ Finset.range n, F ((v + i) / n)) :=
    Finset.measurable_sum _ (fun i _ => hFm.comp (by fun_prop))
  have hnn : ∀ v, 0 ≤ ∑ i ∈ Finset.range n, F ((v + i) / n) :=
    fun v => Finset.sum_nonneg fun i _ => hF0 _
  have hl : ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (∑ i ∈ Finset.range n, F ((v + i) / n)) =
      (n : ℝ≥0∞) * ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, F x) := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hF0 _)]
    have h := sys_intensity01 n (f := fun x => ENNReal.ofReal (F x))
      (ENNReal.measurable_ofReal.comp hFm)
    rw [h, ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0)]
  have hfin : ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (∑ i ∈ Finset.range n, F ((v + i) / n)) < ⊤ := by
    rw [hl]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal (hnn _)]
    exact hfin
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable, hl,
      ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ => hF0 x)]

/-- **Randomised rounding.** -/
theorem floor_avg {h : ℝ} (hh : 0 ≤ h) :
    ∫⁻ v in Ioo (0 : ℝ) 1, ((⌊h + v⌋₊ : ℕ) : ℝ≥0∞) = ENNReal.ofReal h := by
  set k := ⌊h⌋₊
  set r := h - k
  have hk : (k : ℝ) ≤ h := Nat.floor_le hh
  have hk' : h < k + 1 := Nat.lt_floor_add_one h
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  have hpt : ∀ v ∈ Ioo (0 : ℝ) 1,
      ((⌊h + v⌋₊ : ℕ) : ℝ≥0∞) = (k : ℝ≥0∞) + (Ici (1 - r)).indicator 1 v := by
    intro v hv
    by_cases hv' : 1 - r ≤ v
    · rw [indicator_of_mem (show v ∈ Ici (1 - r) from hv'), Pi.one_apply]
      have : ⌊h + v⌋₊ = k + 1 := by
        rw [Nat.floor_eq_iff (by linarith [hv.1])]; push_cast
        constructor <;> linarith [hv.2]
      rw [this]; push_cast; rfl
    · rw [indicator_of_notMem (show v ∉ Ici (1 - r) from hv'), add_zero]
      have : ⌊h + v⌋₊ = k := by
        rw [Nat.floor_eq_iff (by linarith [hv.1])]
        push Not at hv'
        have := hv.1
        constructor <;> linarith
      rw [this]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
    lintegral_add_left measurable_const, lintegral_const,
    lintegral_indicator_one measurableSet_Ici]
  rw [Measure.restrict_apply measurableSet_Ici, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo]
  have hset : Ici (1 - r) ∩ Ioo (0 : ℝ) 1 = Ico (1 - r) 1 := by
    ext v; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
  rw [hset, Real.volume_Ico]
  have : h = (k : ℝ) + r := by simp only [r]; ring
  rw [this, ENNReal.ofReal_add (Nat.cast_nonneg _) hr0, ENNReal.ofReal_natCast]
  norm_num

/-- **A uniform index from a uniform phase.** `n ∫_0^1 F(⌊n v⌋) dv = Σ_{k<n} F(k)`. -/
theorem floor_index (n : ℕ) (F : ℕ → ℝ≥0∞) :
    (n : ℝ≥0∞) * ∫⁻ v in Ioo (0 : ℝ) 1, F ⌊(n : ℝ) * v⌋₊ = ∑ k ∈ Finset.range n, F k := by
  have hf : Measurable (fun u : ℝ => F ⌊(n : ℝ) * u⌋₊) :=
    (measurable_from_nat (f := F)).comp ((measurable_const_mul (n : ℝ)).nat_floor)
  have h := sys_intensity01 n hf
  rw [← h]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpt : ∀ v ∈ Ioo (0 : ℝ) 1, ∑ k ∈ Finset.range n, F ⌊(n : ℝ) * ((v + k) / n)⌋₊ =
      ∑ k ∈ Finset.range n, F k := by
    intro v hv
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [mul_div_cancel₀ _ hn'.ne', Nat.floor_eq_iff (by linarith [hv.1])]
    constructor <;> linarith [hv.1, hv.2]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  norm_num

/-- **Systematic sampling, lower bound for a block.** -/
theorem sys_lower {Q : ℝ → ℝ} {l w H v : ℝ} (hw : 0 < w) (hv : v ∈ Ioo (0 : ℝ) 1) (N : ℕ)
    (hmono : MonotoneOn Q (Ioo l (l + w))) (h0 : ∀ x ∈ Ioo l (l + w), 0 ≤ Q x)
    (hH : ∀ x ∈ Ioo l (l + w), Q x ≤ H) (hH0 : 0 ≤ H)
    (hint : IntervalIntegrable Q volume l (l + w)) :
    N / w * (∫ x in l..(l + w), Q x) - H ≤ ∑ k ∈ Finset.range N, Q (l + w * (v + k) / N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; linarith
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hN' : (0 : ℝ) < (M + 1 : ℕ) := Nat.cast_pos.2 hN
  set s := w / (M + 1 : ℕ)
  have hs : 0 < s := div_pos hw hN'
  set p : ℕ → ℝ := fun k => l + w * (v + k) / (M + 1 : ℕ)
  have hp : ∀ k, p k = l + s * (v + k) := fun k => by simp only [p, s]; ring
  have hpmem : ∀ k ≤ M, p k ∈ Ioo l (l + w) := by
    intro k hk
    rw [hp]
    have hk' : (k : ℝ) ≤ M := Nat.cast_le.2 hk
    have hsw : s * (M + 1) = w := by simp only [s]; push_cast; field_simp
    constructor
    · have : 0 < s * (v + k) := mul_pos hs (by linarith [hv.1, (Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      linarith
    · have : s * (v + k) < s * (M + 1) := mul_lt_mul_of_pos_left (by linarith [hv.2]) hs
      linarith
  have hsub : ∀ a b, a ∈ Icc l (l + w) → b ∈ Icc l (l + w) → IntervalIntegrable Q volume a b :=
    fun a b ha hb => hint.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le (by linarith)])
      (by rwa [uIcc_of_le (by linarith)]))
  have hIcc : ∀ k ≤ M, p k ∈ Icc l (l + w) := fun k hk => Ioo_subset_Icc_self (hpmem k hk)
  have hl : l ∈ Icc l (l + w) := ⟨le_rfl, by linarith⟩
  have hr : l + w ∈ Icc l (l + w) := ⟨by linarith, le_rfl⟩
  -- decomposition of the integral
  have hsplit : ∫ x in l..(l + w), Q x =
      (∫ x in l..p 0, Q x) + (∑ k ∈ Finset.range M, ∫ x in p k..p (k + 1), Q x) +
        ∫ x in p M..(l + w), Q x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k hk =>
      hsub _ _ (hIcc k hk.le) (hIcc (k + 1) (by omega))),
      intervalIntegral.integral_add_adjacent_intervals (hsub _ _ hl (hIcc 0 (Nat.zero_le _)))
        (hsub _ _ (hIcc 0 (Nat.zero_le _)) (hIcc M le_rfl)),
      intervalIntegral.integral_add_adjacent_intervals (hsub _ _ hl (hIcc M le_rfl))
        (hsub _ _ (hIcc M le_rfl) hr)]
  have hstep : ∀ k < M, ∫ x in p k..p (k + 1), Q x ≤ s * Q (p (k + 1)) := by
    intro k hk
    have hle : p k ≤ p (k + 1) := by rw [hp, hp]; push_cast; nlinarith
    calc ∫ x in p k..p (k + 1), Q x ≤ ∫ x in p k..p (k + 1), Q (p (k + 1)) :=
          intervalIntegral.integral_mono_on_of_le_Ioo hle
            (hsub _ _ (hIcc k hk.le) (hIcc (k + 1) (by omega))) intervalIntegrable_const
            (fun x hx => hmono ⟨(hpmem k hk.le).1.trans hx.1, hx.2.trans (hpmem (k+1) (by omega)).2⟩
              (hpmem (k + 1) (by omega)) hx.2.le)
      _ = s * Q (p (k + 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hp, hp]; push_cast; ring
  have hfirst : ∫ x in l..p 0, Q x ≤ H * (s * v) := by
    calc ∫ x in l..p 0, Q x ≤ ∫ x in l..p 0, H :=
          intervalIntegral.integral_mono_on_of_le_Ioo (hIcc 0 (Nat.zero_le _)).1
            (hsub _ _ hl (hIcc 0 (Nat.zero_le _))) intervalIntegrable_const
            (fun x hx => hH x ⟨hx.1, hx.2.trans (hpmem 0 (Nat.zero_le _)).2⟩)
      _ = H * (s * v) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hp]; push_cast; ring
  have hlast : ∫ x in p M..(l + w), Q x ≤ H * (s * (1 - v)) := by
    have hsw : s * (M + 1) = w := by simp only [s]; push_cast; field_simp
    calc ∫ x in p M..(l + w), Q x ≤ ∫ x in p M..(l + w), H :=
          intervalIntegral.integral_mono_on_of_le_Ioo (hIcc M le_rfl).2
            (hsub _ _ (hIcc M le_rfl) hr) intervalIntegrable_const
            (fun x hx => hH x ⟨(hpmem M le_rfl).1.trans hx.1, hx.2⟩)
      _ = H * (s * (1 - v)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hp]; linear_combination (-H) * hsw
  have hsum : ∑ k ∈ Finset.range M, ∫ x in p k..p (k + 1), Q x ≤
      s * ∑ k ∈ Finset.range M, Q (p (k + 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.1 hk)
  have hQ0 : 0 ≤ Q (p 0) := h0 _ (hpmem 0 (Nat.zero_le _))
  have hrw : ∑ k ∈ Finset.range (M + 1), Q (l + w * (v + k) / (M + 1 : ℕ)) =
      ∑ k ∈ Finset.range M, Q (p (k + 1)) + Q (p 0) := Finset.sum_range_succ' _ _
  rw [hrw]
  have hint_le : ∫ x in l..(l + w), Q x ≤ s * (H + ∑ k ∈ Finset.range M, Q (p (k + 1))) := by
    rw [hsplit]; nlinarith
  have hNw : ((M + 1 : ℕ) : ℝ) / w * s = 1 := by simp only [s]; field_simp
  have hNw0 : 0 ≤ ((M + 1 : ℕ) : ℝ) / w := by positivity
  calc ((M + 1 : ℕ) : ℝ) / w * (∫ x in l..(l + w), Q x) - H
      ≤ ((M + 1 : ℕ) : ℝ) / w * (s * (H + ∑ k ∈ Finset.range M, Q (p (k + 1)))) - H := by
        have := mul_le_mul_of_nonneg_left hint_le hNw0; linarith
    _ = ∑ k ∈ Finset.range M, Q (p (k + 1)) := by rw [← mul_assoc, hNw]; ring
    _ ≤ _ := by linarith

/-- **Systematic sampling, the tail block.** -/
theorem sys_tail {Q : ℝ → ℝ} {g v : ℝ} (n m : ℕ) (hn : 1 ≤ n) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hm : ∀ i : ℕ, m ≤ i ↔ g < (v + i) / n)
    (hmono : MonotoneOn Q (Ioo 0 1)) (h0 : ∀ x, 0 ≤ Q x)
    (hint : IntervalIntegrable Q volume 0 1) :
    ∑ i ∈ Finset.range n, (if m ≤ i then Q ((v + i) / n) else 0) ≤
      n * (∫ x in g..1, Q x) + Q ((v + (n - 1 : ℕ)) / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hI0 : 0 ≤ ∫ x in g..1, Q x := intervalIntegral.integral_nonneg hg1 (fun x _ => h0 x)
  have hR0 : 0 ≤ n * (∫ x in g..1, Q x) + Q ((v + (n - 1 : ℕ)) / n) :=
    add_nonneg (mul_nonneg hn'.le hI0) (h0 _)
  by_cases hmn : n ≤ m
  · rw [Finset.sum_eq_zero fun i hi => if_neg (by
      have := Finset.mem_range.1 hi; omega)]
    exact hR0
  push Not at hmn
  set x : ℕ → ℝ := fun i => (v + i) / n
  have hxmem : ∀ i < n, x i ∈ Ioo (0 : ℝ) 1 := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    simp only [x]
    constructor
    · exact div_pos (by linarith [hv.1, (Nat.cast_nonneg i : (0:ℝ) ≤ i)]) hn'
    · rw [div_lt_one hn']; linarith [hv.2]
  have hsub : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → IntervalIntegrable Q volume a b :=
    fun a b ha hb => hint.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
      (by rwa [uIcc_of_le zero_le_one]))
  have hIcc : ∀ i < n, x i ∈ Icc (0 : ℝ) 1 := fun i hi => Ioo_subset_Icc_self (hxmem i hi)
  -- rewrite the sum as a sum over `Ico m n`
  have hfilter : ∑ i ∈ Finset.range n, (if m ≤ i then Q ((v + i) / n) else 0) =
      ∑ i ∈ Finset.Ico m n, Q (x i) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilter]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_Ico_succ_top (by omega : m ≤ n'), Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  -- each kept point below the top is dominated by the integral over its cell
  have hcell : ∀ k < n' - m,
      Q (x (m + k)) ≤ (n' + 1 : ℕ) * (∫ t in x (m + k)..x (m + k + 1), Q t) := by
    intro k hk
    have h1 : m + k < n' + 1 := by omega
    have h2 : m + k + 1 < n' + 1 := by omega
    have hle : x (m + k) ≤ x (m + k + 1) := by
      simp only [x]; exact div_le_div_of_nonneg_right (by push_cast; linarith) hn'.le
    have hlen : x (m + k + 1) - x (m + k) = 1 / ((n' + 1 : ℕ) : ℝ) := by
      simp only [x]; push_cast; field_simp; ring
    have := intervalIntegral.integral_mono_on_of_le_Ioo hle intervalIntegrable_const
      (hsub _ _ (hIcc _ h1) (hIcc _ h2))
      (fun t ht => hmono (hxmem _ h1) ⟨(hxmem _ h1).1.trans ht.1, ht.2.trans (hxmem _ h2).2⟩
        ht.1.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
    have hn1 : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ) := hn'
    calc Q (x (m + k)) = ((n' + 1 : ℕ) : ℝ) * (1 / ((n' + 1 : ℕ) : ℝ) * Q (x (m + k))) := by
          field_simp
      _ ≤ _ := by gcongr
  have htel : ∑ k ∈ Finset.range (n' - m), ∫ t in x (m + k)..x (m + k + 1), Q t =
      ∫ t in x m..x n', Q t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k => x (m + k)) (μ := volume)
      (f := Q) (n := n' - m) (fun k hk => hsub _ _ (hIcc _ (by omega)) (hIcc _ (by omega)))
    simp only [add_zero, Nat.add_sub_cancel' (show m ≤ n' by omega)] at this
    rw [← this]
    rfl
  have hgm : g ≤ x m := ((hm m).1 le_rfl).le
  have hmono_int : ∫ t in x m..x n', Q t ≤ ∫ t in g..1, Q t :=
    intervalIntegral.integral_mono_interval hgm (by
      simp only [x]; gcongr; exact_mod_cast (show m ≤ n' by omega))
      (hxmem n' (by omega)).2.le (ae_of_all _ fun t => h0 t)
      (hsub _ _ ⟨hg0, hg1⟩ ⟨zero_le_one, le_rfl⟩)
  have hsumc := Finset.sum_le_sum fun k (hk : k ∈ Finset.range (n' - m)) =>
    hcell k (Finset.mem_range.1 hk)
  rw [← Finset.mul_sum, htel] at hsumc
  have hn1 : (0 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have : ((n' + 1 : ℕ) : ℝ) * (∫ t in x m..x n', Q t) ≤ ((n' + 1 : ℕ) : ℝ) * (∫ t in g..1, Q t) :=
    mul_le_mul_of_nonneg_left hmono_int hn1
  simp only [x] at hsumc this ⊢
  push_cast at hsumc this ⊢
  linarith

end MixSys

#print axioms MixSys.sys_intensity
#print axioms MixSys.sys_mean
#print axioms MixSys.floor_avg
#print axioms MixSys.floor_index
#print axioms MixSys.sys_lower
#print axioms MixSys.sys_tail
