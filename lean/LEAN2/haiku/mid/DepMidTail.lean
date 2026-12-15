/-
dep:mid:thm, probability, tail-identity and splice parts (haiku/mid, 11 Dec 2026).

Statement (APPROACH/claims/dep.tex, dep:mid:thm). X = 2^K (1+U), U uniform on (0,1) independent
of K, P(K=k) = 2^{-(k+1)}, k >= 0.

Proved in this file (all from the mixture definition, no document formula assumed):
  (a) P(X > 48) = 3/128                                   -- lawTail_48 (from DepMidProb part)
  (b) P(X1/4 + 3 X2/4 > 48) = 8903/393216 < 3/128         -- weightedProb_eq, weightedProb_lt_lawTail
  (c) density: stairDensity non-increasing on [1,inf)      -- stairDensity_noninc
  (1) tail identity: lawMeas (Ioi x) = integral over (x,inf) of dens, for all real x, where
      lawMeas is the law of 2^K (1+U) on R and dens is the staircase density (0 below 1)
                                                          -- tail_identity, lawTail_eq_lintegral
  (3) splice at 384 with tail (9/8)/x: spliceDens non-increasing on [1,inf) (spliceDens_noninc),
      spliced tail is regularly varying of index -1 (spliceTail_regvar), and the staircase tail
      is dominated by the spliced tail for x >= 1 (lawTail_le_spliceTail, via x lawTail x <= 9/8)

NOT in this file: the midpoint condition (X1+X2)/2 dominating X in the stochastic order
(claim symbol \depst, i.e. P((X1+X2)/2 > t) >= P(X > t) for all t; this is an inequality, not
equality in law), and the failure of weighted superadditivity for the spliced law (the staircase
failure is in DepMidProb).

Definitions and conventions: see the comments on each definition below.
No placeholder proofs and no unverified assumptions.
-/
import Mathlib

open Set MeasureTheory intervalIntegral Filter Topology

namespace DepMidProb

/-- `tauF t = (t_+)^2 / 2`, the document's `tau` over the reals -/
noncomputable def tauF (t : ℝ) : ℝ := (max t 0)^2 / 2

lemma hasDerivAt_tauF_pos {t : ℝ} (ht : 0 < t) : HasDerivAt tauF t t := by
  have hev : tauF =ᶠ[nhds t] fun s => s^2 / 2 := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp [tauF, max_eq_left hs.le]
  have h : HasDerivAt (fun s : ℝ => s^2/2) t t := by
    have := (hasDerivAt_pow 2 t).div_const 2
    convert this using 1
    norm_num
  exact h.congr_of_eventuallyEq hev

lemma hasDerivAt_tauF_neg {t : ℝ} (ht : t < 0) : HasDerivAt tauF 0 t := by
  have hev : tauF =ᶠ[nhds t] fun _ => (0:ℝ) := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    simp [tauF, max_eq_right hs.le]
  exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hev

lemma tauF_slope_bound (x : ℝ) (hx : x ≠ 0) : |slope tauF 0 x| ≤ |x| / 2 := by
  rw [slope_def_field]
  have h0 : tauF 0 = 0 := by simp [tauF]
  simp only [h0, sub_zero]
  rcases lt_or_gt_of_ne hx with h | h
  · have : tauF x / x = 0 := by
      simp only [tauF, max_eq_right h.le]
      simp
    rw [this]; simp only [abs_zero]; positivity
  · have : tauF x / x = x / 2 := by
      simp only [tauF, max_eq_left h.le]
      field_simp
    rw [this, abs_of_pos h, abs_div, abs_of_pos h]
    norm_num

lemma hasDerivAt_tauF_zero : HasDerivAt tauF 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun x : ℝ => |x| / 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => |x| / 2) (𝓝 0) (𝓝 0) := by
      have h := (continuous_abs.div_const (2:ℝ)).tendsto (0:ℝ)
      rw [abs_zero, zero_div] at h
      exact h
    exact this.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.norm_eq_abs]
  exact tauF_slope_bound x hx

lemma hasDerivAt_tauF (t : ℝ) : HasDerivAt tauF (max t 0) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [max_eq_right h.le]; exact hasDerivAt_tauF_neg h
  · subst h; simpa using hasDerivAt_tauF_zero
  · rw [max_eq_left h.le]; exact hasDerivAt_tauF_pos h

/-- `∫_0^1 (c - w x)_+ dx = (tau c - tau (c - w)) / w` for `w > 0` -/
lemma integral_max_lin (c w : ℝ) (hw : 0 < w) :
    ∫ x in (0:ℝ)..1, max (c - w*x) 0 = (tauF c - tauF (c - w)) / w := by
  have hF : ∀ x ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun x => -(tauF (c - w*x)) / w) (max (c - w*x) 0) x := by
    intro x _
    have hlin : HasDerivAt (fun x : ℝ => c - w*x) (-w) x := by
      simpa using ((hasDerivAt_id x).const_mul w).const_sub c
    have hcomp := (hasDerivAt_tauF (c - w*x)).comp x hlin
    have := (hcomp.neg).div_const w
    have e : -(max (c - w*x) 0 * -w) / w = max (c - w*x) 0 := by
      field_simp
    rw [e] at this
    exact this
  have hcont : Continuous fun x : ℝ => max (c - w*x) 0 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
  show -(tauF (c - w*1)) / w - -(tauF (c - w*0)) / w = _
  simp only [mul_one, mul_zero, sub_zero]
  ring


lemma clamp_eq (t w : ℝ) (hw : 0 < w) :
    min 1 (max 0 (t / w)) = (max t 0 - max (t - w) 0) / w := by
  rcases le_total t 0 with h | h
  · have h1 : t / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hw.le
    rw [max_eq_left h1, max_eq_right h, max_eq_right (by linarith : t - w ≤ 0)]
    simp
  rcases le_total t w with h' | h'
  · have h1 : 0 ≤ t / w := div_nonneg h hw.le
    have h2 : t / w ≤ 1 := (div_le_one hw).mpr h'
    rw [max_eq_right h1, min_eq_right h2, max_eq_left h, max_eq_right (by linarith : t - w ≤ 0)]
    simp
  · have h1 : 0 ≤ t / w := div_nonneg h hw.le
    have h2 : 1 ≤ t / w := (le_div_iff₀ hw).mpr (by linarith)
    rw [max_eq_right h1, min_eq_left h2, max_eq_left h, max_eq_left (by linarith : 0 ≤ t - w)]
    field_simp
    ring

/-- The probability that `w1 U1 + w2 U2 > z` for independent uniforms on `(0,1)`,
as the Lebesgue measure of the set in the unit square. -/
lemma sumTail_formula (w1 w2 z : ℝ) (h1 : 0 < w1) (h2 : 0 < w2) :
    ((volume : Measure (ℝ × ℝ))
        {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧ z < w1 * p.1 + w2 * p.2}).toReal
      = 1 - (tauF z - tauF (z - w1) - tauF (z - w2) + tauF (z - w2 - w1)) / (w1 * w2) := by
  set S := {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧ z < w1 * p.1 + w2 * p.2} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioo.preimage measurable_snd).inter
        (measurableSet_lt measurable_const
          ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))))
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      (Ioo (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - min 1 (max 0 ((z - w1*x)/w2)))) x := by
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' S = Ioo (max 0 ((z - w1*x)/w2)) 1 := by
        ext y
        simp only [hS, mem_preimage, mem_setOf_eq, mem_Ioo, max_lt_iff]
        constructor
        · rintro ⟨_, ⟨hy0, hy1⟩, hzy⟩
          refine ⟨⟨hy0, ?_⟩, hy1⟩
          rw [div_lt_iff₀ h2]; linarith
        · rintro ⟨⟨hy0, hq⟩, hy1⟩
          refine ⟨hx, ⟨hy0, hy1⟩, ?_⟩
          have := (div_lt_iff₀ h2).mp hq
          linarith
      rw [hpre, Real.volume_Ioo]
      rcases le_total (max 0 ((z - w1*x)/w2)) 1 with h | h
      · rw [min_eq_right h]
      · rw [min_eq_left h, sub_self, ENNReal.ofReal_zero,
          ENNReal.ofReal_of_nonpos (show 1 - max 0 ((z - w1*x)/w2) ≤ 0 by linarith)]
    · rw [indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [hS, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hx', _⟩
        exact hx hx'
      rw [hpre, measure_empty]
  have hcont : Continuous fun x : ℝ => 1 - min 1 (max 0 ((z - w1*x)/w2)) := by
    fun_prop
  have hnn : ∀ x : ℝ, 0 ≤ 1 - min 1 (max 0 ((z - w1*x)/w2)) := fun x => by
    have := min_le_left 1 (max 0 ((z - w1*x)/w2))
    linarith
  have hvol : (volume : Measure (ℝ × ℝ)) S
      = ENNReal.ofReal (∫ x in Ioo (0:ℝ) 1, (1 - min 1 (max 0 ((z - w1*x)/w2)))) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
    simp only [hslice]
    rw [lintegral_indicator measurableSet_Ioo]
    have hint : IntegrableOn (fun x : ℝ => 1 - min 1 (max 0 ((z - w1*x)/w2))) (Ioo (0:ℝ) 1) :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  rw [hvol, ENNReal.toReal_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hpt : ∀ x : ℝ, 1 - min 1 (max 0 ((z - w1*x)/w2))
        = (1 - (1/w2) * max (z - w1*x) 0) + (1/w2) * max (z - w2 - w1*x) 0 := by
      intro x
      rw [clamp_eq (z - w1*x) w2 h2]
      field_simp
      ring
    rw [intervalIntegral.integral_congr (fun x _ => hpt x)]
    have hA : IntervalIntegrable (fun x : ℝ => max (z - w1*x) 0) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => max (z - w1*x) 0).intervalIntegrable 0 1
    have hB : IntervalIntegrable (fun x : ℝ => max (z - w2 - w1*x) 0) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => max (z - w2 - w1*x) 0).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (hA.const_mul _))
      (hB.const_mul _), intervalIntegral.integral_sub intervalIntegrable_const (hA.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_max_lin z w1 h1, integral_max_lin (z - w2) w1 h1]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_smul]
    field_simp
    ring
  · exact setIntegral_nonneg measurableSet_Ioo (fun x _ => hnn x)


/-! ### The mixture over K -/

/-- `P(K = k) = 2^{-(k+1)}` -/
noncomputable def pk (k : ℕ) : ℝ := (1/2 : ℝ)^(k+1)

lemma pk_nonneg (k : ℕ) : 0 ≤ pk k := by unfold pk; positivity

lemma summable_pk : Summable pk := by
  unfold pk
  have : (fun k : ℕ => (1/2 : ℝ)^(k+1)) = fun k => (1/2 : ℝ) * (1/2 : ℝ)^k := by
    funext k; rw [pow_succ]; ring
  rw [this]
  exact summable_geometric_two.mul_left _

lemma tsum_pk : ∑' k : ℕ, pk k = 1 := by
  unfold pk
  have : (fun k : ℕ => (1/2 : ℝ)^(k+1)) = fun k => (1/2 : ℝ) * (1/2 : ℝ)^k := by
    funext k; rw [pow_succ]; ring
  rw [this, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- `P(X1/4 + 3X2/4 > 48 | K1 = j, K2 = k)`: Lebesgue measure of the set of
`(U1,U2)` in `(0,1)^2` where `2^j(1+U1)/4 + 3*2^k(1+U2)/4 > 48`. -/
noncomputable def cellTail (j k : ℕ) : ℝ :=
  ((volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
      48 < (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4}).toReal

/-- the cell conditional CDF of the document, `P(X1/4+3X2/4 <= 48 | K1=j,K2=k)`,
written as the convolution formula of `sumTail_formula` -/
lemma cellTail_formula (j k : ℕ) :
    cellTail j k = 1 - (tauF (48 - 2^j/4 - 3*2^k/4) - tauF (48 - 2^j/4 - 3*2^k/4 - 2^j/4)
      - tauF (48 - 2^j/4 - 3*2^k/4 - 3*2^k/4)
      + tauF (48 - 2^j/4 - 3*2^k/4 - 3*2^k/4 - 2^j/4)) / ((2^j/4) * (3*2^k/4)) := by
  unfold cellTail
  have hw1 : (0:ℝ) < 2^j/4 := by positivity
  have hw2 : (0:ℝ) < 3*2^k/4 := by positivity
  have hset : {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
      48 < (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4}
      = {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
          (48 - 2^j/4 - 3*2^k/4) < (2^j/4) * p.1 + (3*2^k/4) * p.2} := by
    ext p
    simp only [mem_setOf_eq]
    have e : (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4
        = (2^j/4) * p.1 + (3*2^k/4) * p.2 + (2^j/4 + 3*2^k/4) := by ring
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, b, by linarith⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, b, by linarith⟩
  rw [hset, sumTail_formula _ _ _ hw1 hw2]

lemma cellTail_eq_one_of_left {j k : ℕ} (hj : 8 ≤ j) : cellTail j k = 1 := by
  unfold cellTail
  have hbig : (256:ℝ) ≤ (2:ℝ)^j := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
    norm_num at this; linarith
  have hset : {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
      48 < (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4}
      = Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
    ext p
    simp only [mem_setOf_eq, mem_prod]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      refine ⟨a, b, ?_⟩
      have h1 : (2:ℝ)^j * 1 ≤ (2:ℝ)^j * (1 + p.1) :=
        mul_le_mul_of_nonneg_left (by linarith [a.1]) (by positivity)
      have h2 : 0 ≤ 3 * (2:ℝ)^k * (1 + p.2) / 4 :=
        div_nonneg (mul_nonneg (by positivity) (by linarith [b.1])) (by norm_num)
      linarith
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

lemma cellTail_eq_one_of_right {j k : ℕ} (hk : 8 ≤ k) : cellTail j k = 1 := by
  unfold cellTail
  have hbig : (256:ℝ) ≤ (2:ℝ)^k := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    norm_num at this; linarith
  have hset : {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
      48 < (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4}
      = Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
    ext p
    simp only [mem_setOf_eq, mem_prod]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      refine ⟨a, b, ?_⟩
      have h1 : 0 ≤ (2:ℝ)^j * (1 + p.1) / 4 :=
        div_nonneg (mul_nonneg (by positivity) (by linarith [a.1])) (by norm_num)
      have h2 : 3 * (2:ℝ)^k * 1 ≤ 3 * (2:ℝ)^k * (1 + p.2) :=
        mul_le_mul_of_nonneg_left (by linarith [b.1]) (by positivity)
      have h3 : (3:ℝ) * 256 ≤ 3 * (2:ℝ)^k := by linarith
      linarith
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

/-- the weighted probability `P(X1/4 + 3 X2/4 > 48)`, conditioning on `(K1, K2)` -/
noncomputable def weightedProb : ℝ := ∑' j : ℕ, ∑' k : ℕ, pk j * pk k * cellTail j k

/-- the finite-sum reduction: only the 64 cells with `K1, K2 < 8` contribute a deficit -/
lemma weightedProb_reduce :
    weightedProb = 1 - ∑ j ∈ Finset.range 8, ∑ k ∈ Finset.range 8,
      pk j * pk k * (1 - cellTail j k) := by
  set d : ℕ → ℕ → ℝ := fun j k => pk j * pk k * (1 - cellTail j k) with hd
  have hd0 : ∀ j k, (8 ≤ j ∨ 8 ≤ k) → d j k = 0 := by
    intro j k h
    rcases h with h | h
    · simp [hd, cellTail_eq_one_of_left h]
    · simp [hd, cellTail_eq_one_of_right h]
  have hdsum : ∀ j, Summable (fun k => d j k) := fun j =>
    summable_of_ne_finset_zero (s := Finset.range 8) (fun k hk => hd0 j k (Or.inr (by
      simp only [Finset.mem_range, not_lt] at hk; exact hk)))
  have hinner : ∀ j, (∑' k, pk j * pk k * cellTail j k) = pk j - ∑ k ∈ Finset.range 8, d j k := by
    intro j
    have e : (fun k => pk j * pk k * cellTail j k) = fun k => pk j * pk k - d j k := by
      funext k; simp only [hd]; ring
    rw [e, (summable_pk.mul_left (pk j)).tsum_sub (hdsum j), tsum_mul_left, tsum_pk, mul_one]
    congr 1
    exact tsum_eq_sum (fun k hk => hd0 j k (Or.inr (by
      simp only [Finset.mem_range, not_lt] at hk; exact hk)))
  unfold weightedProb
  simp_rw [hinner]
  have hjs : Summable (fun j => ∑ k ∈ Finset.range 8, d j k) :=
    summable_of_ne_finset_zero (s := Finset.range 8) (fun j hj => Finset.sum_eq_zero (fun k _ =>
      hd0 j k (Or.inl (by simp only [Finset.mem_range, not_lt] at hj; exact hj))))
  rw [summable_pk.tsum_sub hjs, tsum_pk]
  congr 1
  exact tsum_eq_sum (fun j hj => Finset.sum_eq_zero (fun k _ =>
    hd0 j k (Or.inl (by simp only [Finset.mem_range, not_lt] at hj; exact hj))))

/-- `P(X1/4 + 3X2/4 > 48) = 8903/393216` -/
theorem weightedProb_eq : weightedProb = 8903 / 393216 := by
  rw [weightedProb_reduce]
  simp only [cellTail_formula]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pk, tauF, max_def]
  norm_num

/-! ### The law of X = 2^K (1+U) and its tail at 48 -/

/-- `P(X > x | K = k) = P(U > x/2^k - 1)`: Lebesgue measure in `(0,1)` -/
noncomputable def uTail (k : ℕ) (x : ℝ) : ℝ :=
  ((volume : Measure ℝ) {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)}).toReal

/-- `P(X > x) = sum_k P(K=k) P(X > x | K=k)` -/
noncomputable def lawTail (x : ℝ) : ℝ := ∑' k : ℕ, pk k * uTail k x

lemma uTail_eq_one_of_lt {k : ℕ} {x : ℝ} (hx : x < (2:ℝ)^k) : uTail k x = 1 := by
  unfold uTail
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)} = Ioo (0:ℝ) 1 := by
    ext u
    simp only [mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · intro hu
      refine ⟨hu, lt_of_lt_of_le hx ?_⟩
      have : (0:ℝ) ≤ 2^k * u := mul_nonneg (by positivity) hu.1.le
      nlinarith
  rw [hs, Real.volume_Ioo]
  norm_num

lemma uTail_eq_zero_of_le {k : ℕ} {x : ℝ} (hx : (2:ℝ)^k * 2 ≤ x) : uTail k x = 0 := by
  unfold uTail
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)} = ∅ := by
    ext u
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hu
    have h2 : (0:ℝ) ≤ 2^k := by positivity
    nlinarith [hu.2]
  rw [hs]
  simp

lemma uTail_five : uTail 5 48 = 1/2 := by
  unfold uTail
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ (48:ℝ) < (2:ℝ)^5 * (1 + u)} = Ioo (1/2 : ℝ) 1 := by
    ext u
    simp only [mem_setOf_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; norm_num at c; exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩; refine ⟨⟨by linarith, b⟩, ?_⟩; norm_num; linarith
  rw [hs, Real.volume_Ioo]
  norm_num

lemma pk_tail_six : (∑' k : ℕ, pk (k + 6)) = (1/64 : ℝ) := by
  unfold pk
  have hfun : (fun k : ℕ => (1/2 : ℝ)^(k+6+1)) = fun k => ((1/2 : ℝ)^7 * (1/2 : ℝ)^k) := by
    funext k
    rw [show k + 6 + 1 = 7 + k by ring, pow_add]
  rw [hfun, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- P(X > 48) = 3/128 from the series over K -/
theorem lawTail_48 : lawTail 48 = 3/128 := by
  unfold lawTail
  have hsum : Summable (fun k : ℕ => pk k * uTail k 48) := by
    rw [← summable_nat_add_iff 6]
    have : (fun k : ℕ => pk (k+6) * uTail (k+6) 48) = fun k => pk (k+6) := by
      funext k
      rw [uTail_eq_one_of_lt (by
        have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 6 ≤ k + 6 by omega)
        norm_num at this; linarith), mul_one]
    rw [this]
    exact (summable_nat_add_iff 6).mpr summable_pk
  rw [← hsum.sum_add_tsum_nat_add 6]
  have htail : (∑' k : ℕ, pk (k+6) * uTail (k+6) 48) = 1/64 := by
    have : (fun k : ℕ => pk (k+6) * uTail (k+6) 48) = fun k => pk (k+6) := by
      funext k
      rw [uTail_eq_one_of_lt (by
        have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 6 ≤ k + 6 by omega)
        norm_num at this; linarith), mul_one]
    rw [this, pk_tail_six]
  rw [htail]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [uTail_eq_zero_of_le (by norm_num), uTail_eq_zero_of_le (by norm_num),
    uTail_eq_zero_of_le (by norm_num), uTail_eq_zero_of_le (by norm_num),
    uTail_eq_zero_of_le (by norm_num), uTail_five]
  simp only [pk]
  norm_num


/-- `P(X1/4 + 3X2/4 > 48) < P(X > 48)`, from the two exact values -/
theorem weightedProb_lt_lawTail : weightedProb < lawTail 48 := by
  rw [weightedProb_eq, lawTail_48]; norm_num

/-! ### The density, piece by piece -/

lemma uTail_cell {k : ℕ} {x : ℝ} (h1 : (2:ℝ)^k ≤ x) (h2 : x < (2:ℝ)^(k+1)) :
    uTail k x = 2 - x / 2^k := by
  unfold uTail
  have hpos : (0:ℝ) < 2^k := by positivity
  have hx1 : 1 ≤ x / 2^k := (one_le_div hpos).mpr h1
  have hx2 : x / 2^k < 2 := by
    rw [div_lt_iff₀ hpos]; rw [pow_succ] at h2; linarith
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)} = Ioo (x / 2^k - 1) 1 := by
    ext u
    simp only [mem_setOf_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨_, b⟩, c⟩
      have : x / 2^k < 1 + u := (div_lt_iff₀ hpos).mpr (by linarith)
      exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩
      have hu : x / 2^k < 1 + u := by linarith
      have hc : x < (1 + u) * 2^k := (div_lt_iff₀ hpos).mp hu
      refine ⟨⟨by linarith, b⟩, by linarith⟩
  rw [hs, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- the density of the mixture on the dyadic cell `[2^k, 2^{k+1})`, written as in the document -/
noncomputable def stairDensity (x : ℝ) : ℝ :=
  (1/2) * ((1/4 : ℝ) ^ (Nat.log 2 (Nat.floor x)))

lemma stairDensity_cell (k : ℕ) {x : ℝ} (h1 : (2:ℝ)^k ≤ x) (h2 : x < (2:ℝ)^(k+1)) :
    stairDensity x = (1/2) * ((1/4 : ℝ)^k) := by
  unfold stairDensity
  have hx0 : 0 ≤ x := (by positivity : (0:ℝ) ≤ (2:ℝ)^k).trans h1
  have hfloor1 : 2^k ≤ Nat.floor x := by
    apply Nat.le_floor
    simpa [Nat.cast_pow] using h1
  have hfloor2 : Nat.floor x < 2^(k+1) := by
    rw [Nat.floor_lt hx0]
    simpa [Nat.cast_pow] using h2
  have hlog : Nat.log 2 (Nat.floor x) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow hfloor1 hfloor2
  rw [hlog]

lemma sum_pk_range (k : ℕ) : ∑ j ∈ Finset.range (k+1), pk j = 1 - (1/2 : ℝ)^(k+1) := by
  induction k with
  | zero => norm_num [pk]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold pk
    ring

/-- `P(X > x) = (1/2)^{k+1} (3 - x/2^k)` on the cell `[2^k, 2^{k+1})` -/
lemma lawTail_cell {k : ℕ} {x : ℝ} (h1 : (2:ℝ)^k ≤ x) (h2 : x < (2:ℝ)^(k+1)) :
    lawTail x = (1/2 : ℝ)^(k+1) * (3 - x / 2^k) := by
  have hpos : (0:ℝ) < 2^k := by positivity
  set ite1 : ℕ → ℝ := fun j => if k < j then pk j else 0 with hite1
  set ite2 : ℕ → ℝ := fun j => if j = k then pk k * (2 - x / 2^k) else 0 with hite2
  have hpt : ∀ j, pk j * uTail j x = ite1 j + ite2 j := by
    intro j
    rcases lt_trichotomy j k with h | h | h
    · have hu : uTail j x = 0 := by
        apply uTail_eq_zero_of_le
        have : (2:ℝ)^(j+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ] at this; linarith
      have hn : ¬ k < j := by omega
      have hne : j ≠ k := by omega
      simp [hu, hite1, hite2, hn, hne]
    · subst h
      rw [uTail_cell h1 h2]
      simp [hite1, hite2, pk]
    · have hu : uTail j x = 1 := by
        apply uTail_eq_one_of_lt
        have : (2:ℝ)^(k+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hne : j ≠ k := by omega
      simp [hu, hite1, hite2, h, hne]
  have hs1 : Summable ite1 := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) summable_pk
    · simp only [hite1]; split_ifs
      · exact pk_nonneg j
      · exact le_refl _
    · simp only [hite1]; split_ifs
      · exact le_refl _
      · exact pk_nonneg j
  have hs2 : Summable ite2 := summable_of_ne_finset_zero (s := {k}) (fun j hj => by
    simp only [Finset.mem_singleton] at hj
    simp [hite2, hj])
  have hlaw : lawTail x = ∑' j, (ite1 j + ite2 j) := by
    unfold lawTail
    exact tsum_congr hpt
  rw [hlaw, hs1.tsum_add hs2]
  have h2v : ∑' j, ite2 j = pk k * (2 - x / 2^k) := by
    simp only [hite2]
    exact tsum_ite_eq k _
  have h1v : ∑' j, ite1 j = (1/2 : ℝ)^(k+1) := by
    have hfull : ∑' j, pk j = ∑' j, (ite1 j + (if j < k+1 then pk j else 0)) := by
      congr 1; funext j
      simp only [hite1]
      rcases lt_trichotomy j k with h | h | h
      · simp [show j < k + 1 by omega, show ¬ k < j by omega]
      · subst h; simp
      · simp [show ¬ j < k + 1 by omega, show k < j by omega]
    have hs3 : Summable (fun j => if j < k+1 then pk j else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (k+1)) (fun j hj => by
        simp only [Finset.mem_range, not_lt] at hj
        simp [show ¬ j < k+1 by omega])
    have h3 : ∑' j, (if j < k+1 then pk j else 0) = ∑ j ∈ Finset.range (k+1), pk j := by
      rw [tsum_eq_sum (s := Finset.range (k+1)) (fun j hj => by
        simp only [Finset.mem_range, not_lt] at hj
        simp [show ¬ j < k+1 by omega])]
      exact Finset.sum_congr rfl (fun j hj => by
        simp only [Finset.mem_range] at hj
        simp [hj])
    rw [hs1.tsum_add hs3, h3, sum_pk_range, tsum_pk] at hfull
    linarith
  rw [h1v, h2v]
  unfold pk
  ring

/-- the cell formula gives `P(X > 1) = 1` -/
lemma lawTail_one : lawTail 1 = 1 := by
  rw [lawTail_cell (k := 0) (x := 1) (by norm_num) (by norm_num)]
  norm_num

/-- on the open cell the survival function has derivative minus the density -/
lemma lawTail_hasDerivAt {k : ℕ} {x : ℝ} (h1 : (2:ℝ)^k < x) (h2 : x < (2:ℝ)^(k+1)) :
    HasDerivAt lawTail (-stairDensity x) x := by
  rw [stairDensity_cell k (le_of_lt h1) h2]
  have hev : lawTail =ᶠ[nhds x] fun y => (1/2:ℝ)^(k+1) * (3 - y / 2^k) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    exact lawTail_cell hy.1.le hy.2
  have hd : HasDerivAt (fun y : ℝ => (1/2:ℝ)^(k+1) * (3 - y / 2^k))
      ((1/2:ℝ)^(k+1) * (-(1 / 2^k))) x := by
    have := (((hasDerivAt_id x).div_const ((2:ℝ)^k)).const_sub (3:ℝ)).const_mul ((1/2:ℝ)^(k+1))
    convert this using 1
    simp
  have h := hd.congr_of_eventuallyEq hev
  convert h using 1
  have e : (1/4:ℝ)^k = (1/2)^k * (1/2)^k := by rw [← mul_pow]; norm_num
  rw [e, pow_succ, one_div_pow]
  ring

/-- the staircase density is non-increasing on `[1, ∞)` -/
theorem stairDensity_noninc {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    stairDensity y ≤ stairDensity x := by
  unfold stairDensity
  have hf := Nat.floor_mono hxy
  have hl := Nat.log_mono_right (b := 2) hf
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1) hl
  nlinarith


/-! ### (1) The tail identity `P(X > x) = ∫_{(x,∞)} density`

`lawMeas` is the law of `X = 2^K (1+U)` as a measure on `ℝ`: the image of
`P_K ⊗ Leb|_(0,1)` under `(k,u) ↦ 2^k (1+u)`. `dens` is its density (zero below 1). -/

/-- the density of `X` (value `0` below `1`) -/
noncomputable def dens (y : ℝ) : ENNReal :=
  (Ici (1:ℝ)).indicator (fun y => ENNReal.ofReal (stairDensity y)) y

/-- the law of `K`: mass `pk k` at `k` -/
noncomputable def Kmeas : Measure ℕ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (pk k) • Measure.dirac k

/-- the law of `X = 2^K (1+U)` on `ℝ` -/
noncomputable def lawMeas : Measure ℝ :=
  Measure.map (fun p : ℕ × ℝ => (2:ℝ)^p.1 * (1 + p.2))
    (Kmeas.prod (volume.restrict (Ioo (0:ℝ) 1)))

lemma measurable_affine : Measurable (fun p : ℕ × ℝ => (2:ℝ)^p.1 * (1 + p.2)) := by
  fun_prop

lemma vol_uSet_ne_top (k : ℕ) (x : ℝ) :
    (volume : Measure ℝ) {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)} ≠ ⊤ := by
  refine ne_top_of_le_ne_top (?_ : (volume : Measure ℝ) (Ioo (0:ℝ) 1) ≠ ⊤)
    (measure_mono (fun u hu => hu.1))
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

lemma vol_uSet_eq (k : ℕ) (x : ℝ) :
    (volume : Measure ℝ) {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)}
      = ENNReal.ofReal (uTail k x) := by
  unfold uTail
  rw [ENNReal.ofReal_toReal (vol_uSet_ne_top k x)]

lemma uTail_nonneg' (k : ℕ) (x : ℝ) : 0 ≤ uTail k x := ENNReal.toReal_nonneg

lemma uTail_le_one' (k : ℕ) (x : ℝ) : uTail k x ≤ 1 := by
  unfold uTail
  calc _ ≤ ((volume : Measure ℝ) (Ioo (0:ℝ) 1)).toReal :=
        ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          (measure_mono (fun u hu => hu.1))
    _ = 1 := by rw [Real.volume_Ioo]; simp

lemma summable_pk_uTail (x : ℝ) : Summable (fun k : ℕ => pk k * uTail k x) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg' k x))
    (fun k => ?_) summable_pk
  have := uTail_le_one' k x
  have := pk_nonneg k
  nlinarith

/-- `P(X > x) = sum_k P(K=k) P(X>x | K=k)` as an `ENNReal` identity -/
lemma lawMeas_Ioi (x : ℝ) : lawMeas (Ioi x) = ENNReal.ofReal (lawTail x) := by
  unfold lawMeas
  rw [Measure.map_apply measurable_affine measurableSet_Ioi]
  rw [Measure.prod_apply (measurable_affine measurableSet_Ioi)]
  unfold Kmeas
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  unfold lawTail
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg' k x))
    (summable_pk_uTail x)]
  congr 1
  ext k
  have hmeas : MeasurableSet (Prod.mk k ⁻¹' ((fun p : ℕ × ℝ => (2:ℝ)^p.1 * (1 + p.2)) ⁻¹' Ioi x)) :=
    (measurable_affine measurableSet_Ioi).preimage measurable_prodMk_left
  rw [ENNReal.ofReal_mul (pk_nonneg k), smul_eq_mul, Measure.restrict_apply hmeas]
  congr 1
  rw [← vol_uSet_eq k x]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_setOf_eq]
  tauto

/-- the dyadic cells `[2^k, 2^{k+1})` cover `[1, ∞)` -/
lemma exists_cell {y : ℝ} (hy : 1 ≤ y) : ∃ k : ℕ, (2:ℝ)^k ≤ y ∧ y < (2:ℝ)^(k+1) := by
  have hn : 1 ≤ Nat.floor y := Nat.le_floor (by simpa using hy)
  refine ⟨Nat.log 2 (Nat.floor y), ?_, ?_⟩
  · have h1 : 2 ^ Nat.log 2 (Nat.floor y) ≤ Nat.floor y := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2:ℝ)^(Nat.log 2 (Nat.floor y)) ≤ (Nat.floor y : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by linarith))
  · have h1 : Nat.floor y < 2 ^ (Nat.log 2 (Nat.floor y) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : ((Nat.floor y : ℕ) : ℝ) + 1 ≤ (2:ℝ)^(Nat.log 2 (Nat.floor y) + 1) := by
      exact_mod_cast Nat.succ_le_of_lt h1
    exact (Nat.lt_floor_add_one y).trans_le h2

lemma cell_pairwise_disjoint :
    Pairwise fun i j : ℕ => Disjoint (Ico ((2:ℝ)^i) ((2:ℝ)^(i+1))) (Ico ((2:ℝ)^j) ((2:ℝ)^(j+1))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro y hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have : (2:ℝ)^(i+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) h
    linarith [hi.2, hj.1]
  · have : (2:ℝ)^(j+1) ≤ 2^i := pow_le_pow_right₀ (by norm_num) h
    linarith [hj.2, hi.1]

/-- per-cell mass: `Leb((x,∞) ∩ [2^k,2^{k+1})) = 2^k P(X > x | K=k)` -/
lemma cell_vol (k : ℕ) (x : ℝ) :
    (volume : Measure ℝ) (Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1)))
      = ENNReal.ofReal ((2:ℝ)^k * uTail k x) := by
  have hpos : (0:ℝ) < 2^k := by positivity
  rcases lt_or_ge x ((2:ℝ)^k) with h | h
  · rw [uTail_eq_one_of_lt h, mul_one]
    have hs : Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1)) = Ico ((2:ℝ)^k) ((2:ℝ)^(k+1)) := by
      ext y
      constructor
      · rintro ⟨_, hy⟩; exact hy
      · intro hy; exact ⟨lt_of_lt_of_le h hy.1, hy⟩
    rw [hs, Real.volume_Ico]
    congr 1
    rw [pow_succ]; ring
  · rcases lt_or_ge x ((2:ℝ)^(k+1)) with h2 | h2
    · rw [uTail_cell h h2]
      have hs : Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1)) = Ioo x ((2:ℝ)^(k+1)) := by
        ext y
        constructor
        · rintro ⟨hy1, _, hy3⟩; exact ⟨hy1, hy3⟩
        · rintro ⟨hy1, hy3⟩
          exact ⟨hy1, h.trans hy1.le, hy3⟩
      rw [hs, Real.volume_Ioo]
      congr 1
      field_simp
      ring
    · rw [uTail_eq_zero_of_le (by rw [← pow_succ]; exact h2), mul_zero, ENNReal.ofReal_zero]
      have hs : Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1)) = ∅ := by
        ext y
        constructor
        · rintro ⟨hy1, _, hy3⟩
          have hx' : x < y := hy1
          linarith
        · intro hy; exact hy.elim
      rw [hs, measure_empty]

/-- `∫_{(x,∞)} dens` as a sum over the dyadic cells -/
lemma lintegral_dens_Ioi (x : ℝ) :
    ∫⁻ y in Ioi x, dens y
      = ∑' k : ℕ, ENNReal.ofReal ((1/2:ℝ) * (1/4:ℝ)^k)
          * (volume : Measure ℝ) (Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1))) := by
  unfold dens
  rw [setLIntegral_indicator measurableSet_Ici]
  have hU : Ici (1:ℝ) ∩ Ioi x = ⋃ k : ℕ, (Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1))) := by
    ext y
    constructor
    · rintro ⟨hy2, hy1⟩
      obtain ⟨k, hk1, hk2⟩ := exists_cell (hy2 : (1:ℝ) ≤ y)
      exact mem_iUnion.mpr ⟨k, hy1, hk1, hk2⟩
    · intro hy
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      have h1 : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      exact ⟨le_trans h1 hk.2.1, hk.1⟩
  rw [hU, lintegral_iUnion (fun k => measurableSet_Ioi.inter measurableSet_Ico)]
  · congr 1
    ext k
    rw [setLIntegral_congr_fun (measurableSet_Ioi.inter measurableSet_Ico)
      (g := fun _ => ENNReal.ofReal ((1/2:ℝ) * (1/4:ℝ)^k))]
    · rw [setLIntegral_const]
    · intro y hy
      have hy1 : (2:ℝ)^k ≤ y := hy.2.1
      have hy2 : y < (2:ℝ)^(k+1) := hy.2.2
      simp only [mem_Ici]
      rw [stairDensity_cell k hy1 hy2]
  · intro i j hij
    exact (cell_pairwise_disjoint hij).mono inter_subset_right inter_subset_right

/-- the tail identity, in the form of `lawTail` -/
lemma lawTail_eq_lintegral (x : ℝ) :
    ENNReal.ofReal (lawTail x) = ∫⁻ y in Ioi x, dens y := by
  rw [lintegral_dens_Ioi]
  unfold lawTail
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg' k x))
    (summable_pk_uTail x)]
  congr 1
  ext k
  rw [cell_vol, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e : (1/4:ℝ)^k * 2^k = (1/2)^k := by rw [← mul_pow]; norm_num
  unfold pk
  rw [pow_succ]
  calc (1/2:ℝ)^k * (1/2) * uTail k x = (1/2) * ((1/4:ℝ)^k * 2^k) * uTail k x := by rw [e]; ring
    _ = _ := by ring

/-- **Tail identity.** `P(X > x) = ∫_{(x,∞)} f(y) dy` for every real `x`, where `f = dens`
is the staircase density `(1/2) 4^{-k}` on `[2^k, 2^{k+1})`, zero below `1`. -/
theorem tail_identity (x : ℝ) : lawMeas (Ioi x) = ∫⁻ y in Ioi x, dens y := by
  rw [lawMeas_Ioi, lawTail_eq_lintegral]

/-! ### (3) The splice at 384 with tail `(9/8)/x`, and regular variation -/

/-- tail of the spliced law: the staircase tail up to `384`, then `(9/8)/x` -/
noncomputable def spliceTail (x : ℝ) : ℝ := if x ≤ 384 then lawTail x else (9/8) / x

/-- density of the spliced law: the staircase density up to `384`, then `(9/8)/x^2` -/
noncomputable def spliceDens (y : ℝ) : ℝ := if y ≤ 384 then stairDensity y else (9/8) / y^2

lemma lawTail_384 : lawTail 384 = (9/8) / 384 := by
  rw [lawTail_cell (k := 8) (x := 384) (by norm_num) (by norm_num)]; norm_num

lemma stairDensity_384 : stairDensity 384 = (9/8) / 384^2 := by
  rw [stairDensity_cell 8 (x := 384) (by norm_num) (by norm_num)]; norm_num

/-- the two pieces agree at `384` (the tail and the density) -/
lemma spliceTail_of_ge {x : ℝ} (hx : 384 ≤ x) : spliceTail x = (9/8) / x := by
  unfold spliceTail
  by_cases h : x ≤ 384
  · have hx384 : x = 384 := le_antisymm h hx
    subst hx384
    rw [if_pos le_rfl, lawTail_384]
  · rw [if_neg h]

/-- the spliced density is non-increasing on `[1, ∞)` -/
theorem spliceDens_noninc {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    spliceDens y ≤ spliceDens x := by
  unfold spliceDens
  by_cases hy : y ≤ 384
  · have hx' : x ≤ 384 := hxy.trans hy
    rw [if_pos hy, if_pos hx']
    exact stairDensity_noninc hx hxy
  · rw [if_neg hy]
    have hy' : (384:ℝ) < y := lt_of_not_ge hy
    by_cases hx2 : x ≤ 384
    · rw [if_pos hx2]
      have h1 : stairDensity 384 ≤ stairDensity x := stairDensity_noninc hx hx2
      rw [stairDensity_384] at h1
      have h2 : (9/8:ℝ) / y^2 ≤ (9/8) / 384^2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      linarith
    · rw [if_neg hx2]
      have hx' : (384:ℝ) < x := lt_of_not_ge hx2
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

/-- regular variation of index `-1`: `spliceTail (l x) / spliceTail x → 1/l` for each `l > 0` -/
theorem spliceTail_regvar {l : ℝ} (hl : 0 < l) :
    Tendsto (fun x => spliceTail (l * x) / spliceTail x) atTop (𝓝 (1 / l)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (384:ℝ), eventually_ge_atTop (384 / l)] with x hx1 hx2
  have hlx : (384:ℝ) ≤ l * x := by
    have := (div_le_iff₀ hl).mp hx2
    linarith
  have hxpos : x ≠ 0 := by intro h; rw [h] at hx1; norm_num at hx1
  rw [spliceTail_of_ge hlx, spliceTail_of_ge hx1]
  have hlne : l ≠ 0 := ne_of_gt hl
  field_simp

/-- `x * P(X > x) <= 9/8` for `x >= 1` (the staircase tail is dominated by `(9/8)/x`) -/
lemma x_mul_lawTail_le {x : ℝ} (hx : 1 ≤ x) : x * lawTail x ≤ 9/8 := by
  obtain ⟨k, hk1, hk2⟩ := exists_cell hx
  rw [lawTail_cell hk1 hk2]
  have hpos : (0:ℝ) < 2^k := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x / 2^k := ⟨_, rfl⟩
  have hxy : y * 2^k = x := by rw [hy]; exact div_mul_cancel₀ x (ne_of_gt hpos)
  rw [← hy, ← hxy]
  have e : (1/2:ℝ)^(k+1) * 2^k = 1/2 := by
    rw [show (1/2:ℝ)^(k+1) * 2^k = (1/2) * ((1/2:ℝ)*2)^k by rw [pow_succ, mul_pow]; ring]
    norm_num
  have : y * 2^k * ((1/2:ℝ)^(k+1) * (3 - y)) = (y * (3 - y)) * ((1/2:ℝ)^(k+1) * 2^k) := by ring
  rw [this, e]
  nlinarith [sq_nonneg (y - 3/2)]

/-- the staircase tail is below the spliced tail for `x >= 1` -/
lemma lawTail_le_spliceTail {x : ℝ} (hx : 1 ≤ x) : lawTail x ≤ spliceTail x := by
  unfold spliceTail
  split_ifs with h
  · exact le_rfl
  · have hx0 : (0:ℝ) < x := by linarith
    rw [le_div_iff₀ hx0]
    linarith [x_mul_lawTail_le hx, mul_comm x (lawTail x)]

#print axioms tail_identity
#print axioms lawTail_eq_lintegral
#print axioms lintegral_dens_Ioi
#print axioms lawMeas_Ioi
#print axioms spliceDens_noninc
#print axioms spliceTail_regvar
#print axioms lawTail_le_spliceTail
#print axioms x_mul_lawTail_le

end DepMidProb
