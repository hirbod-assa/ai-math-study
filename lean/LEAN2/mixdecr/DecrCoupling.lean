/-
DecrCoupling (mixdecr, 11 Dec 2026): the functions H, I, J and the coupling of
Lemma depP:mix:decr-prop-coupling (APPROACH/proofs/dep.tex, subsubsection "Non-increasing densities"),
for Theorem dep:mix:decr (APPROACH/claims/dep.tex).

(a) What is proved: if G has a non-increasing density (`DecrDensity`), n >= 2, c in (0, 1/n) and
  J(c) = 0, then W_n >= H(c) (`W_ge_H`), on every atomless probability space, assuming (E1).

(b) Definitions against the document.
  * `H G n c = (n-1) Q((n-1)c) + Q(1-c)`, `I G n c = ∫_{(n-1)c}^{1-c} Q`,
    `J G n c = I(c) - (1/n - c) H(c)`: the document's H, I, J (paragraph "The functions H, D, R, J").
  * `HypE1`: the document's external result (E1) ("complete mixability of laws with a
    non-increasing density", taken on trust in the document), used only at m = n: for every n >= 2,
    a < b, and every law P with a density p >= 0 that is non-increasing on [a,b] and zero outside
    [a,b], if mean(P) >= a + (b-a)/n then there is a joint law π on R^n with all marginals P and
    Σ z_i = n mean(P) π-a.s. ("random variables Y_1..Y_n ~ P with Y_1+...+Y_n = n mean(P) a.s.").
    It is an explicit hypothesis of every theorem that uses it (verdict CONDITIONAL).
  * The coupling (document, Step 2): the joint law
      `piG = Σ_j (Leb|(0,c)).map (vecB j) + (1 - n c) • π`,
    where `vecB j v` puts Q(1-v) in coordinate j and Q((n-1)v) in the other n-1 coordinates, and π is
    the (E1) coupling of the middle block P_mid = law of Q(V'), V' uniform on (m, 1-c), m = (n-1)c.
    This is the document's construction with the random index τ and the event A = {B < nc} written as
    a mixture of measures.
  Lemmas: `H_convex` (Lemma HD (a), convexity), `integral_H` (Lemma HD (a), ∫_c^{1/n} H = I(c)),
  `H_ge` (Lemma HD (d)), `Pmid_eq` (Step 1: P_mid has density f/(1-nc) on [a,b]), `marg` (marginals),
  `floor_piG` (the sum is >= H(c) a.s.).

(c) Differences: (E1) is used only at m = n and in its joint-law form; the middle block has no atom
  here (the claim's G has a density, so p_0 = 0 and w = 0 in Step 1), so Lemma atomCM (and (E2)) is
  not needed in this file.
-/
import DecrBase

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace MixDecr
open MixWeak MixEng

variable {G : Measure ℝ} {f : ℝ → ℝ} {n : ℕ}

noncomputable def H (G : Measure ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  ((n : ℝ) - 1) * Q G (((n : ℝ) - 1) * c) + Q G (1 - c)

noncomputable def I (G : Measure ℝ) (n : ℕ) (c : ℝ) : ℝ := ∫ v in ((n : ℝ) - 1) * c..1 - c, Q G v

noncomputable def J (G : Measure ℝ) (n : ℕ) (c : ℝ) : ℝ := I G n c - (1 / n - c) * H G n c

/-- The external result (E1) of the document, at `m = n`, in joint-law form. -/
def HypE1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a b : ℝ) (p : ℝ → ℝ), a < b → (∀ x, 0 ≤ p x) → Measurable p →
    AntitoneOn p (Icc a b) → (∀ x, x ∉ Icc a b → p x = 0) →
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (p x)) →
    a + (b - a) / n ≤ ∫ x, x ∂(volume.withDensity fun x => ENNReal.ofReal (p x)) →
    ∃ π : Measure (Fin n → ℝ), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun z => z i) = volume.withDensity fun x => ENNReal.ofReal (p x)) ∧
      ∀ᵐ z ∂π, ∑ i, z i = n * ∫ x, x ∂(volume.withDensity fun x => ENNReal.ofReal (p x))

theorem n_facts (hn : 2 ≤ n) : (1 : ℝ) ≤ (n : ℝ) - 1 ∧ (0 : ℝ) < n ∧ (1 : ℝ) / n ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by linarith, by linarith, ?_⟩
  exact one_div_le_one_div_of_le (by norm_num) h2

theorem mem_m (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioc 0 (1 / (n : ℝ))) :
    ((n : ℝ) - 1) * c ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h0, _⟩ := n_facts hn
  refine ⟨by nlinarith [hc.1], ?_⟩
  have : ((n : ℝ) - 1) * c ≤ ((n : ℝ) - 1) * (1 / n) := mul_le_mul_of_nonneg_left hc.2 (by linarith)
  have e : ((n : ℝ) - 1) * (1 / n) = 1 - 1 / n := by field_simp
  have : (0 : ℝ) < 1 / n := by positivity
  linarith

theorem mem_top (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioc 0 (1 / (n : ℝ))) : 1 - c ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨_, _, h2⟩ := n_facts hn
  exact ⟨by linarith [hc.2], by linarith [hc.1]⟩

theorem convex_comp_affine {g : ℝ → ℝ} {s S : Set ℝ} (hg : ConvexOn ℝ s g) (p q : ℝ)
    (hS : Convex ℝ S) (hmap : ∀ c ∈ S, p * c + q ∈ s) : ConvexOn ℝ S (fun c => g (p * c + q)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  have h := hg.2 (hmap x hx) (hmap y hy) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : p * (a * x + b * y) + q = a * (p * x + q) + b * (p * y + q) := by
    linear_combination (-q) * hab
  rw [e]; exact h

/-- Lemma HD (a): `H` is convex on `(0, 1/n]` -/
theorem H_convex (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) :
    ConvexOn ℝ (Ioc 0 (1 / (n : ℝ))) (H G n) := by
  obtain ⟨h1, _, _⟩ := n_facts hn
  have hQ := Q_convex hG hf
  have c1 := convex_comp_affine hQ ((n : ℝ) - 1) 0 (convex_Ioc _ _) (fun c hc => by
    have := mem_m hn hc; rw [add_zero]; exact ⟨this.1.le, this.2⟩)
  have c2 := convex_comp_affine hQ (-1) 1 (convex_Ioc _ _) (fun c hc => by
    have := mem_top hn hc
    rw [show (-1 : ℝ) * c + 1 = 1 - c by ring]; exact ⟨this.1.le, this.2⟩)
  have := (c1.smul (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)).add c2
  convert this using 1
  funext c
  simp only [H, smul_eq_mul, add_zero, Pi.add_apply]
  congr 2; ring

theorem H_contOn (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) :
    ContinuousOn (H G n) (Ioc 0 (1 / (n : ℝ))) := by
  have hQ := Q_contOn hG hf
  have a1 : ContinuousOn (fun c => Q G (((n : ℝ) - 1) * c)) (Ioc 0 (1 / (n : ℝ))) :=
    hQ.comp (by fun_prop) (fun c hc => mem_m hn hc)
  have a2 : ContinuousOn (fun c => Q G (1 - c)) (Ioc 0 (1 / (n : ℝ))) :=
    hQ.comp (by fun_prop) (fun c hc => mem_top hn hc)
  exact (continuousOn_const.mul a1).add a2

theorem H_ii (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1 / n) : IntervalIntegrable (H G n) volume c (1 / n) := by
  refine ((H_contOn hG hf hn).mono ?_).intervalIntegrable
  rw [uIcc_of_le hc']
  exact fun x hx => ⟨hc.trans_le hx.1, hx.2⟩

/-- Lemma HD (a): `∫_c^{1/n} H = I(c)` -/
theorem integral_H (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1 / n) : ∫ w in c..(1 / (n : ℝ)), H G n w = I G n c := by
  obtain ⟨h1, h0, _⟩ := n_facts hn
  have hS : Icc c (1 / (n : ℝ)) ⊆ Ioc 0 (1 / (n : ℝ)) := fun x hx => ⟨hc.trans_le hx.1, hx.2⟩
  have i1 : IntervalIntegrable (fun w => ((n : ℝ) - 1) * Q G (((n : ℝ) - 1) * w)) volume c (1 / n) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hc']
    exact continuousOn_const.mul ((Q_contOn hG hf).comp (by fun_prop)
      (fun w hw => mem_m hn (hS hw)))
  have i2 : IntervalIntegrable (fun w => Q G (1 - w)) volume c (1 / n) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hc']
    exact (Q_contOn hG hf).comp (by fun_prop) (fun w hw => mem_top hn (hS hw))
  unfold H I
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left,
    intervalIntegral.integral_comp_sub_left (fun v => Q G v) 1]
  have e : ((n : ℝ) - 1) * (1 / n) = 1 - 1 / n := by field_simp
  rw [e, intervalIntegral.integral_add_adjacent_intervals (Q_ii hG _ _) (Q_ii hG _ _)]

/-- Lemma HD (d): if `J(c) = 0` then `H(w) ≥ H(c)` for `w ∈ (0,c]` -/
theorem H_ge (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) {c w : ℝ}
    (hc : c ∈ Ioo 0 (1 / (n : ℝ))) (hJ : J G n c = 0) (hw : w ∈ Ioc 0 c) : H G n c ≤ H G n w := by
  by_contra hlt
  push Not at hlt
  have hwc : w < c := lt_of_le_of_ne hw.2 (by rintro rfl; exact lt_irrefl _ hlt)
  set d := (1 : ℝ) / n
  set k := (H G n c - H G n w) / (c - w)
  have hk : 0 < k := div_pos (by linarith) (by linarith)
  have hconv := H_convex hG hf hn
  have hlin : ∀ y ∈ Icc c d, H G n c + k * (y - c) ≤ H G n y := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst h; simp
    · have := hconv.slope_mono_adjacent (x := w) (y := c) (z := y) ⟨hw.1, hw.2.trans hc.2.le⟩
        ⟨hc.1.trans h, hy.2⟩ hwc h
      rw [le_div_iff₀ (sub_pos.2 h)] at this
      linarith
  have hii : IntervalIntegrable (fun y => H G n c + k * (y - c)) volume c d :=
    (by fun_prop : Continuous fun y => H G n c + k * (y - c)).intervalIntegrable _ _
  have hint := intervalIntegral.integral_mono_on hc.2.le hii (H_ii hG hf hn hc.1 hc.2.le) hlin
  rw [integral_H hG hf hn hc.1 hc.2.le] at hint
  have e : ∫ y in c..d, (H G n c + k * (y - c)) = (d - c) * H G n c + k * ((d - c) ^ 2 / 2) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun y => k * (y - c)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun y => y) c,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at hint
  have hJ' : I G n c = (d - c) * H G n c := by unfold J at hJ; linarith
  have hdc : 0 < d - c := sub_pos.2 hc.2
  have : 0 < k * ((d - c) ^ 2 / 2) := by positivity
  linarith

/-! ### The middle block -/

section Mid
variable (G n) in
/-- the middle block `P_mid`: the law of `Q(V')`, `V'` uniform on `(m, 1-c)` -/
noncomputable def Pmid (c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (1 - n * c)) • (volume.restrict (Ioo (((n : ℝ) - 1) * c) (1 - c))).map (Q G)

theorem m_lt_top (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo 0 (1 / (n : ℝ))) :
    ((n : ℝ) - 1) * c < 1 - c ∧ 0 < 1 - n * c := by
  obtain ⟨_, h0, _⟩ := n_facts hn
  have : (n : ℝ) * c < 1 := by
    have := mul_lt_mul_of_pos_left hc.2 h0
    rwa [mul_one_div_cancel h0.ne'] at this
  constructor <;> nlinarith

/-- `Q(m) < Q(1-c)` and `Q(m) > 0`, with `G(Q(m)) = m`, `G(Q(1-c)) = 1-c` -/
theorem ab_facts (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo 0 (1 / (n : ℝ))) :
    0 < Q G (((n : ℝ) - 1) * c) ∧ Q G (((n : ℝ) - 1) * c) < Q G (1 - c) ∧
    cdf G (Q G (((n : ℝ) - 1) * c)) = ((n : ℝ) - 1) * c ∧ cdf G (Q G (1 - c)) = 1 - c := by
  have hm := mem_m hn ⟨hc.1, hc.2.le⟩
  have ht := mem_top hn ⟨hc.1, hc.2.le⟩
  have hlt := (m_lt_top hn hc).1
  have e1 := cdf_Q hG hf hm
  have e2 := cdf_Q hG hf ht
  refine ⟨Q_pos hG hf hm, ?_, e1, e2⟩
  rcases lt_or_eq_of_le (Q_mono hm ht hlt.le) with h | h
  · exact h
  · exfalso; rw [h] at e1; linarith

/-- Step 1: `(Leb|(m,1-c)).map Q = G|(Q(m), Q(1-c)]` -/
theorem mid_map (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo 0 (1 / (n : ℝ))) :
    (volume.restrict (Ioo (((n : ℝ) - 1) * c) (1 - c))).map (Q G) =
      G.restrict (Ioc (Q G (((n : ℝ) - 1) * c)) (Q G (1 - c))) := by
  obtain ⟨_, _, e1, e2⟩ := ab_facts hG hf hn hc
  have hm := mem_m hn ⟨hc.1, hc.2.le⟩
  have ht := mem_top hn ⟨hc.1, hc.2.le⟩
  have hR : G.restrict (Ioc (Q G (((n : ℝ) - 1) * c)) (Q G (1 - c))) =
      ((volume.restrict (Ioo (0 : ℝ) 1)).map (Q G)).restrict
        (Ioc (Q G (((n : ℝ) - 1) * c)) (Q G (1 - c))) := by rw [Q_map hG]
  rw [hR, Measure.restrict_map Q_meas measurableSet_Ioc,
    Measure.restrict_restrict (Q_meas measurableSet_Ioc)]
  have hset : Q G ⁻¹' Ioc (Q G (((n : ℝ) - 1) * c)) (Q G (1 - c)) ∩ Ioo 0 1 =
      Ioc (((n : ℝ) - 1) * c) (1 - c) := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, hv⟩
      have hv' : v ∈ Ioo (0 : ℝ) 1 := hv
      rw [Q_le_iff hv', e2] at h2
      have : ¬ v ≤ ((n : ℝ) - 1) * c := by
        rw [← e1, ← Q_le_iff hv']; exact not_le.2 h1
      exact ⟨not_le.1 this, h2⟩
    · rintro ⟨h1, h2⟩
      have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.trans h1, lt_of_le_of_lt h2 ht.2⟩
      refine ⟨⟨?_, ?_⟩, hv'⟩
      · by_contra h; rw [not_lt, Q_le_iff hv', e1] at h; linarith
      · rw [Q_le_iff hv', e2]; exact h2
  rw [hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

variable (n) in
/-- the density of `P_mid` -/
noncomputable def pmid (f : ℝ → ℝ) (a b c : ℝ) (x : ℝ) : ℝ :=
  (Icc a b).indicator (fun x => f x / (1 - n * c)) x

theorem Pmid_eq (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo 0 (1 / (n : ℝ))) :
    Pmid G n c = volume.withDensity (fun x => ENNReal.ofReal
      (pmid n f (Q G (((n : ℝ) - 1) * c)) (Q G (1 - c)) c x)) := by
  set a := Q G (((n : ℝ) - 1) * c)
  set b := Q G (1 - c)
  have hpos := (m_lt_top hn hc).2
  unfold Pmid
  have hGr : G.restrict (Ioc a b) =
      (volume.restrict (Ioc a b)).withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [← restrict_withDensity measurableSet_Ioc, ← hf.eq]
  rw [mid_map hG hf hn hc, hGr,
    ← withDensity_indicator measurableSet_Ioc, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [(Set.countable_singleton a).ae_notMem volume] with x hx
  have hxa : x ≠ a := hx
  simp only [Pi.smul_apply, smul_eq_mul, pmid]
  by_cases h : x ∈ Ioc a b
  · have h' : x ∈ Icc a b := Ioc_subset_Icc_self h
    rw [indicator_of_mem h, indicator_of_mem h', ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  · have h' : x ∉ Icc a b := fun h'' => h ⟨lt_of_le_of_ne h''.1 (Ne.symm hxa), h''.2⟩
    rw [indicator_of_notMem h, indicator_of_notMem h']
    simp

theorem Pmid_prob (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo 0 (1 / (n : ℝ))) :
    IsProbabilityMeasure (Pmid G n c) := by
  obtain ⟨hlt, hpos⟩ := m_lt_top hn hc
  constructor
  unfold Pmid
  rw [Measure.smul_apply, Measure.map_apply Q_meas MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / (1 - (n : ℝ) * c) * (1 - c - ((n : ℝ) - 1) * c) = 1 by field_simp; ring]
  simp

theorem Pmid_mean (hG : LossLaw G) (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo 0 (1 / (n : ℝ))) :
    ∫ x, x ∂(Pmid G n c) = 1 / (1 - n * c) * I G n c := by
  obtain ⟨hlt, hpos⟩ := m_lt_top hn hc
  unfold Pmid I
  rw [integral_smul_measure, integral_map (f := fun x : ℝ => x) Q_meas.aemeasurable measurable_id.aestronglyMeasurable,
    intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

end Mid

/-! ### The coupling -/

variable (G n) in
/-- tail block, slot `j`: `Q(1-v)` in coordinate `j`, `Q((n-1)v)` elsewhere -/
noncomputable def vecB (j : Fin n) (v : ℝ) : Fin n → ℝ :=
  fun i => if i = j then Q G (1 - v) else Q G (((n : ℝ) - 1) * v)

theorem measurable_vecB (j : Fin n) : Measurable (vecB G n j) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold vecB
  split_ifs
  · exact Q_meas.comp (by fun_prop)
  · exact Q_meas.comp (by fun_prop)

variable (G n) in
noncomputable def piG (c : ℝ) (π : Measure (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  ∑ j : Fin n, (volume.restrict (Ioo 0 c)).map (vecB G n j) + ENNReal.ofReal (1 - n * c) • π

theorem map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] {g : α → β}
    (hg : Measurable g) (s : Finset ι) (μ : ι → Measure α) :
    (∑ j ∈ s, μ j).map g = ∑ j ∈ s, (μ j).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hg, ih]

theorem map_affine' {a : ℝ} (ha : a ≠ 0) (d : ℝ) :
    Measure.map (fun v : ℝ => a * v + d) volume = ENNReal.ofReal |a⁻¹| • volume := by
  have h1 : Measure.map (fun v : ℝ => a * v) volume = ENNReal.ofReal |a⁻¹| • volume :=
    Real.map_volume_mul_left ha
  have : (fun v : ℝ => a * v + d) = (fun x => x + d) ∘ (fun v => a * v) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), h1,
    Measure.map_smul _ (by fun_prop : Measurable fun x : ℝ => x + d).aemeasurable,
    map_add_right_eq_self]

/-- the image of `Leb|(0,c)` under an affine map -/
theorem map_restrict_affine {a : ℝ} (ha : a ≠ 0) (d : ℝ) {s T : Set ℝ} (hT : MeasurableSet T)
    (hpre : (fun v : ℝ => a * v + d) ⁻¹' T = s) :
    (volume.restrict s).map (fun v : ℝ => a * v + d) = ENNReal.ofReal |a⁻¹| • volume.restrict T := by
  rw [← hpre, ← Measure.restrict_map (by fun_prop) hT, map_affine' ha, Measure.restrict_smul]

theorem marg (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo 0 (1 / (n : ℝ))) {π : Measure (Fin n → ℝ)}
    (hπ : ∀ i, π.map (fun z => z i) = Pmid G n c) (i : Fin n) :
    (piG G n c π).map (fun z => z i) = G := by
  obtain ⟨h1, h0, _⟩ := n_facts hn
  obtain ⟨hlt, hpos⟩ := m_lt_top hn hc
  have hm := mem_m hn ⟨hc.1, hc.2.le⟩
  have hev : Measurable fun z : Fin n → ℝ => z i := measurable_pi_apply i
  set m := ((n : ℝ) - 1) * c
  set A' := (volume.restrict (Ioo (0 : ℝ) c)).map (fun v => Q G (1 - v))
  set B' := (volume.restrict (Ioo (0 : ℝ) c)).map (fun v => Q G (((n : ℝ) - 1) * v))
  have hF : ∀ j : Fin n, ((volume.restrict (Ioo (0 : ℝ) c)).map (vecB G n j)).map (fun z => z i) =
      if j = i then A' else B' := by
    intro j
    rw [Measure.map_map hev (measurable_vecB j)]
    by_cases hj : j = i
    · subst hj; rw [if_pos rfl]; congr 1; funext v; simp [vecB]
    · rw [if_neg hj]; congr 1; funext v; simp [vecB, Ne.symm hj]
  have hA : A' = (volume.restrict (Ioo (1 - c) 1)).map (Q G) := by
    have := map_restrict_affine (a := -1) (by norm_num) 1 (s := Ioo 0 c) (T := Ioo (1 - c) 1)
      measurableSet_Ioo (by
        ext v
        simp only [mem_preimage, mem_Ioo]
        constructor
        · rintro ⟨h1', h2'⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1', h2'⟩
          exact ⟨by linarith, by linarith⟩)
    norm_num at this
    rw [← this, Measure.map_map Q_meas (by fun_prop)]
    simp only [A']
    congr 1; funext v; simp only [Function.comp]; congr 1; ring
  have hB : B' = ENNReal.ofReal (1 / ((n : ℝ) - 1)) • (volume.restrict (Ioo 0 m)).map (Q G) := by
    have := map_restrict_affine (a := (n : ℝ) - 1) (by linarith) 0 (s := Ioo 0 c) (T := Ioo 0 m)
      measurableSet_Ioo (by
        ext v; simp only [mem_preimage, mem_Ioo, add_zero, m]
        constructor
        · rintro ⟨h1', h2'⟩
          exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨h1', h2'⟩
          exact ⟨by nlinarith, by nlinarith⟩)
    rw [abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < (n : ℝ) - 1)), ← one_div] at this
    rw [← Measure.map_smul _ Q_meas.aemeasurable, ← this, Measure.map_map Q_meas (by fun_prop)]
    simp only [B']
    congr 1; funext v; simp
  rw [piG, Measure.map_add _ _ hev, map_finset_sum hev, Measure.map_smul _ hev.aemeasurable, hπ i]
  simp_rw [hF]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl,
    Finset.sum_congr rfl (g := fun _ => B') (fun j hj => if_neg (Finset.ne_of_mem_erase hj)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, hB, smul_smul, Pmid, smul_smul]
  have e1 : ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) - 1)) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_sub (by omega)]
    rw [show ((n : ℝ) - (1 : ℕ)) * (1 / ((n : ℝ) - 1)) = 1 by push_cast; field_simp]
    simp
  have e2 : ENNReal.ofReal (1 - n * c) * ENNReal.ofReal (1 / (1 - n * c)) = 1 := by
    rw [← ENNReal.ofReal_mul hpos.le, mul_one_div_cancel hpos.ne']; simp
  rw [e1, e2, one_smul, one_smul, hA, ← Measure.map_add _ _ Q_meas, ← Measure.map_add _ _ Q_meas]
  conv_rhs => rw [← Q_map hG]
  congr 1
  have hc0 : 0 ≤ m := hm.1.le
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := 1 - c)),
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := m)),
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := m)),
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)),
    add_assoc, add_comm, ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc hc0 hlt.le,
    ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc (by linarith [hc.1, hc.2]) (by linarith [hc.1])]

/-- the sum of the tail block is `H(v)` -/
theorem sum_vecB (hn : 2 ≤ n) (j : Fin n) (v : ℝ) : ∑ i, vecB G n j v i = H G n v := by
  unfold vecB H
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl,
    Finset.sum_congr rfl (g := fun _ => Q G (((n : ℝ) - 1) * v))
      (fun i hi => if_neg (Finset.ne_of_mem_erase hi)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast; ring

theorem floor_piG (hG : LossLaw G) (hf : DecrDensity G f) (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo 0 (1 / (n : ℝ))) (hJ : J G n c = 0) {π : Measure (Fin n → ℝ)}
    (hπ : ∀ᵐ z ∂π, ∑ i, z i = H G n c) :
    ∀ᵐ z ∂(piG G n c π), H G n c ≤ ∑ i, z i := by
  rw [ae_iff]
  have hS : MeasurableSet {z : Fin n → ℝ | ¬ H G n c ≤ ∑ i, z i} :=
    (measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).compl
  rw [piG, Measure.add_apply, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  have h2 : π {z : Fin n → ℝ | ¬ H G n c ≤ ∑ i, z i} = 0 := by
    rw [← ae_iff]; filter_upwards [hπ] with z hz; rw [hz]
  have h1 : ∀ j : Fin n, (volume.restrict (Ioo 0 c)).map (vecB G n j)
      {z : Fin n → ℝ | ¬ H G n c ≤ ∑ i, z i} = 0 := by
    intro j
    rw [Measure.map_apply (measurable_vecB j) hS, Measure.restrict_apply (measurable_vecB j hS)]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Ioo, mem_empty_iff_false, iff_false,
      not_and]
    intro hv hv0 hvc
    rw [sum_vecB hn] at hv
    exact hv (H_ge hG hf hn hc hJ ⟨hv0, hvc.le⟩)
  rw [Finset.sum_eq_zero (fun j _ => h1 j), h2]; simp

/-- **Lemma depP:mix:decr-prop-coupling** (assuming (E1)): if `J(c) = 0` then `W_n ≥ H(c)`. -/
theorem W_ge_H {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hG : LossLaw G) (hf : DecrDensity G f) (hE1 : HypE1)
    (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo 0 (1 / (n : ℝ))) (hJ : J G n c = 0) :
    H G n c ≤ W P G n := by
  obtain ⟨h1, h0, _⟩ := n_facts hn
  obtain ⟨hapos, hab, _, _⟩ := ab_facts hG hf hn hc
  obtain ⟨hlt, hpos⟩ := m_lt_top hn hc
  set a := Q G (((n : ℝ) - 1) * c)
  set b := Q G (1 - c)
  have hPeq := Pmid_eq hG hf hn hc
  have hprob := Pmid_prob (G := G) hn hc
  have hmean := Pmid_mean hG hn hc
  have hJ' : I G n c = (1 / n - c) * H G n c := by unfold J at hJ; linarith
  have hmean' : ∫ x, x ∂(Pmid G n c) = H G n c / n := by
    rw [hmean, hJ']; field_simp
  have hH : H G n c = ((n : ℝ) - 1) * a + b := rfl
  have hmeanW := hmean'
  rw [hPeq] at hprob hmeanW
  obtain ⟨π, hπp, hπm, hπs⟩ := hE1 n hn a b (pmid n f a b c) hab
    (fun x => by unfold pmid; exact indicator_nonneg (fun y _ => div_nonneg (hf.nonneg y) hpos.le) x)
    ((hf.meas.div_const _).indicator measurableSet_Icc)
    (fun x hx y hy hxy => by
      unfold pmid
      rw [indicator_of_mem hx, indicator_of_mem hy]
      exact div_le_div_of_nonneg_right (hf.anti (mem_Ioi.2 (hapos.trans_le hx.1))
        (mem_Ioi.2 (hapos.trans_le hy.1)) hxy) hpos.le)
    (fun x hx => by unfold pmid; exact indicator_of_notMem hx _) hprob
    (by rw [hmeanW, hH]; field_simp; ring_nf; exact le_rfl)
  have hπm' : ∀ i, π.map (fun z => z i) = Pmid G n c := fun i => (hπm i).trans hPeq.symm
  have hπs' : ∀ᵐ z ∂π, ∑ i, z i = H G n c := by
    filter_upwards [hπs] with z hz; rw [hz, hmeanW]; field_simp
  have hmarg := marg hG hf hn hc hπm'
  have : IsProbabilityMeasure (piG G n c π) := by
    constructor
    have h0' : (0 : ℕ) < n := by omega
    have := congrArg (fun μ : Measure ℝ => μ univ) (hmarg ⟨0, h0'⟩)
    rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, preimage_univ] at this
    rw [this]; have := hG.prob; exact measure_univ
  obtain ⟨Z, hZ, hmap⟩ := AtomlessUniform.realise_atomless ha (piG G n c π)
  set X : Fin n → Ω → ℝ := fun i ω => Z ω i
  have hX : IsCoupling P G n X := fun i => ⟨(measurable_pi_apply i).comp hZ, by
    show Measure.map ((fun z : Fin n → ℝ => z i) ∘ Z) P = G
    rw [← Measure.map_map (measurable_pi_apply i) hZ, hmap, hmarg i]⟩
  have hs : ∀ᵐ ω ∂P, H G n c ≤ ∑ i, X i ω := by
    have := floor_piG hG hf hn hc hJ hπs'
    rw [← hmap] at this
    exact ae_of_ae_map hZ.aemeasurable this
  exact le_W hG n ⟨X, hX, hs⟩

end MixDecr

#print axioms MixDecr.integral_H
#print axioms MixDecr.H_ge
#print axioms MixDecr.marg
#print axioms MixDecr.W_ge_H
