/-
eq:ups:two. With two distortion agents at constant wealth, utility
vectors are averages of complementary jackpot vectors; maximising a
weighted utility requires the survival profile to stay at maximisers.
This file proves the complementary-tail identity, the hull inclusion
for finite-range survival profiles, and equality in the weighted layer
bound. The layer probability ν represents uniform time at wealth one.
The converse realisation of the full hull, part (b), and the complete
Pareto and jackpot characterisations in part (c) are outside this check.

Added (haiku worker, two2): the reverse inclusion of part (a) for
finitely many points. Given finitely many points s_k in [0,1] and weights
p_k, a uniform U (ER for constant wealth) yields two allocations whose
distortion utilities are x * sum p_k w1(s_k) and x * sum p_k w2(1-s_k).
-/
import Mathlib
open MeasureTheory Set Filter
namespace EqUpsTwo

theorem complementary_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    (Y : Ω → ℝ) (hY : Measurable Y) [NullSingletonClass ν] [SigmaFinite ν] :
    ∀ᵐ t ∂ν, P.real {x | Y x < t} = 1 - P.real {x | t < Y x} := by
  filter_upwards [meas_le_ae_eq_meas_lt P ν Y] with t ht
  have he : {x | Y x < t} = {x | t ≤ Y x}ᶜ := by
    ext x
    simp [not_le]
  have hM : MeasurableSet {x | t ≤ Y x} := measurableSet_le measurable_const hY
  have hh := measureReal_add_measureReal_compl (μ := P) hM
  rw [← he] at hh
  have h₁ : P.real univ = 1 := by simp
  rw [h₁] at hh
  have h₂ : P.real {x | t ≤ Y x} = P.real {x | t < Y x} := congrArg ENNReal.toReal ht
  linarith

theorem finite_layer_hull {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν]
    (w₁ w₂ : ℝ → ℝ) (s : T → ℝ) (R : Finset ℝ)
    (hs : ∀ᵐ t ∂ν, s t ∈ R) (hR : ∀ r ∈ R, r ∈ Icc 0 1)
    (hint : Integrable (fun t => (w₁ (s t), w₂ (1-s t))) ν) :
    (∫ t, (w₁ (s t), w₂ (1-s t)) ∂ν) ∈
      convexHull ℝ ((fun r => (w₁ r, w₂ (1-r))) '' Icc 0 1) := by
  let f (r : ℝ) := (w₁ r,w₂ (1-r))
  have hfin : (f '' (↑R : Set ℝ)).Finite := R.finite_toSet.image f
  apply convexHull_mono (image_mono hR)
  refine (convex_convexHull ℝ _).integral_mem (hfin.isClosed_convexHull ℝ) ?_ hint
  exact hs.mono fun t ht => subset_convexHull ℝ _ (mem_image_of_mem f ht)

theorem weighted_maximiser {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν]
    (score : ℝ → ℝ) (s : T → ℝ) (M : ℝ)
    (hM : ∀ r ∈ Icc 0 1, score r ≤ M)
    (hs : ∀ᵐ t ∂ν, s t ∈ Icc 0 1)
    (hi : Integrable (score ∘ s) ν) :
    (∫ t, score (s t) ∂ν) = M ↔ ∀ᵐ t ∂ν, score (s t) = M := by
  constructor
  · intro h
    have hpos : 0 ≤ᵐ[ν] (fun t => M - score (s t)) :=
      hs.mono fun _ ht => sub_nonneg.mpr (hM _ ht)
    have hI := (integrable_const M).sub hi
    have hz : (∫ t, M - score (s t) ∂ν) = 0 := by
      change (∫ t, M - (score ∘ s) t ∂ν) = 0
      rw [integral_sub (integrable_const M) hi]
      simpa using sub_eq_zero.mpr h.symm
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hpos hI).mp hz] with t ht
    exact (sub_eq_zero.mp ht).symm
  · intro h
    simpa using integral_congr_ae h

/-! ## Reverse inclusion of part (a): finitely many layers -/

/-- Distortion functional rho_w(Y) = int_0^infty w(P(Y > t)) dt. -/
noncomputable def rho {Ω : Type*} [MeasurableSpace Ω] (w : ℝ → ℝ) (P : Measure Ω)
    (Y : Ω → ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), w (P.real {ω | t < Y ω})

/-- A weighting function: nondecreasing on [0,1] with values in [0,1], w(0)=0, w(1)=1. -/
def IsWeighting (w : ℝ → ℝ) : Prop :=
  MonotoneOn w (Icc 0 1) ∧ MapsTo w (Icc 0 1) (Icc 0 1) ∧ w 0 = 0 ∧ w 1 = 1

/-- equps(x) for two distortion agents: utility vectors of allocations (Y1, Y2) of the
constant wealth x (Y1, Y2 >= 0, Y1 + Y2 = x). -/
def equpsSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (x : ℝ) (w1 w2 : ℝ → ℝ) :
    Set (ℝ × ℝ) :=
  {v | ∃ Y1 Y2 : Ω → ℝ, Measurable Y1 ∧ Measurable Y2 ∧ (∀ ω, 0 ≤ Y1 ω) ∧
    (∀ ω, 0 ≤ Y2 ω) ∧ (∀ ω, Y1 ω + Y2 ω = x) ∧ v = (rho w1 P Y1, rho w2 P Y2)}

/-- Cumulative weights: cum q k = sum of q i over the indices i with i.val < k. -/
def cum {m : ℕ} (q : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), q i

lemma cum_zero {m : ℕ} (q : Fin m → ℝ) : cum q 0 = 0 := by
  simp [cum]

lemma cum_mono {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) : Monotone (cum q) := by
  intro j k hjk
  unfold cum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  · intro i _ _
    exact hq i

lemma cum_last {m : ℕ} (q : Fin m → ℝ) : cum q m = ∑ i, q i := by
  unfold cum
  rw [Finset.filter_true_of_mem (fun i _ => i.isLt)]

lemma cum_eq_sum {m : ℕ} (q : Fin m → ℝ) (j : ℕ) :
    cum q j = ∑ i, if i.val < j then q i else 0 := by
  unfold cum
  rw [Finset.sum_filter]

lemma cum_succ_sub {m : ℕ} (q : Fin m → ℝ) (k : Fin m) :
    cum q (k.val + 1) - cum q k.val = q k := by
  rw [cum_eq_sum, cum_eq_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, show i.val < k.val + 1 by omega]
    · simp [show ¬ i.val < k.val by omega, show ¬ i.val < k.val + 1 by omega]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- Covering: every r in [0,1) lies in some block [cum k, cum (k+1)). -/
lemma cover {m : ℕ} {q : Fin m → ℝ} (hsum : ∑ i, q i = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ k : Fin m, cum q k.val ≤ r ∧ r < cum q (k.val + 1) := by
  classical
  have hex : ∃ j, r < cum q j := ⟨m, by rw [cum_last, hsum]; exact hr1⟩
  have hspec : r < cum q (Nat.find hex) := Nat.find_spec hex
  have hle : Nat.find hex ≤ m :=
    Nat.find_min' hex (by rw [cum_last, hsum]; exact hr1)
  have hne : Nat.find hex ≠ 0 := by
    intro h
    rw [h, cum_zero] at hspec
    linarith
  obtain ⟨j1, hj1⟩ : ∃ j1, Nat.find hex = j1 + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hj1lt : j1 < m := by omega
  have hmin : ¬ (r < cum q j1) := Nat.find_min hex (by omega)
  refine ⟨⟨j1, hj1lt⟩, ?_, ?_⟩
  · exact not_lt.mp hmin
  · rw [← hj1]
    exact hspec

/-- Survival profile of the layer construction: g(u) = sum of q_j over j with u < a_j. -/
noncomputable def gfun {m : ℕ} (a q : Fin m → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => u < a j), q j

lemma gfun_nonneg {m : ℕ} {a q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (u : ℝ) :
    0 ≤ gfun a q u :=
  Finset.sum_nonneg (fun j _ => hq j)

lemma gfun_le_one {m : ℕ} {a q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    (u : ℝ) : gfun a q u ≤ 1 := by
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => hq j)

lemma gfun_anti {m : ℕ} {a q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) {u v : ℝ} (huv : u ≤ v) :
    gfun a q v ≤ gfun a q u := by
  unfold gfun
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    linarith
  · intro j _ _
    exact hq j

lemma layer_hi {m : ℕ} {a q : Fin m → ℝ} (ha : Antitone a) (hq : ∀ i, 0 ≤ q i)
    (k : Fin m) {u : ℝ} (hu : u < a k) :
    cum q (k.val + 1) ≤ gfun a q u := by
  unfold cum gfun
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hik : i ≤ k := Fin.le_iff_val_le_val.2 (by omega)
    exact lt_of_lt_of_le hu (ha hik)
  · intro j _ _
    exact hq j

lemma layer_lo {m : ℕ} {a q : Fin m → ℝ} (ha : Antitone a) (hq : ∀ i, 0 ≤ q i)
    (k : Fin m) {u : ℝ} (hu : a k ≤ u) :
    gfun a q u ≤ cum q k.val := by
  unfold cum gfun
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hcon
    have hkj : k ≤ j := Fin.le_iff_val_le_val.2 (by omega)
    have := ha hkj
    linarith
  · intro j _ _
    exact hq j

/-- Layer integral: a function that is constant c k on the k-th layer (x L k, x H k),
vanishes beyond x, and has disjoint layers, integrates to sum c k * x * (H k - L k). -/
lemma layer_integral {x : ℝ} (hx : 0 < x) {m : ℕ} (L H c : Fin m → ℝ)
    (hL0 : ∀ k, 0 ≤ L k) (hLH : ∀ k, L k ≤ H k) (hH1 : ∀ k, H k ≤ 1)
    (f : ℝ → ℝ)
    (hcov : ∀ t, 0 < t → t < x → (∀ k, t ≠ x * L k) → (∀ k, t ≠ x * H k) →
      ∃ k, x * L k < t ∧ t < x * H k)
    (hdisj : ∀ k k' t, x * L k < t → t < x * H k → x * L k' < t → t < x * H k' → k = k')
    (hf : ∀ k t, x * L k < t → t < x * H k → f t = c k)
    (h0 : ∀ t, x ≤ t → f t = 0) :
    ∫ t in Ioi (0:ℝ), f t = ∑ k, c k * (x * (H k - L k)) := by
  classical
  set E : Set ℝ := Set.range (fun k => x * L k) ∪ Set.range (fun k => x * H k) with hE
  have hEfin : E.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hEnull0 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ E := by
    rw [ae_iff]
    simpa using hEfin.measure_zero volume
  have hEnull : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), t ∉ E := ae_restrict_of_ae hEnull0
  have hpt : f =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun t => ∑ k, (Ioo (x * L k) (x * H k)).indicator (fun _ => c k) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hEnull] with t ht0 htE
    have ht0' : 0 < t := ht0
    have hnot1 : ∀ k, t ≠ x * L k := fun k h => htE (Or.inl ⟨k, h.symm⟩)
    have hnot2 : ∀ k, t ≠ x * H k := fun k h => htE (Or.inr ⟨k, h.symm⟩)
    by_cases hxt : t < x
    · obtain ⟨k, hk1, hk2⟩ := hcov t ht0' hxt hnot1 hnot2
      rw [hf k t hk1 hk2, Finset.sum_eq_single k]
      · rw [Set.indicator_of_mem (show t ∈ Ioo (x * L k) (x * H k) from ⟨hk1, hk2⟩)]
      · intro j _ hjk
        apply Set.indicator_of_notMem
        intro hmem
        exact hjk (hdisj j k t hmem.1 hmem.2 hk1 hk2)
      · intro h
        exact absurd (Finset.mem_univ k) h
    · have hxt' : x ≤ t := not_lt.mp hxt
      rw [h0 t hxt']
      symm
      apply Finset.sum_eq_zero
      intro k _
      apply Set.indicator_of_notMem
      intro hmem
      have := mul_le_of_le_one_right hx.le (hH1 k)
      linarith [hmem.2]
  have hsub : ∀ k, Ioo (x * L k) (x * H k) ⊆ Ioi (0:ℝ) := fun k t ht =>
    lt_of_le_of_lt (mul_nonneg hx.le (hL0 k)) ht.1
  have hfinm : ∀ k, (volume.restrict (Ioi (0:ℝ))) (Ioo (x * L k) (x * H k)) ≠ ⊤ := by
    intro k
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 (hsub k),
      Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hint : ∀ k, Integrable
      (fun t => (Ioo (x * L k) (x * H k)).indicator (fun _ => c k) t)
      (volume.restrict (Ioi (0:ℝ))) := by
    intro k
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (hfinm k)
  rw [integral_congr_ae hpt, integral_finsetSum Finset.univ (fun k _ => hint k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
  have hm : (volume.restrict (Ioi (0:ℝ))).real (Ioo (x * L k) (x * H k))
      = x * H k - x * L k := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.2 (hsub k), Real.volume_Ioo,
      ENNReal.toReal_ofReal (by nlinarith [hLH k, hx])]
  rw [hm]
  ring

lemma cum_nonneg {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (k : ℕ) : 0 ≤ cum q k :=
  Finset.sum_nonneg (fun i _ => hq i)

lemma cum_le_one {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1) (k : ℕ) :
    cum q k ≤ 1 := by
  unfold cum
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hq j)

lemma mul_lt_mul_iff_pos {x a b : ℝ} (hx : 0 < x) : x * a < x * b ↔ a < b :=
  ⟨fun h => lt_of_mul_lt_mul_left h hx.le, fun h => mul_lt_mul_of_pos_left h hx⟩

/-- Probability of an initial segment of the uniform law on [0,1]. -/
lemma prob_Iio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → ℝ} (hU : Measurable U) (hUlaw : P.map U = volume.restrict (Icc (0:ℝ) 1))
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P.real (U ⁻¹' Iio a) = a := by
  rw [measureReal_def, ← Measure.map_apply hU measurableSet_Iio, hUlaw,
    Measure.restrict_apply measurableSet_Iio]
  have hset : Iio a ∩ Icc (0:ℝ) 1 = Ico 0 a := by
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [hset, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Probability of a final segment of the uniform law on [0,1]. -/
lemma prob_Ici {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → ℝ} (hU : Measurable U) (hUlaw : P.map U = volume.restrict (Icc (0:ℝ) 1))
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P.real (U ⁻¹' Ici a) = 1 - a := by
  rw [measureReal_def, ← Measure.map_apply hU measurableSet_Ici, hUlaw,
    Measure.restrict_apply measurableSet_Ici]
  have hset : Ici a ∩ Icc (0:ℝ) 1 = Icc a 1 := by
    ext u
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, by linarith, h3⟩
  rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

/-- The two layer equivalences for a point t in the layer k. -/
lemma layer_iff {m : ℕ} {a q : Fin m → ℝ} (ha : Antitone a) (hq : ∀ i, 0 ≤ q i)
    {x : ℝ} (hx : 0 < x) (k : Fin m) {t : ℝ} (hL : x * cum q k.val < t)
    (hH : t < x * cum q (k.val + 1)) (u : ℝ) :
    (t < x * gfun a q u ↔ u < a k) ∧ (x * gfun a q u < t ↔ a k ≤ u) := by
  constructor
  · constructor
    · intro h
      by_contra hu
      have h1 := mul_le_mul_of_nonneg_left (layer_lo ha hq k (not_lt.mp hu)) hx.le
      linarith
    · intro hu
      have h1 := mul_le_mul_of_nonneg_left (layer_hi ha hq k hu) hx.le
      linarith
  · constructor
    · intro h
      by_contra hu
      have h1 := mul_le_mul_of_nonneg_left (layer_hi ha hq k (not_le.mp hu)) hx.le
      linarith
    · intro hu
      have h1 := mul_le_mul_of_nonneg_left (layer_lo ha hq k hu) hx.le
      linarith

lemma cum_disj {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) {k k' : Fin m} (hk : k < k') :
    cum q (k.val + 1) ≤ cum q k'.val :=
  cum_mono hq (by have := Fin.lt_iff_val_lt_val.1 hk; omega)

/-- Finite realisation: a uniform U gives two allocations of the constant wealth x whose
distortion utilities are sum_k w1(a_k) x q_k and sum_k w2(1 - a_k) x q_k, for a
nonincreasing profile a with values in [0,1] and weights q summing to one. -/
theorem finite_realization {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : P.map U = volume.restrict (Icc (0:ℝ) 1))
    {m : ℕ} {a q : Fin m → ℝ} (ha : Antitone a) (ha01 : ∀ k, a k ∈ Icc (0:ℝ) 1)
    (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1) {x : ℝ} (hx : 0 < x)
    (w1 w2 : ℝ → ℝ) (hw1 : w1 0 = 0) (hw2 : w2 0 = 0) :
    ∃ Y1 Y2 : Ω → ℝ, Measurable Y1 ∧ Measurable Y2 ∧ (∀ ω, 0 ≤ Y1 ω) ∧
      (∀ ω, 0 ≤ Y2 ω) ∧ (∀ ω, Y1 ω + Y2 ω = x) ∧
      rho w1 P Y1 = ∑ k, w1 (a k) * (x * q k) ∧
      rho w2 P Y2 = ∑ k, w2 (1 - a k) * (x * q k) := by
  have hanti : Antitone (gfun a q) := fun u v huv => gfun_anti hq huv
  have hgm : Measurable (gfun a q) := hanti.measurable
  have hcum0 : ∀ k : ℕ, 0 ≤ cum q k := fun k => cum_nonneg hq k
  have hcum1 : ∀ k : ℕ, cum q k ≤ 1 := fun k => cum_le_one hq hsum k
  -- coverage and disjointness of the layers for Y1
  have hcov1 : ∀ t, 0 < t → t < x → (∀ k : Fin m, t ≠ x * cum q k.val) →
      (∀ k : Fin m, t ≠ x * cum q (k.val + 1)) →
      ∃ k : Fin m, x * cum q k.val < t ∧ t < x * cum q (k.val + 1) := by
    intro t ht0 htx h1 _
    have hd0 : 0 ≤ t / x := div_nonneg ht0.le hx.le
    have hd1 : t / x < 1 := (div_lt_one hx).2 htx
    have hteq : x * (t / x) = t := by field_simp
    obtain ⟨k, hk1, hk2⟩ := cover hsum hd0 hd1
    have hne : cum q k.val ≠ t / x := fun h => h1 k (by rw [h, hteq])
    refine ⟨k, ?_, ?_⟩
    · have := (mul_lt_mul_iff_pos hx).2 (lt_of_le_of_ne hk1 hne)
      rwa [hteq] at this
    · have := (mul_lt_mul_iff_pos hx).2 hk2
      rwa [hteq] at this
  have hdisj1 : ∀ k k' : Fin m, ∀ t : ℝ, x * cum q k.val < t → t < x * cum q (k.val + 1) →
      x * cum q k'.val < t → t < x * cum q (k'.val + 1) → k = k' := by
    intro k k' t h1 h2 h3 h4
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h5 := mul_le_mul_of_nonneg_left (cum_disj hq hlt) hx.le
      linarith
    · have h5 := mul_le_mul_of_nonneg_left (cum_disj hq hlt) hx.le
      linarith
  have hf1 : ∀ k : Fin m, ∀ t : ℝ, x * cum q k.val < t → t < x * cum q (k.val + 1) →
      w1 (P.real {ω | t < x * gfun a q (U ω)}) = w1 (a k) := by
    intro k t h1 h2
    have hset : {ω | t < x * gfun a q (U ω)} = U ⁻¹' Iio (a k) := by
      ext ω
      exact (layer_iff ha hq hx k h1 h2 (U ω)).1
    rw [hset, prob_Iio P hU hUlaw (ha01 k).1 (ha01 k).2]
  have h0_1 : ∀ t : ℝ, x ≤ t → w1 (P.real {ω | t < x * gfun a q (U ω)}) = 0 := by
    intro t ht
    have hempty : {ω | t < x * gfun a q (U ω)} = ∅ := by
      ext ω
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      have := mul_le_of_le_one_right hx.le (gfun_le_one (a := a) hq hsum (U ω))
      linarith
    simp [hempty, hw1]
  -- coverage, disjointness of the layers for Y2 (reversed layers in t)
  have hcov2 : ∀ t, 0 < t → t < x → (∀ k : Fin m, t ≠ x * (1 - cum q (k.val + 1))) →
      (∀ k : Fin m, t ≠ x * (1 - cum q k.val)) →
      ∃ k : Fin m, x * (1 - cum q (k.val + 1)) < t ∧ t < x * (1 - cum q k.val) := by
    intro t ht0 htx _ h2
    have hd0 : 0 < t / x := div_pos ht0 hx
    have hd1 : t / x < 1 := (div_lt_one hx).2 htx
    have hteq : x * (t / x) = t := by field_simp
    obtain ⟨k, hk1, hk2⟩ := cover hsum (r := 1 - t / x) (by linarith) (by linarith)
    refine ⟨k, ?_, ?_⟩
    · have h3 : 1 - cum q (k.val + 1) < t / x := by linarith
      have := (mul_lt_mul_iff_pos hx).2 h3
      rwa [hteq] at this
    · have hne : cum q k.val ≠ 1 - t / x := fun h =>
        h2 k (by rw [show 1 - cum q k.val = t / x by linarith, hteq])
      have h4 : t / x < 1 - cum q k.val := by
        have := lt_of_le_of_ne hk1 hne
        linarith
      have := (mul_lt_mul_iff_pos hx).2 h4
      rwa [hteq] at this
  have hdisj2 : ∀ k k' : Fin m, ∀ t : ℝ, x * (1 - cum q (k.val + 1)) < t →
      t < x * (1 - cum q k.val) → x * (1 - cum q (k'.val + 1)) < t →
      t < x * (1 - cum q k'.val) → k = k' := by
    intro k k' t h1 h2 h3 h4
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h5 := mul_le_mul_of_nonneg_left
        (show 1 - cum q k'.val ≤ 1 - cum q (k.val + 1) by linarith [cum_disj hq hlt]) hx.le
      linarith
    · have h5 := mul_le_mul_of_nonneg_left
        (show 1 - cum q k.val ≤ 1 - cum q (k'.val + 1) by linarith [cum_disj hq hlt]) hx.le
      linarith
  have hf2 : ∀ k : Fin m, ∀ t : ℝ, x * (1 - cum q (k.val + 1)) < t →
      t < x * (1 - cum q k.val) →
      w2 (P.real {ω | t < x - x * gfun a q (U ω)}) = w2 (1 - a k) := by
    intro k t h1 h2
    have hL : x * cum q k.val < x - t := by linarith
    have hH : x - t < x * cum q (k.val + 1) := by linarith
    have hset : {ω | t < x - x * gfun a q (U ω)} = U ⁻¹' Ici (a k) := by
      ext ω
      simp only [mem_setOf_eq, mem_preimage, mem_Ici]
      have key := (layer_iff ha hq hx k hL hH (U ω)).2
      constructor
      · intro h
        exact key.1 (by linarith)
      · intro h
        have := key.2 h
        linarith
    rw [hset, prob_Ici P hU hUlaw (ha01 k).1 (ha01 k).2]
  have h0_2 : ∀ t : ℝ, x ≤ t → w2 (P.real {ω | t < x - x * gfun a q (U ω)}) = 0 := by
    intro t ht
    have hempty : {ω | t < x - x * gfun a q (U ω)} = ∅ := by
      ext ω
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      have := mul_nonneg hx.le (gfun_nonneg (a := a) hq (U ω))
      linarith
    simp [hempty, hw2]
  refine ⟨fun ω => x * gfun a q (U ω), fun ω => x - x * gfun a q (U ω), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact measurable_const.mul (hgm.comp hU)
  · exact measurable_const.sub (measurable_const.mul (hgm.comp hU))
  · intro ω
    exact mul_nonneg hx.le (gfun_nonneg hq _)
  · intro ω
    have := mul_le_of_le_one_right hx.le (gfun_le_one (a := a) hq hsum (U ω))
    linarith
  · intro ω
    ring
  · unfold rho
    show ∫ t in Ioi (0:ℝ), w1 (P.real {ω | t < x * gfun a q (U ω)}) = _
    have key := layer_integral (f := fun t => w1 (P.real {ω | t < x * gfun a q (U ω)})) hx
      (fun k : Fin m => cum q k.val) (fun k : Fin m => cum q (k.val + 1))
      (fun k : Fin m => w1 (a k))
      (fun k => hcum0 _) (fun k => cum_mono hq (Nat.le_succ _)) (fun k => hcum1 _)
      (fun t => fun ht0 htx h1 h2 => hcov1 t ht0 htx h1 h2)
      (fun k k' t h1 h2 h3 h4 => hdisj1 k k' t h1 h2 h3 h4)
      (fun k t h1 h2 => hf1 k t h1 h2) (fun t ht => h0_1 t ht)
    exact key.trans (Finset.sum_congr rfl fun k _ => by
      rw [cum_succ_sub])
  · unfold rho
    show ∫ t in Ioi (0:ℝ), w2 (P.real {ω | t < x - x * gfun a q (U ω)}) = _
    have key := layer_integral (f := fun t => w2 (P.real {ω | t < x - x * gfun a q (U ω)})) hx
      (fun k : Fin m => 1 - cum q (k.val + 1)) (fun k : Fin m => 1 - cum q k.val)
      (fun k : Fin m => w2 (1 - a k))
      (fun k => by linarith [hcum1 (k.val + 1)])
      (fun k => by linarith [cum_mono hq (Nat.le_succ k.val)])
      (fun k => by linarith [hcum0 k.val])
      (fun t => fun ht0 htx h1 h2 => hcov2 t ht0 htx h1 h2)
      (fun k k' t h1 h2 h3 h4 => hdisj2 k k' t h1 h2 h3 h4)
      (fun k t h1 h2 => hf2 k t h1 h2) (fun t ht => h0_2 t ht)
    exact key.trans (Finset.sum_congr rfl fun k _ => by
      rw [show (1 - cum q k.val) - (1 - cum q (k.val + 1)) = q k by
        linarith [cum_succ_sub q k]])

/-- Finite realisation for an arbitrary (unsorted) finite profile: the layers are
arranged by sorting the profile, using Mathlib's `Tuple.sort`. -/
theorem finite_realization_gen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : P.map U = volume.restrict (Icc (0:ℝ) 1))
    {m : ℕ} (p s : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) {x : ℝ} (hx : 0 < x) (w1 w2 : ℝ → ℝ)
    (hw1 : w1 0 = 0) (hw2 : w2 0 = 0) :
    ∃ Y1 Y2 : Ω → ℝ, Measurable Y1 ∧ Measurable Y2 ∧ (∀ ω, 0 ≤ Y1 ω) ∧
      (∀ ω, 0 ≤ Y2 ω) ∧ (∀ ω, Y1 ω + Y2 ω = x) ∧
      rho w1 P Y1 = ∑ k, w1 (s k) * (x * p k) ∧
      rho w2 P Y2 = ∑ k, w2 (1 - s k) * (x * p k) := by
  obtain ⟨σ, hmono⟩ : ∃ σ : Equiv.Perm (Fin m), Monotone ((fun k => -s k) ∘ σ) :=
    ⟨Tuple.sort _, Tuple.monotone_sort _⟩
  have hanti : Antitone (fun i => s (σ i)) := by
    intro i j hij
    have h : -s (σ i) ≤ -s (σ j) := hmono hij
    show s (σ j) ≤ s (σ i)
    linarith
  have hsum' : ∑ i, p (σ i) = 1 := by
    rw [Equiv.sum_comp σ p, hsum]
  obtain ⟨Y1, Y2, h1, h2, h3, h4, h5, h6, h7⟩ :=
    finite_realization P hU hUlaw hanti (fun k => hs (σ k)) (fun i => hp (σ i)) hsum' hx
      w1 w2 hw1 hw2
  refine ⟨Y1, Y2, h1, h2, h3, h4, h5, ?_, ?_⟩
  · rw [h6]
    exact Equiv.sum_comp σ (fun k => w1 (s k) * (x * p k))
  · rw [h7]
    exact Equiv.sum_comp σ (fun k => w2 (1 - s k) * (x * p k))

/-- Finite realisation indexed by a Finset. -/
theorem finset_realization {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : P.map U = volume.restrict (Icc (0:ℝ) 1))
    {ι : Type*} (t : Finset ι) (p s : ι → ℝ) (hp : ∀ i ∈ t, 0 ≤ p i)
    (hsum : ∑ i ∈ t, p i = 1) (hs : ∀ i ∈ t, s i ∈ Icc (0:ℝ) 1) {x : ℝ} (hx : 0 < x)
    (w1 w2 : ℝ → ℝ) (hw1 : w1 0 = 0) (hw2 : w2 0 = 0) :
    ∃ Y1 Y2 : Ω → ℝ, Measurable Y1 ∧ Measurable Y2 ∧ (∀ ω, 0 ≤ Y1 ω) ∧
      (∀ ω, 0 ≤ Y2 ω) ∧ (∀ ω, Y1 ω + Y2 ω = x) ∧
      rho w1 P Y1 = ∑ i ∈ t, w1 (s i) * (x * p i) ∧
      rho w2 P Y2 = ∑ i ∈ t, w2 (1 - s i) * (x * p i) := by
  let e := Fintype.equivFin t
  have hsum' : ∑ k, p (e.symm k) = 1 := by
    rw [Equiv.sum_comp e.symm (fun i : t => p i), Finset.sum_coe_sort t p, hsum]
  obtain ⟨Y1, Y2, h1, h2, h3, h4, h5, h6, h7⟩ :=
    finite_realization_gen P hU hUlaw (fun k => p (e.symm k)) (fun k => s (e.symm k))
      (fun k => hp _ (e.symm k).2) hsum' (fun k => hs _ (e.symm k).2) hx w1 w2 hw1 hw2
  refine ⟨Y1, Y2, h1, h2, h3, h4, h5, ?_, ?_⟩
  · rw [h6]
    exact (Equiv.sum_comp e.symm (fun i : t => w1 (s i) * (x * p i))).trans
      (Finset.sum_coe_sort t (fun i => w1 (s i) * (x * p i)))
  · rw [h7]
    exact (Equiv.sum_comp e.symm (fun i : t => w2 (1 - s i) * (x * p i))).trans
      (Finset.sum_coe_sort t (fun i => w2 (1 - s i) * (x * p i)))

/-- Reverse inclusion of part (a): every point of x times the convex hull of the curve
(w1 r, w2 (1 - r)) is the utility vector of an allocation of the constant wealth x.
ER enters through the uniform variable U (ER for constant wealth). -/
theorem reverse_inclusion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : P.map U = volume.restrict (Icc (0:ℝ) 1))
    {x : ℝ} (hx : 0 < x) {w1 w2 : ℝ → ℝ} (hw1 : IsWeighting w1) (hw2 : IsWeighting w2)
    (v : ℝ × ℝ) (hv : v ∈ convexHull ℝ ((fun r => (w1 r, w2 (1 - r))) '' Icc (0:ℝ) 1)) :
    (x * v.1, x * v.2) ∈ equpsSet P x w1 w2 := by
  rw [convexHull_eq] at hv
  obtain ⟨ι, t, w, z, hw0, hwsum, hz, hcm⟩ := hv
  have hr : ∀ i ∈ t, ∃ r : ℝ, r ∈ Icc (0:ℝ) 1 ∧ z i = (w1 r, w2 (1 - r)) := by
    intro i hi
    obtain ⟨r, hr, hzr⟩ := hz i hi
    exact ⟨r, hr, hzr.symm⟩
  choose! r hr1 hr2 using hr
  obtain ⟨Y1, Y2, h1, h2, h3, h4, h5, h6, h7⟩ :=
    finset_realization P hU hUlaw t w r (fun i hi => hw0 i hi) hwsum
      (fun i hi => hr1 i hi) hx w1 w2 hw1.2.2.1 hw2.2.2.1
  have hv' : v = ∑ i ∈ t, w i • z i := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 t z hwsum]
  have hv1 : v.1 = ∑ i ∈ t, w i * w1 (r i) := by
    rw [hv', Prod.fst_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Prod.smul_fst, smul_eq_mul, hr2 i hi]
  have hv2 : v.2 = ∑ i ∈ t, w i * w2 (1 - r i) := by
    rw [hv', Prod.snd_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Prod.smul_snd, smul_eq_mul, hr2 i hi]
  refine ⟨Y1, Y2, h1, h2, h3, h4, h5, ?_⟩
  rw [h6, h7, hv1, hv2, Prod.mk.injEq]
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

#print axioms cum_succ_sub
#print axioms finite_realization_gen
#print axioms finset_realization
#print axioms reverse_inclusion
#print axioms finite_realization
#print axioms cover
#print axioms layer_hi
#print axioms layer_lo
#print axioms layer_integral
#print axioms complementary_tail
#print axioms finite_layer_hull
#print axioms weighted_maximiser
end EqUpsTwo
