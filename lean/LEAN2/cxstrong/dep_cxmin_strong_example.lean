/-
dep:cxmin:strong, part (ii): the explicit example (cxstrong, 11 Dec 2026).

(a) Label dep:cxmin:strong (APPROACH/claims/dep.tex). Statement in words: "(ii) Every law F with finite
mean and W_1(F,D) < 1/48 has no cx-minimum in S_3(F,F,F); explicit examples are laws with a density
positive on a bounded interval, e.g. (1-δ)(1/6) Σ_a U[a-ε,a+ε] + δ U[-ε,18+ε] over the six atoms a,
with ε = 1/100, δ = 10^-4."

(b) Lean definitions against the document:
* `eps = 1/100`, `del = 1/10000`: ε and δ.
* `unif l r = ofReal (1/(r-l)) • volume.restrict (Icc l r)`: the uniform law U[l,r].
* `Fex = Σ_{i : Fin 6} ofReal ((1-del)/6) • unif (A i - eps) (A i + eps) + ofReal del • unif (-eps) (18+eps)`
  with `A = (0,4,9,12,14,18)` (DepStrong.A): the document's law
  (1-δ)(1/6) Σ_a U[a-ε,a+ε] + δ U[-ε,18+ε].
* `dens`: the density Σ_a (1-δ)/6 · 1/(2ε) · 1_[a-ε,a+ε] + δ · 1/(18+2ε) · 1_[-ε,18+ε] (in [0,∞]).
* `DepStrongII.W1 F = ∫⁻ |cdf F - cdf D|` as in dep_cxmin_strong_ii (wave5/B): W_1(F,D) in the
  distribution-function form of dep.tex.
Theorems:
* `Fex_isProb` (instance), `Fex_integrable` (finite mean), `cdf_Fex` (explicit piecewise-linear cdf),
  `cdf_Fex_continuous`;
* `Fex_density : Fex = volume.withDensity dens`, `dens_pos` (density > 0 on [-ε,18+ε]),
  `dens_zero` (density 0 outside, so the support is the bounded interval [-ε,18+ε]);
* `W1_Fex : W1 Fex < 1/48`, by the crude bound
  |F - D| ≤ Σ_a (1-δ)/12 · 1_[a-ε,a+ε] + δ · 1_[-ε,18+ε] pointwise, whose integral is
  6 (1-δ)/12 · 2ε + δ (18+2ε) = 0.011801 < 1/48 (exact rational arithmetic);
* `example_no_cx_minimum` (via the general theorem DepStrongIIAtoms.no_cx_minimum) and
  `example_no_cx_minimum_cont` (via wave5/B's DepStrongII.no_cx_minimum_F, which needs the
  continuity proved here): on every atomless probability space S_3(Fex,Fex,Fex) has no cx-minimum;
  `example_no_stoploss_minimum`: the stronger stop-loss form (no element minimises every E(S-t)_+).

(c) Difference from the document: none. ("explicit examples are laws with a density positive on a
bounded interval" is instantiated by this one law, as the claim's "e.g." does.)
-/
import dep_cxmin_strong_ii_atoms

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section
namespace DepStrongExample
open DepStrong DepStrongAtomless DepStrongII

set_option maxHeartbeats 2000000

def eps : ℝ := 1/100
def del : ℝ := 1/10000

/-- the uniform law on [l,r] -/
def unif (l r : ℝ) : Measure ℝ := ENNReal.ofReal (1/(r-l)) • volume.restrict (Icc l r)

/-- the document's example law (1-δ)(1/6) Σ_a U[a-ε,a+ε] + δ U[-ε,18+ε] -/
def Fex : Measure ℝ :=
  ∑ i : Fin 6, ENNReal.ofReal ((1-del)/6) • unif (A i - eps) (A i + eps) +
    ENNReal.ofReal del • unif (-eps) (18+eps)

theorem A_nonneg (i : Fin 6) : 0 ≤ A i := by fin_cases i <;> norm_num [A]
theorem A_le (i : Fin 6) : A i ≤ 18 := by fin_cases i <;> norm_num [A]

theorem hc0 : (0:ℝ) ≤ (1-del)/6 := by norm_num [del]
theorem hd0 : (0:ℝ) ≤ del := by norm_num [del]

theorem Fex_apply {s : Set ℝ} (hs : MeasurableSet s) :
    Fex s = ∑ i : Fin 6, ENNReal.ofReal ((1-del)/6) *
        (ENNReal.ofReal (1/((A i + eps) - (A i - eps))) * volume (s ∩ Icc (A i - eps) (A i + eps))) +
      ENNReal.ofReal del *
        (ENNReal.ofReal (1/((18+eps) - (-eps))) * volume (s ∩ Icc (-eps) (18+eps))) := by
  simp only [Fex, unif, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.restrict_apply hs, smul_eq_mul]

theorem piece {l r : ℝ} (hlr : l < r) (x : ℝ) :
    ENNReal.ofReal (1/(r-l)) * volume (Iic x ∩ Icc l r) =
      ENNReal.ofReal (clamp01 ((x-l)/(r-l))) := by
  have hrl : 0 < r - l := sub_pos.2 hlr
  have e : Iic x ∩ Icc l r = Icc l (min x r) := by
    ext z; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [e, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  rcases lt_or_ge x l with h | h
  · rw [ENNReal.ofReal_of_nonpos, c_zero, ENNReal.ofReal_zero]
    · exact div_nonpos_iff.2 (Or.inr ⟨by linarith, hrl.le⟩)
    · apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith [min_le_left x r]
  rcases le_or_gt x r with h2 | h2
  · rw [min_eq_left h2, c_id (div_nonneg (by linarith) hrl.le) ((div_le_one hrl).2 (by linarith))]
    congr 1; ring
  · rw [min_eq_right h2.le, c_one ((one_le_div hrl).2 (by linarith))]
    congr 1; field_simp

theorem whole {l r : ℝ} (hlr : l < r) :
    ENNReal.ofReal (1/(r-l)) * volume (univ ∩ Icc l r) = 1 := by
  have hrl : 0 < r - l := sub_pos.2 hlr
  rw [univ_inter, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1/(r-l) * (r-l) = 1 by field_simp]
  simp

theorem Fex_univ : Fex univ = 1 := by
  rw [Fex_apply MeasurableSet.univ]
  have hv : ∀ i : Fin 6, ENNReal.ofReal (1/((A i + eps) - (A i - eps))) *
      volume (univ ∩ Icc (A i - eps) (A i + eps)) = 1 := fun i => whole (by unfold eps; linarith)
  simp_rw [hv, whole (show -eps < 18 + eps by norm_num [eps]), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hc0),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => hc0) hd0]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num [del]

instance Fex_isProb : IsProbabilityMeasure Fex := ⟨Fex_univ⟩

/-- the explicit cdf of the example -/
def Φ (x : ℝ) : ℝ :=
  ∑ i : Fin 6, (1-del)/6 * clamp01 ((x - (A i - eps)) / ((A i + eps) - (A i - eps))) +
    del * clamp01 ((x - (-eps)) / ((18+eps) - (-eps)))

theorem clamp_nonneg (s : ℝ) : 0 ≤ clamp01 s := le_max_left _ _
theorem clamp_le_one (s : ℝ) : clamp01 s ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem Φ_nonneg (x : ℝ) : 0 ≤ Φ x :=
  add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg hc0 (clamp_nonneg _))
    (mul_nonneg hd0 (clamp_nonneg _))

theorem Fex_Iic (x : ℝ) : Fex (Iic x) = ENNReal.ofReal (Φ x) := by
  rw [Fex_apply measurableSet_Iic]
  have hp : ∀ i : Fin 6, ENNReal.ofReal (1/((A i + eps) - (A i - eps))) *
      volume (Iic x ∩ Icc (A i - eps) (A i + eps)) =
      ENNReal.ofReal (clamp01 ((x - (A i - eps)) / ((A i + eps) - (A i - eps)))) :=
    fun i => piece (by unfold eps; linarith) x
  simp_rw [hp, piece (show -eps < 18 + eps by norm_num [eps]) x]
  simp_rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul hd0]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hc0 (clamp_nonneg _)),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => mul_nonneg hc0 (clamp_nonneg _))
      (mul_nonneg hd0 (clamp_nonneg _))]
  rfl

theorem cdf_Fex (x : ℝ) : cdf Fex x = Φ x := by
  have h := ofReal_cdf Fex x
  rw [Fex_Iic] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _) (Φ_nonneg x)).1 h

theorem cdf_Fex_continuous : Continuous (cdf Fex) := by
  have e : (cdf Fex : ℝ → ℝ) = Φ := funext cdf_Fex
  rw [e]
  have hc : ∀ l k : ℝ, Continuous (fun x : ℝ => clamp01 ((x - l) / k)) := fun l k => by
    unfold clamp01
    exact continuous_const.max (((continuous_id.sub continuous_const).div_const k).min
      continuous_const)
  unfold Φ
  exact (continuous_finset_sum _ fun i _ => continuous_const.mul (hc _ _)).add
    (continuous_const.mul (hc _ _))

/-! ### the cdf of D -/

instance D_isProb : IsProbabilityMeasure D := by
  constructor
  rw [D_apply]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul, mul_one]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def cdfDf (x : ℝ) : ℝ := (1/6) * ∑ i : Fin 6, (if A i ≤ x then (1:ℝ) else 0)

theorem cdf_D (x : ℝ) : cdf D x = cdfDf x := by
  have h := ofReal_cdf D x
  have hn : 0 ≤ cdfDf x := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)
  have key : D (Iic x) = ENNReal.ofReal (cdfDf x) := by
    rw [D_apply, cdfDf, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
      (fun i _ => by split_ifs <;> norm_num)]
    congr 1
    · rw [show (1/6 : ℝ) = (6:ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    · congr 1; funext i
      simp only [Set.indicator, mem_Iic]; split_ifs <;> simp
  rw [key] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _) hn).1 h

theorem cdfDf_zero {x : ℝ} (h : x < 0) : cdfDf x = 0 := by
  unfold cdfDf
  rw [Finset.sum_eq_zero (fun i _ => if_neg (not_le.2 (lt_of_lt_of_le h (A_nonneg i))))]
  ring

theorem cdfDf_one {x : ℝ} (h : 18 ≤ x) : cdfDf x = 1 := by
  unfold cdfDf
  rw [Finset.sum_congr rfl (fun i _ => if_pos ((A_le i).trans h))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem cdfDf_bounds (x : ℝ) : 0 ≤ cdfDf x ∧ cdfDf x ≤ 1 := by
  have h0 : ∀ i : Fin 6, 0 ≤ (if A i ≤ x then (1:ℝ) else 0) := fun i => by split_ifs <;> norm_num
  have h1 : ∀ i : Fin 6, (if A i ≤ x then (1:ℝ) else 0) ≤ 1 := fun i => by split_ifs <;> norm_num
  unfold cdfDf
  simp only [Fin.sum_univ_six]
  constructor <;>
    linarith [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h1 0, h1 1, h1 2, h1 3, h1 4, h1 5]

/-! ### pointwise bound and W1 -/

theorem atom_bound (a x : ℝ) :
    (1-del)/6 * |clamp01 ((x - (a - eps)) / ((a + eps) - (a - eps))) - (if a ≤ x then 1 else 0)| ≤
      (Icc (a - eps) (a + eps)).indicator (fun _ => (1-del)/12) x := by
  have hs : (x - (a - eps)) / ((a + eps) - (a - eps)) = 50 * (x - a) + 1/2 := by
    unfold eps; field_simp; ring
  rw [hs]
  have hc12 : (0:ℝ) ≤ (1-del)/12 := by norm_num [del]
  rcases lt_or_ge x (a - eps) with h1 | h1
  · have hn : x ∉ Icc (a - eps) (a + eps) := fun h => by linarith [h.1]
    unfold eps at h1
    rw [Set.indicator_of_notMem hn, c_zero (by linarith), if_neg (by linarith)]
    simp
  rcases le_or_gt x (a + eps) with h2 | h2
  · rw [Set.indicator_of_mem (show x ∈ Icc (a - eps) (a + eps) from ⟨h1, h2⟩)]
    unfold eps at h1 h2
    rw [c_id (by linarith) (by linarith)]
    have hb : |50 * (x - a) + 1/2 - (if a ≤ x then 1 else 0)| ≤ 1/2 := by
      rw [abs_le]
      split_ifs with h
      · constructor <;> linarith
      · push_neg at h; constructor <;> linarith
    calc (1-del)/6 * |50 * (x - a) + 1/2 - (if a ≤ x then 1 else 0)|
        ≤ (1-del)/6 * (1/2) := mul_le_mul_of_nonneg_left hb hc0
      _ = (1-del)/12 := by ring
  · have hn : x ∉ Icc (a - eps) (a + eps) := fun h => by linarith [h.2]
    unfold eps at h2
    rw [Set.indicator_of_notMem hn, c_one (by linarith), if_pos (by linarith)]
    simp

theorem bg_bound (x : ℝ) :
    del * |clamp01 ((x - (-eps)) / ((18 + eps) - (-eps))) - cdfDf x| ≤
      (Icc (-eps) (18+eps)).indicator (fun _ => del) x := by
  rcases lt_or_ge x (-eps) with h1 | h1
  · have hn : x ∉ Icc (-eps) (18+eps) := fun h => by linarith [h.1]
    rw [Set.indicator_of_notMem hn, c_zero, cdfDf_zero (by unfold eps at h1; linarith)]
    · simp
    · apply div_nonpos_iff.2 (Or.inr ⟨by linarith, by norm_num [eps]⟩)
  rcases le_or_gt x (18 + eps) with h2 | h2
  · rw [Set.indicator_of_mem (show x ∈ Icc (-eps) (18+eps) from ⟨h1, h2⟩)]
    have hb : |clamp01 ((x - (-eps)) / ((18 + eps) - (-eps))) - cdfDf x| ≤ 1 := by
      have := cdfDf_bounds x
      rw [abs_le]
      constructor <;> linarith [clamp_nonneg ((x - (-eps)) / ((18 + eps) - (-eps))),
        clamp_le_one ((x - (-eps)) / ((18 + eps) - (-eps)))]
    calc del * |clamp01 ((x - (-eps)) / ((18 + eps) - (-eps))) - cdfDf x| ≤ del * 1 :=
          mul_le_mul_of_nonneg_left hb hd0
      _ = del := mul_one _
  · have hn : x ∉ Icc (-eps) (18+eps) := fun h => by linarith [h.2]
    have hpos : (0:ℝ) < (18 + eps) - (-eps) := by norm_num [eps]
    rw [Set.indicator_of_notMem hn, c_one ((one_le_div hpos).2 (by linarith)),
      cdfDf_one (by unfold eps at h2; linarith)]
    simp

/-- the dominating step function -/
def g (x : ℝ) : ℝ :=
  ∑ i : Fin 6, (Icc (A i - eps) (A i + eps)).indicator (fun _ => (1-del)/12) x +
    (Icc (-eps) (18+eps)).indicator (fun _ => del) x

theorem pointwise (x : ℝ) : |Φ x - cdfDf x| ≤ g x := by
  have hid : Φ x - cdfDf x =
      ∑ i : Fin 6, (1-del)/6 * (clamp01 ((x - (A i - eps)) / ((A i + eps) - (A i - eps))) -
        (if A i ≤ x then 1 else 0)) +
      del * (clamp01 ((x - (-eps)) / ((18+eps) - (-eps))) - cdfDf x) := by
    unfold Φ cdfDf; simp only [Fin.sum_univ_six]; ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) ?_)
  · rw [abs_mul, abs_of_nonneg hc0]; exact atom_bound (A i) x
  · rw [abs_mul, abs_of_nonneg hd0]; exact bg_bound x

theorem ind_ofReal (s : Set ℝ) (k : ℝ) (x : ℝ) :
    ENNReal.ofReal (s.indicator (fun _ => k) x) = s.indicator (fun _ => ENNReal.ofReal k) x := by
  simp only [Set.indicator]; split_ifs <;> simp

theorem lint_g : ∫⁻ x, ENNReal.ofReal (g x) =
    ENNReal.ofReal (6 * ((1-del)/12 * (2*eps)) + del * (18 + 2*eps)) := by
  have hc : (0:ℝ) ≤ (1-del)/12 := by norm_num [del]
  have inn : ∀ (s : Set ℝ) (k : ℝ), 0 ≤ k → ∀ x, 0 ≤ s.indicator (fun _ => k) x :=
    fun s k hk x => Set.indicator_nonneg (fun _ _ => hk) x
  have hg : ∀ x, ENNReal.ofReal (g x) =
      ∑ i : Fin 6, (Icc (A i - eps) (A i + eps)).indicator (fun _ => ENNReal.ofReal ((1-del)/12)) x +
        (Icc (-eps) (18+eps)).indicator (fun _ => ENNReal.ofReal del) x := by
    intro x; unfold g
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => inn _ _ hc x) (inn _ _ hd0 x),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => inn _ _ hc x), ind_ofReal]
    simp_rw [ind_ofReal]
  rw [lintegral_congr hg, lintegral_add_left (Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator measurableSet_Icc)),
    lintegral_finsetSum _ (fun i _ => measurable_const.indicator measurableSet_Icc),
    lintegral_indicator_const measurableSet_Icc]
  simp_rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  have h2 : ∀ i : Fin 6, A i + eps - (A i - eps) = 2 * eps := fun i => by ring
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hd0,
    show (18 + eps - -eps) = 18 + 2*eps by ring,
    show ((6:ℕ):ENNReal) = ENNReal.ofReal 6 by simp,
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num [del, eps]) (by norm_num [del, eps])]

/-- **W_1(F,D) < 1/48 for the explicit example** (in fact ≤ 0.011801). -/
theorem W1_Fex : W1 Fex < ENNReal.ofReal (1/48) := by
  unfold W1
  calc ∫⁻ x, ENNReal.ofReal |cdf Fex x - cdf D x|
      ≤ ∫⁻ x, ENNReal.ofReal (g x) := lintegral_mono fun x => by
        rw [cdf_Fex, cdf_D]; exact ENNReal.ofReal_le_ofReal (pointwise x)
    _ = ENNReal.ofReal (6 * ((1-del)/12 * (2*eps)) + del * (18 + 2*eps)) := lint_g
    _ < ENNReal.ofReal (1/48) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num [del, eps]

/-! ### density -/

/-- the density of the example: Σ_a (1-δ)/6 · 1/(2ε) on [a-ε,a+ε] plus δ/(18+2ε) on [-ε,18+ε] -/
def dens (x : ℝ) : ENNReal :=
  ∑ i : Fin 6, (Icc (A i - eps) (A i + eps)).indicator
      (fun _ => ENNReal.ofReal ((1-del)/6) * ENNReal.ofReal (1/((A i + eps) - (A i - eps)))) x +
    (Icc (-eps) (18+eps)).indicator
      (fun _ => ENNReal.ofReal del * ENNReal.ofReal (1/((18+eps) - (-eps)))) x

theorem Fex_density : Fex = volume.withDensity dens := by
  ext s hs
  rw [Fex_apply hs, withDensity_apply _ hs]
  unfold dens
  rw [lintegral_add_left (Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator measurableSet_Icc)),
    lintegral_finsetSum _ (fun i _ => measurable_const.indicator measurableSet_Icc),
    lintegral_indicator_const measurableSet_Icc]
  simp_rw [lintegral_indicator_const measurableSet_Icc, Measure.restrict_apply measurableSet_Icc]
  simp only [inter_comm s, mul_assoc]

theorem dens_pos {x : ℝ} (hx : x ∈ Icc (-eps) (18+eps)) : 0 < dens x := by
  unfold dens
  rw [Set.indicator_of_mem hx]
  refine lt_of_lt_of_le ?_ le_add_self
  apply ENNReal.mul_pos <;> (rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; norm_num [del, eps])

theorem I_sub_J (i : Fin 6) : Icc (A i - eps) (A i + eps) ⊆ Icc (-eps) (18+eps) :=
  Icc_subset_Icc (by linarith [A_nonneg i]) (by linarith [A_le i])

theorem dens_zero {x : ℝ} (hx : x ∉ Icc (-eps) (18+eps)) : dens x = 0 := by
  unfold dens
  rw [Set.indicator_of_notMem hx, add_zero]
  exact Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun h => hx (I_sub_J i h)) _

theorem Fex_integrable : Integrable id Fex := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 19 ?_
  have hJ : Fex (Icc (-eps) (18+eps))ᶜ = 0 := by
    have hsub : ∀ i : Fin 6, (Icc (-eps) (18+eps))ᶜ ∩ Icc (A i - eps) (A i + eps) = ∅ :=
      fun i => (disjoint_compl_left.mono_right (I_sub_J i)).inter_eq
    rw [Fex_apply measurableSet_Icc.compl]
    simp_rw [hsub, compl_inter_self, measure_empty, mul_zero]
    simp
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hJ
  simp only [mem_setOf_eq, id, Real.norm_eq_abs, not_le] at hx
  intro hm
  simp only [mem_Icc] at hm
  have : |x| < 19 :=
    abs_lt.2 ⟨by unfold eps at hm; linarith [hm.1], by unfold eps at hm; linarith [hm.2]⟩
  linarith

/-! ### conclusion for the example -/

/-- **The explicit example has no cx-minimum** in S_3(F,F,F) on every atomless space
(through the general part (ii), atoms allowed). -/
theorem example_no_cx_minimum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P) :
    ¬ ∃ Y, CouplingF P Fex Y ∧ ∀ Y', CouplingF P Fex Y' → ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
      ∫ ω, φ (Y 0 ω + Y 1 ω + Y 2 ω) ∂P ≤ ∫ ω, φ (Y' 0 ω + Y' 1 ω + Y' 2 ω) ∂P :=
  DepStrongIIAtoms.no_cx_minimum ha Fex_integrable W1_Fex

/-- the same through wave5/B's continuous-cdf version -/
theorem example_no_cx_minimum_cont {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P) :
    ¬ ∃ Y, CouplingF P Fex Y ∧ ∀ Y', CouplingF P Fex Y' → ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
      ∫ ω, φ (Y 0 ω + Y 1 ω + Y 2 ω) ∂P ≤ ∫ ω, φ (Y' 0 ω + Y' 1 ω + Y' 2 ω) ∂P :=
  no_cx_minimum_F ha Fex_integrable cdf_Fex_continuous W1_Fex

/-- stop-loss form for the example: no element of S_3(Fex,Fex,Fex) minimises every E(S-t)_+ -/
theorem example_no_stoploss_minimum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P) :
    ¬ ∃ Y, CouplingF P Fex Y ∧ ∀ Y', CouplingF P Fex Y' → ∀ t : ℝ,
      stopLoss P Y t ≤ stopLoss P Y' t :=
  DepStrongIIAtoms.no_stoploss_minimum ha Fex_integrable W1_Fex

end DepStrongExample

#print axioms DepStrongExample.Fex_isProb
#print axioms DepStrongExample.Fex_integrable
#print axioms DepStrongExample.cdf_Fex
#print axioms DepStrongExample.cdf_Fex_continuous
#print axioms DepStrongExample.Fex_density
#print axioms DepStrongExample.dens_pos
#print axioms DepStrongExample.dens_zero
#print axioms DepStrongExample.W1_Fex
#print axioms DepStrongExample.example_no_cx_minimum
#print axioms DepStrongExample.example_no_cx_minimum_cont
#print axioms DepStrongExample.example_no_stoploss_minimum
