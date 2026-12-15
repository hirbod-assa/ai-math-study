/-
MixSCoreP (opus/mixS, 12 Dec 2026): the objects of the core lemma (APPROACH/proofs/dep.tex,
Lemma depP:mix:sharp-lem-T3) for one law, and their deterministic properties.

For a probability law `B` on `[0,L]`, atoms `α_1,...,α_J` in `[0,L]` with masses `a'_j > 0`,
`a = Σ a'_j < 1` and `A' = Σ a'_j δ_{α_j} ≤ B`:
* `Aat α a = A'`, `Dlaw B α a = D = (B - A')/(1 - a)` (a probability law on `[0,L]`, `Dlaw_blaw`),
  `lintegral_B` (`B = (1-a) D + A'`) and `mean_B` (`mean B = (1-a) mean D + Σ a'_j α_j`);
* `NDf m a v = ⌊m(1-a) + v⌋` (document: `N_D` with values `⌊m(1-a)⌋, ⌈m(1-a)⌉` and mean `m(1-a)`);
* `dvec α = (e_1 - e_J)/(α_J - α_1)` (`Σ d = 0`, `α·d = -1`);
* `yv`: the target count vector `y = (m - N_D) a'/a + z d`;
* `coreZ`: the configuration (the `N_D` systematic points, then `k_j` copies of `α_j`), and
  `sum_coreZ`: its sums split into the two blocks when `k` is a count vector with `Σ k = m - N_D`;
* `floor_identity`: `S_D + α·y = m mean(B)` (document: "A direct computation gives ...");
* `y_lower`: `y_j ≥ m a'_j - 1 - 2 L |d|_∞` (document: display before "So y ∈ Y_{m-N_D}").
-/
import MixSWeights
import MixSSample
import MixSCount

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

variable {J : ℕ}

/-- total atom mass `a` -/
def asum (a : Fin J → ℝ) : ℝ := ∑ j, a j

/-- `A' = Σ a'_j δ_{α_j}` -/
noncomputable def Aat (α a : Fin J → ℝ) : Measure ℝ :=
  ∑ j, ENNReal.ofReal (a j) • Measure.dirac (α j)

/-- `D = (B - A')/(1 - a)` -/
noncomputable def Dlaw (B : Measure ℝ) (α a : Fin J → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1 - asum a))⁻¹ • (B - Aat α a)


theorem lintegral_Aat (α a : Fin J → ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(Aat α a) = ∑ j, ENNReal.ofReal (a j) * f (α j) := by
  unfold Aat
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem Aat_apply (α a : Fin J → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    Aat α a s = ∑ j, ENNReal.ofReal (a j) * s.indicator 1 (α j) := by
  unfold Aat
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

instance Aat_finite (α a : Fin J → ℝ) : IsFiniteMeasure (Aat α a) := by
  constructor
  rw [Aat_apply α a MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact (ENNReal.sum_lt_top).2 fun j _ => ENNReal.ofReal_lt_top

theorem Aat_univ {α a : Fin J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    Aat α a univ = ENNReal.ofReal (asum a) := by
  rw [Aat_apply α a MeasurableSet.univ, asum, ENNReal.ofReal_sum_of_nonneg (fun j _ => ha j)]
  simp

theorem integral_Aat (α : Fin J → ℝ) {a : Fin J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∫ x, x ∂(Aat α a) = ∑ j, a j * α j := by
  unfold Aat
  rw [integral_finsetSum_measure (fun j _ =>
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (ha j)]

section law
variable {B : Measure ℝ} {L : ℝ} {α a : Fin J → ℝ}
  (hB : BLaw B L) (ha : ∀ j, 0 < a j) (has : asum a < 1) (hA : Aat α a ≤ B)
include hB ha has hA

omit hB ha hA in
theorem one_sub_pos : 0 < 1 - asum a := by linarith

theorem sub_univ : (B - Aat α a) univ = ENNReal.ofReal (1 - asum a) := by
  have := hB.prob
  rw [Measure.sub_apply MeasurableSet.univ hA, measure_univ, Aat_univ (fun j => (ha j).le),
    ENNReal.ofReal_sub 1 (show (0:ℝ) ≤ asum a from Finset.sum_nonneg fun j _ => (ha j).le),
    ENNReal.ofReal_one]

theorem smul_Dlaw : ENNReal.ofReal (1 - asum a) • Dlaw B α a = B - Aat α a := by
  have hc : ENNReal.ofReal (1 - asum a) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact one_sub_pos has
  rw [Dlaw, smul_smul, ENNReal.mul_inv_cancel hc ENNReal.ofReal_ne_top, one_smul]

theorem Dlaw_prob : IsProbabilityMeasure (Dlaw B α a) := by
  have hc : ENNReal.ofReal (1 - asum a) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact one_sub_pos has
  constructor
  rw [Dlaw, Measure.smul_apply, sub_univ hB ha has hA, smul_eq_mul,
    ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top]

theorem Dlaw_blaw : BLaw (Dlaw B α a) L := by
  refine ⟨Dlaw_prob hB ha has hA, ?_, ?_⟩
  · rw [Dlaw, Measure.smul_apply, Measure.sub_apply measurableSet_Iio hA, hB.nonneg, zero_tsub,
      smul_zero]
  · rw [Dlaw, Measure.smul_apply, Measure.sub_apply measurableSet_Ioi hA, hB.le, zero_tsub,
      smul_zero]

theorem B_eq : B = ENNReal.ofReal (1 - asum a) • Dlaw B α a + Aat α a := by
  rw [smul_Dlaw hB ha has hA, Measure.sub_add_cancel_of_le hA]

theorem lintegral_B (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂B = ENNReal.ofReal (1 - asum a) * ∫⁻ x, f x ∂(Dlaw B α a) +
      ∑ j, ENNReal.ofReal (a j) * f (α j) := by
  conv_lhs => rw [B_eq hB ha has hA]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_Aat, smul_eq_mul]

theorem mean_B : ∫ x, x ∂B = (1 - asum a) * ∫ x, x ∂(Dlaw B α a) + ∑ j, a j * α j := by
  have hD := Dlaw_blaw hB ha has hA
  have := hD.prob
  have hiD := hD.integrable
  have hiA : Integrable (fun x : ℝ => x) (Aat α a) := by
    unfold Aat
    exact (integrable_finsetSum_measure).2 fun j _ =>
      (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  conv_lhs => rw [B_eq hB ha has hA]
  rw [integral_add_measure (hiD.smul_measure ENNReal.ofReal_ne_top) hiA, integral_smul_measure,
    integral_Aat α (fun j => (ha j).le), ENNReal.toReal_ofReal (one_sub_pos has).le, smul_eq_mul]

end law

/-! ### the count `N_D` -/

/-- `N_D = ⌊m(1-a) + v⌋` -/
noncomputable def NDf (m : ℕ) (as v : ℝ) : ℕ := ⌊(m : ℝ) * (1 - as) + v⌋₊

theorem NDf_nonneg_arg {m : ℕ} {as v : ℝ} (has1 : as < 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (m : ℝ) * (1 - as) + v :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hv.1.le

theorem NDf_le {m : ℕ} {as v : ℝ} (has0 : 0 ≤ as) (has1 : as < 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    NDf m as v ≤ m := by
  have h : NDf m as v < m + 1 := by
    unfold NDf
    rw [Nat.floor_lt (NDf_nonneg_arg has1 hv)]
    push_cast
    nlinarith [hv.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  omega

theorem NDf_upper {m : ℕ} {as v : ℝ} (has1 : as < 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    (NDf m as v : ℝ) ≤ (m : ℝ) * (1 - as) + v := Nat.floor_le (NDf_nonneg_arg has1 hv)

theorem NDf_lower (m : ℕ) (as v : ℝ) : (m : ℝ) * (1 - as) + v - 1 < NDf m as v := by
  have := Nat.lt_floor_add_one ((m : ℝ) * (1 - as) + v); unfold NDf; linarith

theorem NDf_dev {m : ℕ} {as v : ℝ} (has1 : as < 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    |(NDf m as v : ℝ) - m * (1 - as)| ≤ 1 := by
  have h1 := NDf_upper (m := m) has1 hv
  have h2 := NDf_lower m as v
  rw [abs_le]; constructor <;> linarith [hv.1, hv.2]

/-! ### the direction `d` -/

/-- the first index -/
def i0 (hJ : 2 ≤ J) : Fin J := ⟨0, by omega⟩
/-- the last index -/
def i1 (hJ : 2 ≤ J) : Fin J := ⟨J - 1, by omega⟩

theorem i0_ne_i1 (hJ : 2 ≤ J) : i0 hJ ≠ i1 hJ := by
  intro h; have := congrArg Fin.val h; simp [i0, i1] at this; omega

/-- `d = (e_1 - e_J)/(α_J - α_1)` -/
noncomputable def dvec (hJ : 2 ≤ J) (α : Fin J → ℝ) : Fin J → ℝ := fun j =>
  ((if j = i0 hJ then 1 else 0) - (if j = i1 hJ then 1 else 0)) / (α (i1 hJ) - α (i0 hJ))

theorem sum_dvec (hJ : 2 ≤ J) (α : Fin J → ℝ) : ∑ j, dvec hJ α j = 0 := by
  unfold dvec
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (i0 hJ),
    Finset.sum_ite_eq' Finset.univ (i1 hJ)]
  simp

theorem phi_dvec (hJ : 2 ≤ J) {α : Fin J → ℝ} (hne : α (i1 hJ) - α (i0 hJ) ≠ 0) :
    ∑ j, α j * dvec hJ α j = -1 := by
  unfold dvec
  simp_rw [mul_div_assoc', mul_sub, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (i0 hJ),
    Finset.sum_ite_eq' Finset.univ (i1 hJ)]
  simp only [Finset.mem_univ, if_true]
  rw [div_eq_iff hne]; ring

theorem abs_dvec (hJ : 2 ≤ J) {α : Fin J → ℝ} (hpos : 0 < α (i1 hJ) - α (i0 hJ)) (j : Fin J) :
    |dvec hJ α j| ≤ 1 / (α (i1 hJ) - α (i0 hJ)) := by
  unfold dvec
  rw [abs_div, abs_of_pos hpos]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  by_cases h0 : j = i0 hJ
  · have h1 : j ≠ i1 hJ := h0 ▸ i0_ne_i1 hJ
    simp [h0, i0_ne_i1 hJ]
  · by_cases h1 : j = i1 hJ
    · simp [h1, (i0_ne_i1 hJ).symm]
    · simp [h0, h1]

/-! ### the target count vector -/

/-- `y = (m - N) a'/a + z d` -/
noncomputable def yv (m N : ℕ) (a : Fin J → ℝ) (z : ℝ) (d : Fin J → ℝ) : Fin J → ℝ :=
  fun j => ((m : ℝ) - N) * (a j / asum a) + z * d j

theorem sum_yv {m N : ℕ} {a : Fin J → ℝ} (z : ℝ) {d : Fin J → ℝ} (has : asum a ≠ 0)
    (hd : ∑ j, d j = 0) : ∑ j, yv m N a z d j = (m : ℝ) - N := by
  unfold yv
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd, mul_zero, add_zero,
    ← Finset.sum_div]
  rw [show ∑ j, a j = asum a from rfl, div_self has, mul_one]

theorem phi_yv (m N : ℕ) (α a : Fin J → ℝ) (z : ℝ) (d : Fin J → ℝ) :
    ∑ j, α j * yv m N a z d j =
      ((m : ℝ) - N) * ((∑ j, a j * α j) / asum a) + z * ∑ j, α j * d j := by
  unfold yv
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **the floor identity**: `S_D + α·y = m mean(B)` -/
theorem floor_identity {m N : ℕ} {α a d : Fin J → ℝ} {S mD mB : ℝ} (has : asum a ≠ 0)
    (hmB : mB = (1 - asum a) * mD + ∑ j, a j * α j) (hφ : ∑ j, α j * d j = -1) :
    S + ∑ j, α j * yv m N a (((N : ℝ) - m * (1 - asum a)) * (mD - (∑ j, a j * α j) / asum a) +
      (S - N * mD)) d j = m * mB := by
  rw [phi_yv, hφ, hmB]
  field_simp
  ring

/-- **the lower bound on the target counts** -/
theorem y_lower {m N : ℕ} {a d : Fin J → ℝ} {z L dinv : ℝ} (ha : ∀ j, 0 < a j)
    (hN : (m : ℝ) * asum a - 1 ≤ m - N) (hz : |z| ≤ 2 * L) (hd : ∀ j, |d j| ≤ dinv)
    (hdinv : 0 ≤ dinv) (j : Fin J) :
    (m : ℝ) * a j - 1 - 2 * L * dinv ≤ yv m N a z d j := by
  unfold yv
  have hpos : 0 < asum a := Finset.sum_pos (fun j _ => ha j) ⟨j, Finset.mem_univ j⟩
  have hle : a j ≤ asum a := Finset.single_le_sum (f := a) (fun j _ => (ha j).le) (Finset.mem_univ j)
  have hq0 : 0 ≤ a j / asum a := div_nonneg (ha j).le hpos.le
  have hq1 : a j / asum a ≤ 1 := (div_le_one hpos).2 hle
  have h1 : ((m : ℝ) * asum a - 1) * (a j / asum a) ≤ ((m : ℝ) - N) * (a j / asum a) :=
    mul_le_mul_of_nonneg_right hN hq0
  have h2 : ((m : ℝ) * asum a - 1) * (a j / asum a) = m * a j - a j / asum a := by
    field_simp
  have h3 : -(2 * L * dinv) ≤ z * d j := by
    have : |z * d j| ≤ 2 * L * dinv := by
      rw [abs_mul]
      exact mul_le_mul hz (hd j) (abs_nonneg _) (le_trans (abs_nonneg _) hz)
    linarith [neg_abs_le (z * d j)]
  linarith

/-! ### the configuration -/

/-- extension of a vector on `Fin J` by `0` -/
noncomputable def ext (v : Fin J → ℝ) (j : ℕ) : ℝ := if h : j < J then v ⟨j, h⟩ else 0

/-- real cumulative counts -/
noncomputable def Kr (k : Fin J → ℝ) (j : ℕ) : ℝ := ∑ j' ∈ Finset.range j, ext k j'

/-- the configuration, indexed by `ℕ` -/
noncomputable def coreZn (D : Measure ℝ) (α : Fin J → ℝ) (N : ℕ) (U : ℝ) (k : Fin J → ℝ)
    (i : ℕ) : ℝ :=
  if i < N then qf D ((U + i) / N) else
    ∑ j ∈ Finset.range J, if Kr k j ≤ (i : ℝ) - N ∧ (i : ℝ) - N < Kr k (j + 1) then ext α j else 0

/-- the configuration -/
noncomputable def coreZ (m : ℕ) (D : Measure ℝ) (α : Fin J → ℝ) (N : ℕ) (U : ℝ)
    (k : Fin J → ℝ) : Fin m → ℝ := fun i => coreZn D α N U k i

/-- **the two blocks of the configuration** -/
theorem sum_coreZ {M : Type*} [AddCommMonoid M] (F : ℝ → M) {m m0 N : ℕ} (D : Measure ℝ)
    (α : Fin J → ℝ) (U : ℝ) (κ : Kt J m0) (hN : N ≤ m) (hsum : ∑ j, (κ j : ℕ) = m - N) :
    ∑ i, F (coreZ m D α N U (vec κ) i) =
      ∑ k ∈ Finset.range N, F (qf D ((U + k) / N)) + ∑ j, (κ j : ℕ) • F (α j) := by
  set kn : ℕ → ℕ := fun j => if h : j < J then (κ ⟨j, h⟩ : ℕ) else 0 with hkn
  have hext : ∀ j, ext (vec κ) j = (kn j : ℝ) := by
    intro j
    by_cases h : j < J
    · simp [ext, h, hkn, vec]
    · simp [ext, h, hkn]
  have hK : ∀ j, Kr (vec κ) j = (Kc kn j : ℝ) := by
    intro j; simp only [Kr, Kc, hext]; push_cast; rfl
  have hKJ : Kc kn J = m - N := by
    rw [← hsum, Kc]
    rw [← Fin.sum_univ_eq_sum_range kn J]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hkn, j.isLt]
  have hslot : ∀ x : ℕ, coreZn D α N U (vec κ) (N + x) = slot kn (ext α) J x := by
    intro x
    unfold coreZn slot
    rw [if_neg (by omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : ((N + x : ℕ) : ℝ) - N = (x : ℝ) := by push_cast; ring
    rw [hc, hK, hK]
    simp only [Nat.cast_le, Nat.cast_lt]
  have e1 : ∑ i, F (coreZ m D α N U (vec κ) i) =
      ∑ i ∈ Finset.range m, F (coreZn D α N U (vec κ) i) :=
    Fin.sum_univ_eq_sum_range (fun i => F (coreZn D α N U (vec κ) i)) m
  rw [e1, show m = N + Kc kn J by omega, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : i < N := Finset.mem_range.1 hi
    simp [coreZn, this]
  · simp_rw [hslot]
    rw [sum_slots, ← Fin.sum_univ_eq_sum_range (fun j => kn j • F (ext α j)) J]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hkn, ext, j.isLt]

end MixSO
