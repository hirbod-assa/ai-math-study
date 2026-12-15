/-
CxwLaws: the laws F and F_η of dep:cxmin:weak (cxweak, 11 Dec 2026).

(a) Label dep:cxmin:weak (APPROACH/claims/dep.tex). The laws in the statement:
  F   = (2/5) δ_{2/5} + (3/5) [ (7/10) U[0,2/5] + (3/10) U[2/5,1] ],
  F_η = the law obtained by replacing the atom by (2/5) U[2/5 - η/2, 2/5 + η/2],
and the claim "F_η has a unimodal density, positive exactly on (0,1)".

(b) Lean definitions against the document.
* `unif a b = ofReal (1/(b-a)) • volume.restrict (Icc a b)`: U[a,b], the uniform law on [a,b].
* `Fw` and `Feta η`: literally the two mixtures above (the coefficients are `ENNReal.ofReal` of
  the document's numbers).
* `dens η`: the density of F_η, the sum of the three uniform densities on open intervals:
  2/(5η) on (2/5-η/2, 2/5+η/2), 21/20 on (0,2/5), 3/10 on (2/5,1). Its values on the successive
  intervals are those of the document's proof (21/20, 21/20 + 2/(5η), 3/10 + 2/(5η), 3/10).
* unimodal (document: "f nondecreasing on (essinf F, m) and nonincreasing on (m, esssup F)"):
  `MonotoneOn (dens η) (Ioo 0 (2/5))` and `AntitoneOn (dens η) (Ioo (2/5) 1)`, with m = 2/5;
  essinf F_η = 0 and esssup F_η = 1 are proved in distribution-function form
  (`cdf (Feta η) x = 0 ↔ x ≤ 0`, `cdf (Feta η) x = 1 ↔ 1 ≤ x`).
* "positive exactly on (0,1)": `0 < dens η x ↔ x ∈ Ioo 0 1`.
Main results: `Feta_eq_withDensity`, `dens_pos_iff`, `dens_unimodal`, `cdf_Feta_eq_zero_iff`,
`cdf_Feta_eq_one_iff`, distribution functions `Fw_Iic`, `Feta_Iic`, probability laws, supports in
[0,1], and `map_eq_of_cdf` (a law is determined by its distribution function).

(c) Differences: none. (A density is defined up to null sets; the statement is proved for the
explicit representative `dens η`, which is the one in the document's proof.)
-/
import CxwEngine

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section
namespace CxwLaws
open DepStrongII CxwEngine

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

/-- the uniform law U[a,b] -/
def unif (a b : ℝ) : Measure ℝ := ENNReal.ofReal (1 / (b - a)) • volume.restrict (Icc a b)

/-- F = (2/5) δ_{2/5} + (3/5) [ (7/10) U[0,2/5] + (3/10) U[2/5,1] ] -/
def Fw : Measure ℝ :=
  ENNReal.ofReal (2/5) • Measure.dirac (2/5) +
    ENNReal.ofReal (3/5) • (ENNReal.ofReal (7/10) • unif 0 (2/5) + ENNReal.ofReal (3/10) • unif (2/5) 1)

/-- F_η: the atom replaced by (2/5) U[2/5 - η/2, 2/5 + η/2] -/
def Feta (η : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2/5) • unif (2/5 - η/2) (2/5 + η/2) +
    ENNReal.ofReal (3/5) • (ENNReal.ofReal (7/10) • unif 0 (2/5) + ENNReal.ofReal (3/10) • unif (2/5) 1)

/-- distribution function of F -/
def cdfW (x : ℝ) : ℝ :=
  2/5 * (if 2/5 ≤ x then 1 else 0) +
    3/5 * (7/10 * clamp01 ((x - 0) / (2/5 - 0)) + 3/10 * clamp01 ((x - 2/5) / (1 - 2/5)))

/-- distribution function of F_η -/
def cdfEta (η x : ℝ) : ℝ :=
  2/5 * clamp01 ((x - (2/5 - η/2)) / ((2/5 + η/2) - (2/5 - η/2))) +
    3/5 * (7/10 * clamp01 ((x - 0) / (2/5 - 0)) + 3/10 * clamp01 ((x - 2/5) / (1 - 2/5)))

theorem unif_Iic {a b : ℝ} (hab : a < b) (x : ℝ) :
    unif a b (Iic x) = ENNReal.ofReal (clamp01 ((x - a) / (b - a))) := by
  have hba : 0 < b - a := by linarith
  rw [unif, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  rcases lt_or_ge x a with h | h
  · rw [show Iic x ∩ Icc a b = ∅ by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith]
    rw [measure_empty, mul_zero, c_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)]
    simp
  rcases le_or_gt b x with h' | h'
  · rw [show Iic x ∩ Icc a b = Icc a b by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · exact fun h => h.2
      · intro h2; exact ⟨by linarith [h2.2], h2⟩]
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
      c_one (by rw [le_div_iff₀ hba]; linarith)]
    congr 1; field_simp
  · rw [show Iic x ∩ Icc a b = Icc a x by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · intro h2; exact ⟨h2.2.1, h2.1⟩
      · intro h2; exact ⟨h2.2, h2.1, by linarith [h2.2]⟩]
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
      c_id (div_nonneg (by linarith) hba.le) (by rw [div_le_one hba]; linarith)]
    congr 1; field_simp

theorem unif_univ {a b : ℝ} (hab : a < b) : unif a b univ = 1 := by
  have hba : 0 < b - a := by linarith
  rw [unif, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    smul_eq_mul, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / (b - a) * (b - a) = 1 by field_simp]; simp

theorem unif_compl {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : unif a b (Icc 0 1)ᶜ = 0 := by
  rw [unif, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc.compl]
  rw [show (Icc (0:ℝ) 1)ᶜ ∩ Icc a b = ∅ by
    ext y; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3⟩; exact h1 ⟨by linarith, by linarith⟩]
  simp

theorem dirac_Iic (c x : ℝ) : Measure.dirac c (Iic x) = ENNReal.ofReal (if c ≤ x then 1 else 0) := by
  rw [Measure.dirac_apply' c measurableSet_Iic]
  by_cases h : c ≤ x
  · simp [h]
  · simp [h]

theorem mix_ofReal {a b c d e u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ENNReal.ofReal a * ENNReal.ofReal d +
        ENNReal.ofReal b * (ENNReal.ofReal c * ENNReal.ofReal u + ENNReal.ofReal e * ENNReal.ofReal v) =
      ENNReal.ofReal (a * d + b * (c * u + e * v)) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul he,
    ← ENNReal.ofReal_add (mul_nonneg hc hu) (mul_nonneg he hv), ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha hd) (mul_nonneg hb (add_nonneg (mul_nonneg hc hu)
      (mul_nonneg he hv)))]

theorem ite_nonneg' (p : Prop) [Decidable p] : (0:ℝ) ≤ if p then 1 else 0 := by
  split_ifs <;> norm_num

theorem Fw_Iic (x : ℝ) : Fw (Iic x) = ENNReal.ofReal (cdfW x) := by
  simp only [Fw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [unif_Iic (by norm_num), unif_Iic (by norm_num), dirac_Iic,
    mix_ofReal (by norm_num) (by norm_num) (by norm_num) (ite_nonneg' _) (by norm_num)
      (clamp_mem _).1 (clamp_mem _).1]
  rfl

theorem Feta_Iic {η : ℝ} (hη : 0 < η) (x : ℝ) : Feta η (Iic x) = ENNReal.ofReal (cdfEta η x) := by
  simp only [Feta, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [unif_Iic (a := 2/5 - η/2) (b := 2/5 + η/2) (by linarith), unif_Iic (by norm_num),
    unif_Iic (by norm_num),
    mix_ofReal (by norm_num) (by norm_num) (by norm_num) (clamp_mem _).1 (by norm_num)
      (clamp_mem _).1 (clamp_mem _).1]
  rfl

theorem Fw_univ : Fw univ = 1 := by
  simp only [Fw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [unif_univ (by norm_num), unif_univ (by norm_num), measure_univ, ← ENNReal.ofReal_one,
    mix_ofReal (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  norm_num

instance : IsProbabilityMeasure Fw := ⟨Fw_univ⟩

theorem Feta_prob {η : ℝ} (hη : 0 < η) : IsProbabilityMeasure (Feta η) := by
  constructor
  simp only [Feta, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [unif_univ (a := 2/5 - η/2) (b := 2/5 + η/2) (by linarith), unif_univ (by norm_num),
    unif_univ (by norm_num),
    ← ENNReal.ofReal_one,
    mix_ofReal (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  norm_num

theorem Fw_supp : ∀ᵐ x ∂Fw, x ∈ Icc (0:ℝ) 1 := by
  rw [ae_iff]
  change Fw (Icc (0:ℝ) 1)ᶜ = 0
  simp only [Fw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [unif_compl (le_refl _) (by norm_num), unif_compl (by norm_num) (le_refl _),
    Measure.dirac_apply' _ measurableSet_Icc.compl,
    indicator_of_notMem (show (2/5:ℝ) ∉ (Icc (0:ℝ) 1)ᶜ by
      simp only [mem_compl_iff, not_not]; constructor <;> norm_num)]
  simp

theorem Feta_supp {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/500) : ∀ᵐ x ∂(Feta η), x ∈ Icc (0:ℝ) 1 := by
  rw [ae_iff]
  change Feta η (Icc (0:ℝ) 1)ᶜ = 0
  simp only [Feta, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [unif_compl (le_refl _) (by norm_num), unif_compl (by norm_num) (le_refl _),
    unif_compl (by linarith) (by linarith)]
  simp

/-- a law on ℝ is determined by its distribution function -/
theorem map_eq_of_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fm : Measure ℝ} [IsFiniteMeasure Fm] {X : Ω → ℝ} (hX : Measurable X) (g : ℝ → ℝ)
    (hF : ∀ x, Fm (Iic x) = ENNReal.ofReal (g x)) (hP : ∀ x, P.real {ω | X ω ≤ x} = g x) :
    P.map X = Fm := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hX measurableSet_Iic, hF, ← hP, ofReal_measureReal]
  rfl

/-! ### the density of F_η -/

/-- the density of F_η (sum of the three uniform densities on open intervals) -/
def dens (η x : ℝ) : ℝ :=
  (if 2/5 - η/2 < x ∧ x < 2/5 + η/2 then 2 / (5 * η) else 0) +
    (if 0 < x ∧ x < 2/5 then 21/20 else 0) + (if 2/5 < x ∧ x < 1 then 3/10 else 0)

theorem Feta_eq_withDensity {η : ℝ} (hη : 0 < η) :
    Feta η = volume.withDensity (fun x => ENNReal.ofReal (dens η x)) := by
  have hc : (0:ℝ) ≤ 2 / (5 * η) := div_nonneg (by norm_num) (by linarith)
  have e : (fun x => ENNReal.ofReal (dens η x)) =
      (Ioo (2/5 - η/2) (2/5 + η/2)).indicator (fun _ => ENNReal.ofReal (2 / (5 * η))) +
      (Ioo 0 (2/5)).indicator (fun _ => ENNReal.ofReal (21/20)) +
      (Ioo (2/5) 1).indicator (fun _ => ENNReal.ofReal (3/10)) := by
    funext x
    simp only [dens, Pi.add_apply, indicator_apply, mem_Ioo]
    rw [ENNReal.ofReal_add (add_nonneg (by split_ifs <;> simp [hc]) (by split_ifs <;> norm_num))
        (by split_ifs <;> norm_num),
      ENNReal.ofReal_add (by split_ifs <;> simp [hc]) (by split_ifs <;> norm_num)]
    congr 1; congr 1
    all_goals split_ifs <;> simp
  rw [e, withDensity_add_left ((measurable_const.indicator measurableSet_Ioo).add
      (measurable_const.indicator measurableSet_Ioo)),
    withDensity_add_left (measurable_const.indicator measurableSet_Ioo),
    withDensity_indicator measurableSet_Ioo, withDensity_indicator measurableSet_Ioo,
    withDensity_indicator measurableSet_Ioo, withDensity_const, withDensity_const,
    withDensity_const, Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0:ℝ)) (b := 2/5)),
    Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (2/5:ℝ)) (b := 1))]
  simp only [Feta, unif, smul_add, smul_smul]
  rw [add_assoc]
  congr 2
  · rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; field_simp; ring
  · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num

theorem clamp_pos {y : ℝ} (hy : 0 < y) : 0 < clamp01 y := by
  unfold clamp01; exact lt_max_of_lt_right (lt_min hy one_pos)

theorem clamp_lt_one {y : ℝ} (hy : y < 1) : clamp01 y < 1 := by
  unfold clamp01; exact max_lt one_pos (min_lt_of_left_lt hy)

section dens
variable {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/500)
include hη hη1

theorem dens_nonneg (x : ℝ) : 0 ≤ dens η x := by
  have hc : (0:ℝ) ≤ 2 / (5 * η) := div_nonneg (by norm_num) (by linarith)
  unfold dens
  split_ifs <;> linarith

/-- positive exactly on (0,1) -/
theorem dens_pos_iff (x : ℝ) : 0 < dens η x ↔ x ∈ Ioo (0:ℝ) 1 := by
  have hc : (0:ℝ) < 2 / (5 * η) := div_pos (by norm_num) (by linarith)
  constructor
  · intro h
    by_contra hx
    simp only [mem_Ioo, not_and_or, not_lt] at hx
    unfold dens at h
    rw [if_neg, if_neg, if_neg] at h
    · linarith
    all_goals rintro ⟨h1, h2⟩; rcases hx with h3 | h3 <;> linarith
  · intro hx
    unfold dens
    rcases lt_trichotomy x (2/5) with h | h | h
    · rw [if_pos (show 0 < x ∧ x < 2/5 from ⟨hx.1, h⟩)]
      have := dens_nonneg hη hη1 x
      split_ifs <;> linarith
    · rw [if_pos (show 2/5 - η/2 < x ∧ x < 2/5 + η/2 from ⟨by linarith, by linarith⟩)]
      split_ifs <;> linarith
    · rw [if_pos (show 2/5 < x ∧ x < 1 from ⟨h, hx.2⟩)]
      split_ifs <;> linarith

theorem dens_zero_of (x : ℝ) (hx : x ∉ Ioo (0:ℝ) 1) : dens η x = 0 :=
  le_antisymm (not_lt.1 fun h => hx ((dens_pos_iff hη hη1 x).1 h)) (dens_nonneg hη hη1 x)

/-- unimodal with mode 2/5: nondecreasing on (0, 2/5), nonincreasing on (2/5, 1) -/
theorem dens_unimodal :
    MonotoneOn (dens η) (Ioo 0 (2/5)) ∧ AntitoneOn (dens η) (Ioo (2/5) 1) := by
  have hc : (0:ℝ) ≤ 2 / (5 * η) := div_nonneg (by norm_num) (by linarith)
  have e1 : ∀ x ∈ Ioo (0:ℝ) (2/5),
      dens η x = 21/20 + (if 2/5 - η/2 < x then 2 / (5 * η) else 0) := by
    intro x hx
    unfold dens
    rw [if_pos (show 0 < x ∧ x < 2/5 from ⟨hx.1, hx.2⟩),
      if_neg (show ¬ (2/5 < x ∧ x < 1) by rintro ⟨h, _⟩; linarith [hx.2])]
    by_cases h : 2/5 - η/2 < x
    · rw [if_pos (show 2/5 - η/2 < x ∧ x < 2/5 + η/2 from ⟨h, by linarith [hx.2]⟩), if_pos h]; ring
    · rw [if_neg (show ¬ (2/5 - η/2 < x ∧ x < 2/5 + η/2) from fun h' => h h'.1), if_neg h]; ring
  have e2 : ∀ x ∈ Ioo (2/5:ℝ) 1,
      dens η x = 3/10 + (if x < 2/5 + η/2 then 2 / (5 * η) else 0) := by
    intro x hx
    unfold dens
    rw [if_pos (show 2/5 < x ∧ x < 1 from ⟨hx.1, hx.2⟩),
      if_neg (show ¬ (0 < x ∧ x < 2/5) by rintro ⟨_, h⟩; linarith [hx.1])]
    by_cases h : x < 2/5 + η/2
    · rw [if_pos (show 2/5 - η/2 < x ∧ x < 2/5 + η/2 from ⟨by linarith [hx.1], h⟩), if_pos h]; ring
    · rw [if_neg (show ¬ (2/5 - η/2 < x ∧ x < 2/5 + η/2) from fun h' => h h'.2), if_neg h]; ring
  constructor
  · intro a ha b hb hab
    rw [e1 a ha, e1 b hb]
    split_ifs <;> linarith
  · intro a ha b hb hab
    rw [e2 a ha, e2 b hb]
    split_ifs <;> linarith

theorem cdf_Feta (x : ℝ) : cdf (Feta η) x = cdfEta η x := by
  haveI := Feta_prob hη
  rw [cdf_eq_real, measureReal_def, Feta_Iic hη, ENNReal.toReal_ofReal]
  unfold cdfEta
  have := clamp_mem ((x - (2/5 - η/2)) / ((2/5 + η/2) - (2/5 - η/2)))
  have := clamp_mem ((x - 0) / (2/5 - 0))
  have := clamp_mem ((x - 2/5) / (1 - 2/5))
  nlinarith

/-- essinf F_η = 0 (distribution-function form) -/
theorem cdf_Feta_eq_zero_iff (x : ℝ) : cdf (Feta η) x = 0 ↔ x ≤ 0 := by
  rw [cdf_Feta hη hη1]
  unfold cdfEta
  have k1 := clamp_mem ((x - (2/5 - η/2)) / ((2/5 + η/2) - (2/5 - η/2)))
  have k3 := clamp_mem ((x - 2/5) / (1 - 2/5))
  constructor
  · intro h
    by_contra hx
    push_neg at hx
    have := clamp_pos (show 0 < (x - 0) / (2/5 - 0) by apply div_pos <;> linarith)
    nlinarith
  · intro hx
    rw [c_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      c_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
      c_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
    ring

/-- esssup F_η = 1 (distribution-function form) -/
theorem cdf_Feta_eq_one_iff (x : ℝ) : cdf (Feta η) x = 1 ↔ 1 ≤ x := by
  rw [cdf_Feta hη hη1]
  unfold cdfEta
  have k1 := clamp_mem ((x - (2/5 - η/2)) / ((2/5 + η/2) - (2/5 - η/2)))
  have k2 := clamp_mem ((x - 0) / (2/5 - 0))
  constructor
  · intro h
    by_contra hx
    push_neg at hx
    have := clamp_lt_one (show (x - 2/5) / (1 - 2/5) < 1 by rw [div_lt_one (by norm_num)]; linarith)
    nlinarith
  · intro hx
    rw [c_one (by rw [le_div_iff₀ (by linarith)]; linarith),
      c_one (by rw [le_div_iff₀ (by norm_num)]; linarith),
      c_one (by rw [le_div_iff₀ (by norm_num)]; linarith)]
    ring

end dens

end CxwLaws

#print axioms CxwLaws.Fw_Iic
#print axioms CxwLaws.Feta_Iic
#print axioms CxwLaws.Feta_eq_withDensity
#print axioms CxwLaws.dens_pos_iff
#print axioms CxwLaws.dens_unimodal
#print axioms CxwLaws.cdf_Feta_eq_zero_iff
#print axioms CxwLaws.cdf_Feta_eq_one_iff
