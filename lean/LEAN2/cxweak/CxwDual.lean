/-
CxwDual: the dual half of Certificate 1 of dep:cxmin:weak (cxweak, 11 Dec 2026).

(a) Label dep:cxmin:weak, proof "Certificate 1" + Lemma "Non-existence certificate"
(APPROACH/proofs/dep.tex): levels t1 = 43/40, t2 = 23/20, weights (4/7, 3/7),
H(s) = (4/7)(s - t1)_+ + (3/7)(s - t2)_+, and the piecewise linear dual ψ with the values of the
document's table (1680 ψ(i/80), i = 0..80), which satisfies ψ(x1)+ψ(x2)+ψ(x3) ≤ H(x1+x2+x3) on
[0,1]^3; hence for every coupling of a law supported in [0,1]:
  (4/7) E(S - t1)_+ + (3/7) E(S - t2)_+ ≥ 3 ∫ ψ dF.
And the values D = 3 ∫ ψ dF = 1421/64000, 3 ∫ ψ dF_η = 1421/64000 - 3η/20.

(b) Lean objects.
* `dualValue y` (copied from codex2/B/dep_cxmin_weak.lean, with its proof `continuous_dual`):
  1680 ψ(y/80), the piecewise affine interpolation of the document's table (breakpoints at
  19, 22, 28, 32, 35; checked against the table: slopes 12 on [0,19], 0 on [19,22], 12 on [22,28],
  21 on [28,32], 0 on [32,35], 12 on [35,80], values -332 at 0, -104 at 19, 52 at 32, 592 at 80).
* `psi x = dualValue (80 * clamp01 x) / 1680`: ψ on [0,1]; outside [0,1] it is frozen at the end
  values (immaterial: every law here lives on [0,1]; this makes ψ bounded).
* `stopLoss P Y t = ∫ (Y0+Y1+Y2 - t)_+ dP` (DepStrongAtomless, as in cxstrong);
  `CouplingF P Fm Y`: three measurable maps with law Fm (DepStrongII, as in cxstrong).
Main results: `dual_pointwise`, `lower_bound` (any probability space, any law on [0,1]),
`int_psi_Fw`, `int_psi_Feta`.

(c) Differences: none (the document checks the vertex inequality at grid triples and invokes a
vertex lemma; here the inequality is proved directly on the whole cube, by codex2/B).
-/
import CxwLaws

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section
namespace CxwDual
open DepStrong DepStrongAtomless DepStrongII CxwEngine CxwLaws

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

/-- 1680 ψ(y/80): the piecewise affine interpolation of the document's table -/
def dualValue (x : ℝ) : ℝ :=
  if x ≤ 19 then 12 * x - 332
  else if x ≤ 22 then -104
  else if x ≤ 28 then 12 * x - 368
  else if x ≤ 32 then 21 * x - 620
  else if x ≤ 35 then 52
  else 12 * x - 368

/-- the pointwise dual inequality on the cube, scaled (codex2/B/dep_cxmin_weak.lean) -/
theorem continuous_dual (x y z : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 80) (hy : y ∈ Set.Icc (0 : ℝ) 80)
    (hz : z ∈ Set.Icc (0 : ℝ) 80) :
    dualValue x + dualValue y + dualValue z ≤
      12 * max (x + y + z - 86) 0 + 9 * max (x + y + z - 92) 0 := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hz0, hz1⟩ := hz
  let S := x + y + z
  let R := 12 * max (S - 86) 0 + 9 * max (S - 92) 0
  change dualValue x + dualValue y + dualValue z ≤ R
  have r₀ : 0 ≤ R := by
    dsimp [R]
    linarith [le_max_right (S - 86) 0, le_max_right (S - 92) 0]
  have r₁ : 12 * (x + y + z - 86) ≤ R := by
    dsimp [R, S]
    linarith [le_max_left (x + y + z - 86) 0, le_max_right (x + y + z - 92) 0]
  have r₂ : 12 * (x + y + z - 86) + 9 * (x + y + z - 92) ≤ R := by
    dsimp [R, S]
    linarith [le_max_left (x + y + z - 86) 0, le_max_left (x + y + z - 92) 0]
  simp only [dualValue]
  split_ifs <;> linarith

/-- the dual function ψ -/
def psi (x : ℝ) : ℝ := dualValue (80 * clamp01 x) / 1680

theorem psi_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : psi x = dualValue (80 * x) / 1680 := by
  rw [psi, c_id hx.1 hx.2]

theorem measurable_dualValue : Measurable dualValue := by
  have e : dualValue = fun x => if x ≤ 19 then 12 * x - 332
      else if x ≤ 22 then -104
      else if x ≤ 28 then 12 * x - 368
      else if x ≤ 32 then 21 * x - 620
      else if x ≤ 35 then 52
      else 12 * x - 368 := rfl
  rw [e]
  refine Measurable.ite measurableSet_Iic (by fun_prop) ?_
  refine Measurable.ite measurableSet_Iic (by fun_prop) ?_
  refine Measurable.ite measurableSet_Iic (by fun_prop) ?_
  refine Measurable.ite measurableSet_Iic (by fun_prop) ?_
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

theorem continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

theorem measurable_psi : Measurable psi :=
  (measurable_dualValue.comp (continuous_clamp01.measurable.const_mul 80)).div_const 1680

theorem psi_bound (x : ℝ) : |psi x| ≤ 1 := by
  obtain ⟨c0, c1⟩ := clamp_mem x
  have h0 : 0 ≤ 80 * clamp01 x := by linarith
  have h1 : 80 * clamp01 x ≤ 80 := by linarith
  have : |dualValue (80 * clamp01 x)| ≤ 1680 := by
    simp only [dualValue]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  rw [psi, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1680), div_le_one (by norm_num)]
  exact this

/-- ψ(x1)+ψ(x2)+ψ(x3) ≤ H(x1+x2+x3) on [0,1]^3 -/
theorem dual_pointwise {x1 x2 x3 : ℝ} (h1 : x1 ∈ Icc (0:ℝ) 1) (h2 : x2 ∈ Icc (0:ℝ) 1)
    (h3 : x3 ∈ Icc (0:ℝ) 1) :
    psi x1 + psi x2 + psi x3 ≤
      4/7 * stop (43/40) (x1 + x2 + x3) + 3/7 * stop (23/20) (x1 + x2 + x3) := by
  rw [psi_eq h1, psi_eq h2, psi_eq h3]
  have := continuous_dual (80 * x1) (80 * x2) (80 * x3) ⟨by linarith [h1.1], by linarith [h1.2]⟩
    ⟨by linarith [h2.1], by linarith [h2.2]⟩ ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have e1 : max (80 * x1 + 80 * x2 + 80 * x3 - 86) 0 = 80 * stop (43/40) (x1 + x2 + x3) := by
    unfold stop
    rcases le_total (x1 + x2 + x3) (43/40) with h | h
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have e2 : max (80 * x1 + 80 * x2 + 80 * x3 - 92) 0 = 80 * stop (23/20) (x1 + x2 + x3) := by
    unfold stop
    rcases le_total (x1 + x2 + x3) (23/20) with h | h
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  rw [e1, e2] at this
  linarith

/-! ### the lower bound for every coupling -/

section lower
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem stop_abs_le (t s : ℝ) : |stop t s| ≤ |s| + |t| := by
  unfold stop
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · linarith [le_abs_self s, neg_abs_le t]
  · positivity

theorem integrable_stop_of_supp {Y : Fin 3 → Ω → ℝ} (hYm : ∀ c, Measurable (Y c))
    (hYs : ∀ c, ∀ᵐ ω ∂P, Y c ω ∈ Icc (0:ℝ) 1) (t : ℝ) :
    Integrable (fun ω => stop t (Y 0 ω + Y 1 ω + Y 2 ω)) P := by
  refine Integrable.of_bound (C := 3 + |t|)
    ((((hYm 0).add (hYm 1)).add (hYm 2)).sub_const t |>.max measurable_const).aestronglyMeasurable ?_
  filter_upwards [hYs 0, hYs 1, hYs 2] with ω h0 h1 h2
  rw [Real.norm_eq_abs]
  refine (stop_abs_le t _).trans ?_
  rw [abs_of_nonneg (by linarith [h0.1, h1.1, h2.1])]
  linarith [h0.2, h1.2, h2.2]

/-- the lower bound of the non-existence certificate: every coupling of a law on [0,1] -/
theorem lower_bound {Fm : Measure ℝ} [IsProbabilityMeasure Fm]
    (hsupp : ∀ᵐ x ∂Fm, x ∈ Icc (0:ℝ) 1) {Y : Fin 3 → Ω → ℝ} (hY : CouplingF P Fm Y) :
    3 * ∫ x, psi x ∂Fm ≤ 4/7 * stopLoss P Y (43/40) + 3/7 * stopLoss P Y (23/20) := by
  have hYm : ∀ c, Measurable (Y c) := fun c => (hY c).1
  have hYs : ∀ c, ∀ᵐ ω ∂P, Y c ω ∈ Icc (0:ℝ) 1 := fun c =>
    ae_of_ae_map (hYm c).aemeasurable (by rw [(hY c).2]; exact hsupp)
  have hpsiY : ∀ c, ∫ ω, psi (Y c ω) ∂P = ∫ x, psi x ∂Fm := by
    intro c
    rw [← (hY c).2, integral_map (hYm c).aemeasurable measurable_psi.aestronglyMeasurable]
  have hpi : ∀ c, Integrable (fun ω => psi (Y c ω)) P := fun c =>
    Integrable.of_bound (measurable_psi.comp (hYm c)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact psi_bound _)
  have i1 := integrable_stop_of_supp hYm hYs (43/40)
  have i2 := integrable_stop_of_supp hYm hYs (23/20)
  unfold stopLoss
  have e : 4/7 * ∫ ω, stop (43/40) (Y 0 ω + Y 1 ω + Y 2 ω) ∂P +
      3/7 * ∫ ω, stop (23/20) (Y 0 ω + Y 1 ω + Y 2 ω) ∂P =
      ∫ ω, (4/7 * stop (43/40) (Y 0 ω + Y 1 ω + Y 2 ω) +
        3/7 * stop (23/20) (Y 0 ω + Y 1 ω + Y 2 ω)) ∂P := by
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  rw [e]
  have hsum : ∫ ω, (psi (Y 0 ω) + psi (Y 1 ω) + psi (Y 2 ω)) ∂P = 3 * ∫ x, psi x ∂Fm := by
    rw [integral_add (f := fun ω => psi (Y 0 ω) + psi (Y 1 ω)) ((hpi 0).add (hpi 1)) (hpi 2),
      integral_add (hpi 0) (hpi 1), hpsiY 0,
      hpsiY 1, hpsiY 2]
    ring
  rw [← hsum]
  apply integral_mono_ae (((hpi 0).add (hpi 1)).add (hpi 2))
    ((i1.const_mul _).add (i2.const_mul _))
  filter_upwards [hYs 0, hYs 1, hYs 2] with ω h0 h1 h2
  exact dual_pointwise h0 h1 h2

end lower

/-! ### the values 3 ∫ ψ dF and 3 ∫ ψ dF_η -/

theorem psi_ii (a b : ℝ) : IntervalIntegrable psi volume a b := by
  constructor <;>
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne measurable_psi.aestronglyMeasurable
      (M := 1) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact psi_bound x)

theorem psi_piece {a b α β : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, psi x = α + β * x) :
    ∫ x in a..b, psi x = α * (b - a) + β * ((b ^ 2 - a ^ 2) / 2) := by
  rw [intervalIntegral.integral_congr (g := fun x => α + β * x)
    (fun x hx => h x (by rwa [uIcc_of_le hab] at hx)), integral_affine]

theorem piece_formula {a b α β : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∀ y, 80 * a ≤ y → y ≤ 80 * b → dualValue y / 1680 = α + β * (y / 80)) :
    ∀ x ∈ Icc a b, psi x = α + β * x := by
  intro x hx
  rw [psi_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩, h (80 * x) (by linarith [hx.1])
    (by linarith [hx.2])]
  ring

theorem int_lower : ∫ x in (0:ℝ)..(2/5), psi x = -2411/67200 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (psi_ii 0 (19/80)) (psi_ii _ (2/5)),
    ← intervalIntegral.integral_add_adjacent_intervals (psi_ii (19/80) (22/80)) (psi_ii _ (2/5)),
    ← intervalIntegral.integral_add_adjacent_intervals (psi_ii (22/80) (28/80)) (psi_ii _ (2/5))]
  rw [psi_piece (α := -332/1680) (β := 960/1680) (by norm_num) (piece_formula le_rfl (by norm_num)
      (fun y h1 h2 => by simp only [dualValue]; split_ifs <;> linarith)),
    psi_piece (α := -104/1680) (β := 0) (by norm_num) (piece_formula (by norm_num) (by norm_num)
      (fun y h1 h2 => by simp only [dualValue]; split_ifs <;> linarith)),
    psi_piece (α := -368/1680) (β := 960/1680) (by norm_num) (piece_formula (by norm_num)
      (by norm_num) (fun y h1 h2 => by simp only [dualValue]; split_ifs <;> linarith)),
    psi_piece (α := -620/1680) (β := 1) (by norm_num) (piece_formula (by norm_num) (by norm_num)
      (fun y h1 h2 => by simp only [dualValue]; split_ifs <;> linarith))]
  norm_num

theorem int_upper : ∫ x in (2/5:ℝ)..1, psi x = 2441/22400 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (psi_ii (2/5) (35/80)) (psi_ii _ 1)]
  rw [psi_piece (α := 52/1680) (β := 0) (by norm_num) (piece_formula (by norm_num) (by norm_num)
      (fun y h1 h2 => by simp only [dualValue]; split_ifs <;> linarith)),
    psi_piece (α := -368/1680) (β := 960/1680) (by norm_num) (piece_formula (by norm_num)
      le_rfl (fun y h1 h2 => by simp only [dualValue]; split_ifs <;> linarith))]
  norm_num

theorem psi_two_fifths : psi (2/5) = 13/420 := by
  rw [psi_eq ⟨by norm_num, by norm_num⟩]; simp only [dualValue]; norm_num

theorem integrable_psi_unif (a b : ℝ) : Integrable psi (unif a b) :=
  (Measure.integrableOn_of_bounded measure_Icc_lt_top.ne measurable_psi.aestronglyMeasurable
    (M := 1) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact psi_bound x)).smul_measure
    ENNReal.ofReal_ne_top

theorem integrable_psi_dirac (a : ℝ) : Integrable psi (Measure.dirac a) :=
  Integrable.of_bound measurable_psi.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact psi_bound x)

theorem integral_psi_unif {a b : ℝ} (hab : a < b) :
    ∫ x, psi x ∂(unif a b) = 1 / (b - a) * ∫ x in a..b, psi x := by
  rw [unif, integral_smul_measure, ENNReal.toReal_ofReal (by
    have : 0 < b - a := by linarith
    positivity), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
    smul_eq_mul]

theorem int_psi_Fw : 3 * ∫ x, psi x ∂Fw = 1421/64000 := by
  rw [Fw, integral_add_measure ((integrable_psi_dirac _).smul_measure ENNReal.ofReal_ne_top)
    ((((integrable_psi_unif _ _).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_psi_unif _ _).smul_measure ENNReal.ofReal_ne_top)).smul_measure
      ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_add_measure ((integrable_psi_unif _ _).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_psi_unif _ _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_psi_unif (by norm_num), integral_psi_unif (by norm_num), int_lower, int_upper,
    psi_two_fifths]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem int_atom {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/500) :
    ∫ x in (2/5 - η/2)..(2/5 + η/2), psi x = η * (13/420 - η/8) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (psi_ii (2/5 - η/2) (2/5))
    (psi_ii _ (2/5 + η/2))]
  rw [psi_piece (α := -620/1680) (β := 1) (by linarith) (piece_formula (by linarith)
      (by norm_num) (fun y h1 h2 => by simp only [dualValue]; split_ifs <;> linarith)),
    psi_piece (α := 52/1680) (β := 0) (by linarith) (piece_formula (by norm_num)
      (by linarith) (fun y h1 h2 => by simp only [dualValue]; split_ifs <;> linarith))]
  ring

theorem int_psi_Feta {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/500) :
    3 * ∫ x, psi x ∂(Feta η) = 1421/64000 - 3 * η / 20 := by
  rw [Feta, integral_add_measure ((integrable_psi_unif _ _).smul_measure ENNReal.ofReal_ne_top)
    ((((integrable_psi_unif _ _).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_psi_unif _ _).smul_measure ENNReal.ofReal_ne_top)).smul_measure
      ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_add_measure ((integrable_psi_unif _ _).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_psi_unif _ _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_psi_unif (a := 2/5 - η/2) (b := 2/5 + η/2) (by linarith),
    integral_psi_unif (by norm_num), integral_psi_unif (by norm_num), int_lower, int_upper,
    int_atom hη hη1]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  field_simp
  ring

end CxwDual

#print axioms CxwDual.dual_pointwise
#print axioms CxwDual.lower_bound
#print axioms CxwDual.int_psi_Fw
#print axioms CxwDual.int_psi_Feta
