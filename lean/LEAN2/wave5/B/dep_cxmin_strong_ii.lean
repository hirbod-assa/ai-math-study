/-
dep:cxmin:strong, part (ii), for laws F with a continuous distribution function, on an atomless space
(wave 5, group B, 11 Dec 2026).

Claim (dep.tex, current text): "(ii) Every law F with finite mean and W_1(F,D) < 1/48 has no cx-minimum in
S_3(F,F,F); explicit examples are laws with a density positive on a bounded interval, e.g. ..."
with W_1(F,G) = ∫ |F(x) - G(x)| dx (distribution functions) and S_3 the sums of three F-distributed variables
on an atomless probability space.

Lean definitions against the document:
* `D`, `Coupling`, `stopLoss` as in dep_cxmin_strong_atomless.lean; `Fm` a probability law on ℝ with finite
  mean (`Integrable id Fm`) and CONTINUOUS distribution function `cdf Fm`; `W1 Fm = ∫⁻ |cdf Fm - cdf D|`
  (a lintegral, so W1 < 1/48 includes finiteness); `CouplingF`: three measurable maps with law Fm.
* cx-minimum as before (∫ φ(S*) ≤ ∫ φ(S) for every convex φ).
Theorem `no_cx_minimum_F`: on every atomless probability space, if W1(F,D) < 1/48 then S_3(F,F,F) has no
cx-minimum.
Proof (the document's stability argument, made explicit): (backward) from any F-coupling Y build the D-coupling
X_c = gD(F(Y_c)) (gD a non-decreasing step quantile of D; F(Y_c) uniform by the probability integral transform)
with E|X_c - Y_c| = W1 (comonotone coupling, W1Comonotone); (forward) from the two cyclic D-couplings of part (i)
realised as functions of one uniform W, build F-couplings Y_c = Q_F(V_c) comonotone with X_c, again with
E|X_c - Y_c| = W1; stop-loss is 1-Lipschitz in each summand, so each stop-loss moves by at most 3 W1, and
1 - 6 W1 <= 3/4 + 6 W1 would force W1 >= 1/48.
Difference from the document: F is assumed to have a continuous distribution function (no atoms). This covers
the document's explicit examples (laws with a density), but not general F with atoms in the W1-ball
(SPECIALISED). Not checked: that the explicit example law has W1 < 1/48 (its formula is not instantiated).
-/
import dep_cxmin_strong_atomless
import CdfTransform
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section
namespace DepStrongII
open DepStrong DepStrongAtomless

set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### uniform masses -/

theorem unif_between {U : Ω → ℝ} (hU : Measurable U) (hmap : P.map U = volume.restrict (Ioo 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (s : Set ℝ) (hs : MeasurableSet s)
    (h1 : Ioo a b ⊆ s) (h2 : s ⊆ Icc a b) : P.real (U ⁻¹' s) = b - a := by
  rw [measureReal_def, ← Measure.map_apply hU hs, hmap, Measure.restrict_apply hs]
  have l : volume (Ioo a b) ≤ volume (s ∩ Ioo 0 1) := by
    apply measure_mono
    intro x hx; exact ⟨h1 hx, by linarith [hx.1], by linarith [hx.2]⟩
  have u : volume (s ∩ Ioo 0 1) ≤ volume (Icc a b) := measure_mono (inter_subset_left.trans h2)
  rw [Real.volume_Ioo] at l
  rw [Real.volume_Icc] at u
  rw [le_antisymm u l, ENNReal.toReal_ofReal (by linarith)]

theorem floor_mass (n : ℕ) (hn : 0 < n) {U : Ω → ℝ} (hU : Measurable U)
    (hmap : P.map U = volume.restrict (Ioo 0 1)) (k : ℕ) (hk : k < n) :
    P.real {ω | ⌊(n:ℝ) * U ω⌋₊ = k} = 1 / n := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hae : ∀ᵐ ω ∂P, U ω ∈ Ioo (0:ℝ) 1 := by
    apply ae_of_ae_map hU.aemeasurable; rw [hmap]; exact ae_restrict_mem measurableSet_Ioo
  have he : {ω | ⌊(n:ℝ) * U ω⌋₊ = k} =ᵐ[P] U ⁻¹' Ico ((k:ℝ)/n) ((k+1)/n) := by
    filter_upwards [hae] with ω hω
    simp only [eq_iff_iff]
    change ⌊(n:ℝ) * U ω⌋₊ = k ↔ U ω ∈ Ico ((k:ℝ)/n) ((k+1)/n)
    rw [Nat.floor_eq_iff (by nlinarith [hω.1]), mem_Ico, div_le_iff₀ hnr, lt_div_iff₀ hnr]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [measureReal_congr he]
  have hk' : (k:ℝ) + 1 ≤ n := by exact_mod_cast hk
  rw [unif_between hU hmap (by positivity) (by gcongr; linarith) ((div_le_one hnr).mpr hk')
    (Ico ((k:ℝ)/n) ((k+1)/n)) measurableSet_Ico Ioo_subset_Ico_self Ico_subset_Icc_self]
  field_simp; ring

/-! ### the step quantile of D -/

def idx (u : ℝ) : Fin 6 := ⟨min ⌊6 * u⌋₊ 5, by omega⟩

def gD (u : ℝ) : ℝ := A (idx u)

theorem A_mono : Monotone A := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [Fin.le_def] at h <;> norm_num [A]

theorem idx_mono : Monotone idx := by
  intro u v h
  show min ⌊6 * u⌋₊ 5 ≤ min ⌊6 * v⌋₊ 5
  exact min_le_min_right _ (Nat.floor_mono (by linarith))

theorem gD_mono : Monotone gD := A_mono.comp idx_mono

theorem gD_meas : Measurable gD := by
  have : gD = (fun k : ℕ => A ⟨min k 5, by omega⟩) ∘ (fun u : ℝ => ⌊6 * u⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp ((measurable_const.mul measurable_id).nat_floor)

/-- a variable with masses 1/6 at the six atoms has law D -/
theorem law_of_masses {X : Ω → ℝ} (hX : Measurable X) (h : ∀ i, P.real (X ⁻¹' {A i}) = 1/6) :
    P.map X = D := by
  classical
  have hae : ∀ᵐ ω ∂P, ∃ i, X ω = A i := by
    have hU : P.real (⋃ i, X ⁻¹' {A i}) = 1 := by
      rw [measureReal_iUnion_fintype]
      · simp [h]
      · intro i j hij
        exact Set.disjoint_left.mpr fun ω h1 h2 => hij (A_inj (h1.symm.trans h2))
      · intro i; exact hX (measurableSet_singleton _)
    have hm : MeasurableSet (⋃ i, X ⁻¹' {A i}) :=
      MeasurableSet.iUnion fun i => hX (measurableSet_singleton _)
    have h0 : P (⋃ i, X ⁻¹' {A i})ᶜ = 0 := by
      rw [measure_compl hm (measure_ne_top _ _), measure_univ, ← ofReal_measureReal, hU]; simp
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [mem_setOf_eq, not_exists] at hω
    simp only [mem_compl_iff, mem_iUnion, mem_preimage, mem_singleton_iff, not_exists]
    exact hω
  ext s hs
  rw [Measure.map_apply hX hs, D_apply, ← ofReal_measureReal]
  have key : P.real (X ⁻¹' s) = (1/6 : ℝ) * ∑ i : Fin 6, s.indicator 1 (A i) := by
    rw [← integral_indicator_one (hX hs)]
    have e : (X ⁻¹' s).indicator (1 : Ω → ℝ) =ᵐ[P]
        fun ω => ∑ i : Fin 6, s.indicator 1 (A i) * (X ⁻¹' {A i}).indicator 1 ω := by
      filter_upwards [hae] with ω ⟨i, hi⟩
      rw [Finset.sum_eq_single i]
      · simp [Set.indicator, hi]
      · intro b _ hb; simp [Set.indicator, hi, A_inj.ne (Ne.symm hb)]
      · simp
    rw [integral_congr_ae e, integral_finset_sum]
    · rw [Finset.mul_sum]; congr 1; funext i
      rw [integral_const_mul, integral_indicator_one (hX (measurableSet_singleton _))]
      change _ * P.real (X ⁻¹' {A i}) = _
      rw [h i]; ring
    · intro i _
      exact ((integrable_const (1:ℝ)).indicator (hX (measurableSet_singleton _))).const_mul _
  rw [key, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
    (fun i _ => by simp only [Set.indicator]; split_ifs <;> norm_num)]
  congr 1
  · rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  · congr 1; funext i
    simp only [Set.indicator]; split_ifs <;> simp

/-- gD of a uniform variable has law D -/
theorem law_gD {U : Ω → ℝ} (hU : Measurable U) (hmap : P.map U = volume.restrict (Ioo 0 1)) :
    P.map (fun ω => gD (U ω)) = D := by
  apply law_of_masses (gD_meas.comp hU)
  intro i
  have hae : ∀ᵐ ω ∂P, U ω ∈ Ioo (0:ℝ) 1 := by
    apply ae_of_ae_map hU.aemeasurable; rw [hmap]; exact ae_restrict_mem measurableSet_Ioo
  have he : (fun ω => gD (U ω)) ⁻¹' {A i} =ᵐ[P] {ω | ⌊((6:ℕ):ℝ) * U ω⌋₊ = i.val} := by
    filter_upwards [hae] with ω hω
    simp only [eq_iff_iff]
    change gD (U ω) = A i ↔ ⌊((6:ℕ):ℝ) * U ω⌋₊ = i.val
    have hlt : ⌊((6:ℕ):ℝ) * U ω⌋₊ < 6 := by
      rw [Nat.floor_lt (by push_cast; nlinarith [hω.1])]; push_cast; nlinarith [hω.2]
    unfold gD
    rw [A_inj.eq_iff]
    simp only [idx, Fin.ext_iff]
    push_cast at hlt ⊢
    have := i.isLt
    omega
  show P.real ((fun ω => gD (U ω)) ⁻¹' {A i}) = 1/6
  rw [measureReal_congr he, floor_mass 6 (by norm_num) hU hmap i.val i.isLt]
  norm_num

/-! ### forward: a table coupling of D realised comonotonically with uniforms -/

def clamp01 (s : ℝ) : ℝ := max 0 (min s 1)

theorem c_one {s : ℝ} (h : 1 ≤ s) : clamp01 s = 1 := by
  unfold clamp01; rw [min_eq_right h, max_eq_right zero_le_one]
theorem c_id {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : clamp01 s = s := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]
theorem c_zero {s : ℝ} (h : s ≤ 0) : clamp01 s = 0 := by
  unfold clamp01; rw [min_eq_left (by linarith), max_eq_left h]

theorem sum_clamp (v : ℝ) (h0 : 0 ≤ v) (h1 : v < 1) :
    (∑ i : Fin 6, clamp01 (6 * v - i)) / 6 = v := by
  simp only [Fin.sum_univ_six]
  norm_num
  rcases lt_or_ge v (1/6) with a | a
  · rw [c_id (by linarith) (by linarith), c_zero (by linarith), c_zero (by linarith),
      c_zero (by linarith), c_zero (by linarith), c_zero (by linarith)]; ring
  rcases lt_or_ge v (2/6) with b | b
  · rw [c_one (by linarith), c_id (by linarith) (by linarith), c_zero (by linarith),
      c_zero (by linarith), c_zero (by linarith), c_zero (by linarith)]; ring
  rcases lt_or_ge v (3/6) with c | c
  · rw [c_one (by linarith), c_one (by linarith), c_id (by linarith) (by linarith),
      c_zero (by linarith), c_zero (by linarith), c_zero (by linarith)]; ring
  rcases lt_or_ge v (4/6) with d | d
  · rw [c_one (by linarith), c_one (by linarith), c_one (by linarith),
      c_id (by linarith) (by linarith), c_zero (by linarith), c_zero (by linarith)]; ring
  rcases lt_or_ge v (5/6) with e | e
  · rw [c_one (by linarith), c_one (by linarith), c_one (by linarith), c_one (by linarith),
      c_id (by linarith) (by linarith), c_zero (by linarith)]; ring
  · rw [c_one (by linarith), c_one (by linarith), c_one (by linarith), c_one (by linarith),
      c_one (by linarith), c_id (by linarith) (by linarith)]; ring


/-! ### couplings of F, W1, transfer -/

def W1 (Fm : Measure ℝ) : ENNReal := ∫⁻ x, ENNReal.ofReal |cdf Fm x - cdf D x|

def CouplingF (P : Measure Ω) (Fm : Measure ℝ) (Y : Fin 3 → Ω → ℝ) : Prop :=
  ∀ c, Measurable (Y c) ∧ P.map (Y c) = Fm

theorem real_le_eq_cdf {X : Ω → ℝ} (hX : Measurable X) (x : ℝ) :
    P.real {ω | X ω ≤ x} = cdf (P.map X) x := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  rw [cdf_eq_real, map_measureReal_apply hX measurableSet_Iic]; rfl

theorem integrable_of_law {Fm : Measure ℝ} (hmean : Integrable id Fm) {Y : Ω → ℝ}
    (hY : Measurable Y) (hmap : P.map Y = Fm) : Integrable Y P := by
  rw [← hmap] at hmean
  exact (integrable_map_measure hmean.aestronglyMeasurable hY.aemeasurable).mp hmean

theorem gD_bound (u : ℝ) : |gD u| ≤ 18 := by
  unfold gD
  generalize idx u = i
  fin_cases i <;> norm_num [A, abs_of_nonneg]

theorem integrable_gD {U : Ω → ℝ} (hU : Measurable U) : Integrable (fun ω => gD (U ω)) P :=
  Integrable.of_bound (gD_meas.comp hU).aestronglyMeasurable 18
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact gD_bound _)

/-- stop-loss of a sum moves by at most the sum of the L1 distances of the summands -/
theorem transfer {X Y : Fin 3 → Ω → ℝ} (hX : ∀ c, Integrable (X c) P) (hY : ∀ c, Integrable (Y c) P)
    (t : ℝ) :
    |stopLoss P X t - stopLoss P Y t| ≤
      ∑ c : Fin 3, (∫⁻ ω, ENNReal.ofReal |X c ω - Y c ω| ∂P).toReal := by
  have hS : ∀ Z : Fin 3 → Ω → ℝ, (∀ c, Integrable (Z c) P) →
      Integrable (fun ω => stop t (Z 0 ω + Z 1 ω + Z 2 ω)) P := by
    intro Z hZ
    have hs : Integrable (fun ω => Z 0 ω + Z 1 ω + Z 2 ω) P := ((hZ 0).add (hZ 1)).add (hZ 2)
    have hb : Integrable (fun ω => |Z 0 ω + Z 1 ω + Z 2 ω| + |t|) P :=
      hs.abs.add (integrable_const |t|)
    refine Integrable.mono' hb ?_ (Eventually.of_forall fun ω => ?_)
    · exact (hs.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
    · show ‖stop t (Z 0 ω + Z 1 ω + Z 2 ω)‖ ≤ |Z 0 ω + Z 1 ω + Z 2 ω| + |t|
      simp only [stop, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      apply max_le
      · linarith [le_abs_self (Z 0 ω + Z 1 ω + Z 2 ω), neg_abs_le t]
      · positivity
  have hd : ∀ c, Integrable (fun ω => |X c ω - Y c ω|) P := fun c => ((hX c).sub (hY c)).abs
  have hl : ∀ c, (∫⁻ ω, ENNReal.ofReal |X c ω - Y c ω| ∂P).toReal = ∫ ω, |X c ω - Y c ω| ∂P := by
    intro c
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => abs_nonneg _)
      (hd c).aestronglyMeasurable]
  simp_rw [hl]
  unfold stopLoss
  rw [← integral_sub (hS X hX) (hS Y hY)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hsum : Integrable (fun ω => ∑ c : Fin 3, |X c ω - Y c ω|) P :=
    integrable_finset_sum _ (fun c _ => hd c)
  rw [← integral_finset_sum _ (fun c _ => hd c)]
  apply integral_mono (((hS X hX).sub (hS Y hY)).abs) hsum
  intro ω
  simp only [Fin.sum_univ_three, stop]
  have k : ∀ a b : ℝ, |max (a - t) 0 - max (b - t) 0| ≤ |a - b| := by
    intro a b
    rw [abs_le]; constructor <;>
    · rcases le_total (a - t) 0 with h1 | h1 <;> rcases le_total (b - t) 0 with h2 | h2 <;>
        simp only [max_eq_left, max_eq_right, h1, h2] <;>
        cases abs_le.mp (le_refl |a - b|) <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  refine (k _ _).trans ?_
  have := abs_add_three (X 0 ω - Y 0 ω) (X 1 ω - Y 1 ω) (X 2 ω - Y 2 ω)
  calc |X 0 ω + X 1 ω + X 2 ω - (Y 0 ω + Y 1 ω + Y 2 ω)|
      = |(X 0 ω - Y 0 ω) + (X 1 ω - Y 1 ω) + (X 2 ω - Y 2 ω)| := by ring_nf
    _ ≤ _ := this

/-- backward step: from an F-coupling to a D-coupling at L1 distance W1 in each coordinate -/
theorem backward {Fm : Measure ℝ} [IsProbabilityMeasure Fm] (hc : Continuous (cdf Fm))
    {Y : Fin 3 → Ω → ℝ} (hY : CouplingF P Fm Y) :
    ∃ X, Coupling P X ∧ (∀ c, Integrable (X c) P) ∧
      ∀ c, ∫⁻ ω, ENNReal.ofReal |X c ω - Y c ω| ∂P = W1 Fm := by
  refine ⟨fun c ω => gD (cdf Fm (Y c ω)), fun c => ⟨gD_meas.comp (hc.measurable.comp (hY c).1), ?_⟩,
    fun c => integrable_gD (hc.measurable.comp (hY c).1), fun c => ?_⟩
  · exact law_gD (hc.measurable.comp (hY c).1) (CdfTransform.pit hc (hY c).1 (hY c).2)
  · have hlaw : P.map (fun ω => gD (cdf Fm (Y c ω))) = D :=
      law_gD (hc.measurable.comp (hY c).1) (CdfTransform.pit hc (hY c).1 (hY c).2)
    have key := W1Comonotone.comonotone_W1 (P := P) (hY c).1 (S := univ) (fun _ => trivial)
      ((gD_mono.comp (monotone_cdf Fm)).monotoneOn _) (monotone_id.monotoneOn _)
      (gD_meas.comp hc.measurable) measurable_id
    simp only [Function.comp, id] at key
    rw [key, W1]
    congr 1; funext x
    have e1 : P.real {ω | gD (cdf Fm (Y c ω)) ≤ x} = cdf D x := by
      rw [← hlaw]
      exact real_le_eq_cdf (X := fun ω => gD (cdf Fm (Y c ω)))
        (gD_meas.comp (hc.measurable.comp (hY c).1)) x
    have e2 : P.real {ω | Y c ω ≤ x} = cdf Fm x := by
      rw [← (hY c).2]; exact real_le_eq_cdf (hY c).1 x
    rw [e1, e2, abs_sub_comm]

/-- forward step: a table coupling of D (k+1 equally likely triples, balanced margins), realised with a
uniform W, together with an F-coupling at L1 distance W1 in each coordinate -/
theorem forward (ha : EqAtomless.Atomless P) {Fm : Measure ℝ} [IsProbabilityMeasure Fm]
    (hmean : Integrable id Fm) {k : ℕ} (trip : Fin (k+1) → Fin 3 → Fin 6)
    (hbal : ∀ c (f : Fin 6 → ℝ), (∑ m, f (trip m c)) / (k+1) = (∑ i, f i) / 6) :
    ∃ X Y : Fin 3 → Ω → ℝ,
      (∀ t, stopLoss P X t = (∑ m, cost t (trip m 0) (trip m 1) (trip m 2)) / (k+1)) ∧
      CouplingF P Fm Y ∧ (∀ c, Integrable (X c) P) ∧ (∀ c, Integrable (Y c) P) ∧
      ∀ c, ∫⁻ ω, ENNReal.ofReal |X c ω - Y c ω| ∂P = W1 Fm := by
  obtain ⟨W, hW, hW01, hWmap⟩ := CdfTransform.exists_uniform_everywhere ha
  let n : ℕ := k + 1
  have hn' : (n:ℝ) = (k:ℝ) + 1 := by simp [n]
  have hnr : (0:ℝ) < n := by positivity
  have hZlt : ∀ ω, ⌊(n:ℝ) * W ω⌋₊ < n := by
    intro ω
    rw [Nat.floor_lt (by nlinarith [(hW01 ω).1])]
    nlinarith [(hW01 ω).2]
  let Z : Ω → Fin (k+1) := fun ω => ⟨⌊(n:ℝ) * W ω⌋₊, hZlt ω⟩
  have hZpre : ∀ m : Fin (k+1), Z ⁻¹' {m} = {ω | ⌊(n:ℝ) * W ω⌋₊ = m.val} := by
    intro m; ext ω; simp [Z, Fin.ext_iff]
  have hZ : Measurable Z := measurable_to_countable' fun m => by
    rw [hZpre m]
    exact measurableSet_eq_fun ((measurable_const.mul hW).nat_floor) measurable_const
  have hZq : ∀ m : Fin (k+1), P.real (Z ⁻¹' {m}) = 1 / n := by
    intro m; rw [hZpre m]; exact floor_mass n (Nat.succ_pos k) hW hWmap m.val m.isLt
  let R : Ω → ℝ := fun ω => (n:ℝ) * W ω - ⌊(n:ℝ) * W ω⌋₊
  have hR : ∀ ω, 0 ≤ R ω ∧ R ω < 1 := by
    intro ω
    have h0 : 0 ≤ (n:ℝ) * W ω := by nlinarith [(hW01 ω).1]
    exact ⟨by simp only [R]; linarith [Nat.floor_le h0], by simp only [R]; linarith [Nat.lt_floor_add_one ((n:ℝ) * W ω)]⟩
  have hRm : Measurable R := (measurable_const.mul hW).sub
    (measurable_from_nat.comp ((measurable_const.mul hW).nat_floor))
  let V : Fin 3 → Ω → ℝ := fun c ω => (((trip (Z ω) c : ℕ) : ℝ) + R ω) / 6
  have hVm : ∀ c, Measurable (V c) := by
    intro c
    have h1 : Measurable (fun ω => (((trip (Z ω) c : ℕ) : ℝ))) :=
      (measurable_from_top (f := fun m : Fin (k+1) => (((trip m c : ℕ) : ℝ)))).comp hZ
    exact (h1.add hRm).div_const 6
  have hX : ∀ c ω, gD (V c ω) = A (trip (Z ω) c) := by
    intro c ω
    unfold gD; congr 1
    apply Fin.ext
    simp only [idx, V]
    have : ⌊6 * ((((trip (Z ω) c : ℕ) : ℝ) + R ω) / 6)⌋₊ = (trip (Z ω) c : ℕ) := by
      rw [Nat.floor_eq_iff (by linarith [(hR ω).1, Nat.cast_nonneg (α := ℝ) (trip (Z ω) c : ℕ)])]
      constructor <;> linarith [(hR ω).1, (hR ω).2]
    rw [this]
    have := (trip (Z ω) c).isLt
    omega
  -- law of V c
  have hVlaw : ∀ c, P.map (V c) = volume.restrict (Ioo 0 1) := by
    intro c
    have : IsProbabilityMeasure (P.map (V c)) :=
      (Measure.isProbabilityMeasure_map_iff (hVm c).aemeasurable).2 inferInstance
    have hV0 : ∀ ω, 0 ≤ V c ω := fun ω => by
      simp only [V]; have := (hR ω).1; positivity
    have hV1 : ∀ ω, V c ω < 1 := fun ω => by
      simp only [V]
      have h5 : ((trip (Z ω) c : ℕ) : ℝ) ≤ 5 := by
        have := (trip (Z ω) c).isLt; exact_mod_cast (by omega : (trip (Z ω) c : ℕ) ≤ 5)
      rw [div_lt_one (by norm_num)]; linarith [(hR ω).2]
    apply Measure.ext_of_Iic
    intro v
    rw [Measure.map_apply (hVm c) measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    rcases lt_or_ge v 0 with hv0 | hv0
    · have e1 : V c ⁻¹' Iic v = ∅ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        linarith [hV0 ω]
      have e2 : Iic v ∩ Ioo (0:ℝ) 1 = ∅ := by
        ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩; linarith
      rw [e1, e2]; simp
    rcases le_or_gt 1 v with hv1 | hv1
    · have e1 : V c ⁻¹' Iic v = univ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        linarith [hV1 ω]
      rw [e1, show Iic v ∩ Ioo (0:ℝ) 1 = Ioo 0 1 from
        inter_eq_right.mpr (fun y (hy : y ∈ Ioo (0:ℝ) 1) => (show y ≤ v by linarith [hy.2]))]
      simp [Real.volume_Ioo]
    have hR' : volume (Iic v ∩ Ioo (0:ℝ) 1) = ENNReal.ofReal v := by
      rw [show Iic v ∩ Ioo (0:ℝ) 1 = Ioc 0 v by
        ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        constructor
        · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
        · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩]
      simp [Real.volume_Ioc]
    rw [hR', ← ofReal_measureReal]
    congr 1
    -- P(V c ≤ v) = v
    set T : Fin (k+1) → Set ℝ := fun m =>
      Ico ((m:ℝ)/n) ((m+1)/n) ∩ Iic (((m:ℝ) + 6 * v - (trip m c : ℕ)) / n)
    have hpiece : ∀ m, Z ⁻¹' {m} ∩ V c ⁻¹' Iic v = W ⁻¹' T m := by
      intro m; ext ω
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Iic, T, mem_Ico]
      constructor
      · rintro ⟨hz, hv⟩
        have hz' : ⌊(n:ℝ) * W ω⌋₊ = m.val := by rw [← hz]
        rw [Nat.floor_eq_iff (by nlinarith [(hW01 ω).1])] at hz'
        simp only [V, hz] at hv
        refine ⟨⟨by rw [div_le_iff₀ hnr]; linarith [hz'.1], by rw [lt_div_iff₀ hnr]; linarith [hz'.2]⟩, ?_⟩
        rw [le_div_iff₀ hnr]
        have : R ω = (n:ℝ) * W ω - m.val := by simp only [R]; rw [show ⌊(n:ℝ) * W ω⌋₊ = m.val from by rw [← hz]]
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6), this] at hv
        linarith
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rw [div_le_iff₀ hnr] at h1; rw [lt_div_iff₀ hnr] at h2; rw [le_div_iff₀ hnr] at h3
        have hz : ⌊(n:ℝ) * W ω⌋₊ = m.val := by
          rw [Nat.floor_eq_iff (by nlinarith [(hW01 ω).1])]; constructor <;> linarith
        have hzm : Z ω = m := Fin.ext hz
        refine ⟨hzm, ?_⟩
        simp only [V, hzm]
        have : R ω = (n:ℝ) * W ω - m.val := by simp only [R]; rw [hz]
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6), this]
        linarith
    have hTm : ∀ m, P.real (W ⁻¹' T m) = clamp01 (6 * v - (trip m c : ℕ)) / n := by
      intro m
      set sv := 6 * v - ((trip m c : ℕ) : ℝ)
      have hc0 : 0 ≤ clamp01 sv := le_max_left _ _
      have hc1 : clamp01 sv ≤ 1 := max_le zero_le_one (min_le_right _ _)
      have hm1 : (m:ℝ) + 1 ≤ n := by exact_mod_cast m.isLt
      have key := unif_between hW hWmap (a := (m:ℝ)/n) (b := ((m:ℝ) + clamp01 sv)/n)
        (by positivity) (by gcongr; linarith) (by rw [div_le_one hnr]; linarith)
        (T m) (measurableSet_Ico.inter measurableSet_Iic) ?_ ?_
      · rw [key]; field_simp; ring
      · intro x hx
        simp only [mem_Ioo] at hx
        have hpos : 0 < clamp01 sv := by
          by_contra h; push_neg at h
          have := lt_trans hx.1 hx.2
          rw [div_lt_div_iff_of_pos_right hnr] at this; linarith
        have hcl : clamp01 sv = min sv 1 := by
          unfold clamp01 at hpos ⊢; exact max_eq_right (le_of_lt (lt_max_iff.mp hpos |>.resolve_left (lt_irrefl 0)))
        simp only [T, mem_inter_iff, mem_Ico, mem_Iic]
        rw [hcl] at hx
        refine ⟨⟨hx.1.le, lt_of_lt_of_le hx.2 ?_⟩, le_trans hx.2.le ?_⟩
        · gcongr; exact min_le_right _ _
        · rw [show (m:ℝ) + 6 * v - ((trip m c : ℕ) : ℝ) = m + sv by ring]; gcongr; exact min_le_left _ _
      · intro x hx
        simp only [T, mem_inter_iff, mem_Ico, mem_Iic] at hx
        refine ⟨hx.1.1, ?_⟩
        have h3 : x ≤ ((m:ℝ) + sv) / n := by
          rw [show (m:ℝ) + sv = m + 6 * v - ((trip m c : ℕ) : ℝ) by ring]; exact hx.2
        have h4 : x ≤ ((m:ℝ) + 1) / n := hx.1.2.le
        have h5 : x ≤ ((m:ℝ) + min sv 1) / n := by
          rcases le_total sv 1 with h | h
          · rw [min_eq_left h]; exact h3
          · rw [min_eq_right h]; exact h4
        exact h5.trans (by gcongr; exact le_max_right _ _)
    have hU : V c ⁻¹' Iic v = ⋃ m, (Z ⁻¹' {m} ∩ V c ⁻¹' Iic v) := by
      ext ω; simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_eq_left']
    rw [hU, measureReal_iUnion_fintype]
    · simp_rw [hpiece, hTm]
      rw [← Finset.sum_div, hn', hbal c (fun i => clamp01 (6 * v - (i : ℕ)))]
      exact sum_clamp v hv0 hv1
    · intro i j hij
      exact Set.disjoint_left.mpr fun ω h1 h2 => hij (h1.1.symm.trans h2.1)
    · intro m; exact (hZ (measurableSet_singleton m)).inter ((hVm c) measurableSet_Iic)
  -- the couplings
  let X : Fin 3 → Ω → ℝ := fun c ω => A (trip (Z ω) c)
  let Y : Fin 3 → Ω → ℝ := fun c ω => EqUniformLaw.quantile Fm (V c ω)
  have hXg : ∀ c, X c = fun ω => gD (V c ω) := fun c => funext fun ω => (hX c ω).symm
  have hYm : ∀ c, Measurable (Y c) := fun c => (EqUniformLaw.measurable_quantile Fm).comp (hVm c)
  have hYlaw : ∀ c, P.map (Y c) = Fm := by
    intro c
    change P.map (EqUniformLaw.quantile Fm ∘ V c) = Fm
    rw [← Measure.map_map (EqUniformLaw.measurable_quantile Fm) (hVm c), hVlaw c,
      EqUniformLaw.quantile_map]
  refine ⟨X, Y, fun t => ?_, fun c => ⟨hYm c, hYlaw c⟩, fun c => ?_,
    fun c => integrable_of_law hmean (hYm c) (hYlaw c), fun c => ?_⟩
  · unfold stopLoss
    have := AtomlessFinite.integral_label (μ := P) hZ
      (fun m => cost t (trip m 0) (trip m 1) (trip m 2))
    simp only [cost] at this ⊢
    rw [this, Finset.sum_div]
    congr 1; funext m
    rw [hZq m, hn']; ring
  · rw [hXg c]; exact integrable_gD (hVm c)
  · have hae : ∀ᵐ ω ∂P, V c ω ∈ Ioo (0:ℝ) 1 := by
      apply ae_of_ae_map (hVm c).aemeasurable; rw [hVlaw c]; exact ae_restrict_mem measurableSet_Ioo
    have key := CdfTransform.comonotone_W1_ae (P := P) (hVm c) measurableSet_Ioo
      (s0 := 1/2) (by norm_num) hae (gD_mono.monotoneOn _) (CdfTransform.quantile_monotoneOn Fm)
      gD_meas (EqUniformLaw.measurable_quantile Fm)
    rw [hXg c]
    change ∫⁻ ω, ENNReal.ofReal |gD (V c ω) - EqUniformLaw.quantile Fm (V c ω)| ∂P = _
    rw [key, W1]
    congr 1; funext x
    have hl := law_gD (hVm c) (hVlaw c)
    have e1 : P.real {ω | gD (V c ω) ≤ x} = cdf D x := by
      rw [← hl]; exact real_le_eq_cdf (X := fun ω => gD (V c ω)) (gD_meas.comp (hVm c)) x
    have e2 : P.real {ω | EqUniformLaw.quantile Fm (V c ω) ≤ x} = cdf Fm x := by
      conv_rhs => rw [← hYlaw c]
      exact real_le_eq_cdf (hYm c) x
    rw [e1, e2, abs_sub_comm]

/-- **Part (ii)** (for F with continuous distribution function): on every atomless probability space,
if F has finite mean and W1(F,D) < 1/48 then S_3(F,F,F) has no cx-minimum. -/
theorem no_cx_minimum_F (ha : EqAtomless.Atomless P) {Fm : Measure ℝ} [IsProbabilityMeasure Fm]
    (hmean : Integrable id Fm) (hc : Continuous (cdf Fm)) (hW : W1 Fm < ENNReal.ofReal (1/48)) :
    ¬ ∃ Y, CouplingF P Fm Y ∧ ∀ Y', CouplingF P Fm Y' → ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
      ∫ ω, φ (Y 0 ω + Y 1 ω + Y 2 ω) ∂P ≤ ∫ ω, φ (Y' 0 ω + Y' 1 ω + Y' 2 ω) ∂P := by
  rintro ⟨Y, hY, hmin⟩
  have hfin : W1 Fm ≠ ⊤ := ne_top_of_lt hW
  set w := (W1 Fm).toReal
  have hw : w < 1/48 := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hW
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hconv : ∀ t : ℝ, ConvexOn ℝ univ (fun s => stop t s) := by
    intro t; unfold stop
    exact ((convexOn_id convex_univ).sub (concaveOn_const _ convex_univ)).sup
      (convexOn_const 0 convex_univ)
  have hYi : ∀ c, Integrable (Y c) P := fun c => integrable_of_law hmean (hY c).1 (hY c).2
  -- backward
  obtain ⟨X, hX, hXi, hXd⟩ := backward hc hY
  have tb : ∀ t, |stopLoss P X t - stopLoss P Y t| ≤ 3 * w := by
    intro t
    have := transfer hXi hYi t
    simp only [hXd, Fin.sum_univ_three] at this
    linarith
  have low := (coupling_lower hX).1
  -- forward, two witnesses
  have hb28 : ∀ c (f : Fin 6 → ℝ), (∑ m, f (trip28 m c)) / ((11:ℕ) + 1 : ℝ) = (∑ i, f i) / 6 := by
    intro c f; fin_cases c <;> simp [Fin.sum_univ_succ, trip28] <;> ring
  have hb30 : ∀ c (f : Fin 6 → ℝ), (∑ m, f (trip30 m c)) / ((5:ℕ) + 1 : ℝ) = (∑ i, f i) / 6 := by
    intro c f; fin_cases c <;> simp [Fin.sum_univ_succ, trip30] <;> ring
  obtain ⟨X28, Y28, s28, hY28, hX28i, hY28i, d28⟩ := forward ha hmean trip28 hb28
  obtain ⟨X30, Y30, s30, hY30, hX30i, hY30i, d30⟩ := forward ha hmean trip30 hb30
  have v28 : stopLoss P X28 28 = 3/4 := by
    rw [s28]; simp [Fin.sum_univ_succ, trip28, cost, A, stop]; norm_num
  have v30 : stopLoss P X30 30 = 0 := by
    rw [s30]; simp [Fin.sum_univ_succ, trip30, cost, A, stop]; norm_num
  have t28 : |stopLoss P X28 28 - stopLoss P Y28 28| ≤ 3 * w := by
    have := transfer hX28i hY28i 28
    simp only [d28, Fin.sum_univ_three] at this; linarith
  have t30 : |stopLoss P X30 30 - stopLoss P Y30 30| ≤ 3 * w := by
    have := transfer hX30i hY30i 30
    simp only [d30, Fin.sum_univ_three] at this; linarith
  have m28 : stopLoss P Y 28 ≤ stopLoss P Y28 28 := hmin Y28 hY28 _ (hconv 28)
  have m30 : stopLoss P Y 30 ≤ stopLoss P Y30 30 := hmin Y30 hY30 _ (hconv 30)
  have a1 := abs_le.mp (tb 28)
  have a2 := abs_le.mp (tb 30)
  have a3 := abs_le.mp t28
  have a4 := abs_le.mp t30
  linarith

end DepStrongII

#print axioms DepStrongII.law_gD
#print axioms DepStrongII.sum_clamp
#print axioms DepStrongII.transfer
#print axioms DepStrongII.backward
#print axioms DepStrongII.forward
#print axioms DepStrongII.no_cx_minimum_F
