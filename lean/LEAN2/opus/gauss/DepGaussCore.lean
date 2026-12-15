/-
dep:gauss:thm, part (i): the probabilistic core, on the standard Gaussian measure of
`EuclideanSpace ℝ ι`, for unit vectors `u i` (so `Z_i = ⟪u i, x⟫` is a centred Gaussian vector
with correlation matrix `R i j = ⟪u i, u j⟫`).
-/
import DepGaussPhi

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace DepGauss

variable {ι : Type*} [Fintype ι]

/-- `θᵀRθ < 1` when `R i j ≤ 1` and two positive weights have `R i j < 1`. -/
lemma quad_lt_one (θ : ι → ℝ) (R : ι → ι → ℝ) (hθ : ∀ i, 0 ≤ θ i) (hs : ∑ i, θ i = 1)
    (hR : ∀ i j, R i j ≤ 1) (i j : ι) (hi : 0 < θ i) (hj : 0 < θ j) (hij : R i j < 1) :
    (∑ a, ∑ b, θ a * θ b * R a b) < 1 := by
  classical
  have hm (a b : ι) : θ a * θ b * R a b ≤ θ a * θ b :=
    mul_le_of_le_one_right (mul_nonneg (hθ a) (hθ b)) (hR a b)
  have hinner : ∑ b, θ i * θ b * R i b < ∑ b, θ i * θ b := by
    exact Finset.sum_lt_sum (fun b _ => hm i b)
      ⟨j, Finset.mem_univ _, mul_lt_of_lt_one_right (mul_pos hi hj) hij⟩
  have houter : (∑ a, ∑ b, θ a * θ b * R a b) < ∑ a, ∑ b, θ a * θ b :=
    Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum (fun b _ => hm a b))
      ⟨i, Finset.mem_univ _, hinner⟩
  simpa only [← Finset.mul_sum, ← Finset.sum_mul, hs, mul_one] using houter

/-- Law of a linear functional under the standard Gaussian measure. -/
lemma law_inner (w : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => ⟪w, x⟫) =
      gaussianReal 0 (‖w‖ ^ 2).toNNReal := by
  have h : (fun x : EuclideanSpace ℝ ι => ⟪w, x⟫) = ⇑(innerSL ℝ w) := by
    funext x; rw [innerSL_apply_apply]
  rw [h, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm]

instance : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
  (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure

lemma stdGaussian_open_pos {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < stdGaussian (EuclideanSpace ℝ ι) U := by
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) hU.measurableSet]
  apply IsOpen.measure_pos
  · exact hU.preimage (by fun_prop)
  · obtain ⟨y, hy⟩ := hne
    exact ⟨WithLp.ofLp y, by simpa using hy⟩

/-- `P(⟪w,x⟫ < c) ≥ Φ(c)` when `0 < ‖w‖ ≤ 1` and `c ≥ 0`. -/
lemma prob_inner_lt_ge (w : EuclideanSpace ℝ ι) (hw : ‖w‖ ≤ 1) (hw0 : w ≠ 0) (c : ℝ)
    (hc : 0 ≤ c) :
    ENNReal.ofReal (Phi c) ≤ stdGaussian (EuclideanSpace ℝ ι) {x | ⟪w, x⟫ < c} := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι => ⟪w, x⟫) := by fun_prop
  have hset : {x : EuclideanSpace ℝ ι | ⟪w, x⟫ < c} = (fun x => ⟪w, x⟫) ⁻¹' Iio c := rfl
  rw [hset, ← Measure.map_apply hmeas measurableSet_Iio, law_inner]
  have hs0 : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hg : gaussianReal 0 (‖w‖ ^ 2).toNNReal = (gaussianReal 0 1).map (‖w‖ * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
  have hN : ENNReal.ofReal (Phi c) = gaussianReal 0 1 (Iio c) := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Phi, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      measure_congr Iio_ae_eq_Iic]
  rw [hg, Measure.map_apply (measurable_const_mul _) measurableSet_Iio, hN]
  apply measure_mono
  intro y hy
  have hy' : y < c := hy
  show ‖w‖ * y < c
  rcases le_or_gt 0 y with h | h
  · nlinarith
  · nlinarith

/-- `P(⟪w,x⟫ ≠ a) = 1` for a unit vector `w`. -/
lemma prob_inner_ne (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) (a : ℝ) :
    stdGaussian (EuclideanSpace ℝ ι) {x | ⟪w, x⟫ ≠ a} = 1 := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι => ⟪w, x⟫) := by fun_prop
  have hset : {x : EuclideanSpace ℝ ι | ⟪w, x⟫ ≠ a} = (fun x => ⟪w, x⟫) ⁻¹' {a}ᶜ := rfl
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton a).compl, law_inner, hw]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  simp only [one_pow, Real.toNNReal_one]
  rw [prob_compl_eq_one_sub (measurableSet_singleton a), measure_singleton, tsub_zero]

/-- **Core of part (i).** -/
theorem core (u : ι → EuclideanSpace ℝ ι) (hu : ∀ i, ⟪u i, u i⟫ = 1) (θ : ι → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1)
    (hpair : ∃ i j, 0 < θ i ∧ 0 < θ j ∧ ⟪u i, u j⟫ < 1) (t : ℝ) (ht1 : 1 < t) (ht2 : t ≤ 2) :
    ENNReal.ofReal (1 / t) <
      stdGaussian (EuclideanSpace ℝ ι) {x | t < ∑ i, θ i * (1 / Phi ⟪u i, x⟫)} := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ ι) with hμ
  set Ev := {x : EuclideanSpace ℝ ι | t < ∑ i, θ i * (1 / Phi ⟪u i, x⟫)} with hEv
  have hnorm : ∀ i, ‖u i‖ = 1 := fun i => by
    have h := hu i
    rw [real_inner_self_eq_norm_sq] at h
    have h0 := norm_nonneg (u i)
    exact le_antisymm (by nlinarith) (by nlinarith)
  set v : EuclideanSpace ℝ ι := ∑ i, θ i • u i with hv
  have hY : ∀ x, ⟪v, x⟫ = ∑ i, θ i * ⟪u i, x⟫ := fun x => by
    simp [hv, sum_inner, real_inner_smul_left]
  have hvv : ⟪v, v⟫ = ∑ i, ∑ j, θ i * θ j * ⟪u i, u j⟫ := by
    rw [hY v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]; ring
  have hσ : ⟪v, v⟫ < 1 := by
    obtain ⟨i, j, hi, hj, hij⟩ := hpair
    rw [hvv]
    refine quad_lt_one θ (fun a b => ⟪u a, u b⟫) hθ hsum (fun a b => ?_) i j hi hj hij
    have := real_inner_le_norm (u a) (u b)
    rw [hnorm, hnorm, one_mul] at this
    exact this
  have hvnorm : ‖v‖ < 1 := by
    have := real_inner_self_eq_norm_sq v
    nlinarith [norm_nonneg v]
  -- the level `c = Φ⁻¹(1/t) ≥ 0`
  have ht0 : 0 < t := by linarith
  obtain ⟨c, hc⟩ := exists_Phi_eq (1 / t) (by positivity) (by rw [div_lt_one ht0]; exact ht1)
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    have h1 := Phi_strictMono hneg
    rw [hc, Phi_zero] at h1
    have h2 : 1 / 2 ≤ 1 / t := one_div_le_one_div_of_le ht0 ht2
    linarith
  have hgc : gInv c = t := by rw [gInv, hc, one_div, inv_inv]
  -- Jensen
  have hJ : ∀ x, gInv ⟪v, x⟫ ≤ ∑ i, θ i * (1 / Phi ⟪u i, x⟫) := fun x => by
    have := strictConvexOn_gInv.convexOn.map_sum_le (t := Finset.univ) (w := θ)
      (p := fun i => ⟪u i, x⟫) (fun i _ => hθ i) hsum (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    rw [hY x]
    simpa [gInv, one_div] using this
  have hA1 : {x | ⟪v, x⟫ < c} ⊆ Ev := fun x hx => by
    have h := strictAnti_gInv hx
    rw [hgc] at h
    exact lt_of_lt_of_le h (hJ x)
  have hinvt : ENNReal.ofReal (1 / t) < 1 := by
    rw [ENNReal.ofReal_lt_one, div_lt_one ht0]; exact ht1
  by_cases hv0 : v = 0
  · rcases hc0.lt_or_eq with hcpos | hceq
    · -- `σ = 0`, `c > 0`: the event is everything
      have : (univ : Set (EuclideanSpace ℝ ι)) ⊆ Ev := fun x _ => hA1 (by
        show ⟪v, x⟫ < c
        rw [hv0, inner_zero_left]; exact hcpos)
      calc ENNReal.ofReal (1 / t) < 1 := hinvt
        _ = μ univ := measure_univ.symm
        _ ≤ μ Ev := measure_mono this
    · -- `σ = 0`, `t = 2`: strict Jensen almost surely
      obtain ⟨i, j, hi, hj, hij⟩ := hpair
      set S := Finset.univ.filter (fun k => 0 < θ k) with hS
      have hSsum : ∑ k ∈ S, θ k = 1 := by
        rw [hS, Finset.sum_filter_of_ne]
        · exact hsum
        · intro k _ hk; exact lt_of_le_of_ne (hθ k) (Ne.symm hk)
      have hSeq : ∀ f : ι → ℝ, ∑ k ∈ S, θ k * f k = ∑ k, θ k * f k := fun f => by
        rw [hS, Finset.sum_filter_of_ne]
        intro k _ hk; exact lt_of_le_of_ne (hθ k) (Ne.symm (left_ne_zero_of_mul hk))
      have hsub : {x | ⟪u i, x⟫ ≠ 0} ⊆ Ev := fun x hx => by
        have hx' : ⟪u i, x⟫ ≠ 0 := hx
        have hY0 : ∑ k, θ k * ⟪u k, x⟫ = 0 := by rw [← hY x, hv0, inner_zero_left]
        have hp : ∃ a ∈ S, ∃ b ∈ S, ⟪u a, x⟫ ≠ ⟪u b, x⟫ := by
          by_contra hall
          push Not at hall
          have : ∑ k, θ k * ⟪u k, x⟫ = ⟪u i, x⟫ := by
            rw [← hSeq (fun k => ⟪u k, x⟫)]
            have hiS : i ∈ S := by simp [hS, hi]
            rw [Finset.sum_congr rfl (fun k hk => by rw [hall k hk i hiS])]
            rw [← Finset.sum_mul, hSsum, one_mul]
          rw [hY0] at this
          exact hx' this.symm
        have hlt := strictConvexOn_gInv.map_sum_lt (t := S) (w := θ) (p := fun k => ⟪u k, x⟫)
          (fun k hk => (Finset.mem_filter.1 hk).2) hSsum (fun _ _ => Set.mem_univ _) hp
        simp only [smul_eq_mul] at hlt
        rw [hSeq (fun k => ⟪u k, x⟫), hY0, hSeq (fun k => gInv ⟪u k, x⟫)] at hlt
        rw [hceq, hgc] at hlt
        show t < ∑ k, θ k * (1 / Phi ⟪u k, x⟫)
        simpa [gInv, one_div] using hlt
      calc ENNReal.ofReal (1 / t) < 1 := hinvt
        _ = μ {x | ⟪u i, x⟫ ≠ 0} := (prob_inner_ne (u i) (hnorm i) 0).symm
        _ ≤ μ Ev := measure_mono hsub
  · -- `σ > 0`
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hjex : ∃ j, 0 < θ j ∧ ⟪u j, v⟫ < ‖v‖ := by
      by_contra h
      push Not at h
      have h1 : ∀ j, θ j * ‖v‖ ≤ θ j * ⟪u j, v⟫ := fun j => by
        rcases (hθ j).lt_or_eq with hp | hz
        · exact mul_le_mul_of_nonneg_left (h j hp) (hθ j)
        · rw [← hz]; simp
      have h2 : ‖v‖ ≤ ⟪v, v⟫ := by
        have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
        rw [← Finset.sum_mul, hsum, one_mul] at this
        rw [hY v]; exact this
      rw [real_inner_self_eq_norm_sq] at h2
      nlinarith [mul_lt_mul_of_pos_left hvnorm hpos]
    obtain ⟨j, hθj, hjv⟩ := hjex
    obtain ⟨m, hm⟩ := (tendsto_Phi_atBot.eventually (gt_mem_nhds (half_pos hθj))).exists
    set B := {x : EuclideanSpace ℝ ι | c < ⟪v, x⟫ ∧ ⟪u j, x⟫ < m} with hB
    have hBsub : B ⊆ Ev := fun x hx => by
      obtain ⟨_, hx2⟩ := hx
      have hP : Phi ⟪u j, x⟫ < θ j / 2 := (Phi_strictMono hx2).trans hm
      have hPpos := Phi_pos ⟪u j, x⟫
      have hterm : 2 < θ j * (1 / Phi ⟪u j, x⟫) := by
        rw [mul_one_div, lt_div_iff₀ hPpos]; linarith
      have hle : θ j * (1 / Phi ⟪u j, x⟫) ≤ ∑ k, θ k * (1 / Phi ⟪u k, x⟫) :=
        Finset.single_le_sum (f := fun k => θ k * (1 / Phi ⟪u k, x⟫))
          (fun k _ => mul_nonneg (hθ k) (one_div_nonneg.2 (Phi_pos _).le)) (Finset.mem_univ j)
      show t < ∑ k, θ k * (1 / Phi ⟪u k, x⟫)
      linarith
    have hdisj : Disjoint {x : EuclideanSpace ℝ ι | ⟪v, x⟫ < c} B := by
      rw [Set.disjoint_left]
      intro x hx hxB
      have h1 : ⟪v, x⟫ < c := hx
      have h2 := hxB.1
      linarith
    have hBopen : IsOpen B := by
      have h1 : Continuous (fun x : EuclideanSpace ℝ ι => ⟪v, x⟫) := by fun_prop
      have h2 : Continuous (fun x : EuclideanSpace ℝ ι => ⟪u j, x⟫) := by fun_prop
      exact (isOpen_lt continuous_const h1).inter (isOpen_lt h2 continuous_const)
    have hBne : B.Nonempty := by
      set w : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v - u j with hw
      have hb : 0 < ⟪v, w⟫ := by
        have e1 : ⟪v, w⟫ = ‖v‖⁻¹ * ‖v‖ ^ 2 - ⟪v, u j⟫ := by
          rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have e2 : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by
          rw [sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        rw [e1, e2, real_inner_comm]
        linarith
      have ha : ⟪u j, w⟫ < 0 := by
        have e1 : ⟪u j, w⟫ = ‖v‖⁻¹ * ⟪u j, v⟫ - 1 := by
          rw [hw, inner_sub_right, real_inner_smul_right, hu j]
        rw [e1, sub_neg, inv_mul_lt_iff₀ hpos, mul_one]
        exact hjv
      set s : ℝ := max 0 (max (c / ⟪v, w⟫) (m / ⟪u j, w⟫)) + 1 with hs
      refine ⟨s • w, ?_, ?_⟩
      · show c < ⟪v, s • w⟫
        rw [real_inner_smul_right]
        have : c / ⟪v, w⟫ < s :=
          lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_add_one _)
        rwa [div_lt_iff₀ hb] at this
      · show ⟪u j, s • w⟫ < m
        rw [real_inner_smul_right]
        have : m / ⟪u j, w⟫ < s :=
          lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_add_one _)
        rwa [div_lt_iff_of_neg ha] at this
    have hBpos : 0 < μ B := stdGaussian_open_pos hBopen hBne
    calc ENNReal.ofReal (1 / t) = ENNReal.ofReal (Phi c) := by rw [hc]
      _ ≤ μ {x | ⟪v, x⟫ < c} := prob_inner_lt_ge v hvnorm.le hv0 c hc0
      _ < μ {x | ⟪v, x⟫ < c} + μ B := ENNReal.lt_add_right (measure_ne_top _ _) hBpos.ne'
      _ = μ ({x | ⟪v, x⟫ < c} ∪ B) := (measure_union hdisj hBopen.measurableSet).symm
      _ ≤ μ Ev := measure_mono (union_subset hA1 hBsub)

end DepGauss

#print axioms DepGauss.core
