/-
eq:ups:half. The majorisation bound integrates the weighted tail score
below the concave envelope at mean total tail mass one. For three agents
the half-layer construction gives a score of 3/2 times the optimal
two-coordinate score at total 2/3.
The layer functions s are survivals, with their sum having mean one
supplied as an explicit hypothesis; ν represents uniform layer time.
The function F is the concave envelope, represented by any concave
upper bound on the weighted tail score. The half-layer helper checks
the probabilities and score formula for the six allocation outcomes.
The model uses EqBase allocation and strict-survival definitions for
actual probability spaces. The pairwise inequality uses any continuous
concave majorant of the two-coordinate convolution. The wT example uses
the definitions of EqUpsWT. Pointwise representatives are as in EqBase.
-/
import EqBase
import EqAtomless
import EqUpsWT
import eq_rdu_cor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.FinCases
open MeasureTheory Set Filter BigOperators EqBase
namespace EqUpsHalf

theorem majorisation_bound {T ι : Type*} [MeasurableSpace T]
    [Fintype ι] (ν : Measure T) [IsProbabilityMeasure ν]
    (w F : ℝ → ℝ) (s : ι → T → ℝ) (l : ι → ℝ) (n : ℝ)
    (hF : ConcaveOn ℝ (Icc (0:ℝ) n) F) (hFc : ContinuousOn F (Icc 0 n))
    (hdom : ∀ p : ι → ℝ, (∀ i, p i ∈ Icc 0 1) →
      (∑ i, l i * w (p i)) ≤ F (∑ i, p i))
    (hs : ∀ᵐ t ∂ν, (∀ i, s i t ∈ Icc 0 1) ∧ (∑ i, s i t) ∈ Icc 0 n)
    (hm : (∫ t, ∑ i, s i t ∂ν) = 1)
    (hi : Integrable (fun t => ∑ i, s i t) ν)
    (hFi : Integrable (fun t => F (∑ i, s i t)) ν)
    (hsi : ∀ i, Integrable (fun t => w (s i t)) ν) :
    ∑ i, l i * (∫ t, w (s i t) ∂ν) ≤ F 1 := by
  classical
  calc
    _ = ∫ t, ∑ i, l i * w (s i t) ∂ν := by
      rw [integral_finsetSum _ (fun i _ => (hsi i).const_mul (l i))]
      simp_rw [integral_const_mul]
    _ ≤ ∫ t, F (∑ i, s i t) ∂ν := by
      apply integral_mono_ae (integrable_finsetSum _ (fun i _ => (hsi i).const_mul (l i))) hFi
      filter_upwards [hs] with t ht
      exact hdom (fun i => s i t) ht.1
    _ ≤ F 1 := by
      rw [← hm]
      exact hF.le_map_integral hFc isClosed_Icc (hs.mono fun _ h => h.2) hi hFi

theorem half_layer_probabilities (w : ℝ → ℝ) (s : ℝ)
    (hs : s ∈ Icc (1/3 : ℝ) (2/3)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 3*a+3*b = 1 ∧ a+2*b=s ∧
      3 * ((w (a+2*b) + w a)/2) = (3/2)*(w s + w (2/3-s)) := by
  refine ⟨2/3-s,s-1/3,sub_nonneg.mpr hs.2,sub_nonneg.mpr hs.1,by ring,by ring,?_⟩
  rw [show (2/3-s)+(2*(s-1/3)) = s by ring]
  ring

#print axioms majorisation_bound
#print axioms half_layer_probabilities

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {w : ℝ → ℝ} {Y : Fin 3 → Ω → ℝ}

private noncomputable def ν : Measure ℝ := volume.restrict (Ioc 0 1)
private instance : IsProbabilityMeasure ν := ⟨by norm_num [ν, Real.volume_Ioc]⟩

private lemma rho_integral (hw : IsWeight w) (hY : IsAlloc (fun _ => (1:ℝ)) Y) (i : Fin 3) :
    rho μ w (Y i) = ∫ t, w (surv μ (Y i) t) ∂ν := by
  rw [rho_eq_interval hw.zero zero_le_one (EqRduCor.alloc_bound hY i),
    intervalIntegral.integral_of_le zero_le_one]
  rfl

private lemma mean_integral (hY : IsAlloc (fun _ => (1:ℝ)) Y) (i : Fin 3) :
    (∫ ω, Y i ω ∂μ) = ∫ t, surv μ (Y i) t ∂ν := by
  rw [integral_eq_surv (hY.1 i) (hY.2.1 i) zero_le_one (EqRduCor.alloc_bound hY i),
    intervalIntegral.integral_of_le zero_le_one]
  rfl

private lemma reflect (f : ℝ → ℝ) : (∫ t, f (1-t) ∂ν) = ∫ t, f t ∂ν := by
  simp only [ν, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_sub_left]
  simp

private lemma mean_sum (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    (∑ i, ∫ ω, Y i ω ∂μ) = 1 := by
  rw [← integral_finsetSum _ (fun i _ =>
    integrable_of_bounded (hY.1 i) (hY.2.1 i) (EqRduCor.alloc_bound hY i))]
  simp [hY.2.2]

theorem pair_bound (hw : IsWeight w) (hY : IsAlloc (fun _ => (1:ℝ)) Y)
    {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc 0 1) F) (hFc : ContinuousOn F (Icc 0 1))
    (hdom : ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → w a + w b ≤ F (a+b))
    {i j : Fin 3} (hij : i ≠ j) :
    rho μ w (Y i) + rho μ w (Y j) ≤ F ((∫ ω, Y i ω ∂μ) + ∫ ω, Y j ω ∂μ) := by
  let a := surv μ (Y i)
  let b (t : ℝ) := surv μ (Y j) (1-t)
  have hsum (t : ℝ) : a t + b t ∈ Icc (0:ℝ) 1 := by
    refine ⟨add_nonneg (surv_nonneg _) (surv_nonneg _), ?_⟩
    have hd : Disjoint {ω | t < Y i ω} {ω | 1-t < Y j ω} := by
      apply disjoint_left.2
      intro ω hi hj
      have hh := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({i,j} : Finset (Fin 3))) (f := fun k => Y k ω)
        (fun k _ _ => hY.2.1 k ω)
      rw [hY.2.2 ω] at hh
      have hn : i ∉ ({j} : Finset (Fin 3)) := by simpa using hij
      rw [Finset.sum_insert hn, Finset.sum_singleton] at hh
      exact (not_lt_of_ge hh) (by linarith [show t < Y i ω from hi, show 1-t < Y j ω from hj])
    rw [show a t + b t = μ.real ({ω | t < Y i ω} ∪ {ω | 1-t < Y j ω}) from
      (measureReal_union hd (measurableSet_lt measurable_const (hY.1 j))).symm]
    exact measureReal_le_one
  have ha : Measurable a := (surv_antitone _).measurable
  have hb : Measurable b := (surv_antitone _).measurable.comp (measurable_const.sub measurable_id)
  have hi : Integrable (fun t => a t+b t) ν :=
    integrable_of_bounded (ha.add hb) (fun t => (hsum t).1) (fun t => (hsum t).2)
  have hfi : Integrable (fun t => F (a t+b t)) ν := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
    have hm : Measurable (fun t => F (a t+b t)) :=
      (continuousOn_iff_continuous_domRestrict.mp hFc).measurable.comp
        ((ha.add hb).subtype_mk (p := fun r => r ∈ Icc (0:ℝ) 1) (h := hsum))
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (Eventually.of_forall fun t => hC _ (hsum t))
  have hleft (k : Fin 3) : Integrable (fun t => w (surv μ (Y k) t)) ν := by
    apply integrable_of_bounded (wsurv_antitone hw _).measurable
    · intro t
      simpa only [hw.zero] using hw.mono (by simp) (surv_mem (μ := μ) (Y := Y k) t) (surv_nonneg t)
    · intro t
      simpa only [hw.one] using hw.mono (surv_mem (μ := μ) (Y := Y k) t) (by simp) (surv_le_one t)
  have hbint : Integrable (fun t => w (b t)) ν := by
    apply integrable_of_bounded ((wsurv_antitone hw _).measurable.comp (measurable_const.sub measurable_id))
    · intro t
      change 0 ≤ w (b t)
      simpa only [hw.zero] using hw.mono (by simp) (surv_mem (μ := μ) (Y := Y j) (1-t)) (surv_nonneg (1-t))
    · intro t
      change w (b t) ≤ 1
      simpa only [hw.one] using hw.mono (surv_mem (μ := μ) (Y := Y j) (1-t)) (by simp) (surv_le_one (1-t))
  have hm : (∫ t, a t+b t ∂ν) = (∫ ω, Y i ω ∂μ) + ∫ ω, Y j ω ∂μ := by
    rw [integral_add (integrable_of_bounded ha (fun _ => surv_nonneg _) (fun _ => surv_le_one _))
      (integrable_of_bounded hb (fun _ => surv_nonneg _) (fun _ => surv_le_one _))]
    rw [mean_integral hY i, mean_integral hY j]
    congr 1
    exact reflect (surv μ (Y j))
  calc
    _ = ∫ t, (w (a t) + w (b t)) ∂ν := by
      rw [rho_integral hw hY i, rho_integral hw hY j, integral_add (hleft i) hbint]
      exact congrArg (_ + ·) (reflect (fun t => w (surv μ (Y j) t))).symm
    _ ≤ ∫ t, F (a t+b t) ∂ν :=
      integral_mono ((hleft i).add hbint) hfi
        (fun t => hdom _ _ (surv_nonneg _) (surv_nonneg _) (hsum t).2)
    _ ≤ _ := hm ▸ hF.le_map_integral hFc isClosed_Icc (Eventually.of_forall hsum) hi hfi

theorem sharp_wT (ha : EqAtomless.Atomless μ) :
    IsGreatest {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      v = ∑ i, rho μ EqUpsWT.wT (Y i)} (27/20) ∧ IsGreatest EqUpsWT.hset 1 := by
  refine ⟨⟨?_, ?_⟩, EqUpsWT.h_one⟩
  · obtain ⟨A, hm, hd, _, hA⟩ := EqAtomless.partition μ ha MeasurableSet.univ
      (fun _ : Fin 3 => (1:ℝ)/3) (by norm_num) (by norm_num)
    obtain ⟨hY, hv⟩ := EqUpsWT.perm_alloc (hm 0) (hm 1) (hd (by decide : (0:Fin 3) ≠ 1)) (hA 0) (hA 1)
    exact ⟨_, hY, hv.symm⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have hline (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : EqUpsWT.wT s ≤ 27/20*s := by
      unfold EqUpsWT.wT
      split_ifs <;> linarith [hs.1, hs.2]
    calc
      _ ≤ ∑ i, (0 + (27/20) * ∫ ω, Y i ω ∂μ) :=
        Finset.sum_le_sum fun i _ => rho_le_affine EqUpsWT.wT_weight
          (fun s hs => by simpa using hline s hs) (hY.1 i) (hY.2.1 i) (EqRduCor.alloc_bound hY i)
      _ = _ := by simp only [zero_add, ← Finset.mul_sum, mean_sum hY, mul_one]

#print axioms pair_bound
#print axioms sharp_wT
theorem three_agent_upper (hw : IsWeight w) (hY : IsAlloc (fun _ => (1:ℝ)) Y)
    {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc 0 1) F) (hFc : ContinuousOn F (Icc 0 1))
    (hdom : ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → w a + w b ≤ F (a+b)) :
    ∑ i, rho μ w (Y i) ≤ (3/2) * F (2/3) := by
  let e (i : Fin 3) := ∫ ω, Y i ω ∂μ
  have hn (i) : 0 ≤ e i := integral_nonneg (hY.2.1 i)
  have he : e 0 + e 1 + e 2 = 1 := by simpa [e, Fin.sum_univ_three] using mean_sum hY
  let a := e 0 + e 1
  let b := e 0 + e 2
  let c := e 1 + e 2
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨add_nonneg (hn 0) (hn 1), by dsimp [a]; linarith [hn 2]⟩
  have hb : b ∈ Icc (0:ℝ) 1 := ⟨add_nonneg (hn 0) (hn 2), by dsimp [b]; linarith [hn 1]⟩
  have hc : c ∈ Icc (0:ℝ) 1 := ⟨add_nonneg (hn 1) (hn 2), by dsimp [c]; linarith [hn 0]⟩
  have hmid : (1/2)*a+(1/2)*b ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.1,hb.1], by linarith [ha.2,hb.2]⟩
  have h₁ := hF.2 ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2+1/2=1)
  have h₂ := hF.2 hmid hc (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num : (2:ℝ)/3+1/3=1)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (2/3)*((1/2)*a+(1/2)*b)+(1/3)*c = 2/3 by dsimp [a,b,c]; linarith] at h₂
  have hab := pair_bound (μ := μ) hw hY hF hFc hdom (by decide : (0:Fin 3) ≠ 1)
  have hac := pair_bound (μ := μ) hw hY hF hFc hdom (by decide : (0:Fin 3) ≠ 2)
  have hbc := pair_bound (μ := μ) hw hY hF hFc hdom (by decide : (1:Fin 3) ≠ 2)
  change _ ≤ F a at hab
  change _ ≤ F b at hac
  change _ ≤ F c at hbc
  rw [Fin.sum_univ_three]
  linarith

private noncomputable def halfTable : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/2, 1/2, 0], ![1/2, 0, 1/2], ![0, 1/2, 1/2]]

theorem three_agent_lower (ha : EqAtomless.Atomless μ) (hw : IsWeight w)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) (2/3)) :
    ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      ∑ i, rho μ w (Y i) = (3/2)*(w s + w (2/3-s)) := by
  suffices build : ∀ t ∈ Icc (1/3:ℝ) (2/3),
      ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
        ∑ i, rho μ w (Y i) = (3/2)*(w t + w (2/3-t)) by
    by_cases h : 1/3 ≤ s
    · exact build s ⟨h,hs.2⟩
    · obtain ⟨Y, hY, he⟩ := build (2/3-s) ⟨by linarith, by linarith [hs.1]⟩
      refine ⟨Y,hY,?_⟩
      rw [he, sub_sub_cancel, add_comm (w (2/3-s))]
  intro t ht
  obtain ⟨a,b,ha',hb',hab,htab,hscore⟩ := half_layer_probabilities w t ht
  let p : Fin 6 → ℝ := ![a,a,a,b,b,b]
  obtain ⟨C, hCm, hCd, hCu, hp⟩ := EqAtomless.partition μ ha MeasurableSet.univ p
    (by intro i; fin_cases i <;> simp [p, ha', hb'])
    (by simp [p, Fin.sum_univ_succ]; linarith)
  have hC : IsCellPartition C := ⟨hCm, hCd, fun ω => mem_iUnion.mp (by rw [hCu]; trivial)⟩
  let Y (i : Fin 3) := cellFun C (fun k => halfTable k i)
  have hY : IsAlloc (fun _ => (1:ℝ)) Y :=
    cell_isAlloc hC halfTable (fun k i => by fin_cases k <;> fin_cases i <;> norm_num [halfTable])
      (fun k _ _ => by fin_cases k <;> norm_num [halfTable, Fin.sum_univ_three])
  have hu (i : Fin 3) : rho μ w (Y i) = (w (a+2*b)+w a)/2 := by
    have hh := rho_cell_two_level (μ := μ) (d1 := 1/2) (d2 := 1/2) hw hC
      (by norm_num) (by norm_num) (a := fun k => halfTable k i)
      (by intro k; fin_cases k <;> fin_cases i <;> norm_num [halfTable])
    change rho μ w (Y i) = _ at hh
    rw [hh]
    fin_cases i <;> norm_num [hp, p, halfTable, Fin.sum_univ_succ] <;> ring_nf
  exact ⟨Y,hY,by simp only [hu, Fin.sum_const, nsmul_eq_mul]; exact hscore⟩

#print axioms three_agent_upper
#print axioms three_agent_lower

theorem three_agent_contact (ha : EqAtomless.Atomless μ)
    (hw : IsWeight w)
    {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc 0 1) F) (hFc : ContinuousOn F (Icc 0 1))
    (hdom : ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → w a + w b ≤ F (a+b))
    (hcontact : ∃ s ∈ Icc (0:ℝ) (2/3), F (2/3) = w s + w (2/3-s)) :
    IsGreatest {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      v = ∑ i, rho μ w (Y i)} (3/2 * F (2/3)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, he⟩ := hcontact
    obtain ⟨Y, hY, hv⟩ := three_agent_lower ha hw s hs
    exact ⟨Y, hY, by rw [he, hv]⟩
  · rintro _ ⟨Y, hY, rfl⟩
    exact three_agent_upper hw hY hF hFc hdom

theorem two_split_maximum (hwc : ContinuousOn w (Icc 0 1)) :
    ∃ s ∈ Icc (0:ℝ) (2/3), IsGreatest
      ((fun t => w t + w (2/3-t)) '' Icc (0:ℝ) (2/3)) (w s + w (2/3-s)) := by
  have hc : ContinuousOn (fun t => w t + w (2/3-t)) (Icc (0:ℝ) (2/3)) := by
    apply ContinuousOn.add
    · exact hwc.mono (Icc_subset_Icc_right (by norm_num))
    · exact hwc.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hc
  refine ⟨s,hs,⟨⟨s,hs,rfl⟩,?_⟩⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hmax ht

theorem allocation_majorisation {n : ℕ} (hw : IsWeight w)
    (l : Fin n → ℝ) (A : Fin n → Ω → ℝ) (hA : IsAlloc (fun _ => (1:ℝ)) A)
    {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc (0:ℝ) n) F) (hFc : ContinuousOn F (Icc 0 n))
    (hdom : ∀ p : Fin n → ℝ, (∀ i, p i ∈ Icc 0 1) →
      (∑ i, l i * w (p i)) ≤ F (∑ i, p i)) :
    ∑ i, l i * rho μ w (A i) ≤ F 1 := by
  let s (i : Fin n) := surv μ (A i)
  have hSm (i) : Measurable (s i) := (surv_antitone _).measurable
  have hS (i) (t : ℝ) : s i t ∈ Icc (0:ℝ) 1 := surv_mem t
  have hsum (t : ℝ) : (∑ i, s i t) ∈ Icc (0:ℝ) n := by
    refine ⟨Finset.sum_nonneg fun i _ => (hS i t).1, ?_⟩
    calc
      _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => (hS i t).2
      _ = _ := by simp
  have hm : Measurable (fun t => ∑ i, s i t) := Finset.measurable_fun_sum _ fun i _ => hSm i
  have hmean : (∫ t, ∑ i, s i t ∂ν) = 1 := by
    have hZ (i) : Integrable (A i) μ := integrable_of_bounded (hA.1 i) (hA.2.1 i)
      (EqRduCor.alloc_bound hA i)
    rw [integral_finsetSum _ (fun i _ =>
      integrable_of_bounded (hSm i) (fun t => (hS i t).1) (fun t => (hS i t).2))]
    conv_rhs => rw [← show (∑ i, ∫ ω, A i ω ∂μ) = 1 by
      rw [← integral_finsetSum _ (fun i _ => hZ i)]
      simp [hA.2.2]]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_eq_surv (hA.1 i) (hA.2.1 i) zero_le_one (EqRduCor.alloc_bound hA i),
      intervalIntegral.integral_of_le zero_le_one]
    rfl
  have hfint : Integrable (fun t => F (∑ i, s i t)) ν := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
    have hme : Measurable (fun t => F (∑ i, s i t)) :=
      (continuousOn_iff_continuous_domRestrict.mp hFc).measurable.comp
        (hm.subtype_mk (p := fun r => r ∈ Icc (0:ℝ) n) (h := hsum))
    exact Integrable.of_bound hme.aestronglyMeasurable C (Eventually.of_forall fun t => hC _ (hsum t))
  have hwint (i) : Integrable (fun t => w (s i t)) ν := by
    apply integrable_of_bounded (wsurv_antitone hw (A i)).measurable
    · intro t
      simpa only [hw.zero] using hw.mono (by simp) (hS i t) (hS i t).1
    · intro t
      simpa only [hw.one] using hw.mono (hS i t) (by simp) (hS i t).2
  simp_rw [rho_eq_interval hw.zero zero_le_one (EqRduCor.alloc_bound hA _),
    intervalIntegral.integral_of_le zero_le_one]
  exact majorisation_bound ν w F s l n hF hFc hdom (Eventually.of_forall fun t => ⟨fun i => hS i t, hsum t⟩)
    hmean (integrable_of_bounded hm (fun t => (hsum t).1) (fun t => (hsum t).2)) hfint hwint

#print axioms three_agent_contact
#print axioms two_split_maximum
#print axioms allocation_majorisation

end EqUpsHalf
