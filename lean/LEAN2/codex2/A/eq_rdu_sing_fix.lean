/-
eq:rdu:sing, corrected statement (Claude wave 4, 11 Dec 2026).

Document (APPROACH/claims/eq.tex, Proposition eq:rdu:sing): "In a pointwise model (random variables
are functions, xi_i >= 0 everywhere, budget int Y dQ <= int xi_i dQ for an arbitrary probability Q on
F, clearing almost surely), under the hypotheses of Theorem eq:rdu:price every equilibrium has Q << P,
hence Q = P."

FINDING (eq_rdu_sing.lean, EqRduSing.singular_price_counterexample): if the ENDOWMENTS also add up to
the total only P-almost surely, the statement is false (w = id, two agents, Q = (P + delta_2)/2,
endowments = demands = 1/2 off the P-null point 2 and 0 at 2). The written proof uses
1 = int sum_i xi_i dQ, i.e. endowment clearing Q-a.s.

This file proves the statement with endowment clearing everywhere (sum_i xi_i = 1 pointwise), which is
what the written proof uses; demands still clear only P-a.s. Theorem `abs_continuous`:
* P probability, atomless (EqAtomless.Atomless: every event of positive probability has a sub-event of
  strictly smaller positive probability) -- document's definition;
* w : IsWeight (nondecreasing on [0,1], w 0 = 0, w 1 = 1); (W0) w p < 1 for p in [0,1);
  (W_eps) p <= w p on [0, eps] for some eps > 0 -- document's (W0), (W_eps);
* Q an arbitrary probability measure on the same sigma-algebra (no absolute continuity assumed);
* endowments xi_i measurable, xi_i >= 0 everywhere, sum_i xi_i = 1 everywhere; (N) two distinct agents
  with P(xi_i > 0) > 0;
* demands Y_i measurable with 0 <= Y_i <= 1 everywhere (choice set {0 <= Y <= 1}), sum_i Y_i = 1 P-a.s.,
  affordable, and each Y_i maximises rho_w (EqBase.rho, distortion functional under P with strict
  survival function) over measurable 0 <= Z <= 1 with int Z dQ <= int xi_i dQ.
Conclusion: Q << P.
The second half of the sentence ("hence Q = P") is Theorem eq:rdu:price applied to Q << P; that theorem
is only PARTIAL in Lean (eq_rdu_price.lean), so it is not re-proved here.

Proof (differs from the written one in case (iii): no density q_a is needed). Let s be a measurable set
with P(s^c) = 0 carrying no P-singular mass of Q (Lebesgue decomposition). (A) If P(Y_i < 1) > 0 then
int_s Y_i dQ >= int xi_i dQ: otherwise min(1, Y_i 1_s + delta) is affordable for a small delta > 0 and,
by a shift of the layer integral and (W0), strictly better. (B) If this holds for all i, summing gives
Q(s) >= int sum xi dQ = 1, so Q(s^c) = 0 and Q << P. (C) If some Y_k = 1 a.s., then Y_j = 0 a.s. for an
agent j != k with P(xi_j > 0) > 0; if int xi_j dQ > 0 the constant min(1, int xi_j dQ) is affordable and
has positive value; otherwise xi_j = 0 Q-a.s. and an event B inside {xi_j > 0} with 0 < P(B) <= eps is
free and has value w(P(B)) >= P(B) > 0. Both contradict optimality.
-/
import EqBase
import EqAtomless
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

open MeasureTheory Set Filter EqBase
open scoped ENNReal

namespace EqRduSingFix

variable {Ω : Type*} [MeasurableSpace Ω]

/-- a measurable set of full `P`-measure on which `Q` has no `P`-singular mass -/
theorem singular_support (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ∃ s : Set Ω, MeasurableSet s ∧ P sᶜ = 0 ∧
      ∀ A : Set Ω, P A = 0 → Q (A ∩ s) = 0 := by
  obtain ⟨s, hs, hS0, hPc⟩ := Measure.mutuallySingular_singularPart Q P
  refine ⟨s, hs, hPc, fun A hPA => ?_⟩
  rw [Measure.haveLebesgueDecomposition_add Q P, Measure.add_apply]
  have h1 : Q.singularPart P (A ∩ s) = 0 := measure_mono_null inter_subset_right hS0
  have h2 : P.withDensity (Q.rnDeriv P) (A ∩ s) = 0 :=
    withDensity_absolutelyContinuous P _ (measure_mono_null inter_subset_left hPA)
  rw [h1, h2, add_zero]

/-- shifting a payoff up by `δ` (capped at 1) strictly raises its value when `P(Y ≤ 1-δ) > 0` -/
theorem shift_gain {P : Measure Ω} [IsProbabilityMeasure P] {w : ℝ → ℝ} (hw : IsWeight w)
    (hW0 : ∀ p ∈ Ico (0:ℝ) 1, w p < 1) {Y : Ω → ℝ} (hYm : Measurable Y)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hpos : 0 < P.real {ω | Y ω ≤ 1 - δ}) :
    rho P w Y < rho P w (fun ω => min 1 (Y ω + δ)) := by
  have hZ1 : ∀ ω, (fun ω => min 1 (Y ω + δ)) ω ≤ 1 := fun ω => min_le_left _ _
  rw [rho_eq_interval hw.zero zero_le_one hY1, rho_eq_interval hw.zero zero_le_one hZ1]
  have hf : Antitone (fun t => w (surv P Y t)) := wsurv_antitone hw Y
  have hfi : ∀ a b, IntervalIntegrable (fun t => w (surv P Y t)) volume a b :=
    fun a b => hf.intervalIntegrable
  have hg : Antitone (fun t => w (surv P (fun ω => min 1 (Y ω + δ)) t)) := wsurv_antitone hw _
  have hgi : ∀ a b, IntervalIntegrable (fun t => w (surv P (fun ω => min 1 (Y ω + δ)) t))
      volume a b := fun a b => hg.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgi 0 δ) (hgi δ 1)]
  have e1 : ∫ t in (0:ℝ)..δ, w (surv P (fun ω => min 1 (Y ω + δ)) t) = (δ - 0) * 1 := by
    refine integral_eq_const_on_Ioo hδ.le (fun t ht => ?_)
    have hset : {ω | t < min 1 (Y ω + δ)} = univ := by
      ext ω
      simp only [mem_setOf_eq, mem_univ, iff_true]
      exact lt_min (by linarith [ht.2]) (by linarith [hY0 ω, ht.2])
    show w (P.real {ω | t < min 1 (Y ω + δ)}) = 1
    rw [hset, probReal_univ, hw.one]
  have e2 : ∫ t in δ..1, w (surv P (fun ω => min 1 (Y ω + δ)) t) =
      ∫ t in δ..1, w (surv P Y (t - δ)) := by
    rw [intervalIntegral.integral_of_le hδ1, intervalIntegral.integral_of_le hδ1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have hset : {ω | t < min 1 (Y ω + δ)} = {ω | t - δ < Y ω} := by
      ext ω
      simp only [mem_setOf_eq, lt_min_iff]
      constructor
      · rintro ⟨_, h⟩; linarith
      · intro h; exact ⟨ht.2, by linarith⟩
    show w (P.real {ω | t < min 1 (Y ω + δ)}) = w (P.real {ω | t - δ < Y ω})
    rw [hset]
  rw [e1, e2, intervalIntegral.integral_comp_sub_right (fun t => w (surv P Y t)) δ, sub_self,
    ← intervalIntegral.integral_add_adjacent_intervals (hfi 0 (1 - δ)) (hfi (1 - δ) 1)]
  have hbound : ∫ t in (1 - δ)..1, w (surv P Y t) ≤ ∫ _ in (1 - δ)..1, w (surv P Y (1 - δ)) :=
    intervalIntegral.integral_mono_on (by linarith) (hfi _ _) intervalIntegrable_const
      (fun t ht => hf ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, show (1:ℝ) - (1 - δ) = δ by ring] at hbound
  have hlt : w (surv P Y (1 - δ)) < 1 := by
    apply hW0
    refine ⟨surv_nonneg _, ?_⟩
    have hm : MeasurableSet {ω | Y ω ≤ 1 - δ} := measurableSet_le hYm measurable_const
    have hh := measureReal_add_measureReal_compl (μ := P) hm
    have hcomp : {ω | Y ω ≤ 1 - δ}ᶜ = {ω | 1 - δ < Y ω} := by ext; simp [not_le]
    rw [hcomp, probReal_univ] at hh
    show P.real {ω | 1 - δ < Y ω} < 1
    linarith
  have h3 : δ * w (surv P Y (1 - δ)) < δ * 1 := mul_lt_mul_of_pos_left hlt hδ
  linarith

/-- Corrected eq:rdu:sing: with endowments clearing everywhere and demands clearing `P`-a.s., every
equilibrium price `Q` (an arbitrary probability measure) is absolutely continuous w.r.t. `P`. -/
theorem abs_continuous {n : ℕ} (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : EqAtomless.Atomless P) {w : ℝ → ℝ} (hw : IsWeight w)
    (hW0 : ∀ p ∈ Ico (0:ℝ) 1, w p < 1) {ε : ℝ} (hε : 0 < ε) (hWe : ∀ p ∈ Icc 0 ε, p ≤ w p)
    (xi : Fin n → Ω → ℝ) (hxm : ∀ i, Measurable (xi i)) (hx0 : ∀ i ω, 0 ≤ xi i ω)
    (hxs : ∀ ω, ∑ i, xi i ω = 1)
    (hN : ∃ i j, i ≠ j ∧ 0 < P.real {ω | 0 < xi i ω} ∧ 0 < P.real {ω | 0 < xi j ω})
    (Y : Fin n → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (hY1 : ∀ i ω, Y i ω ≤ 1) (hYs : ∀ᵐ ω ∂P, ∑ i, Y i ω = 1)
    (_hbud : ∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q)
    (hopt : ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P w Z ≤ rho P w (Y i)) :
    Q ≪ P := by
  classical
  obtain ⟨s, hs, hPs, hQs⟩ := singular_support P Q
  have hxle : ∀ i ω, xi i ω ≤ 1 := fun i ω => by
    rw [← hxs ω]; exact Finset.single_le_sum (fun j _ => hx0 j ω) (Finset.mem_univ i)
  have hxi : ∀ i, Integrable (xi i) Q := fun i => integrable_of_bounded (hxm i) (hx0 i) (hxle i)
  have hIi : ∀ i, Integrable (s.indicator (Y i)) Q :=
    fun i => (integrable_of_bounded (hYm i) (hY0 i) (hY1 i)).indicator hs
  have hsP : ∀ᵐ ω ∂P, ω ∈ s := by
    rw [ae_iff]; exact hPs
  -- (A) an agent who does not take everything spends her whole budget on `s`
  have stepA : ∀ i, 0 < P.real {ω | Y i ω < 1} →
      ∫ ω, xi i ω ∂Q ≤ ∫ ω, s.indicator (Y i) ω ∂Q := by
    intro i hi
    by_contra hlt
    push_neg at hlt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < P.real {ω | Y i ω ≤ 1 - 1 / ((m:ℝ) + 2)} := by
      by_contra hcon
      push_neg at hcon
      have hnull : ∀ m : ℕ, P {ω | Y i ω ≤ 1 - 1 / ((m:ℝ) + 2)} = 0 := fun m => by
        have h0 := le_antisymm (hcon m) measureReal_nonneg
        rwa [measureReal_eq_zero_iff] at h0
      have hU : {ω | Y i ω < 1} ⊆ ⋃ m : ℕ, {ω | Y i ω ≤ 1 - 1 / ((m:ℝ) + 2)} := by
        intro ω hω
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (show Y i ω < 1 from hω))
        refine mem_iUnion.mpr ⟨m, ?_⟩
        show Y i ω ≤ 1 - 1 / ((m:ℝ) + 2)
        have : 1 / ((m:ℝ) + 2) ≤ 1 / ((m:ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have h0 : P {ω | Y i ω < 1} = 0 := measure_mono_null hU (measure_iUnion_null hnull)
      simp [measureReal_def, h0] at hi
    set b := ∫ ω, xi i ω ∂Q
    set c := ∫ ω, s.indicator (Y i) ω ∂Q
    set δ := min (1 / ((m:ℝ) + 2)) (b - c) with hδdef
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hδa : δ ≤ 1 / ((m:ℝ) + 2) := min_le_left _ _
    have hδb : δ ≤ b - c := min_le_right _ _
    have hδ1 : δ ≤ 1 := hδa.trans (by
      rw [div_le_one (by positivity)]; linarith [show (0:ℝ) ≤ m from m.cast_nonneg])
    have hpos : 0 < P.real {ω | Y i ω ≤ 1 - δ} :=
      lt_of_lt_of_le hm (measureReal_mono (fun ω (h : Y i ω ≤ 1 - 1 / ((m:ℝ) + 2)) =>
        show Y i ω ≤ 1 - δ by linarith))
    have hZm : Measurable (fun ω => min 1 (s.indicator (Y i) ω + δ)) :=
      measurable_const.min (((hYm i).indicator hs).add measurable_const)
    have hind0 : ∀ ω, 0 ≤ s.indicator (Y i) ω := fun ω => indicator_nonneg (fun ω _ => hY0 i ω) ω
    have hZ0 : ∀ ω, 0 ≤ min 1 (s.indicator (Y i) ω + δ) :=
      fun ω => le_min zero_le_one (by linarith [hind0 ω])
    have hZ1 : ∀ ω, min 1 (s.indicator (Y i) ω + δ) ≤ 1 := fun ω => min_le_left _ _
    have hcost : ∫ ω, min 1 (s.indicator (Y i) ω + δ) ∂Q ≤ b := by
      calc ∫ ω, min 1 (s.indicator (Y i) ω + δ) ∂Q
          ≤ ∫ ω, (s.indicator (Y i) ω + δ) ∂Q :=
            integral_mono (integrable_of_bounded hZm hZ0 hZ1) ((hIi i).add (integrable_const δ))
              (fun ω => min_le_right _ _)
        _ = c + δ := by rw [integral_add (hIi i) (integrable_const δ), integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ ≤ b := by linarith
    have hae : (fun ω => min 1 (s.indicator (Y i) ω + δ)) =ᵐ[P] fun ω => min 1 (Y i ω + δ) := by
      filter_upwards [hsP] with ω hω
      simp [indicator_of_mem hω]
    have hgain := shift_gain hw hW0 (hYm i) (hY0 i) (hY1 i) hδ hδ1 hpos
    have hle := hopt i _ hZm hZ0 hZ1 hcost
    rw [rho_congr_ae hae] at hle
    linarith
  by_cases hall : ∀ i, 0 < P.real {ω | Y i ω < 1}
  · -- (B) every agent spends on `s`, so `Q(s) = 1`
    have hsumx : ∑ i, ∫ ω, xi i ω ∂Q = 1 := by
      rw [← integral_finsetSum _ (fun i _ => hxi i)]; simp [hxs]
    have hbadm : MeasurableSet {ω | ¬ (∑ i, Y i ω = 1)} :=
      (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => hYm i) measurable_const).compl
    have hbad : Q ({ω | ¬ (∑ i, Y i ω = 1)} ∩ s) = 0 := hQs _ (ae_iff.1 hYs)
    have hsumc : ∑ i, ∫ ω, s.indicator (Y i) ω ∂Q = Q.real s := by
      rw [← integral_finsetSum _ (fun i _ => hIi i)]
      have hae : (fun ω => ∑ i, s.indicator (Y i) ω) =ᵐ[Q] s.indicator (fun _ => (1:ℝ)) := by
        rw [EventuallyEq, ae_iff]
        refine measure_mono_null (fun ω hω => ?_) hbad
        simp only [mem_setOf_eq] at hω
        by_cases hωs : ω ∈ s
        · refine ⟨fun h => hω ?_, hωs⟩
          simp only [indicator_of_mem hωs]; exact h
        · exfalso; apply hω; simp [indicator_of_notMem hωs]
      rw [integral_congr_ae hae, integral_indicator_const _ hs]; simp
    have hge : 1 ≤ Q.real s := by
      rw [← hsumx, ← hsumc]; exact Finset.sum_le_sum fun i _ => stepA i (hall i)
    have hQc : Q sᶜ = 0 := by
      have h1 : Q.real sᶜ = 0 := by
        rw [measureReal_compl hs, probReal_univ]
        linarith [measureReal_le_one (μ := Q) (s := s)]
      rwa [measureReal_eq_zero_iff] at h1
    intro A hPA
    have hT := measure_toMeasurable (μ := P) A
    rw [hPA] at hT
    refine measure_mono_null (subset_toMeasurable P A) ?_
    refine le_antisymm ?_ bot_le
    calc Q (toMeasurable P A) ≤ Q (toMeasurable P A ∩ s) + Q (toMeasurable P A \ s) :=
          measure_le_inter_add_sdiff _ _ _
      _ ≤ 0 + 0 := by
          gcongr
          · exact (hQs _ hT).le
          · exact (measure_mono (fun ω (h : ω ∈ toMeasurable P A \ s) => h.2)).trans hQc.le
      _ = 0 := by simp
  · -- (C) some agent takes everything: then a second agent with positive endowment can improve
    exfalso
    push_neg at hall
    obtain ⟨k, hk⟩ := hall
    have hk0 : P {ω | Y k ω < 1} = 0 := by
      have h0 := le_antisymm hk measureReal_nonneg
      rwa [measureReal_eq_zero_iff] at h0
    obtain ⟨j, hjk, hj⟩ : ∃ j, j ≠ k ∧ 0 < P.real {ω | 0 < xi j ω} := by
      obtain ⟨i₁, i₂, h12, h1, h2⟩ := hN
      by_cases h : i₁ = k
      · exact ⟨i₂, fun h' => h12 (h.trans h'.symm), h2⟩
      · exact ⟨i₁, h, h1⟩
    have hYk : ∀ᵐ ω ∂P, 1 ≤ Y k ω := by
      rw [ae_iff]; simpa [not_le] using hk0
    have hYj : Y j =ᵐ[P] fun _ => (0:ℝ) := by
      filter_upwards [hYs, hYk] with ω hs1 hk1
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j, k} : Finset (Fin n)))
        (f := fun i => Y i ω) (fun i _ _ => hY0 i ω)
      rw [Finset.sum_pair hjk, hs1] at hpair
      exact le_antisymm (by linarith) (hY0 j ω)
    have hvj : rho P w (Y j) = 0 := by rw [rho_congr_ae hYj, rho_const hw le_rfl]
    have hb0 : 0 ≤ ∫ ω, xi j ω ∂Q := integral_nonneg (hx0 j)
    rcases hb0.lt_or_eq with hbpos | hbz
    · -- positive budget: a constant payoff
      set t := min 1 (∫ ω, xi j ω ∂Q)
      have ht : 0 < t := lt_min zero_lt_one hbpos
      have hle := hopt j (fun _ => t) measurable_const (fun _ => ht.le) (fun _ => min_le_left _ _)
        (by simp [t, min_le_right])
      rw [rho_const hw ht.le, hvj] at hle
      linarith
    · -- zero budget: a free event inside `{xi_j > 0}`
      have hxq : (fun ω => xi j ω) =ᵐ[Q] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω => hx0 j ω) (hxi j)).1 hbz.symm
      have hEm : MeasurableSet {ω | 0 < xi j ω} := measurableSet_lt measurable_const (hxm j)
      have hQE : Q {ω | 0 < xi j ω} = 0 := by
        rw [EventuallyEq, ae_iff] at hxq
        refine measure_mono_null (fun ω (h : 0 < xi j ω) => ?_) hxq
        show ¬ (xi j ω = (0 : Ω → ℝ) ω)
        simp only [Pi.zero_apply]; exact h.ne'
      obtain ⟨B, hBE, hBm, hBpos, hBε⟩ := EqAtomless.small P ha hEm hj hε
      have hQB : Q B = 0 := measure_mono_null hBE hQE
      have hcostB : ∫ ω, B.indicator (fun _ => (1:ℝ)) ω ∂Q ≤ ∫ ω, xi j ω ∂Q := by
        rw [integral_indicator_const _ hBm, ← hbz]
        simp [measureReal_def, hQB]
      have hle := hopt j _ (measurable_const.indicator hBm)
        (fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
        (fun ω => by by_cases h : ω ∈ B <;> simp [h]) hcostB
      rw [rho_ind hw B zero_le_one, one_mul, hvj] at hle
      have := hWe _ ⟨measureReal_nonneg, hBε⟩
      linarith

#print axioms singular_support
#print axioms shift_gain
#print axioms abs_continuous

end EqRduSingFix
