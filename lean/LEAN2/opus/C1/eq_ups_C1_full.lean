/-
eq:ups:C1 (Example "literal UPS not convex under H-RDU"), bundled (opus/C1).

Modules (build order): EqBase → C1ab (parts (i),(ii)) ; EqBase → C1W3 → C1Core → C1iii (part (iii));
then this file.

(i)   n = 2, X ≡ 2, u(z) = min(z,1), w_C: cavex, concave envelope w̄_C, γ = 1/2; (36/125,93/125) and
      (1,0) are in UPS, their midpoint is not; K = UPS - R^2_+ is convex.
(ii)  same u, X, piecewise-linear w2: (1,0), (0,1) ∈ UPS, (1/2,1/2) ∉ UPS.
(iii) X ∈ {1,2}, P(X = 2) = 4/5, two distortion agents with the ten-piece w3 (cavex, γ = 1/2):
      the end points (1213/1504,1213/1504) and (105/376,253/188) are in UPS and the open segment
      between them misses UPS.

UPS is the document's set {(U_1(Y_1),U_2(Y_2)) : Y allocation of X} on an arbitrary probability
space (EqBase `UPS` for distortion agents, `upsU` for the RDU agents u = min(·,1)).
The atomless/ER assumption enters only through the existence of one event: P(E) = 1/5 in (i),
E ⊆ {X = 1} with P(E) = 1/10 in (iii); the `_ER` forms derive it from a uniform U (independent of X).
"The missing part is on the lower side": the excluded points lie in K (for (i),(ii) K = (-∞,1]^2;
for (iii), under ER, the closed segment lies in K(X), `seg_mem_K`).
Not covered: "by Proposition eq:ups:slice the same holds for every n ≥ 2" (both in (i) and in
(iii), together with "after scaling this is the H-RDU case X ≤ x0"), and the w_g interpolant remark.
-/
import C1ab
import C1iiiK

open MeasureTheory Set EqBase ProbabilityTheory

namespace EqUpsC1

universe u

/-- (iii) with the event taken from ER: a uniform `U` independent of `X` -/
theorem P1_mem_ER {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X U : Ω → ℝ} (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) (hU : Measurable U)
    (hunif : ∀ t ∈ Icc (0:ℝ) 1, μ.real {ω | U ω ≤ t} = t) (hind : IndepFun U X μ) :
    P1 ∈ UPS (n := 2) μ w3 X := by
  have hm := hind.measure_inter_preimage_eq_mul (Iic (1/2 : ℝ)) {(1:ℝ)} measurableSet_Iic
    (measurableSet_singleton 1)
  refine P1_mem hX hX12 hP2 (E := {ω | U ω ≤ 1/2} ∩ {ω | X ω = 1})
    ((measurableSet_le hU measurable_const).inter (mE1 hX)) inter_subset_right ?_
  have e : μ.real ({ω | U ω ≤ 1/2} ∩ {ω | X ω = 1}) =
      μ.real {ω | U ω ≤ 1/2} * μ.real {ω | X ω = 1} := by
    unfold Measure.real
    rw [← ENNReal.toReal_mul]; exact congrArg ENNReal.toReal hm
  rw [e, hunif _ ⟨by norm_num, by norm_num⟩, probE1 hX hX12 hP2]; norm_num

/-- Example eq:ups:C1, parts (i), (ii), (iii). -/
theorem eq_ups_C1_full :
    -- (i): the weighting function w_C
    (IsWeight wC ∧ IsCavex wC ∧ IsConcEnv wC wbC ∧ IsGreatest (gammaSet wC wbC) (1/2)) ∧
    -- (i): UPS for X ≡ 2, u = min(·,1)
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      (∀ E : Set Ω, MeasurableSet E → μ.real E = 1/5 →
        (![36/125, 93/125] : Fin 2 → ℝ) ∈ upsU μ wC) ∧
      (∀ U : Ω → ℝ, Measurable U → (∀ t ∈ Icc (0:ℝ) 1, μ.real {ω | U ω ≤ t} = t) →
        (![36/125, 93/125] : Fin 2 → ℝ) ∈ upsU μ wC) ∧
      (![1, 0] : Fin 2 → ℝ) ∈ upsU μ wC ∧
      (1/2 : ℝ) • (![36/125, 93/125] : Fin 2 → ℝ) + (1/2 : ℝ) • ![1, 0] ∉ upsU μ wC ∧
      (1/2 : ℝ) • (![36/125, 93/125] : Fin 2 → ℝ) + (1/2 : ℝ) • ![1, 0] ∈ KU μ wC ∧
      Convex ℝ (KU μ wC)) ∧
    -- (ii)
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      (![1, 0] : Fin 2 → ℝ) ∈ upsU μ w2 ∧ (![0, 1] : Fin 2 → ℝ) ∈ upsU μ w2 ∧
      (![1/2, 1/2] : Fin 2 → ℝ) ∉ upsU μ w2 ∧ (![1/2, 1/2] : Fin 2 → ℝ) ∈ KU μ w2) ∧
    -- (iii): the weighting function w3
    (IsWeight w3 ∧ IsCavex w3 ∧ IsConcEnv w3 wb3 ∧ IsGreatest (gammaSet w3 wb3) (1/2)) ∧
    -- (iii): two-valued wealth, distortion agents
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ),
      Measurable X → (∀ ω, X ω = 1 ∨ X ω = 2) → μ.real {ω | X ω = 2} = 4/5 →
      (![105/376, 253/188] : Fin 2 → ℝ) ∈ UPS (n := 2) μ w3 X ∧
      (∀ E : Set Ω, MeasurableSet E → E ⊆ {ω | X ω = 1} → μ.real E = 1/10 →
        (![1213/1504, 1213/1504] : Fin 2 → ℝ) ∈ UPS (n := 2) μ w3 X) ∧
      (∀ U : Ω → ℝ, Measurable U → (∀ t ∈ Icc (0:ℝ) 1, μ.real {ω | U ω ≤ t} = t) →
        IndepFun U X μ → (![1213/1504, 1213/1504] : Fin 2 → ℝ) ∈ UPS (n := 2) μ w3 X) ∧
      (∀ θ : ℝ, 0 < θ → θ < 1 →
        θ • (![1213/1504, 1213/1504] : Fin 2 → ℝ) + (1 - θ) • (![105/376, 253/188] : Fin 2 → ℝ)
          ∉ UPS (n := 2) μ w3 X) ∧
      -- lower side (under ER): the segment lies in K(X) = UPS(X) - R^2_+
      (∀ U : Ω → ℝ, Measurable U → (∀ t ∈ Icc (0:ℝ) 1, μ.real {ω | U ω ≤ t} = t) →
        IndepFun U X μ → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        θ • (![1213/1504, 1213/1504] : Fin 2 → ℝ) + (1 - θ) • (![105/376, 253/188] : Fin 2 → ℝ)
          ∈ Kset (n := 2) μ w3 X)) := by
  refine ⟨⟨wC_weight, wC_cavex, wC_env, wC_gamma⟩, fun Ω _ μ _ => ?_, fun Ω _ μ _ => ?_,
    ⟨w3_weight, w3_cavex, w3_env, w3_gamma⟩, fun Ω _ μ _ X hX hX12 hP2 => ?_⟩
  · refine ⟨fun E hE hPE => (C1_i hE hPE).1, fun U hU hunif => (C1_i_ER hU hunif).1, C1_i_one,
      C1_i_mid, ?_, KU_convex wC_weight⟩
    rw [KU_eq wC_weight]
    intro i; fin_cases i <;> simp <;> norm_num
  · refine ⟨C1_ii.1, C1_ii.2.1, C1_ii.2.2, ?_⟩
    rw [KU_eq w2_weight]
    intro i; fin_cases i <;> simp <;> norm_num
  · exact ⟨P2_mem hX hX12 hP2, fun E hE hE1 hPE => P1_mem hX hX12 hP2 hE hE1 hPE,
      fun U hU hunif hind => P1_mem_ER hX hX12 hP2 hU hunif hind,
      fun θ h0 h1 => seg_not_mem hX hX12 hP2 h0 h1,
      fun U hU hunif hind θ h0 h1 => seg_mem_K hX hX12 hP2 hU hunif hind h0 h1⟩

end EqUpsC1

#print axioms EqUpsC1.eq_ups_C1_full
