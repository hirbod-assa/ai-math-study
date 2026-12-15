/-
eq:rdu:cortk (Claude, wave 5, 11 Dec 2026): CONDITIONAL only on the shape facts of eq:rdu:tk.

Document (APPROACH/claims/eq.tex l.171): "Assume ER and H-RDU with w = w_g, g = 0.71 (so n >= 8)
and X = x in (0,x_0]; let agent 1 have the largest endowment mean. A competitive equilibrium exists
iff E xi_1 <= x beta or xi_1 = x, where beta = 0.13338233...; equivalently: there is no
equilibrium, at any price, whenever max_i E xi_i > x beta and P(xi_1 < x) > 0."

Wave 4 (eq_rdu_cortk.lean) took the whole criterion of eq:rdu:gamma / eq:rdu:cor(iii) for w_g as a
hypothesis. Now that criterion is proved (EqRduCorIII.cor_iii), so the only remaining hypotheses are
the analytic shape facts of Proposition eq:rdu:tk (i),(ii), which are not Lean-proved:
* `hshape` : w_g is cavex: continuous on [0,1], concave on [0,p0], convex on [p0,1] (rdu:tk (i));
* `hγ`, `hβγ` : gamma(w_g) = beta(w_g) = beta (IsGreatest of the contact set; beta = sInf of the
  affinity set), with 0 < beta < 1 (rdu:tk (ii)).
Proved and used: w_g is a weighting function (EqTK.wTK_weight, strictly increasing) and w_g is linear
on no [0, eps] (EqRduCortk.not_linear, rdu:tk (iii)).
Theorem `cortk_of_shape` (normalised x = 1): P atomless, xi a pointwise measurable allocation of 1,
agent i1 with the largest mean: an equilibrium (any probability Q << P, a.s. clearing) exists iff
E xi_{i1} <= beta or xi_{i1} = 1 a.s. (written P(xi_{i1} < 1) = 0).
The numerical value beta in (0.133382330, 0.133382331) is rdu:tk (ii) and is not used.
-/
import EqTK
import eq_rdu_cortk
import eq_rdu_cor_iii

open MeasureTheory Set Filter EqBase

namespace EqRduCortkShape

variable {Ω : Type*} [MeasurableSpace Ω]

theorem cortk_of_shape {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) {p0 : ℝ} (hp0 : p0 ∈ Icc (0:ℝ) 1)
    (hcont : ContinuousOn EqTK.wTK (Icc 0 1)) (hcav : ConcaveOn ℝ (Icc 0 p0) EqTK.wTK)
    (hvex : ConvexOn ℝ (Icc p0 1) EqTK.wTK) {β : ℝ}
    (hγ : IsGreatest {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p,
      EqTK.wTK x = LPDEA.D437.wbar EqTK.wTK x} β)
    (hβγ : sInf (EqRduCorIII.betaS EqTK.wTK) = β) (hβ0 : 0 < β) (hβ1 : β < 1)
    (xi : Fin (n+1) → Ω → ℝ) (hxi : IsAlloc (fun _ => (1:ℝ)) xi) (i1 : Fin (n+1))
    (hmax : ∀ i, ∫ ω, xi i ω ∂P ≤ ∫ ω, xi i1 ω ∂P) :
    (∃ Q : Measure Ω, ∃ _ : IsProbabilityMeasure Q, Q ≪ P ∧ ∃ Y : Fin (n+1) → Ω → ℝ,
      (∀ i, Measurable (Y i)) ∧ (∀ i ω, 0 ≤ Y i ω) ∧ (∀ i ω, Y i ω ≤ 1) ∧
      (∀ᵐ ω ∂P, ∑ i, Y i ω = 1) ∧ (∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q) ∧
      ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
        ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P EqTK.wTK Z ≤ rho P EqTK.wTK (Y i)) ↔
    (∫ ω, xi i1 ω ∂P ≤ β ∨ P.real {ω | xi i1 ω < 1} = 0) := by
  classical
  rw [EqRduCorIII.cor_iii P ha EqTK.wTK_weight hp0 hcont hcav hvex (by rw [hβγ]; exact hβ0) hγ hβ1
    xi hxi i1 hmax]
  have hxle : ∀ i ω, xi i ω ≤ 1 := fun i ω => EqRduCor.alloc_bound hxi i ω
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨hb1, hlt⟩ := hc
    have hlt1 : 0 < P.real {ω | xi i1 ω < 1} := lt_of_le_of_ne measureReal_nonneg hlt.symm
    apply h
    refine ⟨hb1, hlt1, fun hlin => ?_⟩
    -- `b_{i1} < 1`, so some other agent has a positive mean
    have hi := integrable_of_bounded (μ := P) (hxi.1 i1) (hxi.2.1 i1) (hxle i1)
    have hb1lt : ∫ ω, xi i1 ω ∂P < 1 := by
      have hpos : 0 < ∫ ω, (1 - xi i1 ω) ∂P := by
        rw [integral_pos_iff_support_of_nonneg (fun ω => sub_nonneg.2 (hxle i1 ω))
          ((integrable_const 1).sub hi)]
        have : 0 < P {ω | xi i1 ω < 1} := by
          rw [measureReal_def] at hlt1; exact (ENNReal.toReal_pos_iff.1 hlt1).1
        exact this.trans_le (measure_mono fun ω (hω : xi i1 ω < 1) =>
          show (1 - xi i1 ω) ≠ 0 by linarith)
      rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ,
        smul_eq_mul, mul_one] at hpos
      linarith
    have hxint : ∀ i, Integrable (xi i) P := fun i =>
      integrable_of_bounded (hxi.1 i) (hxi.2.1 i) (hxle i)
    have hbsum : ∑ i, ∫ ω, xi i ω ∂P = 1 := by
      rw [← integral_finset_sum _ (fun i _ => hxint i)]; simp [hxi.2.2]
    obtain ⟨j, hj, hjpos⟩ : ∃ j ∈ Finset.univ.erase i1, 0 < ∫ ω, xi j ω ∂P := by
      by_contra hcon
      push_neg at hcon
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)] at hbsum
      have := Finset.sum_nonpos hcon
      linarith
    obtain ⟨κ, -, hκ⟩ := hlin j (Finset.ne_of_mem_erase hj)
    have ht : 0 < 1 - ((∫ ω, xi i1 ω ∂P) - β) / (1 - β) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    exact EqRduCortk.not_linear _ κ (div_pos hjpos ht) hκ
  · rintro (hb | hz) ⟨hb1, hlt1, -⟩
    · linarith
    · linarith

#print axioms cortk_of_shape

end EqRduCortkShape
