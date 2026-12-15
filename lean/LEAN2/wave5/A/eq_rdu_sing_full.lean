/-
eq:rdu:sing (Claude, wave 5, 11 Dec 2026). FULL against the CURRENT text.

Document (APPROACH/claims/eq.tex l.123, corrected 11 Dec): "In a pointwise model (random variables are
functions, xi_i >= 0 and sum_i xi_i = 1 everywhere, budget int Y dQ <= int xi_i dQ for an arbitrary
probability Q on F, demands clearing almost surely), under the hypotheses of Theorem eq:rdu:price
every equilibrium has Q << P, hence Q = P."

Lean (`sing`): same hypotheses as EqRduPriceFull.price (atomless P, IsWeight w, (W0), (W_eps), (N),
xi measurable, >= 0, summing to 1 everywhere, demands measurable in [0,1], clearing P-a.s., budgets and
optimality under Q), but Q is an ARBITRARY probability measure on the same sigma-algebra.
Conclusion: Q << P and Q = P. Proof: EqRduSingFix.abs_continuous (wave 4) then EqRduPriceFull.price.
The wave-4 counterexample (eq_rdu_sing.lean) concerned the earlier wording without "sum xi_i = 1
everywhere"; the current text includes it, so no false statement remains.
-/
import eq_rdu_sing_fix
import eq_rdu_price_full

open MeasureTheory Set EqBase

namespace EqRduSingFull

variable {Ω : Type*} [MeasurableSpace Ω]

theorem sing {n : ℕ} (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : EqAtomless.Atomless P) {w : ℝ → ℝ} (hw : IsWeight w)
    (hW0 : ∀ p ∈ Ico (0:ℝ) 1, w p < 1) {ε : ℝ} (hε : 0 < ε) (hWe : ∀ p ∈ Icc 0 ε, p ≤ w p)
    (xi : Fin n → Ω → ℝ) (hxm : ∀ i, Measurable (xi i)) (hx0 : ∀ i ω, 0 ≤ xi i ω)
    (hxs : ∀ ω, ∑ i, xi i ω = 1)
    (hN : ∃ i j, i ≠ j ∧ 0 < P.real {ω | 0 < xi i ω} ∧ 0 < P.real {ω | 0 < xi j ω})
    (Y : Fin n → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (hY1 : ∀ i ω, Y i ω ≤ 1) (hYs : ∀ᵐ ω ∂P, ∑ i, Y i ω = 1)
    (hbud : ∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q)
    (hopt : ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P w Z ≤ rho P w (Y i)) :
    Q ≪ P ∧ Q = P := by
  have hac := EqRduSingFix.abs_continuous P Q ha hw hW0 hε hWe xi hxm hx0 hxs hN Y hYm hY0 hY1 hYs
    hbud hopt
  exact ⟨hac, EqRduPriceFull.price P Q ha hac hw hW0 hε hWe xi hxm hx0 hxs hN Y hYm hY0 hY1 hYs
    hbud hopt⟩

#print axioms sing

end EqRduSingFull
