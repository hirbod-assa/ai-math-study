/-
eq:rdu:uniq, uniqueness part (Claude, wave 5, 11 Dec 2026).

Document (APPROACH/claims/eq.tex, Corollary eq:rdu:uniq): "In the source's proposition (ER, H-RDU,
X = x in (0,x_0], E xi_i <= x beta_w), if moreover w(p) < 1 for p < 1 and beta_w < 1, then P is the
only equilibrium price. Without (W0) uniqueness can fail: [example]."
The counterexample is checked in eq_rdu_uniq.lean (EqRduUniq.nonunique_price_example, wave 4).

Lean (`uniq`), after the subsection's normalisation x = 1 (agents are distortion agents with w):
* P atomless (ER implies atomless; EqQuantile.exists_uniform gives the converse for constant X);
* w : IsWeight, wb its concave envelope (EqBase.IsConcEnv), H-RDU's contact condition w = wb on
  [0, 1/n], n >= 2 (cavexity of w is not needed);
* (W0) w p < 1 on [0,1); a number beta_w < 1 with E xi_i <= beta_w for every i (the source's beta_w
  enters only through these two facts, so its exact definition does not matter);
* xi a pointwise measurable allocation of 1; Q << P (the document's definition of an equilibrium
  price); demands as in EqRduPriceFull.price.
Conclusion: Q = P. Proof as in the document: (W_eps) holds with eps = 1/n because wb(p) >= p, and
(N) holds because the means add up to 1 while each is <= beta_w < 1; then EqRduPriceFull.price.
-/
import eq_rdu_price_full

open MeasureTheory Set EqBase

namespace EqRduUniqFull

variable {Ω : Type*} [MeasurableSpace Ω]

/-- a concave majorant of a weighting function lies above the diagonal -/
lemma env_ge_id {w wb : ℝ → ℝ} (hw : IsWeight w) (henv : IsConcEnv w wb) {p : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) : p ≤ wb p := by
  have h0 : 0 ≤ wb 0 := by have := henv.2.1 0 (by simp); rwa [hw.zero] at this
  have h1 : 1 ≤ wb 1 := by have := henv.2.1 1 (by simp); rwa [hw.one] at this
  have := concave_chord henv.1 le_rfl zero_lt_one le_rfl hp.1 hp.2
  nlinarith [hp.1, hp.2]

theorem uniq {n : ℕ} (hn : 2 ≤ n) (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ha : EqAtomless.Atomless P) (hQP : Q ≪ P) {w wb : ℝ → ℝ}
    (hw : IsWeight w) (henv : IsConcEnv w wb) (hcont : ∀ p ∈ Icc (0:ℝ) (1/n), w p = wb p)
    (hW0 : ∀ p ∈ Ico (0:ℝ) 1, w p < 1) {betaw : ℝ} (hbeta : betaw < 1)
    (xi : Fin n → Ω → ℝ) (hxm : ∀ i, Measurable (xi i)) (hx0 : ∀ i ω, 0 ≤ xi i ω)
    (hxs : ∀ ω, ∑ i, xi i ω = 1) (hmean : ∀ i, ∫ ω, xi i ω ∂P ≤ betaw)
    (Y : Fin n → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (hY1 : ∀ i ω, Y i ω ≤ 1) (hYs : ∀ᵐ ω ∂P, ∑ i, Y i ω = 1)
    (hbud : ∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q)
    (hopt : ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P w Z ≤ rho P w (Y i)) :
    Q = P := by
  classical
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε : (0:ℝ) < 1/n := by positivity
  have hn1 : (1:ℝ)/n ≤ 1 := by
    rw [div_le_one hnpos]; exact_mod_cast (by omega : 1 ≤ n)
  have hWe : ∀ p ∈ Icc 0 ((1:ℝ)/n), p ≤ w p := fun p hp => by
    rw [hcont p hp]; exact env_ge_id hw henv ⟨hp.1, hp.2.trans hn1⟩
  -- (N)
  have hxle : ∀ i ω, xi i ω ≤ 1 := fun i ω => by
    rw [← hxs ω]; exact Finset.single_le_sum (fun j _ => hx0 j ω) (Finset.mem_univ i)
  have hxi : ∀ i, Integrable (xi i) P := fun i => integrable_of_bounded (hxm i) (hx0 i) (hxle i)
  have hsum : ∑ i, ∫ ω, xi i ω ∂P = 1 := by
    rw [← integral_finset_sum _ (fun i _ => hxi i)]; simp [hxs]
  have hposP : ∀ i, 0 < ∫ ω, xi i ω ∂P → 0 < P.real {ω | 0 < xi i ω} := by
    intro i hi
    by_contra h
    push_neg at h
    have hnull : P {ω | 0 < xi i ω} = 0 :=
      (measureReal_eq_zero_iff (μ := P)).1 (le_antisymm h measureReal_nonneg)
    have hz : (fun ω => xi i ω) =ᵐ[P] fun _ => (0:ℝ) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
      exact le_antisymm (not_lt.1 hω) (hx0 i ω)
    rw [integral_congr_ae hz, integral_zero] at hi
    exact lt_irrefl _ hi
  obtain ⟨i, hi⟩ : ∃ i, 0 < ∫ ω, xi i ω ∂P := by
    by_contra h
    push_neg at h
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    linarith
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ 0 < ∫ ω, xi j ω ∂P := by
    by_contra h
    push_neg at h
    have hrest : ∑ k ∈ Finset.univ.erase i, ∫ ω, xi k ω ∂P ≤ 0 :=
      Finset.sum_nonpos fun k hk => h k (Finset.ne_of_mem_erase hk)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    linarith [hmean i]
  have hN : ∃ i j, i ≠ j ∧ 0 < P.real {ω | 0 < xi i ω} ∧ 0 < P.real {ω | 0 < xi j ω} :=
    ⟨i, j, hji.symm, hposP i hi, hposP j hj⟩
  exact EqRduPriceFull.price P Q ha hQP hw hW0 hε hWe xi hxm hx0 hxs hN Y hYm hY0 hY1 hYs hbud hopt

#print axioms uniq

end EqRduUniqFull
