/-
eq:rdu:price (Claude, wave 5, 11 Dec 2026). FULL.

Document (APPROACH/claims/eq.tex, Theorem eq:rdu:price): "Let P be atomless, n >= 2, w satisfy (W0)
and (W_eps), and xi satisfy (N). Then every competitive equilibrium with Q << P has Q = P. No strict
monotonicity of w, no condition on the size of the endowments and no shape condition are needed."
Setting of Section eq:rdu (x = 1): distortion agents rho = rho_w, choice set {0 <= Y <= 1},
endowments xi in A_n(1), competitive equilibrium (Y_1..Y_n, Q): (Y_i) in A_n(1), Q << P, each Y_i
maximises rho over 0 <= Y <= 1 with E_Q Y <= E_Q xi_i.

Lean (`price`):
* P probability, EqAtomless.Atomless P (document's "atomless");
* w : EqBase.IsWeight (nondecreasing on [0,1], w 0 = 0, w 1 = 1); (W0) w p < 1 on [0,1);
  (W_eps) p <= w p on [0, eps], eps > 0;
* xi : Fin n -> Omega -> R measurable, xi_i >= 0, sum_i xi_i = 1 everywhere (an allocation of 1; an
  a.s. allocation can be changed on a P-null set, which changes no budget since Q << P);
  (N) two distinct agents with P(xi_i > 0) > 0 (this gives n >= 2);
* Q a probability measure with Q << P;
* Y measurable, 0 <= Y_i <= 1 everywhere, sum_i Y_i = 1 P-a.s. (clearing almost surely), budgets
  int Y_i dQ <= int xi_i dQ, and optimality of Y_i for rho = EqBase.rho P w over measurable
  0 <= Z <= 1 with int Z dQ <= int xi_i dQ.
Conclusion: Q = P.
Proof as in the document: Step 1 (all demands a.s. constant if q = dQ/dP is not a.s. constant) by
EqCheapest.cost_efficient / countermonotone; the covariance argument is replaced by the equivalent
pointwise one: sum_i (q w - q w')(Y_i w - Y_i w') = (q w - q w')(1 - 1) = 0 with every term <= 0.
Step 2 (a small bet on a cheap event, or a free event / a constant payoff when one agent takes
everything) as in the document.
No difference from the document's statement.
-/
import EqBase
import EqAtomless
import EqQuantile
import EqCheapest
import eq_rdu_sing_fix

open MeasureTheory Set Filter EqBase EqCheapest
open scoped ENNReal

namespace EqRduPriceFull

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the profitable-bet arithmetic (EqRduPrice.profitable_bet, repeated to keep imports narrow) -/
theorem profitable_bet (c q p : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hcheap : q < p) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 < b ∧ a+b ≤ 1 ∧ a+b*q = c ∧ c < a+b*p := by
  let b := min c (1-c)
  have hb : 0 < b := lt_min hc₀ (sub_pos.mpr hc₁)
  have hbc : b ≤ c := min_le_left _ _
  have hb1 : b ≤ 1-c := min_le_right _ _
  have h1 := mul_nonneg hb.le hq₀
  have h2 := mul_le_mul_of_nonneg_left hq₁ hb.le
  refine ⟨c-b*q,b,by linarith,hb,by linarith,by ring,?_⟩
  nlinarith [mul_pos hb (sub_pos.mpr hcheap)]

/-- **eq:rdu:price.** Every competitive equilibrium with `Q ≪ P` has `Q = P`. -/
theorem price {n : ℕ} (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : EqAtomless.Atomless P) (hQP : Q ≪ P) {w : ℝ → ℝ} (hw : IsWeight w)
    (hW0 : ∀ p ∈ Ico (0:ℝ) 1, w p < 1) {ε : ℝ} (hε : 0 < ε) (hWe : ∀ p ∈ Icc 0 ε, p ≤ w p)
    (xi : Fin n → Ω → ℝ) (hxm : ∀ i, Measurable (xi i)) (hx0 : ∀ i ω, 0 ≤ xi i ω)
    (hxs : ∀ ω, ∑ i, xi i ω = 1)
    (hN : ∃ i j, i ≠ j ∧ 0 < P.real {ω | 0 < xi i ω} ∧ 0 < P.real {ω | 0 < xi j ω})
    (Y : Fin n → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (hY1 : ∀ i ω, Y i ω ≤ 1) (hYs : ∀ᵐ ω ∂P, ∑ i, Y i ω = 1)
    (hbud : ∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q)
    (hopt : ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P w Z ≤ rho P w (Y i)) :
    Q = P := by
  classical
  set q := dens Q P with hqdef
  have hqm : Measurable q := dens_meas
  have hqi : Integrable q P := dens_int
  have hxle : ∀ i ω, xi i ω ≤ 1 := fun i ω => by
    rw [← hxs ω]; exact Finset.single_le_sum (fun j _ => hx0 j ω) (Finset.mem_univ i)
  have hxi : ∀ i, Integrable (xi i) Q := fun i => integrable_of_bounded (hxm i) (hx0 i) (hxle i)
  have hint1 : ∫ ω, q ω ∂P = 1 := by
    have := dens_set hQP univ
    rw [setIntegral_univ, probReal_univ] at this; exact this.symm
  -- it suffices to show `q = 1` a.e.
  suffices hq1 : q =ᵐ[P] fun _ => (1:ℝ) by
    have hr : Q.rnDeriv P =ᵐ[P] fun _ => (1:ℝ≥0∞) := by
      filter_upwards [hq1, Measure.rnDeriv_lt_top Q P] with ω h hlt
      have h' : (Q.rnDeriv P ω).toReal = 1 := h
      rw [← ENNReal.ofReal_toReal hlt.ne, h', ENNReal.ofReal_one]
    rw [← Measure.withDensity_rnDeriv_eq Q P hQP, withDensity_congr_ae hr]
    exact withDensity_one
  by_contra hq1
  -- Case B: some agent takes everything
  by_cases hall : ∀ i, 0 < P.real {ω | Y i ω < 1}
  swap
  · push_neg at hall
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
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({j, k} : Finset (Fin n))) (f := fun i => Y i ω) (fun i _ _ => hY0 i ω)
      rw [Finset.sum_pair hjk, hs1] at hpair
      exact le_antisymm (by linarith) (hY0 j ω)
    have hvj : rho P w (Y j) = 0 := by rw [rho_congr_ae hYj, rho_const hw le_rfl]
    have hb0 : 0 ≤ ∫ ω, xi j ω ∂Q := integral_nonneg (hx0 j)
    rcases hb0.lt_or_eq with hbpos | hbz
    · set t := min 1 (∫ ω, xi j ω ∂Q)
      have ht : 0 < t := lt_min zero_lt_one hbpos
      have hle := hopt j (fun _ => t) measurable_const (fun _ => ht.le) (fun _ => min_le_left _ _)
        (by simp [t, min_le_right])
      rw [rho_const hw ht.le, hvj] at hle
      linarith
    · have hxq : (fun ω => xi j ω) =ᵐ[Q] 0 :=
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
  -- Case A: every demand is cost-efficient
  have hcm : ∀ i, ∃ N : Set Ω, P N = 0 ∧
      ∀ ω ω', ω ∉ N → ω' ∉ N → (q ω - q ω') * (Y i ω - Y i ω') ≤ 0 := fun i =>
    countermonotone (cost_efficient ha hQP hw hW0 (hYm i) (hY0 i) (hY1 i) (hbud i) (hopt i)
      (hall i))
  choose N hN0 hNc using hcm
  set M := (⋃ i, N i) ∪ {ω | ¬ ∑ i, Y i ω = 1} with hM
  have hM0 : P M = 0 := by
    refine measure_union_null (measure_iUnion_null hN0) ?_
    exact ae_iff.1 hYs
  have hnotM : ∀ ω, ω ∉ M → (∀ i, ω ∉ N i) ∧ ∑ i, Y i ω = 1 := by
    intro ω hω
    refine ⟨fun i h => hω (Or.inl (mem_iUnion.2 ⟨i, h⟩)), ?_⟩
    by_contra h; exact hω (Or.inr h)
  -- each pair outside `M`: all products vanish
  have hzero : ∀ i ω ω', ω ∉ M → ω' ∉ M → (q ω - q ω') * (Y i ω - Y i ω') = 0 := by
    intro i ω ω' hω hω'
    obtain ⟨h1, s1⟩ := hnotM ω hω
    obtain ⟨h2, s2⟩ := hnotM ω' hω'
    have hsum : ∑ j, (q ω - q ω') * (Y j ω - Y j ω') = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, s1, s2, sub_self, mul_zero]
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hNc j ω ω' (h1 j) (h2 j))).1 hsum i
      (Finset.mem_univ i)
  -- `q` takes two values outside `M`
  have hMc : (Mᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    have : P univ = 0 := h ▸ hM0
    simp at this
  obtain ⟨ω0, hω0⟩ := hMc
  obtain ⟨ω1, hω1, hq01⟩ : ∃ ω1, ω1 ∉ M ∧ q ω0 ≠ q ω1 := by
    by_contra h
    push_neg at h
    apply hq1
    have hc : q =ᵐ[P] fun _ => q ω0 := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun ω hω => ?_) hM0
      by_contra hωM
      exact hω (h ω hωM).symm
    have : q ω0 = 1 := by
      rw [integral_congr_ae hc, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint1
      exact hint1
    rw [this] at hc; exact hc
  -- every demand is constant outside `M`
  have hconst : ∀ i ω, ω ∉ M → Y i ω = Y i ω0 := by
    intro i ω hω
    have hne : ∀ ω', ω' ∉ M → q ω ≠ q ω' → Y i ω = Y i ω' := fun ω' hω' hq => by
      have := hzero i ω ω' hω hω'
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hq
      · exact sub_eq_zero.1 h
    have h01 : Y i ω0 = Y i ω1 := by
      have := hzero i ω0 ω1 hω0 hω1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hq01
      · exact sub_eq_zero.1 h
    by_cases h : q ω = q ω0
    · rw [hne ω1 hω1 (by rw [h]; exact hq01), h01]
    · exact hne ω0 hω0 h
  set c : Fin n → ℝ := fun i => Y i ω0
  have hYc : ∀ i, Y i =ᵐ[P] fun _ => c i := by
    intro i
    rw [EventuallyEq, ae_iff]
    exact measure_mono_null (fun ω hω => by_contra fun hωM => hω (hconst i ω hωM)) hM0
  have hcsum : ∑ i, c i = 1 := (hnotM ω0 hω0).2
  have hc1 : ∀ i, c i < 1 := by
    intro i
    refine lt_of_le_of_ne (hY1 i ω0) fun h => ?_
    have := hall i
    have hnull : P {ω | Y i ω < 1} = 0 := by
      refine measure_mono_null (fun ω (hω : Y i ω < 1) => ?_) hM0
      by_contra hωM
      rw [hconst i ω hωM] at hω
      exact absurd h (ne_of_lt hω)
    simp [measureReal_def, hnull] at this
  obtain ⟨j, hj0⟩ : ∃ j, 0 < c j := by
    by_contra h
    push_neg at h
    have : ∑ i, c i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  -- Step 2: a cheap small event
  have hqlt : 0 < P.real {ω | q ω < 1} := by
    by_contra h
    push_neg at h
    have hnull : P {ω | q ω < 1} = 0 :=
      (measureReal_eq_zero_iff (μ := P)).1 (le_antisymm h measureReal_nonneg)
    have hge : ∀ᵐ ω ∂P, 0 ≤ q ω - 1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
      have : ¬ q ω < 1 := hω
      linarith
    have hint0 : ∫ ω, (q ω - 1) ∂P = 0 := by
      rw [integral_sub hqi (integrable_const 1), hint1, integral_const, probReal_univ,
        smul_eq_mul, mul_one, sub_self]
    have := (integral_eq_zero_iff_of_nonneg_ae hge (hqi.sub (integrable_const 1))).1 hint0
    apply hq1
    filter_upwards [this] with ω hω
    have : q ω - 1 = 0 := hω
    linarith
  have hLm : MeasurableSet {ω | q ω < 1} := measurableSet_lt hqm measurable_const
  obtain ⟨B, hBL, hBm, hBpos, hBε⟩ := EqAtomless.small P ha hLm hqlt hε
  have hQBlt : Q.real B < P.real B := by
    have hpos : 0 < ∫ ω in B, (1 - q ω) ∂P :=
      part_pos ((integrable_const 1).sub hqi) hBm
        (Eventually.of_forall fun ω hω => sub_nonneg.2 (hBL hω).le) subset_rfl
        (fun ω hω => sub_pos.2 (hBL hω)) hBpos
    rw [integral_sub (integrable_const 1).integrableOn hqi.integrableOn, setIntegral_const,
      smul_eq_mul, mul_one, ← dens_set hQP B] at hpos
    linarith
  have hwB : P.real B ≤ w (P.real B) := hWe _ ⟨measureReal_nonneg, hBε⟩
  obtain ⟨a, g, ha0, hg, hag, hcost, hval⟩ := profitable_bet (c j) (Q.real B) (w (P.real B))
    hj0 (hc1 j) measureReal_nonneg measureReal_le_one (by linarith)
  set Z : Ω → ℝ := fun ω => a + B.indicator (fun _ => g) ω with hZ
  have hZm : Measurable Z := measurable_const.add (measurable_const.indicator hBm)
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => by
    simp only [hZ]; by_cases h : ω ∈ B <;> simp [h] <;> linarith
  have hZ1 : ∀ ω, Z ω ≤ 1 := fun ω => by
    simp only [hZ]; by_cases h : ω ∈ B <;> simp [h] <;> linarith
  have hrhoZ : rho P w Z = a + g * w (P.real B) := by
    have := rho_two_level (μ := P) (Y := Z) hw (E1 := univ) (E2 := B) ha0 hg.le
      (fun ω h => by simp [hZ, h]) (fun ω _ h => by simp [hZ, h]) (fun ω h => absurd (mem_univ ω) h)
      (subset_univ B)
    rw [this, probReal_univ, hw.one, mul_one]
  have hcostZ : ∫ ω, Z ω ∂Q ≤ ∫ ω, xi j ω ∂Q := by
    have hYj : ∫ ω, Y j ω ∂Q = c j := by
      rw [integral_congr_ae (hQP.ae_le (hYc j)), integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    have : ∫ ω, Z ω ∂Q = a + g * Q.real B := by
      simp only [hZ]
      rw [integral_add (integrable_const a) ((integrable_const g).indicator hBm), integral_const,
        integral_indicator_const _ hBm, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul,
        mul_comm]
    rw [this, hcost, ← hYj]; exact hbud j
  have hle := hopt j Z hZm hZ0 hZ1 hcostZ
  rw [hrhoZ, rho_congr_ae (hYc j), rho_const hw (hj0.le)] at hle
  linarith

#print axioms price

end EqRduPriceFull
