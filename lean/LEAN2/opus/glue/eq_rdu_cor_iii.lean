/-
eq:rdu:cor, part (iii) (Claude, wave 5, 11 Dec 2026).

Document (APPROACH/claims/eq.tex l.147): "Assume ER and H-RDU, X = x in (0,x_0], and write
b_i = E xi_i / x. ... (iii) If 0 < beta <= gamma < 1, an equilibrium fails to exist iff b_1 > gamma,
P(xi_1 < x) > 0 and w is not linear on [0, p*_gamma]." (Agent 1 has the largest mean.)

Lean (`cor_iii`), after the subsection's normalisation x = 1 (constant wealth x <= x_0 with u linear
on [0,x]: the agents are, up to a positive factor, distortion agents; dividing by x):
* P atomless (ER implies atomless; EqQuantile.exists_uniform gives the converse for constant X);
* w : IsWeight, cavex (continuous on [0,1], concave on [0,p0], convex on [p0,1]);
* wbar = LPDEA.D437.wbar w (the smallest concave majorant, LPDEA.D437.wbar_isLeast);
  beta = sInf {p in [0,1] : wbar affine on [p,1]} > 0 (document's beta(w));
  gamma the greatest p in [0,1] with w = wbar on [0,p] (document's gamma(w)), gamma < 1
  (beta <= gamma is automatic);
* xi : Fin (n+1) -> Omega -> R a pointwise measurable allocation of 1, agent i1 with the largest mean.
"An equilibrium exists": there are a probability Q << P and measurable demands 0 <= Y_i <= 1 with
sum_i Y_i = 1 P-a.s., E_Q Y_i <= E_Q xi_i, and each Y_i optimal for rho_w (under P) over measurable
0 <= Z <= 1 with E_Q Z <= E_Q xi_i (the document's competitive equilibrium).
"w linear on [0, p*_gamma]" is written as: for every j != i1, w(s) = kappa s (kappa > 0) on
[0, b_j/(1-t_gamma)] (equivalent: p*_gamma is the largest of these endpoints).
Conclusion: existence <=> not (gamma < b_{i1} and P(xi_{i1} < 1) > 0 and not linear).
Proof: Lemma eq:rdu:lemS (LPDEA.D437.lemmaS, lemmaS_W3, lemmaS_beta, Lean-FULL) gives the
hypotheses of Theorem eq:rdu:gamma (EqRduGammaCrit.Hyp); then (a) EqRduGammaA.part_a, (c) directly
(xi_{i1} = 1 a.s.), (b) EqRduGammaCrit.crit_suff / crit_nec_any_price.
Differences: the H-RDU contact condition gamma >= 1/n is not needed.
-/
import EqBase
import EqAtomless
import D437_LemmaS
import eq_rdu_gamma_a
import eq_rdu_gamma_bc
import eq_rdu_gamma_crit

open MeasureTheory Set Filter EqBase
open scoped ENNReal

namespace EqRduCorIII

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the set whose infimum is `β(w)` -/
def betaS (w : ℝ → ℝ) : Set ℝ :=
  {p | p ∈ Icc (0:ℝ) 1 ∧ ∃ a b : ℝ, ∀ x ∈ Icc p 1, LPDEA.D437.wbar w x = a + b * x}

/-- Lemma eq:rdu:lemS supplies the hypotheses of Theorem eq:rdu:gamma for cavex `w` -/
theorem hyp_of_cavex {w : ℝ → ℝ} (hw : IsWeight w) {p0 : ℝ} (hp0 : p0 ∈ Icc (0:ℝ) 1)
    (hcont : ContinuousOn w (Icc 0 1)) (hcav : ConcaveOn ℝ (Icc 0 p0) w)
    (hvex : ConvexOn ℝ (Icc p0 1) w) (hβ0 : 0 < sInf (betaS w)) {γ : ℝ}
    (hγ : IsGreatest {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p, w x = LPDEA.D437.wbar w x} γ)
    (hγ1 : γ < 1) :
    EqRduGammaCrit.Hyp w (LPDEA.D437.wbar w) (sInf (betaS w)) γ := by
  have hL := LPDEA.D437.wbar_isLeast w hcont
  have hbdd : BddBelow (betaS w) := ⟨0, fun p hp => hp.1.1⟩
  have h1 : (1:ℝ) ∈ betaS w := ⟨⟨zero_le_one, le_rfl⟩, LPDEA.D437.wbar w 1, 0, fun y hy => by
    have : y = 1 := le_antisymm hy.2 hy.1
    subst this; ring⟩
  refine ⟨hw, ⟨hL.1.1, hL.1.2, fun g hg hm s hs => hL.2 g ⟨hg, hm⟩ s hs⟩, hβ0,
    fun p hp => ?_, ?_, fun p hp haff => csInf_le hbdd ⟨hp, haff⟩,
    LPDEA.D437.lemmaS_beta w p0 hp0 hcont hcav hvex, hγ.1.2, hγ.1.1.1, hγ1,
    LPDEA.D437.lemmaS_W3 w p0 hp0 hcont hcav hvex γ hγ hγ1⟩
  · obtain ⟨q, hq, hqp⟩ := exists_lt_of_csInf_lt ⟨1, h1⟩ hp
    exact ⟨q, ⟨csInf_le hbdd hq, hqp⟩, hq.2⟩
  · rcases LPDEA.D437.lemmaS w p0 hp0 hcont hcav hvex with ⟨hC, -⟩ | ⟨γ', -, -, -, haff, hγ'⟩
    · exfalso
      have : (1:ℝ) ∈ {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p, w x = LPDEA.D437.wbar w x} := by
        refine ⟨⟨zero_le_one, le_rfl⟩, fun x hx => ?_⟩
        have : x ∈ LPDEA.D437.C w := by rw [hC]; exact hx
        exact this.2
      linarith [hγ.2 this]
    · have he : γ = γ' := le_antisymm (hγ'.2 hγ.1) (hγ.2 hγ'.1)
      subst he; exact haff

/-- **eq:rdu:cor (iii)** -/
theorem cor_iii {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P)
    {w : ℝ → ℝ} (hw : IsWeight w) {p0 : ℝ} (hp0 : p0 ∈ Icc (0:ℝ) 1)
    (hcont : ContinuousOn w (Icc 0 1)) (hcav : ConcaveOn ℝ (Icc 0 p0) w)
    (hvex : ConvexOn ℝ (Icc p0 1) w) (hβ0 : 0 < sInf (betaS w)) {γ : ℝ}
    (hγ : IsGreatest {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p, w x = LPDEA.D437.wbar w x} γ)
    (hγ1 : γ < 1)
    (xi : Fin (n+1) → Ω → ℝ) (hxi : IsAlloc (fun _ => (1:ℝ)) xi) (i1 : Fin (n+1))
    (hmax : ∀ i, ∫ ω, xi i ω ∂P ≤ ∫ ω, xi i1 ω ∂P) :
    (∃ Q : Measure Ω, ∃ _ : IsProbabilityMeasure Q, Q ≪ P ∧ ∃ Y : Fin (n+1) → Ω → ℝ,
      (∀ i, Measurable (Y i)) ∧ (∀ i ω, 0 ≤ Y i ω) ∧ (∀ i ω, Y i ω ≤ 1) ∧
      (∀ᵐ ω ∂P, ∑ i, Y i ω = 1) ∧ (∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q) ∧
      ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
        ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P w Z ≤ rho P w (Y i)) ↔
    ¬ (γ < ∫ ω, xi i1 ω ∂P ∧ 0 < P.real {ω | xi i1 ω < 1} ∧
      ¬ ∀ j, j ≠ i1 → ∃ κ : ℝ, 0 < κ ∧
        ∀ s ∈ Icc (0:ℝ) ((∫ ω, xi j ω ∂P) / (1 - ((∫ ω, xi i1 ω ∂P) - γ) / (1 - γ))),
          w s = κ * s) := by
  classical
  have h := hyp_of_cavex hw hp0 hcont hcav hvex hβ0 hγ hγ1
  have hxs : ∀ ω, ∑ i, xi i ω = 1 := hxi.2.2
  have hxle : ∀ i ω, xi i ω ≤ 1 := fun i ω => EqRduCor.alloc_bound hxi i ω
  -- an equilibrium at the price `P` with a pointwise allocation is an equilibrium
  have ofRef : (∃ Y, EqRduCor.IsEquilibriumAtReference P w 1 xi Y) →
      ∃ Q : Measure Ω, ∃ _ : IsProbabilityMeasure Q, Q ≪ P ∧ ∃ Y : Fin (n+1) → Ω → ℝ,
      (∀ i, Measurable (Y i)) ∧ (∀ i ω, 0 ≤ Y i ω) ∧ (∀ i ω, Y i ω ≤ 1) ∧
      (∀ᵐ ω ∂P, ∑ i, Y i ω = 1) ∧ (∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q) ∧
      ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
        ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P w Z ≤ rho P w (Y i) := by
    rintro ⟨Y, ⟨hYm, hY0, hYs⟩, hY⟩
    exact ⟨P, inferInstance, Measure.AbsolutelyContinuous.refl _, Y, hYm, hY0,
      fun i ω => EqRduCor.alloc_bound ⟨hYm, hY0, hYs⟩ i ω, Eventually.of_forall hYs,
      fun i => (hY i).1, fun i => (hY i).2⟩
  constructor
  · rintro ⟨Q, hQ, -, Y, hYm, hY0, hY1, hYs, hbud, hopt⟩ ⟨hb1, hlt1, hnot⟩
    exact hnot (EqRduGammaCrit.crit_nec_any_price h Q ha xi hxi.1 hxi.2.1 hxs i1 hb1 hlt1 Y hYm
      hY0 hY1 hYs hbud hopt).2
  · intro hcond
    by_cases hb1 : γ < ∫ ω, xi i1 ω ∂P
    · by_cases hlt1 : 0 < P.real {ω | xi i1 ω < 1}
      · -- case (b): the criterion holds
        have hlin : ∀ j, j ≠ i1 → ∃ κ : ℝ, 0 < κ ∧
            ∀ s ∈ Icc (0:ℝ) ((∫ ω, xi j ω ∂P) / (1 - ((∫ ω, xi i1 ω ∂P) - γ) / (1 - γ))),
              w s = κ * s := by
          by_contra hn; exact hcond ⟨hb1, hlt1, hn⟩
        exact ofRef ((EqRduGammaCrit.crit_iff h ha xi hxi i1 hb1 hlt1).2 hlin)
      · -- case (c): `xi_{i1} = 1` a.s.; the allocation `(1,0,…,0)` at `P`
        have hnull : P {ω | xi i1 ω < 1} = 0 :=
          (measureReal_eq_zero_iff (μ := P)).1 (le_antisymm (not_lt.1 hlt1) measureReal_nonneg)
        have hx1 : ∀ᵐ ω ∂P, xi i1 ω = 1 := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
          exact le_antisymm (hxle i1 ω) (not_lt.1 hω)
        have hxj : ∀ j, j ≠ i1 → xi j =ᵐ[P] fun _ => 0 := by
          intro j hj
          filter_upwards [hx1] with ω hω
          have hs := hxs ω
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1), hω] at hs
          have hz : ∑ k ∈ Finset.univ.erase i1, xi k ω = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hxi.2.1 k ω)).1 hz j
            (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
        refine ⟨P, inferInstance, Measure.AbsolutelyContinuous.refl _,
          fun i _ => if i = i1 then 1 else 0, fun i => measurable_const, fun i ω => ?_,
          fun i ω => ?_, Eventually.of_forall fun ω => by simp, fun i => ?_,
          fun i Z hZm hZ0 hZ1 hZb => ?_⟩
        · show 0 ≤ (if i = i1 then (1:ℝ) else 0); split_ifs <;> norm_num
        · show (if i = i1 then (1:ℝ) else 0) ≤ 1; split_ifs <;> norm_num
        · show ∫ ω, (if i = i1 then (1:ℝ) else 0) ∂P ≤ ∫ ω, xi i ω ∂P
          by_cases hi : i = i1
          · rw [if_pos hi, hi, integral_congr_ae hx1]
          · rw [if_neg hi, integral_zero]; exact integral_nonneg (fun ω => hxi.2.1 i ω)
        · by_cases hi : i = i1
          · show rho P w Z ≤ rho P w (fun _ => if i = i1 then (1:ℝ) else 0)
            simp only [hi, if_true]
            rw [rho_const hw zero_le_one]; exact EqRduGammaBC.rho_le_one hw hZm hZ0 hZ1
          · show rho P w Z ≤ rho P w (fun _ => if i = i1 then (1:ℝ) else 0)
            simp only [hi, if_false]
            rw [rho_const hw le_rfl]
            rw [integral_congr_ae (hxj i hi), integral_zero] at hZb
            have hz : Z =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hZ0
              (integrable_of_bounded hZm hZ0 hZ1)).1 (le_antisymm hZb (integral_nonneg hZ0))
            rw [rho_congr_ae hz]
            exact (rho_const (μ := P) hw le_rfl).le
    · -- case (a): every mean is at most `γ`
      push_neg at hb1
      obtain ⟨A, -, -, -, -, heq⟩ := EqRduGammaA.part_a (μ := P) ha hw h.env h.con_gamma hxi
        (fun i => (hmax i).trans hb1)
      exact ofRef ⟨_, heq⟩

#print axioms hyp_of_cavex
#print axioms cor_iii

end EqRduCorIII
