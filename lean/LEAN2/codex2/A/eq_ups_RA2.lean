/-
eq:ups:RA2. For one concave weighting, two-agent stacking is bounded by the
upper layer convolution. The mixed-coverage lemma assumes the middle-piece
majorisation inequality and supplies the final integration. The second
theorem checks the numerical counterexample with w_T. convolutionScores
implements the sum over x+y<=s with x,y probabilities. The example uses
three equiprobable cells with allocations (1/2,1/2),(1/2,0),(0,1/2);
the exact finite-layer cost is evaluated directly from these payoffs.
-/
import Mathlib
open MeasureTheory Set BigOperators
namespace EqUpsRA2

theorem coverage_inequality {T : Type*} [MeasurableSpace T]
    (ν : Measure T) (f g H : ℝ → ℝ) (a b z : T → ℝ) (u v : ℝ)
    (ha : u = ∫ t, f (a t) ∂ν) (hb : v ≤ ∫ t, g (b t) ∂ν)
    (hi : Integrable (f ∘ a) ν) (hj : Integrable (g ∘ b) ν)
    (hk : Integrable (H ∘ z) ν)
    (hs : ∀ᵐ t ∂ν, 0 ≤ a t ∧ 0 ≤ b t ∧ a t + b t ≤ z t)
    (hH : ∀ x y s, 0 ≤ x → 0 ≤ y → x+y ≤ s → f x+g y ≤ H s) :
    u+v ≤ ∫ t, H (z t) ∂ν := by
  rw [ha]
  refine (add_le_add_right hb _).trans ?_
  change (∫ t, (f ∘ a) t ∂ν) + (∫ t, (g ∘ b) t ∂ν) ≤ ∫ t, H (z t) ∂ν
  rw [← integral_add hi hj]
  refine integral_mono_ae (hi.add hj) hk ?_
  filter_upwards [hs] with t ht
  exact hH _ _ _ ht.1 ht.2.1 ht.2.2

noncomputable def wT (s : ℝ) : ℝ :=
  if s ≤ 1/2 then 0 else if s ≤ 2/3 then (27/5)*(s-1/2) else 7/10+3/10*s

def convolutionScores (s : ℝ) : Set ℝ :=
  {u | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ s ∧ u = wT a + wT b}

theorem wT_convolutions :
    IsGreatest (convolutionScores 1) 1 ∧ IsGreatest (convolutionScores (1/3)) 0 := by
  have hw (s : ℝ) (hs : s ≤ 1) : wT s ≤ 1 := by
    unfold wT
    split <;> try norm_num
    split <;> linarith
  constructor
  · refine ⟨⟨1,0,by norm_num,by norm_num,by norm_num,by norm_num [wT]⟩,?_⟩
    rintro u ⟨a,b,ha,hb,hs,rfl⟩
    by_cases h : a ≤ 1/2
    · rw [show wT a = 0 by unfold wT; rw [ite_eq_left h],zero_add]
      exact
        (show wT b ≤ 1 from hw b (by linarith))
    · have h' : b ≤ 1/2 := by linarith [lt_of_not_ge h]
      calc
        wT a+wT b = wT a := by rw [show wT b = 0 by unfold wT; rw [ite_eq_left h'],add_zero]
        _ ≤ 1 := hw a (by linarith)
  · refine ⟨⟨0,0,by norm_num,by norm_num,by norm_num,by norm_num [wT]⟩,?_⟩
    rintro u ⟨a,b,ha,hb,hs,rfl⟩
    have h₁ : a ≤ 1/2 := by linarith
    have h₂ : b ≤ 1/2 := by linarith
    unfold wT
    rw [ite_eq_left h₁,ite_eq_left h₂,zero_add]

private noncomputable def first : Fin 3 → ℝ := ![1/2,1/2,0]
private noncomputable def second : Fin 3 → ℝ := ![1/2,0,1/2]
private noncomputable def total : Fin 3 → ℝ := ![1,1/2,1/2]

theorem wT_counterexample :
    (∀ i, first i + second i = total i) ∧
    ((∑ i : Fin 3, if first i > 0 then (1 : ℝ)/3 else 0) = 2/3) ∧
    ((∑ i : Fin 3, if second i > 0 then (1 : ℝ)/3 else 0) = 2/3) ∧
    ((∑ i : Fin 3, if total i > 1/2 then (1 : ℝ)/3 else 0) = 1/3) ∧
    (1/2 : ℝ) * wT (2/3) + (1/2) * wT (2/3) = 9/10 ∧
    ((1 : ℝ)+0)/2 = 1/2 ∧ (1/2 : ℝ) < 9/10 := by
  classical
  refine ⟨?_,?_,?_,?_,?_,by norm_num,by norm_num⟩
  · intro i
    fin_cases i <;> norm_num [first,second,total]
  · norm_num [Fin.sum_univ_three,first]
  · norm_num [Fin.sum_univ_three,second]
  · norm_num [Fin.sum_univ_three,total]
  · norm_num [wT]

#print axioms coverage_inequality
#print axioms wT_convolutions
#print axioms wT_counterexample
end EqUpsRA2
