/-
# rm:submod:thm
Two specific perturbations of entropic risk cross while their maximum remains
submodular, and differentiable crossings of a submodular maximum are tangential.
This checks the tangency argument for real loss functions, with gradients given
as linear directional functionals. The hypothesis split states the atomless
splitting property used in the document (two disjoint positive directions
on which the gradient difference is positive). Right-hand limits of difference
quotients represent the derivatives. The second theorem checks that the two
perturbations cross on two equally probable states. rhoTwo is the entropic
risk, scoreTwo is S, bump and sigma are the displayed bump functions, and
firstRiskTwo and secondRiskTwo are the two perturbed risks. Global convexity,
submodularity, and monotonicity of the specific perturbations are outside this check.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Set
open scoped Topology
namespace RMSubmod

theorem crossing_tangent {Ω : Type*} (f g : (Ω → ℝ) → ℝ) (z : Ω → ℝ)
    (D E : (Ω → ℝ) →ₗ[ℝ] ℝ) (htie : f z = g z)
    (hf : ∀ h, Tendsto (fun t : ℝ => (f (z + t • h) - f z) / t) (𝓝[>] 0) (𝓝 (D h)))
    (hg : ∀ h, Tendsto (fun t : ℝ => (g (z + t • h) - g z) / t) (𝓝[>] 0) (𝓝 (E h)))
    (hsub : ∀ x y, max (f (x ⊔ y)) (g (x ⊔ y)) + max (f (x ⊓ y)) (g (x ⊓ y))
      ≤ max (f x) (g x) + max (f y) (g y))
    (split : D ≠ E → ∃ p q : Ω → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      (∀ i, p i = 0 ∨ q i = 0) ∧ E p < D p ∧ E q < D q) :
    D = E := by
  by_contra hne
  obtain ⟨p, q, hp, hq, hd, hdp, hdq⟩ := split hne
  let M := fun x => max (f x) (g x)
  let slope := fun (h : Ω → ℝ) (t : ℝ) => (M (z + t • h) - M z) / t
  have hs (h : Ω → ℝ) : Tendsto (slope h) (𝓝[>] 0) (𝓝 (max (D h) (E h))) := by
    refine ((hf h).max (hg h)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp [slope, M]
    rw [htie, max_self, max_div_div_right ht.le, max_sub_sub_right]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, slope p t + slope (-q) t ≤ slope (p-q) t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    let w := z + t • (p - q)
    have hsup : w ⊔ z = z + t • p := by
      funext i
      change max (z i + t * (p i - q i)) (z i) = z i + t * p i
      rcases hd i with hi | hi
      · rw [hi, zero_sub, max_eq_right (by nlinarith [mul_nonneg ht.le (hq i)])]
        ring
      · rw [hi, sub_zero, max_eq_left (by nlinarith [mul_nonneg ht.le (hp i)])]
    have hinf : w ⊓ z = z + t • (-q) := by
      funext i
      change min (z i + t * (p i - q i)) (z i) = z i + t * (-q i)
      rcases hd i with hi | hi
      · rw [hi, zero_sub, min_eq_left (by nlinarith [mul_nonneg ht.le (hq i)])]
      · rw [hi, sub_zero, min_eq_right (by nlinarith [mul_nonneg ht.le (hp i)])]
        ring
    have hh : M (w ⊔ z) + M (w ⊓ z) ≤ M w + M z := hsub w z
    rw [hsup, hinf] at hh
    dsimp [slope]
    rw [← add_div, div_le_div_iff_of_pos_right ht]
    change _ ≤ M w - M z
    linarith
  have hlim := le_of_tendsto_of_tendsto ((hs p).add (hs (-q))) (hs (p-q)) hev
  rw [map_neg, map_neg, map_sub, map_sub, max_eq_left hdp.le,
    max_eq_right (neg_le_neg hdq.le)] at hlim
  rcases le_total (D p - D q) (E p - E q) with h | h
  · rw [max_eq_right h] at hlim
    linarith
  · rw [max_eq_left h] at hlim
    linarith

noncomputable def bump (u : ℝ) : ℝ := if |u| ≤ 1 then (1-u^2)^3 else 0

noncomputable def sigma (y : ℝ) : ℝ := bump (2 * (y+1))

noncomputable def rhoTwo (x y : ℝ) : ℝ := Real.log ((Real.exp x + Real.exp y)/2)

noncomputable def scoreTwo (x y : ℝ) : ℝ :=
  (sigma (x-rhoTwo x y) + sigma (y-rhoTwo x y))/2

noncomputable def firstRiskTwo (x y : ℝ) : ℝ :=
  rhoTwo x y + (1/100000) * bump (scoreTwo x y / (1/5))

noncomputable def secondRiskTwo (x y : ℝ) : ℝ :=
  rhoTwo x y + (1/100000) * bump ((scoreTwo x y - 1/2) / (1/5))

theorem perturbations_cross :
    secondRiskTwo 0 0 < firstRiskTwo 0 0 ∧
    ∃ x y, firstRiskTwo x y < secondRiskTwo x y := by
  constructor
  · have hρ : rhoTwo 0 0 = 0 := by norm_num [rhoTwo]
    have hS : scoreTwo 0 0 = 0 := by norm_num [scoreTwo, hρ, sigma, bump]
    norm_num [firstRiskTwo, secondRiskTwo, hρ, hS, bump]
  · let y := Real.log (2 - Real.exp (-1))
    have he : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos : 0 < 2 - Real.exp (-1) := by linarith
    have hy : 0 ≤ y := Real.log_nonneg (by linarith)
    have hρ : rhoTwo (-1) y = 0 := by
      unfold rhoTwo y
      rw [Real.exp_log hpos, show (Real.exp (-1) + (2 - Real.exp (-1))) / 2 = 1 by linarith,
        Real.log_one]
    have hσ : sigma y = 0 := by
      unfold sigma bump
      rw [ite_eq_right]
      intro h
      linarith [le_abs_self (2 * (y+1))]
    have hS : scoreTwo (-1) y = 1/2 := by
      simp only [scoreTwo, hρ, sub_zero, hσ, add_zero]
      norm_num [sigma, bump]
    exact ⟨-1, y, by norm_num [firstRiskTwo, secondRiskTwo, hρ, hS, bump]⟩

#print axioms crossing_tangent
#print axioms perturbations_cross
end RMSubmod
