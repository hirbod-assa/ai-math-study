/-
eq:ups:dom. The stated condition is claimed to be non-void iff the lower
secant slope is positive and the envelope right slope is finite.
REFUTED for the permitted nonnegative weights: w(s)=max(0,2s-1), its least
concave majorant is the identity, and its initial contact interval ends at 0.
The lower secant slope is 0, the right slope of the envelope is 1, and
weights (1,0) satisfy the dominant-weight condition. This addresses the
non-voidness assertion, leaving the jackpot-optimality implication open here.
-/
import Mathlib

open Set
namespace EqUpsDom

def w (s : ℝ) : ℝ := max 0 (2*s - 1)

def unitInterval : Set ℝ := Icc 0 1

noncomputable def lowerSlope : ℝ := sInf {r | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
  r = (w b - w a) / (b - a)}

theorem nonvoid_counterexample :
    Continuous w ∧ Monotone w ∧ w 0 = 0 ∧ w 1 = 1 ∧
    (∀ s ∈ unitInterval, w s ≤ s) ∧
    (∀ f : ℝ → ℝ, ConcaveOn ℝ unitInterval f →
      (∀ s ∈ unitInterval, w s ≤ f s) → ∀ s ∈ unitInterval, s ≤ f s) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, w s < s) ∧
    HasDerivWithinAt (fun s : ℝ => s) 1 (Ici 0) 0 ∧
    lowerSlope = 0 ∧ ∃ c j : ℝ, 0 < c ∧ 0 ≤ j ∧ c * lowerSlope ≥ 1 * j := by
  have hw : Monotone w := fun a b hab => max_le_max le_rfl (by linarith)
  have h0 : w 0 = 0 := by norm_num [w]
  have h1 : w 1 = 1 := by norm_num [w]
  have hlower : lowerSlope = 0 := by
    have hm : (0 : ℝ) ∈ {r | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        r = (w b - w a) / (b - a)} := by
      exact ⟨0, 1/2, by norm_num, by norm_num, by norm_num, by norm_num [w]⟩
    have hl : ∀ r ∈ {r | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        r = (w b - w a) / (b - a)}, 0 ≤ r := by
      rintro r ⟨a,b,_,hab,_,rfl⟩
      exact div_nonneg (sub_nonneg.mpr (hw hab.le)) (sub_nonneg.mpr hab.le)
    exact le_antisymm (csInf_le ⟨0,hl⟩ hm) (le_csInf ⟨0,hm⟩ hl)
  refine ⟨by unfold w; fun_prop, hw, h0, h1, ?_, ?_, ?_,
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt, hlower, ?_⟩
  · intro s hs
    exact max_le hs.1 (by linarith [hs.2])
  · intro f hf hm s hs
    have hh := hf.2 (show 0 ∈ unitInterval by norm_num [unitInterval])
      (show 1 ∈ unitInterval by norm_num [unitInterval])
      (show 0 ≤ 1 - s by linarith [hs.2]) hs.1
      (show 1 - s + s = 1 by ring)
    have hfa := hm 0 (by norm_num [unitInterval])
    have hfb := hm 1 (by norm_num [unitInterval])
    rw [h0] at hfa
    rw [h1] at hfb
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hh
    calc
      s ≤ (1 - s) * f 0 + s * f 1 := by
        have hleft := mul_nonneg (sub_nonneg.mpr hs.2) hfa
        have hright := mul_nonneg hs.1 (sub_nonneg.mpr hfb)
        nlinarith
      _ ≤ f s := hh
  · intro s hs
    exact max_lt hs.1 (by linarith [hs.2])
  · exact ⟨1,0,by norm_num,le_rfl,by simp [hlower]⟩

#print axioms nonvoid_counterexample
end EqUpsDom
