/-
# rm:prud:reform
The convex-profile property (H) is equivalent to convexity and third-order
dominance consistency for law-invariant monetary risk measures.
Here the normed real vector space represents bounded losses, the dense set
represents simple losses, and a continuous linear support functional represents
the expectation pairing with a subgradient. The theorem checks the convexity
consequence of (H), using arbitrary continuous linear supports on a dense set.
The dominance equivalence and density of simple losses in the concrete space
are outside this statement.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

namespace RMPrudReform

theorem convex_of_dense_supports {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Continuous f) {S : Set E} (hd : Dense S)
    (hs : ∀ x ∈ S, ∃ l : E →L[ℝ] ℝ, ∀ y, f x + l (y - x) ≤ f y) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change f (a • x + b • y) ≤ a * f x + b * f y
  let w := a • x + b • y
  let X : E → E := fun z => x + (z - w)
  let Y : E → E := fun z => y + (z - w)
  have hc : IsClosed {z | f z ≤ a * f (X z) + b * f (Y z)} := by
    refine isClosed_le hf ?_
    exact (continuous_const.mul (hf.comp (continuous_const.add
      (continuous_id.sub continuous_const)))).add
      (continuous_const.mul (hf.comp (continuous_const.add
        (continuous_id.sub continuous_const))))
  have hsub : S ⊆ {z | f z ≤ a * f (X z) + b * f (Y z)} := by
    intro z hz
    obtain ⟨l, hl⟩ := hs z hz
    have h₁ := mul_le_mul_of_nonneg_left (hl (X z)) ha
    have h₂ := mul_le_mul_of_nonneg_left (hl (Y z)) hb
    have hid : a • (X z - z) + b • (Y z - z) = 0 := by
      have hX : X z - z = x - w := by dsimp [X]; abel
      have hY : Y z - z = y - w := by dsimp [Y]; abel
      rw [hX, hY, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul,
        hab, one_smul, sub_self]
    have hlid := congrArg l hid
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at hlid
    change f z ≤ _
    nlinarith [congrArg (fun t : ℝ => t * f z) hab]
  have hw := (closure_minimal hsub hc : closure S ⊆ _) (hd w)
  simpa [X, Y, w] using hw

#print axioms convex_of_dense_supports

end RMPrudReform

namespace RMPrudReform

/-- Abstract form of the monetary Lipschitz argument. The order-unit bound
is the usual essential-supremum norm bound on bounded losses. -/
theorem monetary_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (cash : E) (ρ : E → ℝ) (hmono : Monotone ρ)
    (hcash : ∀ x m, ρ (x + m • cash) = ρ x + m)
    (horder : ∀ x y, x ≤ y + ‖x-y‖ • cash) :
    LipschitzWith 1 ρ := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hxy := hmono (horder x y)
  have hyx := hmono (horder y x)
  rw [hcash] at hxy hyx
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  rw [norm_sub_rev] at hyx
  exact ⟨by linarith, by linarith⟩

theorem monetary_convex_of_dense_supports {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] (cash : E) (ρ : E → ℝ)
    (hmono : Monotone ρ) (hcash : ∀ x m, ρ (x + m • cash) = ρ x + m)
    (horder : ∀ x y, x ≤ y + ‖x-y‖ • cash)
    {S : Set E} (hd : Dense S)
    (hs : ∀ x ∈ S, ∃ l : E →L[ℝ] ℝ, ∀ y, ρ x + l (y-x) ≤ ρ y) :
    ConvexOn ℝ Set.univ ρ :=
  convex_of_dense_supports (monetary_lipschitz cash ρ hmono hcash horder).continuous hd hs

#print axioms monetary_lipschitz
#print axioms monetary_convex_of_dense_supports
end RMPrudReform
