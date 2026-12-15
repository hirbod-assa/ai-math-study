/-
eq:ups:Jn. The weighted optimum for constant wealth is attained by a
jackpot when the weighting function agrees with its concave envelope up
to at least one third. This conditional check uses the normalisation x=1.
U is the feasible utility-vector set and stdSimplex is Delta_n. A vector
p in the simplex is realised by the jackpot vector (w(p_i))_i under the
explicit realisation hypothesis. The stacking inequality with two exact
agents and the finite transfer lemma at gamma >= 1/3 are supplied as
hypotheses; this file checks their use, including maximiser existence.
The equivalent convex-hull inclusion is outside this check.
-/
import Mathlib
open Set BigOperators
namespace EqUpsJn
open scoped Classical
set_option linter.deprecated false

def score {ι : Type*} [Fintype ι] (l : ι → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i, l i * u i

def profile {ι : Type*} (w : ℝ → ℝ) (p : ι → ℝ) : ι → ℝ := fun i => w (p i)

theorem jackpot_optimal {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : Set (ι → ℝ)) (w envelope : ℝ → ℝ) (l : ι → ℝ) (top : Set ι)
    (hw : ContinuousOn w (Icc 0 1))
    (realise : ∀ p ∈ stdSimplex ℝ ι, profile w p ∈ U)
    (stacking : ∀ u ∈ U, ∃ p ∈ stdSimplex ℝ ι,
      score l u ≤ score l (fun i => if i ∈ top then w (p i) else envelope (p i)))
    (transfer : ∀ p ∈ stdSimplex ℝ ι, ∃ q ∈ stdSimplex ℝ ι,
      score l (fun i => if i ∈ top then w (p i) else envelope (p i)) ≤
        score l (profile w q)) :
    ∃ p ∈ stdSimplex ℝ ι, IsGreatest ((score l) '' U) (score l (profile w p)) := by
  classical
  have hc : ContinuousOn (fun p => score l (profile w p)) (stdSimplex ℝ ι) := by
    unfold score profile
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_const.mul
    exact hw.comp (continuous_apply i).continuousOn
      (fun p hp => mem_Icc_of_mem_stdSimplex hp i)
  obtain ⟨p,hp,hmax⟩ :=
    (isCompact_stdSimplex ℝ ι).exists_isMaxOn ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩ hc
  refine ⟨p,hp,⟨profile w p,realise p hp,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨r,hr,hur⟩ := stacking u hu
  obtain ⟨q,hq,hrq⟩ := transfer r hr
  exact hur.trans (hrq.trans (hmax hq))

#print axioms jackpot_optimal
end EqUpsJn
