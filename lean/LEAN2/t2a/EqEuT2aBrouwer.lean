/-
eq:eu:T2a, Brouwer step discharged.
The earlier file EqEuT2a.lean (copied unchanged from codex2/A/eq_eu_T2a.lean) proves the
budget-balance fixed point `balance_of_brouwer` with Brouwer's fixed-point theorem for the
standard simplex Δ ι = {x | x ≥ 0, Σ x = 1} as an explicit hypothesis.
Here that hypothesis is proved from the external theorem `Brouwer` of the Gametheory library
(math-xmum/Brouwer, MIT licence, "Formalizing Scarf, Brouwer, and Nash in Lean";
same Lean v4.35.0 and Mathlib commit as this project), stated there for continuous self-maps of
finiteSimplex ℝ (Fin n), n > 0. We transfer it to any nonempty finite index type ι.
What remains an input of eq:eu:T2a (unchanged): continuity of the income-fraction maps f, g on
the simplex, that they map into the simplex, and the zero-weight boundary condition; the
economy itself is not modelled. So the claim stays PARTIAL; Brouwer is no longer assumed.
-/
import Gametheory.Brouwer
import EqEuT2a
open Set BigOperators
open Gametheory (finiteSimplex)

namespace EqEuT2aBrouwer
open EqEuT2a

theorem brouwer_Δ {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : (ι → ℝ) → (ι → ℝ)) (hM : MapsTo F (Δ ι) (Δ ι)) (hc : ContinuousOn F (Δ ι)) :
    ∃ x ∈ Δ ι, F x = x := by
  classical
  let n : ℕ+ := ⟨Fintype.card ι, Fintype.card_pos⟩
  let e : ι ≃ Fin n := Fintype.equivFin ι
  have toΔ : ∀ y : finiteSimplex ℝ (Fin n), (fun i => y.1 (e i)) ∈ Δ ι := by
    intro y
    refine ⟨fun i => y.2.1 (e i), ?_⟩
    have := Equiv.sum_comp e (fun j => y.1 j)
    simpa using this.trans y.2.2
  have ofΔ : ∀ x ∈ Δ ι, (fun j => x (e.symm j)) ∈ finiteSimplex ℝ (Fin n) := by
    intro x hx
    refine ⟨fun j => hx.1 _, ?_⟩
    have := Equiv.sum_comp e.symm (fun i => x i)
    simpa using this.trans hx.2
  let G : finiteSimplex ℝ (Fin n) → finiteSimplex ℝ (Fin n) := fun y =>
    ⟨fun j => F (fun i => y.1 (e i)) (e.symm j), ofΔ _ (hM (toΔ y))⟩
  have hin : Continuous (fun y : finiteSimplex ℝ (Fin n) => (fun i => y.1 (e i))) :=
    continuous_pi fun i => (continuous_apply (e i)).comp continuous_subtype_val
  have hG : Continuous G := by
    have h1 : Continuous (fun y : finiteSimplex ℝ (Fin n) => F (fun i => y.1 (e i))) :=
      hc.comp_continuous hin (fun y => toΔ y)
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun j => (continuous_apply (e.symm j)).comp h1
  obtain ⟨y, hy⟩ := Brouwer G hG
  refine ⟨fun i => y.1 (e i), toΔ y, ?_⟩
  funext i
  have := congrArg (fun z : finiteSimplex ℝ (Fin n) => z.1 (e i)) hy
  simpa [G] using this

/-- eq:eu:T2a budget balance with Brouwer proved, for a nonempty finite set of agents. -/
theorem balance {ι : Type*} [Fintype ι] [Nonempty ι]
    (f g : (ι → ℝ) → (ι → ℝ))
    (hf : MapsTo f (Δ ι) (Δ ι)) (hg : MapsTo g (Δ ι) (Δ ι))
    (hfc : ContinuousOn f (Δ ι)) (hgc : ContinuousOn g (Δ ι))
    (hzero : ∀ x ∈ Δ ι, ∀ i, x i = 0 → f x i = 0) :
    ∃ x ∈ Δ ι, f x = g x :=
  balance_of_brouwer f g hf hg hfc hgc hzero (fun F hM hc => brouwer_Δ F hM hc)

#print axioms brouwer_Δ
#print axioms balance
end EqEuT2aBrouwer
