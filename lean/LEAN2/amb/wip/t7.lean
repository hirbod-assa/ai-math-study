import amb_thm_three_A
set_option linter.all false
open Finset Matrix
namespace AmbThree
open Amb
noncomputable section
lemma fin6_cases (j : Fin 6) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
  fin_cases j <;> simp

example (φ : Fin 3 → ℝ) (a : φ 0 < φ 1) (b : φ 1 < φ 2)
  (go : ∀ k : Fin 6, (∀ j, y φ k ≤ y φ j) → (∀ j, j ≠ k → y φ k < y φ j) → ceu φ < edgemin φ) :
   ceu φ < edgemin φ := by
  exact go 3 (fun j => by
            rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith)
          (fun j hj => by
            rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hj | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
end
end AmbThree
