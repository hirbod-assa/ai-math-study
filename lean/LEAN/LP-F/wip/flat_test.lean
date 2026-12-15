import Mathlib
open Finset
def bl : Finset (Finset (Fin 6)) := {{0,1},{2,3},{4,5}}
def fB (A : Finset (Fin 6)) : ℕ := (bl.filter (fun E => E ⊆ A)).card
def qB (A : Finset (Fin 6)) : ℕ := (bl.filter (fun E => (E ∩ A).Nonempty ∧ (E ∩ (univ \ A)).Nonempty)).card
example : (univ.filter (fun A : Finset (Fin 6) => A.Nonempty ∧ A ≠ univ)).card = 62 := by decide
example : (univ.filter (fun A : Finset (Fin 6) => A.Nonempty ∧ A ≠ univ ∧ fB A ≤ 1 ∧ 1 ≤ fB A + qB A)).card = 53 := by decide
example : (∀ E ∈ bl, E.Nonempty) ∧ (∀ E ∈ bl, ∀ E' ∈ bl, E ≠ E' → Disjoint E E') ∧ (∀ x, ∃ E ∈ bl, x ∈ E) := by decide
