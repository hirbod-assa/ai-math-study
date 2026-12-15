/-
eq:ups:R3 and eq:ups:D8 under "P atomless" instead of Assumption ER (Claude, wave 5, 11 Dec 2026).

Wave 4 proved both examples (EqUpsR3.R3_of_uniform, EqUpsD8.D8_of_uniform) on any probability space
carrying a uniform random variable U on (0,1) (Assumption ER for constant wealth), and noted that
"atomless => uniform exists" was not Lean-proved. EqQuantile.exists_uniform now proves it, so both
examples hold on every atomless probability space (EqAtomless.Atomless, the document's definition);
the document states that ER and atomlessness are equivalent for constant X, and Lean now has both
directions (EqUniformLaw.atomless_of_uniform and EqQuantile.exists_uniform).
Statements: verbatim the conclusions of R3_of_uniform / D8_of_uniform.
-/
import EqQuantile
import eq_ups_R3
import eq_ups_D8

open MeasureTheory Set EqBase

namespace EqUpsAtomless

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem R3_of_atomless (ha : EqAtomless.Atomless μ) :
    (∃ Z, IsPO μ EqUpsR3.w (fun _ => (1:ℝ)) Z ∧ (∀ i : Fin 3, 37/80 ≤ rho μ EqUpsR3.w (Z i)) ∧
      ∀ lam : Fin 3 → ℝ, (∀ i, 0 ≤ lam i) → ∑ i, lam i = 1 →
        ¬ IsLamOpt μ EqUpsR3.w (fun _ => (1:ℝ)) lam Z) ∧
    (fun _ : Fin 3 => (7/15:ℝ)) ∈ convexHull ℝ (UPS μ EqUpsR3.w (fun _ => (1:ℝ))) ∧
    (fun _ : Fin 3 => (7/15:ℝ)) ∉ Kset μ EqUpsR3.w (fun _ => (1:ℝ)) := by
  obtain ⟨U, hUm, hU⟩ := EqQuantile.exists_uniform (P := μ) ha
  exact EqUpsR3.R3_of_uniform U hUm hU

theorem D8_of_atomless (ha : EqAtomless.Atomless μ) :
    ∃ C : Fin 8 → Set Ω, IsCellPartition C ∧ (∀ k, μ.real (C k) = EqUpsD8.prob k) ∧
      ∃ Z, IsPO μ EqTK.wTK (fun _ => (1:ℝ)) Z ∧
        (∀ i, rho μ EqTK.wTK (EqUpsD8.Y C i) ≤ rho μ EqTK.wTK (Z i)) ∧
        ¬ IsJackpot μ (fun _ => (1:ℝ)) Z := by
  obtain ⟨U, hUm, hU⟩ := EqQuantile.exists_uniform (P := μ) ha
  exact EqUpsD8.D8_of_uniform U hUm hU

#print axioms R3_of_atomless
#print axioms D8_of_atomless

end EqUpsAtomless
