/-
ins:thm:no(b) — the specified power utility cannot have the stated codomain.

The document requires an extension to a function from positive wealth into
positive reals, agreeing with -y^(-7)/7 at every y ≥ 0.46. Here the domain
is the subtype of positive reals, agreement is encoded by a reciprocal of
the positive integer power, and the codomain constraint is relaxed to
nonnegativity. Even this weaker codomain is impossible. The contradiction
does not depend on differentiability, DARA or optimality of the contract.
Part (a) and the optimal-contract claim under a corrected codomain are
not checked here.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace InsNo

theorem no_nonnegative_power_extension :
    ¬ ∃ u : {y : ℝ // 0 < y} → {v : ℝ // 0 ≤ v},
      ∀ y, (46 : ℝ)/100 ≤ y.val → (u y).val = -(y.val ^ 7)⁻¹ / 7 := by
  rintro ⟨u, hagree⟩
  let y : {y : ℝ // 0 < y} := ⟨1, zero_lt_one⟩
  have he := hagree y (by norm_num [y])
  have hn := (u y).property
  rw [he] at hn
  norm_num [y] at hn

end InsNo

#print axioms InsNo.no_nonnegative_power_extension
