/-
# rm:pool:thm
Pooling-effect consistency, pooling monotonicity, comparison against the first
loss, comparison at sizes one and two, and (C*) are equivalent for general
scenario distortions. This file checks the leave-one-out tranche comparison
for linear scenario distortions on finite sample spaces. The weights p
represent the nonnegative scenario-mixture masses, and the risk is the
weighted expected tranche. pool and leaveOneOut are the full and leave-one-out
averages. Equal leaveOneOut expectations express the exchangeability consequence
used in the proof. A second theorem checks the difference of the four-window
integrals for the necessity test, taking the survival windows as given.
The general claims for nonlinear and discontinuous distortions remain open.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace RMPool

noncomputable def tranche (K x : ℝ) : ℝ := max (x-K) 0 / (1-K)

noncomputable def pool {n : ℕ} (a : Fin n → ℝ) : ℝ := (∑ i, a i) / n

noncomputable def leaveOneOut {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((∑ j, a j) - a i) / ((n : ℝ) - 1)

theorem tranche_pool_step {Ω : Type*} [Fintype Ω] {n : ℕ} (hn : 1 < n)
    (x : Ω → Fin n → ℝ) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (K R : ℝ) (hK : K < 1)
    (hloo : ∀ i, (∑ ω, p ω * tranche K (leaveOneOut (x ω) i)) = R) :
    (∑ ω, p ω * tranche K (pool (x ω))) ≤ R := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hi (a : Fin n → ℝ) : ∑ i, leaveOneOut a i = (n : ℝ) * pool a := by
    unfold leaveOneOut pool
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnpos.ne', show (n : ℝ) - 1 ≠ 0 by linarith]
  have hpt (a : Fin n → ℝ) : (n : ℝ) * tranche K (pool a) ≤
      ∑ i, tranche K (leaveOneOut a i) := by
    unfold tranche
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_div_iff_of_pos_right (sub_pos.mpr hK),
      mul_max_of_nonneg _ _ hnpos.le, mul_zero, max_le_iff]
    constructor
    · calc
        _ = ∑ i, (leaveOneOut a i - K) := by
          rw [Finset.sum_sub_distrib, hi]
          simp [mul_sub, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => le_max_left _ _
    · exact Finset.sum_nonneg fun i _ => le_max_right _ _
  have hb : (n : ℝ) * (∑ ω, p ω * tranche K (pool (x ω))) ≤ (n : ℝ) * R := by
    calc
      _ = ∑ ω, p ω * ((n : ℝ) * tranche K (pool (x ω))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω _
        ring
      _ ≤ ∑ ω, p ω * (∑ i, tranche K (leaveOneOut (x ω) i)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt (x ω)) (hp ω)
      _ = (n : ℝ) * R := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp [hloo, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hb hnpos

theorem four_window_test {V : Type*} (g : V → ℝ) (lo u v u' v' hi : V) :
    (g lo + g u' + g v' + g hi)/4 ≤ (g lo + g u + g v + g hi)/4 ↔
      g u' + g v' ≤ g u + g v := by
  constructor <;> intro h <;> linarith

#print axioms tranche_pool_step
#print axioms four_window_test
end RMPool
