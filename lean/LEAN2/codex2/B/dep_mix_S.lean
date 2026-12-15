/-
dep:mix:S. For the stated nonlattice or absolutely continuous laws
the deficit differs from the stop-loss bound by a sequence tending to zero.

Delta and b are the document's deficit and stop-loss sequence.
The hypothesis upper is the quantitative estimate after choosing its
parameters so the scaled error is arbitrarily small. This verifies
the limit deduction from the eventual estimates. The absorber and
coupling argument producing those estimates is outside this check.
-/
import Mathlib

open Filter
open scoped Topology

theorem dep_mix_S_squeeze (Delta b : ℕ → ℝ)
    (lower : ∀ᶠ n in atTop, b n ≤ Delta n)
    (upper : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᶠ n in atTop,
      Delta n ≤ b n + ε + A / (n : ℝ)) :
    Tendsto (fun n => Delta n - b n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := upper (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (2 * A / ε))
  filter_upwards [lower, hA, eventually_ge_atTop N] with n hl hu hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) hn'
  have hquot : A / (n : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hpos).2
    have hh := (div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN hn'))
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

#print axioms dep_mix_S_squeeze
