/-
dep:mix:decr. Under a decreasing density the deficit is asymptotic to
the stop-loss bound for unbounded support, with additive and tail
asymptotics as described in the document.

stop represents Psi, put represents E(t-X)₊, and J represents the
middle-block balance. The identity uses the two tail integral formulas
as supplied identities. The limit lemma uses the document's relative
asymptotic and an eventual bound on b to derive the additive limit.
No optimal coupling or regular-variation estimate is constructed.
-/
import Mathlib

open Filter
open scoped Topology

theorem dep_decr_balance (n μ c x t I upper lower stop put J : ℝ)
    (htotal : μ = lower + I + upper) (hu : upper = c * x + stop)
    (hl : lower = (n - 1) * c * t - put)
    (hJ : J = I - (1 / n - c) * ((n - 1) * t + x)) (hn : n ≠ 0) :
    n * J = n * μ - ((n - 1) * t + x) - n * stop + n * put := by
  rw [hJ, htotal, hu, hl]
  field_simp
  ring

theorem dep_decr_additive_of_ratio (d b : ℕ → ℝ) (M : ℝ)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n ≤ M)
    (hr : Tendsto (fun n => d n / b n) atTop (𝓝 1)) :
    Tendsto (fun n => d n - b n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hr ⊢
  intro ε hε
  have hm : 0 < |M| + 1 := by positivity
  filter_upwards [hb, hr (ε / (|M| + 1)) (div_pos hε hm)] with n hn hnear
  rw [Real.dist_eq, sub_zero]
  rw [Real.dist_eq, lt_div_iff₀ hm] at hnear
  have he : d n - b n = (d n / b n - 1) * b n := by field_simp [hn.1.ne']
  rw [he, abs_mul, abs_of_pos hn.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [le_abs_self M]) (abs_nonneg _)) hnear

#print axioms dep_decr_balance
#print axioms dep_decr_additive_of_ratio
