import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# rm:prud:deg — polynomial shift (rm.tex Lemma rmP:prud:shift)

`poly_shift_nonneg` : a real polynomial `Q ≥ 0` on `[0,∞)` has all its derivatives `≥ 0` at every
large point.
`shift_moments` : if `s ↦ Σ_i d_i (c_i + s)^{n-1}` is `≥ 0` on `[0,∞)`, then for all large `r` and
all `j ≤ n-1`, `Σ_i d_i (c_i + r)^j ≥ 0` (the moment differences about the shifted origin are
non-negative).
-/

open Polynomial Filter Finset

noncomputable section
namespace RmDeg

/-- for a polynomial with positive leading coefficient, the value is eventually `≥ 0` -/
theorem poly_eventually_nonneg {P : ℝ[X]} (hP : 0 < P.leadingCoeff) :
    ∃ r0 : ℝ, ∀ r ≥ r0, 0 ≤ P.eval r := by
  by_cases hd : 0 < P.degree
  · have := (P.tendsto_atTop_of_leadingCoeff_nonneg hd hP.le).eventually_ge_atTop 0
    exact eventually_atTop.1 this
  · have h0 : P.natDegree = 0 := by
      have : P.degree ≤ 0 := not_lt.1 hd
      exact natDegree_eq_zero_iff_degree_le_zero.2 this
    have hc : P = C P.leadingCoeff := by
      rw [leadingCoeff, h0]; exact eq_C_of_natDegree_eq_zero h0
    refine ⟨0, fun r _ => ?_⟩
    rw [hc]; simp only [eval_C]; exact hP.le

/-- iterated derivatives of a polynomial with positive leading coefficient are `0` or have positive
leading coefficient -/
theorem iter_derivative_lead {Q : ℝ[X]} (hQ : 0 < Q.leadingCoeff) :
    ∀ k : ℕ, derivative^[k] Q = 0 ∨ 0 < (derivative^[k] Q).leadingCoeff
  | 0 => Or.inr hQ
  | k+1 => by
    rw [Function.iterate_succ_apply']
    rcases iter_derivative_lead hQ k with h | h
    · left; rw [h]; simp
    · set P := derivative^[k] Q
      by_cases hn : P.natDegree = 0
      · left; rw [eq_C_of_natDegree_eq_zero hn, derivative_C]
      · right
        have hD : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.2 hn
        have hc : (derivative P).coeff (P.natDegree - 1) = P.leadingCoeff * (P.natDegree : ℝ) := by
          have h1 : ((P.natDegree - 1 : ℕ) : ℝ) + 1 = (P.natDegree : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hD
          rw [coeff_derivative, show P.natDegree - 1 + 1 = P.natDegree by omega, h1]
          rw [leadingCoeff]
        have hpos : 0 < (derivative P).coeff (P.natDegree - 1) := by
          rw [hc]; positivity
        have hle := natDegree_derivative_le P
        have hge : P.natDegree - 1 ≤ (derivative P).natDegree :=
          le_natDegree_of_ne_zero hpos.ne'
        have heq : (derivative P).natDegree = P.natDegree - 1 := le_antisymm hle hge
        rw [leadingCoeff, heq]; exact hpos

theorem poly_shift_nonneg (Q : ℝ[X]) (hQ : ∀ s : ℝ, 0 ≤ s → 0 ≤ Q.eval s) (N : ℕ) :
    ∃ r0 : ℝ, ∀ r ≥ r0, ∀ k : ℕ, k ≤ N → 0 ≤ (derivative^[k] Q).eval r := by
  by_cases h0 : Q = 0
  · exact ⟨0, fun r _ k _ => by rw [h0]; simp⟩
  -- positive leading coefficient
  have hlc : 0 < Q.leadingCoeff := by
    have hne : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exfalso
      by_cases hd : 0 < Q.degree
      · have := (Q.tendsto_atBot_of_leadingCoeff_nonpos hd hneg.le).eventually_lt_atBot 0
        obtain ⟨r0, hr0⟩ := eventually_atTop.1 this
        have h1 := hr0 (max r0 0) (le_max_left _ _)
        have h2 := hQ (max r0 0) (le_max_right _ _)
        linarith
      · have hd0 : Q.natDegree = 0 :=
          natDegree_eq_zero_iff_degree_le_zero.2 (not_lt.1 hd)
        have hc : Q = C Q.leadingCoeff := by
          rw [leadingCoeff, hd0]; exact eq_C_of_natDegree_eq_zero hd0
        have := hQ 0 le_rfl
        rw [hc] at this; simp only [eval_C] at this
        linarith
    · exact hpos
  -- each iterated derivative is eventually non-negative
  have hk : ∀ k : ℕ, ∃ r0 : ℝ, ∀ r ≥ r0, 0 ≤ (derivative^[k] Q).eval r := by
    intro k
    rcases iter_derivative_lead hlc k with h | h
    · exact ⟨0, fun r _ => by rw [h]; simp⟩
    · exact poly_eventually_nonneg h
  choose R hR using hk
  refine ⟨(Finset.range (N+1)).sup' ⟨0, by simp⟩ R, fun r hr k hkN => ?_⟩
  exact hR k r (le_trans (Finset.le_sup' R (Finset.mem_range.2 (Nat.lt_succ_of_le hkN))) hr)

/-- the shifted moment differences are eventually non-negative -/
theorem shift_moments {K n : ℕ} (hn : 1 ≤ n) (d c : ℕ → ℝ)
    (hQ : ∀ s : ℝ, 0 ≤ s → 0 ≤ ∑ i ∈ range (K+1), d i * (c i + s) ^ (n-1)) :
    ∃ r0 : ℝ, ∀ r ≥ r0, ∀ j : ℕ, j ≤ n - 1 → 0 ≤ ∑ i ∈ range (K+1), d i * (c i + r) ^ j := by
  set Q : ℝ[X] := ∑ i ∈ range (K+1), C (d i) * (X + C (c i)) ^ (n-1) with hQdef
  have hev : ∀ s : ℝ, Q.eval s = ∑ i ∈ range (K+1), d i * (c i + s) ^ (n-1) := by
    intro s
    simp only [hQdef, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
    exact sum_congr rfl fun i _ => by ring
  obtain ⟨r0, hr0⟩ := poly_shift_nonneg Q (fun s hs => by rw [hev]; exact hQ s hs) (n-1)
  refine ⟨r0, fun r hr j hj => ?_⟩
  have hk := hr0 r hr (n-1-j) (by omega)
  have hit : derivative^[n-1-j] Q = ∑ i ∈ range (K+1),
      C (d i) * ((n-1).descFactorial (n-1-j) • (X + C (c i)) ^ (n - 1 - (n-1-j))) := by
    simp only [hQdef]
    rw [iterate_derivative_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [iterate_derivative_C_mul, iterate_derivative_X_add_pow]
  rw [hit] at hk
  simp only [nsmul_eq_mul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X,
    eval_natCast, show n - 1 - (n - 1 - j) = j by omega] at hk
  have hpos : (0:ℝ) < ((n-1).descFactorial (n-1-j) : ℝ) := by
    have : (n-1).descFactorial (n-1-j) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have e : ∑ i ∈ range (K+1), d i * (((n-1).descFactorial (n-1-j) : ℝ) * (r + c i) ^ j) =
      ((n-1).descFactorial (n-1-j) : ℝ) * ∑ i ∈ range (K+1), d i * (c i + r) ^ j := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [add_comm r]; ring
  rw [e] at hk
  exact nonneg_of_mul_nonneg_right hk hpos

end RmDeg
end

#print axioms RmDeg.poly_shift_nonneg
#print axioms RmDeg.shift_moments
