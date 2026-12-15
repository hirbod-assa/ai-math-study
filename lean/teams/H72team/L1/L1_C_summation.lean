import Mathlib

/-!
# L1, target C: discrete identity B = I - E and the error bound 0 ≤ E ≤ η C / 2
(P3 Lemma 4.3 "discrete Machina inequality", identity and bound on E;
 refD Lemma L2, second equality's termwise identity, and the error bound in the theorem).

Grid with n cells j = 0, …, n-1 (paper: j = 1, …, m-1), gaps `w j`, CDF differences `a j`,
profile values `φ j` at the grid points j = 0, …, n.
  B = Σ_j w_j [φ_j (a_j)_+ - φ_{j+1} (a_j)_-]
  I = Σ_j w_j a_j (φ_j + φ_{j+1}) / 2
  E = (1/2) Σ_j w_j |a_j| (φ_{j+1} - φ_j)
with (a)_+ = max a 0, (a)_- = max (-a) 0.
-/

namespace L1C

/-- termwise identity -/
theorem term_identity (w a φ0 φ1 : ℝ) :
    w * (φ0 * max a 0 - φ1 * max (-a) 0)
      = w * a * (φ0 + φ1) / 2 - (1 / 2) * w * |a| * (φ1 - φ0) := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (by linarith : -a ≤ 0), abs_of_nonneg ha]
    ring
  · rw [max_eq_right ha, max_eq_left (by linarith : 0 ≤ -a), abs_of_nonpos ha]
    ring

/-- Finset sum version: B = I - E. -/
theorem sum_identity (n : ℕ) (w a φ : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, w j * (φ j * max (a j) 0 - φ (j + 1) * max (-a j) 0)
      = ∑ j ∈ Finset.range n, w j * a j * (φ j + φ (j + 1)) / 2
        - (1 / 2) * ∑ j ∈ Finset.range n, w j * |a j| * (φ (j + 1) - φ j) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [term_identity]
  ring

/-- Error bound: 0 ≤ w_j ≤ η, |a_j| ≤ 1, φ non-decreasing along the grid,
φ_0 ≥ 0, φ_n ≤ C  ⟹  0 ≤ E ≤ η C / 2. -/
theorem error_bound (n : ℕ) (w a φ : ℕ → ℝ) (η C : ℝ) (hη : 0 ≤ η)
    (hw0 : ∀ j < n, 0 ≤ w j) (hwη : ∀ j < n, w j ≤ η) (ha : ∀ j < n, |a j| ≤ 1)
    (hmono : ∀ j < n, φ j ≤ φ (j + 1)) (hφ0 : 0 ≤ φ 0) (hφn : φ n ≤ C) :
    0 ≤ (1 / 2) * ∑ j ∈ Finset.range n, w j * |a j| * (φ (j + 1) - φ j) ∧
    (1 / 2) * ∑ j ∈ Finset.range n, w j * |a j| * (φ (j + 1) - φ j) ≤ η * C / 2 := by
  have hterm : ∀ j ∈ Finset.range n,
      w j * |a j| * (φ (j + 1) - φ j) ≤ η * (φ (j + 1) - φ j) := by
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have hd : 0 ≤ φ (j + 1) - φ j := by linarith [hmono j hjn]
    have h1 : w j * |a j| ≤ η := by
      have := mul_le_mul (hwη j hjn) (ha j hjn) (abs_nonneg _) hη
      linarith
    exact mul_le_mul_of_nonneg_right h1 hd
  have hnn : ∀ j ∈ Finset.range n, 0 ≤ w j * |a j| * (φ (j + 1) - φ j) := by
    intro j hj
    have hjn := Finset.mem_range.mp hj
    exact mul_nonneg (mul_nonneg (hw0 j hjn) (abs_nonneg _)) (by linarith [hmono j hjn])
  have htel : ∑ j ∈ Finset.range n, η * (φ (j + 1) - φ j) = η * (φ n - φ 0) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub]
  have hle := Finset.sum_le_sum hterm
  rw [htel] at hle
  have hsum0 := Finset.sum_nonneg hnn
  refine ⟨by linarith, ?_⟩
  have : η * (φ n - φ 0) ≤ η * C := mul_le_mul_of_nonneg_left (by linarith) hη
  linarith

/-- Combined: B ≥ I - η C / 2 under the hypotheses of `error_bound`. -/
theorem B_ge_I_sub (n : ℕ) (w a φ : ℕ → ℝ) (η C : ℝ) (hη : 0 ≤ η)
    (hw0 : ∀ j < n, 0 ≤ w j) (hwη : ∀ j < n, w j ≤ η) (ha : ∀ j < n, |a j| ≤ 1)
    (hmono : ∀ j < n, φ j ≤ φ (j + 1)) (hφ0 : 0 ≤ φ 0) (hφn : φ n ≤ C) :
    ∑ j ∈ Finset.range n, w j * (φ j * max (a j) 0 - φ (j + 1) * max (-a j) 0)
      ≥ ∑ j ∈ Finset.range n, w j * a j * (φ j + φ (j + 1)) / 2 - η * C / 2 := by
  rw [sum_identity]
  have := (error_bound n w a φ η C hη hw0 hwη ha hmono hφ0 hφn).2
  linarith

end L1C

#print axioms L1C.term_identity
#print axioms L1C.sum_identity
#print axioms L1C.error_bound
#print axioms L1C.B_ge_I_sub
