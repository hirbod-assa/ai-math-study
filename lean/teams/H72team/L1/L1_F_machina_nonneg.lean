import Mathlib

/-!
# L1, extra target F: discrete Machina inequality I ≥ 0
(P3 Lemma 4.3 "I ≥ 0"; refD Lemma L1 (i)+(ii) restricted to laws on a finite grid).

Grid z_0 < z_1 < … < z_n, gaps w_j = z_{j+1} - z_j, profile values φ_0, …, φ_n,
slopes σ_j = (φ_{j+1} - φ_j)/w_j.  Two finite signed "laws" p, q on the grid (masses p_i, q_i,
i = 0..n, no sign condition needed) with equal total mass; a_j = Σ_{i ≤ j} (p_i - q_i)
(difference of distribution functions on [z_j, z_{j+1})).
  I = Σ_{j<n} w_j a_j (φ_j + φ_{j+1}) / 2.
Claim: if φ_0 ≥ 0, σ_0 ≥ 0, σ non-decreasing (φ convex non-decreasing on the grid),
Σ p_i z_i ≤ Σ q_i z_i and Σ p_i (z_i - z_k)_+^2 ≤ Σ q_i (z_i - z_k)_+^2 for every grid point z_k,
then I ≥ 0.
-/

namespace L1F

open Finset

variable (z φ : ℕ → ℝ)

def w (j : ℕ) : ℝ := z (j + 1) - z j
noncomputable def σ (j : ℕ) : ℝ := (φ (j + 1) - φ j) / w z j
noncomputable def κ : ℕ → ℝ
  | 0 => σ z φ 0
  | k + 1 => σ z φ (k + 1) - σ z φ k
/-- trapezoid integral of the linear interpolant of φ from z_0 to z_i -/
noncomputable def U (i : ℕ) : ℝ := ∑ j ∈ range i, w z j * (φ j + φ (j + 1)) / 2

theorem sum_kappa (i : ℕ) : ∑ k ∈ range (i + 1), κ z φ k = σ z φ i := by
  induction i with
  | zero => simp [κ]
  | succ i ih => rw [sum_range_succ, ih]; simp [κ]

theorem phi_repr (n : ℕ) (hw : ∀ j < n, w z j ≠ 0) :
    ∀ i ≤ n, φ i = φ 0 + ∑ k ∈ range i, κ z φ k * (z i - z k) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hin : i < n := by omega
    have h1 := ih (by omega)
    have hs : σ z φ i * w z i = φ (i + 1) - φ i := by
      unfold σ; field_simp [hw i hin]
    have hk := sum_kappa z φ i
    have hexp : ∑ k ∈ range (i + 1), κ z φ k * (z (i + 1) - z k)
        = ∑ k ∈ range (i + 1), κ z φ k * (z i - z k) + w z i * ∑ k ∈ range (i + 1), κ z φ k := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro k _; unfold w; ring
    rw [hexp, sum_range_succ (fun k => κ z φ k * (z i - z k)), hk]
    simp only [sub_self, mul_zero, add_zero]
    linarith

theorem U_repr (n : ℕ) (hw : ∀ j < n, w z j ≠ 0) :
    ∀ i ≤ n, U z φ i = φ 0 * (z i - z 0) + ∑ k ∈ range i, κ z φ k / 2 * (z i - z k) ^ 2 := by
  intro i
  induction i with
  | zero => intro _; simp [U]
  | succ i ih =>
    intro hi
    have hin : i < n := by omega
    have h1 := ih (by omega)
    have hφi := phi_repr z φ n hw i (by omega)
    have hs : σ z φ i * w z i = φ (i + 1) - φ i := by
      unfold σ; field_simp [hw i hin]
    have hk := sum_kappa z φ i
    rw [sum_range_succ] at hk
    have hexp : ∑ k ∈ range i, κ z φ k / 2 * (z (i + 1) - z k) ^ 2
        = ∑ k ∈ range i, κ z φ k / 2 * (z i - z k) ^ 2
          + w z i * ∑ k ∈ range i, κ z φ k * (z i - z k)
          + w z i ^ 2 / 2 * ∑ k ∈ range i, κ z φ k := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro k _; unfold w; ring
    have hU : U z φ (i + 1) = U z φ i + w z i * (φ i + φ (i + 1)) / 2 := by
      unfold U; rw [sum_range_succ]
    rw [hU, h1, sum_range_succ, hexp]
    have hw' : z (i + 1) = z i + w z i := by unfold w; ring
    rw [hw']
    -- φ (i+1) = φ i + σ_i w_i, σ_i = Σ_{k<i} κ_k + κ_i, φ_i = φ_0 + Σ_{k<i} κ_k (z_i - z_k)
    have e2 : φ (i + 1) = φ i + (∑ k ∈ range i, κ z φ k + κ z φ i) * w z i := by
      rw [hk]; linarith
    rw [e2, hφi]
    ring

/-- Abel summation on range (n+1). -/
theorem abel (d c : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), d i * (∑ j ∈ range i, c j)
      = ∑ j ∈ range n, c j * (∑ i ∈ range (n + 1), d i - ∑ i ∈ range (j + 1), d i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun i => d i * ∑ j ∈ range i, c j), ih]
    have e : ∀ j ∈ range n, c j * (∑ i ∈ range (n + 1 + 1), d i - ∑ i ∈ range (j + 1), d i)
        = c j * (∑ i ∈ range (n + 1), d i - ∑ i ∈ range (j + 1), d i) + c j * d (n + 1) := by
      intro j _; rw [sum_range_succ (fun i => d i) (n + 1)]; ring
    rw [sum_range_succ (fun j => c j * (∑ i ∈ range (n + 1 + 1), d i - ∑ i ∈ range (j + 1), d i)),
      sum_congr rfl e, sum_add_distrib, sum_range_succ (fun i => d i) (n + 1), mul_sum]
    rw [sum_range_succ (fun i => d (n + 1) * c i) n]
    have : ∑ j ∈ range n, c j * d (n + 1) = ∑ j ∈ range n, d (n + 1) * c j := by
      apply sum_congr rfl; intro j _; ring
    rw [this]; ring

theorem z_mono (n : ℕ) (hz : ∀ j < n, z j < z (j + 1)) :
    ∀ i k, i ≤ k → k ≤ n → z i ≤ z k := by
  intro i k hik hkn
  induction k with
  | zero => have : i = 0 := by omega
            rw [this]
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · have := ih (by omega) (by omega); have := hz k (by omega); linarith
    · have : i = k + 1 := by omega
      rw [this]

/-- The sum over k < i of the squares equals the sum over all k < n of positive-part squares. -/
theorem U_pp (n : ℕ) (hz : ∀ j < n, z j < z (j + 1)) (i : ℕ) (hi : i ≤ n) :
    ∑ k ∈ range i, κ z φ k / 2 * (z i - z k) ^ 2
      = ∑ k ∈ range n, κ z φ k / 2 * (max (z i - z k) 0) ^ 2 := by
  rw [← sum_range_add_sum_Ico _ hi]
  have h2 : ∑ k ∈ Ico i n, κ z φ k / 2 * (max (z i - z k) 0) ^ 2 = 0 := by
    apply sum_eq_zero; intro k hk
    rw [mem_Ico] at hk
    rw [max_eq_right (by linarith [z_mono z n hz i k hk.1 hk.2.le])]; ring
  rw [h2, add_zero]
  apply sum_congr rfl; intro k hk
  rw [mem_range] at hk
  rw [max_eq_left (by linarith [z_mono z n hz k i hk.le hi])]

/-- Main theorem: discrete Machina inequality I ≥ 0. -/
theorem machina_nonneg (n : ℕ) (p q : ℕ → ℝ)
    (hz : ∀ j < n, z j < z (j + 1))
    (hφ0 : 0 ≤ φ 0) (hσ0 : 0 < n → 0 ≤ σ z φ 0)
    (hconv : ∀ k, k + 1 < n → σ z φ k ≤ σ z φ (k + 1))
    (hmass : ∑ i ∈ range (n + 1), p i = ∑ i ∈ range (n + 1), q i)
    (hmean : ∑ i ∈ range (n + 1), p i * z i ≤ ∑ i ∈ range (n + 1), q i * z i)
    (hquad : ∀ k ≤ n, ∑ i ∈ range (n + 1), p i * (max (z i - z k) 0) ^ 2
                      ≤ ∑ i ∈ range (n + 1), q i * (max (z i - z k) 0) ^ 2) :
    0 ≤ ∑ j ∈ range n, w z j * (∑ i ∈ range (j + 1), (p i - q i)) * (φ j + φ (j + 1)) / 2 := by
  have hw : ∀ j < n, w z j ≠ 0 := by
    intro j hj; unfold w; linarith [hz j hj]
  have hκ : ∀ k < n, 0 ≤ κ z φ k := by
    intro k hk
    cases k with
    | zero => simpa [κ] using hσ0 hk
    | succ k => simp only [κ]; linarith [hconv k hk]
  set d : ℕ → ℝ := fun i => q i - p i with hd
  set c : ℕ → ℝ := fun j => w z j * (φ j + φ (j + 1)) / 2 with hc
  have htot : ∑ i ∈ range (n + 1), d i = 0 := by
    simp only [hd, sum_sub_distrib]; linarith
  -- I = Σ_i d_i U_i
  have hI : ∑ j ∈ range n, w z j * (∑ i ∈ range (j + 1), (p i - q i)) * (φ j + φ (j + 1)) / 2
      = ∑ i ∈ range (n + 1), d i * U z φ i := by
    unfold U
    rw [abel d c n, htot]
    apply sum_congr rfl; intro j _
    have : ∑ i ∈ range (j + 1), (p i - q i) = -∑ i ∈ range (j + 1), d i := by
      simp only [hd, ← sum_neg_distrib]; apply sum_congr rfl; intro i _; ring
    rw [this]; simp only [hc]; ring
  rw [hI]
  -- substitute U_i
  have hUi : ∀ i ∈ range (n + 1), d i * U z φ i
      = φ 0 * (d i * z i - z 0 * d i)
        + ∑ k ∈ range n, κ z φ k / 2 * (d i * (max (z i - z k) 0) ^ 2) := by
    intro i hi
    have hin : i ≤ n := by rw [mem_range] at hi; omega
    rw [U_repr z φ n hw i hin, U_pp z φ n hz i hin, mul_add, mul_sum]
    congr 1
    · ring
    · apply sum_congr rfl; intro k _; ring
  rw [sum_congr rfl hUi, sum_add_distrib, ← mul_sum, sum_comm]
  apply add_nonneg
  · apply mul_nonneg hφ0
    rw [sum_sub_distrib, ← mul_sum, htot, mul_zero, sub_zero]
    simp only [hd, sub_mul, sum_sub_distrib]; linarith
  · apply sum_nonneg; intro k hk
    rw [← mul_sum]
    apply mul_nonneg (by linarith [hκ k (mem_range.mp hk)])
    have := hquad k (by rw [mem_range] at hk; omega)
    simp only [hd, sub_mul, sum_sub_distrib]; linarith

/-- termwise identity (same as L1C.term_identity, repeated so that this file is standalone) -/
theorem term_identity (w a φ0 φ1 : ℝ) :
    w * (φ0 * max a 0 - φ1 * max (-a) 0)
      = w * a * (φ0 + φ1) / 2 - (1 / 2) * w * |a| * (φ1 - φ0) := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (by linarith : -a ≤ 0), abs_of_nonneg ha]; ring
  · rw [max_eq_right ha, max_eq_left (by linarith : 0 ≤ -a), abs_of_nonpos ha]; ring

/-- Assembled deterministic part of P3 Lemmas 4.2-4.3: under the hypotheses of
`machina_nonneg`, if moreover all gaps are ≤ η, |a_j| ≤ 1 and φ_n ≤ C, then
B = Σ_j w_j [φ_j (a_j)_+ - φ_{j+1} (a_j)_-] ≥ -η C / 2. -/
theorem B_lower_bound (n : ℕ) (p q : ℕ → ℝ) (η C : ℝ)
    (hz : ∀ j < n, z j < z (j + 1))
    (hφ0 : 0 ≤ φ 0) (hσ0 : 0 < n → 0 ≤ σ z φ 0)
    (hconv : ∀ k, k + 1 < n → σ z φ k ≤ σ z φ (k + 1))
    (hmass : ∑ i ∈ range (n + 1), p i = ∑ i ∈ range (n + 1), q i)
    (hmean : ∑ i ∈ range (n + 1), p i * z i ≤ ∑ i ∈ range (n + 1), q i * z i)
    (hquad : ∀ k ≤ n, ∑ i ∈ range (n + 1), p i * (max (z i - z k) 0) ^ 2
                      ≤ ∑ i ∈ range (n + 1), q i * (max (z i - z k) 0) ^ 2)
    (hη : 0 ≤ η) (hwη : ∀ j < n, w z j ≤ η)
    (ha : ∀ j < n, |∑ i ∈ range (j + 1), (p i - q i)| ≤ 1)
    (hmono : ∀ j < n, φ j ≤ φ (j + 1)) (hφn : φ n ≤ C) :
    ∑ j ∈ range n, w z j * (φ j * max (∑ i ∈ range (j + 1), (p i - q i)) 0
        - φ (j + 1) * max (-∑ i ∈ range (j + 1), (p i - q i)) 0) ≥ -(η * C / 2) := by
  set a : ℕ → ℝ := fun j => ∑ i ∈ range (j + 1), (p i - q i) with ha_def
  have hI := machina_nonneg z φ n p q hz hφ0 hσ0 hconv hmass hmean hquad
  have hsplit : ∑ j ∈ range n, w z j * (φ j * max (a j) 0 - φ (j + 1) * max (-a j) 0)
      = ∑ j ∈ range n, w z j * a j * (φ j + φ (j + 1)) / 2
        - (1 / 2) * ∑ j ∈ range n, w z j * |a j| * (φ (j + 1) - φ j) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro j _; rw [term_identity]; ring
  have hterm : ∀ j ∈ range n, w z j * |a j| * (φ (j + 1) - φ j) ≤ η * (φ (j + 1) - φ j) := by
    intro j hj
    have hjn := mem_range.mp hj
    have hd : 0 ≤ φ (j + 1) - φ j := by linarith [hmono j hjn]
    have hw0 : 0 ≤ w z j := by unfold w; linarith [hz j hjn]
    have h1 : w z j * |a j| ≤ η := by
      have := mul_le_mul (hwη j hjn) (ha j hjn) (abs_nonneg _) hη
      linarith
    exact mul_le_mul_of_nonneg_right h1 hd
  have htel : ∑ j ∈ range n, η * (φ (j + 1) - φ j) = η * (φ n - φ 0) := by
    rw [← mul_sum, sum_range_sub]
  have hle := sum_le_sum hterm
  rw [htel] at hle
  have : η * (φ n - φ 0) ≤ η * C := mul_le_mul_of_nonneg_left (by linarith) hη
  show ∑ j ∈ range n, w z j * (φ j * max (a j) 0 - φ (j + 1) * max (-a j) 0) ≥ -(η * C / 2)
  rw [hsplit]
  linarith

end L1F

#print axioms L1F.sum_kappa
#print axioms L1F.phi_repr
#print axioms L1F.U_repr
#print axioms L1F.abel
#print axioms L1F.U_pp
#print axioms L1F.machina_nonneg
#print axioms L1F.B_lower_bound
