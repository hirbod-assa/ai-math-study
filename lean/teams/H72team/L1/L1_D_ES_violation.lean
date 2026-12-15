import Mathlib

/-!
# L1, target D: an exact violating pair for ES_{1/2} (E1/REPORT.md §3.4, first row)

Four equally likely atoms.  X = (0, 1, 3, 4), H = (1, 1, -3/500, 1/250), Y = X + H/2
= (1/2, 3/2, 2997/1000, 2001/500).
ES_{1/2} of a uniform 4-point law = average of the two largest values; we define it as the
maximum of the six pairwise averages (`es4`) and prove that this equals (c+d)/2 when
a ≤ b ≤ c ≤ d (`es4_sorted`).
(i)  ∀ t : ℝ, Σ_i (x_i - t)_+^2 ≤ Σ_i (y_i - t)_+^2   (generator form of the quadratic part)
(ii) Σ x_i ≤ Σ y_i
(iii) ES(Y) = 6999/2000 < 7/2 = ES(X).
Proof of (i): case split on the position of t relative to the eight atoms; on each of the
nine intervals the difference is an explicit polynomial of degree ≤ 2 in t.
-/

namespace L1D

/-- ES_{1/2} of the uniform law on {a,b,c,d}: maximum of the pairwise averages. -/
def es4 (a b c d : ℚ) : ℚ :=
  max (max (max ((a + b) / 2) ((a + c) / 2)) (max ((a + d) / 2) ((b + c) / 2)))
      (max ((b + d) / 2) ((c + d) / 2))

/-- Sanity check of the definition: for sorted values it is the mean of the two largest. -/
theorem es4_sorted (a b c d : ℚ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    es4 a b c d = (c + d) / 2 := by
  unfold es4
  apply le_antisymm
  · refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le ?_ le_rfl) <;> linarith
  · exact le_max_of_le_right (le_max_right _ _)

def xs : Fin 4 → ℚ := ![0, 1, 3, 4]
def H : Fin 4 → ℚ := ![1, 1, -3/500, 1/250]
def ys : Fin 4 → ℚ := fun i => xs i + H i / 2

theorem ys_eq : ys = ![1/2, 3/2, 2997/1000, 2001/500] := by
  funext i
  fin_cases i <;> simp [ys, xs, H] <;> norm_num

/-- (ii) the means are ordered. -/
theorem sum_le : ∑ i, xs i ≤ ∑ i, ys i := by
  rw [ys_eq]
  simp [xs, Fin.sum_univ_four]
  norm_num

theorem es_X : es4 (xs 0) (xs 1) (xs 2) (xs 3) = 7 / 2 := by
  rw [es4_sorted] <;> simp [xs] <;> norm_num

theorem es_Y : es4 (ys 0) (ys 1) (ys 2) (ys 3) = 6999 / 2000 := by
  rw [ys_eq, es4_sorted] <;> simp <;> norm_num

/-- (iii) ES strictly decreases although Y dominates X in the sense of (i)+(ii). -/
theorem es_strict : es4 (ys 0) (ys 1) (ys 2) (ys 3) < es4 (xs 0) (xs 1) (xs 2) (xs 3) := by
  rw [es_X, es_Y]; norm_num

theorem gap0 (t : ℝ) (hhi : t ≤ (0:ℝ)) :
    (max ((0:ℝ) - t) 0) ^ 2 + (max ((1:ℝ) - t) 0) ^ 2 + (max ((3:ℝ) - t) 0) ^ 2 + (max ((4:ℝ) - t) 0) ^ 2
      ≤ (max (((1:ℝ)/2) - t) 0) ^ 2 + (max (((3:ℝ)/2) - t) 0) ^ 2 + (max (((2997:ℝ)/1000) - t) 0) ^ 2 + (max (((2001:ℝ)/500) - t) 0) ^ 2 := by
  rw [max_eq_left (by linarith : (0:ℝ) ≤ (0:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ (1:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ (3:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ (4:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((1:ℝ)/2) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((3:ℝ)/2) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((2997:ℝ)/1000) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((2001:ℝ)/500) - t)]
  nlinarith

theorem gap1 (t : ℝ) (hlo : (0:ℝ) ≤ t) (hhi : t ≤ ((1:ℝ)/2)) :
    (max ((0:ℝ) - t) 0) ^ 2 + (max ((1:ℝ) - t) 0) ^ 2 + (max ((3:ℝ) - t) 0) ^ 2 + (max ((4:ℝ) - t) 0) ^ 2
      ≤ (max (((1:ℝ)/2) - t) 0) ^ 2 + (max (((3:ℝ)/2) - t) 0) ^ 2 + (max (((2997:ℝ)/1000) - t) 0) ^ 2 + (max (((2001:ℝ)/500) - t) 0) ^ 2 := by
  rw [max_eq_right (by linarith : (0:ℝ) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ (1:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ (3:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ (4:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((1:ℝ)/2) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((3:ℝ)/2) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((2997:ℝ)/1000) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((2001:ℝ)/500) - t)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - (0:ℝ)) (by linarith : (0:ℝ) ≤ ((1:ℝ)/2) - t), sq_nonneg (t - ((999:ℝ)/1000))]

theorem gap2 (t : ℝ) (hlo : ((1:ℝ)/2) ≤ t) (hhi : t ≤ (1:ℝ)) :
    (max ((0:ℝ) - t) 0) ^ 2 + (max ((1:ℝ) - t) 0) ^ 2 + (max ((3:ℝ) - t) 0) ^ 2 + (max ((4:ℝ) - t) 0) ^ 2
      ≤ (max (((1:ℝ)/2) - t) 0) ^ 2 + (max (((3:ℝ)/2) - t) 0) ^ 2 + (max (((2997:ℝ)/1000) - t) 0) ^ 2 + (max (((2001:ℝ)/500) - t) 0) ^ 2 := by
  rw [max_eq_right (by linarith : (0:ℝ) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ (1:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ (3:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ (4:ℝ) - t), max_eq_right (by linarith : ((1:ℝ)/2) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ ((3:ℝ)/2) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((2997:ℝ)/1000) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((2001:ℝ)/500) - t)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - ((1:ℝ)/2)) (by linarith : (0:ℝ) ≤ (1:ℝ) - t)]

theorem gap3 (t : ℝ) (hlo : (1:ℝ) ≤ t) (hhi : t ≤ ((3:ℝ)/2)) :
    (max ((0:ℝ) - t) 0) ^ 2 + (max ((1:ℝ) - t) 0) ^ 2 + (max ((3:ℝ) - t) 0) ^ 2 + (max ((4:ℝ) - t) 0) ^ 2
      ≤ (max (((1:ℝ)/2) - t) 0) ^ 2 + (max (((3:ℝ)/2) - t) 0) ^ 2 + (max (((2997:ℝ)/1000) - t) 0) ^ 2 + (max (((2001:ℝ)/500) - t) 0) ^ 2 := by
  rw [max_eq_right (by linarith : (0:ℝ) - t ≤ 0), max_eq_right (by linarith : (1:ℝ) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ (3:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ (4:ℝ) - t), max_eq_right (by linarith : ((1:ℝ)/2) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ ((3:ℝ)/2) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((2997:ℝ)/1000) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((2001:ℝ)/500) - t)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - (1:ℝ)) (by linarith : (0:ℝ) ≤ ((3:ℝ)/2) - t), sq_nonneg (t - ((1499:ℝ)/1000))]

theorem gap4 (t : ℝ) (hlo : ((3:ℝ)/2) ≤ t) (hhi : t ≤ ((2997:ℝ)/1000)) :
    (max ((0:ℝ) - t) 0) ^ 2 + (max ((1:ℝ) - t) 0) ^ 2 + (max ((3:ℝ) - t) 0) ^ 2 + (max ((4:ℝ) - t) 0) ^ 2
      ≤ (max (((1:ℝ)/2) - t) 0) ^ 2 + (max (((3:ℝ)/2) - t) 0) ^ 2 + (max (((2997:ℝ)/1000) - t) 0) ^ 2 + (max (((2001:ℝ)/500) - t) 0) ^ 2 := by
  rw [max_eq_right (by linarith : (0:ℝ) - t ≤ 0), max_eq_right (by linarith : (1:ℝ) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ (3:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ (4:ℝ) - t), max_eq_right (by linarith : ((1:ℝ)/2) - t ≤ 0), max_eq_right (by linarith : ((3:ℝ)/2) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ ((2997:ℝ)/1000) - t), max_eq_left (by linarith : (0:ℝ) ≤ ((2001:ℝ)/500) - t)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - ((3:ℝ)/2)) (by linarith : (0:ℝ) ≤ ((2997:ℝ)/1000) - t)]

theorem gap5 (t : ℝ) (hlo : ((2997:ℝ)/1000) ≤ t) (hhi : t ≤ (3:ℝ)) :
    (max ((0:ℝ) - t) 0) ^ 2 + (max ((1:ℝ) - t) 0) ^ 2 + (max ((3:ℝ) - t) 0) ^ 2 + (max ((4:ℝ) - t) 0) ^ 2
      ≤ (max (((1:ℝ)/2) - t) 0) ^ 2 + (max (((3:ℝ)/2) - t) 0) ^ 2 + (max (((2997:ℝ)/1000) - t) 0) ^ 2 + (max (((2001:ℝ)/500) - t) 0) ^ 2 := by
  rw [max_eq_right (by linarith : (0:ℝ) - t ≤ 0), max_eq_right (by linarith : (1:ℝ) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ (3:ℝ) - t), max_eq_left (by linarith : (0:ℝ) ≤ (4:ℝ) - t), max_eq_right (by linarith : ((1:ℝ)/2) - t ≤ 0), max_eq_right (by linarith : ((3:ℝ)/2) - t ≤ 0), max_eq_right (by linarith : ((2997:ℝ)/1000) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ ((2001:ℝ)/500) - t)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - ((2997:ℝ)/1000)) (by linarith : (0:ℝ) ≤ (3:ℝ) - t), sq_nonneg (t - ((1499:ℝ)/500))]

theorem gap6 (t : ℝ) (hlo : (3:ℝ) ≤ t) (hhi : t ≤ (4:ℝ)) :
    (max ((0:ℝ) - t) 0) ^ 2 + (max ((1:ℝ) - t) 0) ^ 2 + (max ((3:ℝ) - t) 0) ^ 2 + (max ((4:ℝ) - t) 0) ^ 2
      ≤ (max (((1:ℝ)/2) - t) 0) ^ 2 + (max (((3:ℝ)/2) - t) 0) ^ 2 + (max (((2997:ℝ)/1000) - t) 0) ^ 2 + (max (((2001:ℝ)/500) - t) 0) ^ 2 := by
  rw [max_eq_right (by linarith : (0:ℝ) - t ≤ 0), max_eq_right (by linarith : (1:ℝ) - t ≤ 0), max_eq_right (by linarith : (3:ℝ) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ (4:ℝ) - t), max_eq_right (by linarith : ((1:ℝ)/2) - t ≤ 0), max_eq_right (by linarith : ((3:ℝ)/2) - t ≤ 0), max_eq_right (by linarith : ((2997:ℝ)/1000) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ ((2001:ℝ)/500) - t)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - (3:ℝ)) (by linarith : (0:ℝ) ≤ (4:ℝ) - t)]

theorem gap7 (t : ℝ) (hlo : (4:ℝ) ≤ t) (hhi : t ≤ ((2001:ℝ)/500)) :
    (max ((0:ℝ) - t) 0) ^ 2 + (max ((1:ℝ) - t) 0) ^ 2 + (max ((3:ℝ) - t) 0) ^ 2 + (max ((4:ℝ) - t) 0) ^ 2
      ≤ (max (((1:ℝ)/2) - t) 0) ^ 2 + (max (((3:ℝ)/2) - t) 0) ^ 2 + (max (((2997:ℝ)/1000) - t) 0) ^ 2 + (max (((2001:ℝ)/500) - t) 0) ^ 2 := by
  rw [max_eq_right (by linarith : (0:ℝ) - t ≤ 0), max_eq_right (by linarith : (1:ℝ) - t ≤ 0), max_eq_right (by linarith : (3:ℝ) - t ≤ 0), max_eq_right (by linarith : (4:ℝ) - t ≤ 0), max_eq_right (by linarith : ((1:ℝ)/2) - t ≤ 0), max_eq_right (by linarith : ((3:ℝ)/2) - t ≤ 0), max_eq_right (by linarith : ((2997:ℝ)/1000) - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ ((2001:ℝ)/500) - t)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - (4:ℝ)) (by linarith : (0:ℝ) ≤ ((2001:ℝ)/500) - t), sq_nonneg (t - ((2001:ℝ)/500))]

theorem gap8 (t : ℝ) (hlo : ((2001:ℝ)/500) ≤ t) :
    (max ((0:ℝ) - t) 0) ^ 2 + (max ((1:ℝ) - t) 0) ^ 2 + (max ((3:ℝ) - t) 0) ^ 2 + (max ((4:ℝ) - t) 0) ^ 2
      ≤ (max (((1:ℝ)/2) - t) 0) ^ 2 + (max (((3:ℝ)/2) - t) 0) ^ 2 + (max (((2997:ℝ)/1000) - t) 0) ^ 2 + (max (((2001:ℝ)/500) - t) 0) ^ 2 := by
  rw [max_eq_right (by linarith : (0:ℝ) - t ≤ 0), max_eq_right (by linarith : (1:ℝ) - t ≤ 0), max_eq_right (by linarith : (3:ℝ) - t ≤ 0), max_eq_right (by linarith : (4:ℝ) - t ≤ 0), max_eq_right (by linarith : ((1:ℝ)/2) - t ≤ 0), max_eq_right (by linarith : ((3:ℝ)/2) - t ≤ 0), max_eq_right (by linarith : ((2997:ℝ)/1000) - t ≤ 0), max_eq_right (by linarith : ((2001:ℝ)/500) - t ≤ 0)]

theorem dominance_explicit (t : ℝ) :
    (max ((0:ℝ) - t) 0) ^ 2 + (max ((1:ℝ) - t) 0) ^ 2 + (max ((3:ℝ) - t) 0) ^ 2 + (max ((4:ℝ) - t) 0) ^ 2
      ≤ (max (((1:ℝ)/2) - t) 0) ^ 2 + (max (((3:ℝ)/2) - t) 0) ^ 2 + (max (((2997:ℝ)/1000) - t) 0) ^ 2 + (max (((2001:ℝ)/500) - t) 0) ^ 2 := by
  rcases le_total t (0:ℝ) with h0 | g0
  · exact gap0 t h0
  rcases le_total t ((1:ℝ)/2) with h1 | g1
  · exact gap1 t g0 h1
  rcases le_total t (1:ℝ) with h2 | g2
  · exact gap2 t g1 h2
  rcases le_total t ((3:ℝ)/2) with h3 | g3
  · exact gap3 t g2 h3
  rcases le_total t ((2997:ℝ)/1000) with h4 | g4
  · exact gap4 t g3 h4
  rcases le_total t (3:ℝ) with h5 | g5
  · exact gap5 t g4 h5
  rcases le_total t (4:ℝ) with h6 | g6
  · exact gap6 t g5 h6
  rcases le_total t ((2001:ℝ)/500) with h7 | g7
  · exact gap7 t g6 h7
  exact gap8 t g7

/-- (i) in terms of the data `xs`, `ys` (cast to ℝ), for every real t. -/
theorem dominance (t : ℝ) :
    ∑ i, (max ((xs i : ℝ) - t) 0) ^ 2 ≤ ∑ i, (max ((ys i : ℝ) - t) 0) ^ 2 := by
  rw [ys_eq]
  simp only [Fin.sum_univ_four, xs]
  have := dominance_explicit t
  norm_num at this ⊢
  exact this

/-- (i)+(ii)+(iii) packaged. -/
theorem violating_pair :
    (∀ t : ℝ, ∑ i, (max ((xs i : ℝ) - t) 0) ^ 2 ≤ ∑ i, (max ((ys i : ℝ) - t) 0) ^ 2) ∧
    (∑ i, xs i ≤ ∑ i, ys i) ∧
    es4 (ys 0) (ys 1) (ys 2) (ys 3) < es4 (xs 0) (xs 1) (xs 2) (xs 3) :=
  ⟨dominance, sum_le, es_strict⟩

end L1D

#print axioms L1D.es4_sorted
#print axioms L1D.dominance_explicit
#print axioms L1D.dominance
#print axioms L1D.sum_le
#print axioms L1D.es_X
#print axioms L1D.es_Y
#print axioms L1D.es_strict
#print axioms L1D.violating_pair
