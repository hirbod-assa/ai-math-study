import amb_thm_band

/-!
Claim `amb:thm:dim`, parts (iv) and (v): SPECIALISED building blocks for the free-vertex
staircase construction.  Imports the module `amb_thm_band` (which provides `IB`, `Cset`,
`supp`, `one`, the band theorem, and the Clarke-set machinery).  Parts (i)-(iii) are in
`amb_thm_dim.lean` (singleton + half of (ii)) and `amb_thm_dim2.lean` (`dim_segment`,
`dim_ii`, `dim_iii`), both already compiled.

The document (proof `ambP:dim`, items (iv), (v)) argues as follows.

(iv)  Let `q` be a free vertex of a polygon `C ⊆ Δ` with neighbours `r`, `r'`, normal cone
`N_q = {φ : (r-q)·φ ≥ 0, (r'-q)·φ ≥ 0}`.  In `H = {φ : φ·1 = 0}` let `n₁, n₂` span the extreme
rays of `N_q ∩ H` with `(r-q)·n₁ = 0 < (r'-q)·n₁ =: κ_a` and `(r'-q)·n₂ = 0 < (r-q)·n₂ =: κ_c`.
Put `a(φ) = (r'-q)·φ / κ_a` and `c(φ) = (r-q)·φ / κ_c`; these vanish on constants and
`N_q = {a ≥ 0, c ≥ 0}`.

  *Staircase.* `x_j = 2^(-j-1)`, `y_j = x_{j+1}(1 + 4^(-j-1)) ∈ (x_{j+1}, x_j)`, `M_0 = 1`,
  `M_{j+1} = M_j (1 + 4^(-j-1))`, so `1 ≤ M_j ↑ M_∞ < e^(1/3) < 3/2`.  `g(0) = 0`,
  `g(τ) = 1 - τ` on `[1/2, 1]`, `g(τ) = M_j τ` on `[y_j, x_j]`, `g(τ) = B_j := M_j y_j` on
  `[x_{j+1}, y_j]`, `j ≥ 0`.  Then `g` is continuous (`M_j y_j = M_{j+1} x_{j+1}`), Lipschitz
  with slopes in `[-1, M_∞]`, positive on `(0,1)`, and `B_j → 0`.

  *The functional.*  With `ε = (1/3) min(κ_a, κ_c)` set
  `β(φ) = ε (a+c) g(c/(a+c))` when `a,c ≥ 0` and `a+c > 0`, else `β = 0`, and
  `I' = min_C + β`.  `I'` is invariant biseparable with revealed set `∂I'(0) = C` and the same
  bets as `min_C` (because `q` is free), yet `I' ≠ min_C`; hence a second element of `J(C,v)`.

(v)  If exactly one vertex is free, the argument (a)-(d) shows that a second element of
`J(C,v)` must have infinitely many linear pieces: the free vertex is recovered only as a limit
of gradients, not as an attained gradient.

THIS FILE proves:
1. the staircase arithmetic: `x_j, y_j, M_j, B_j` are well defined with `x_{j+1} < y_j < x_j`,
   `M_j` increasing, `1 ≤ M_j ≤ 3/2` (an elementary bound; the paper's `M_∞ < e^(1/3) < 3/2`),
   the glueing identity `M_j y_j = M_{j+1} x_{j+1}`, and `x_j → 0`, `y_j → 0`, `B_j → 0`.
2. an explicit polygon `C = conv {q, r, s} ⊆ Δ` (`S = Fin 3`) with nonempty relative interior
   (the three vertices are affinely independent) in which `q` is a free vertex; the free check
   is done for all six interior events by exact arithmetic.  (By the same arithmetic `r` is
   pinned by `{2}` and `s` by `{1}`, so exactly one vertex is free.)

NOT done (and hence not FULL): the functional `I' = min_C + β` itself (continuity,
Lipschitz, positive homogeneity, a.e.-gradient argument via (N6), `∂I'(0) = C`, bet equality
`I'(1_A) = min_C p(A)`, and `I' ≠ min_C`), i.e. the actual "second element of `J(C,v)`".
The explicit numbers of the construction are recorded in the comment above.
-/

set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix BigOperators

namespace AmbDim
open Amb

/-! ### Staircase sequences -/

namespace Stair

noncomputable def x (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)
noncomputable def y (j : ℕ) : ℝ := x (j + 1) * (1 + (1 / 4 : ℝ) ^ (j + 1))
noncomputable def M : ℕ → ℝ
  | 0 => 1
  | (n + 1) => M n * (1 + (1 / 4 : ℝ) ^ (n + 1))
noncomputable def B (j : ℕ) : ℝ := M j * y j

lemma x_pos (j : ℕ) : 0 < x j := by
  unfold x
  exact pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _

lemma x_eq_two_next (j : ℕ) : x j = 2 * x (j + 1) := by
  unfold x
  rw [show (1 / 2 : ℝ) ^ (j + 1) = 2 * ((1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ)) by ring]
  rw [show (1 / 2 : ℝ) ^ (j + 2) = (1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) by rw [pow_succ]]

lemma x_tendsto_zero : Tendsto x atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (Filter.tendsto_add_atTop_nat 1)

lemma quarter_pos (j : ℕ) : 0 < (1 / 4 : ℝ) ^ j :=
  pow_pos (by norm_num : (0 : ℝ) < 1 / 4) j

lemma quarter_lt_one (j : ℕ) (hj : j ≠ 0) : (1 / 4 : ℝ) ^ j < 1 :=
  pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) hj

lemma y_pos (j : ℕ) : 0 < y j := by
  unfold y
  exact mul_pos (x_pos (j + 1)) (by linarith [quarter_pos (j + 1)])

lemma y_gt_xnext (j : ℕ) : x (j + 1) < y j := by
  unfold y
  have hx : 0 < x (j + 1) := x_pos (j + 1)
  have hq : 0 < (1 / 4 : ℝ) ^ (j + 1) := quarter_pos (j + 1)
  nlinarith

lemma y_lt_x (j : ℕ) : y j < x j := by
  rw [x_eq_two_next]
  unfold y
  have hx : 0 < x (j + 1) := x_pos (j + 1)
  have hq : (1 / 4 : ℝ) ^ (j + 1) < 1 :=
    quarter_lt_one (j + 1) (Nat.succ_ne_zero j)
  nlinarith

lemma y_tendsto_zero : Tendsto y atTop (𝓝 0) := by
  have h : Tendsto (fun j => 2 * x (j + 1)) atTop (𝓝 0) := by
    simpa using (x_tendsto_zero.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ))) h ?_ ?_
  · intro j
    exact le_of_lt (y_pos j)
  · intro j
    show y j ≤ 2 * x (j + 1)
    rw [← x_eq_two_next j]
    exact le_of_lt (y_lt_x j)

lemma M_ge_one (j : ℕ) : 1 ≤ M j := by
  induction j with
  | zero => norm_num [M]
  | succ j ih =>
      have hq : 0 ≤ (1 / 4 : ℝ) ^ (j + 1) := le_of_lt (quarter_pos (j + 1))
      rw [M]
      nlinarith

lemma M_pos (j : ℕ) : 0 < M j := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (M_ge_one j)

lemma M_mono (j : ℕ) : M j ≤ M (j + 1) := by
  rw [show M (j + 1) = M j * (1 + (1 / 4 : ℝ) ^ (j + 1)) by rfl]
  have hq : 0 ≤ (1 / 4 : ℝ) ^ (j + 1) := le_of_lt (quarter_pos (j + 1))
  nlinarith [M_pos j]

lemma M_le_three_half (j : ℕ) : M j ≤ 3 / 2 := by
  have h : M j ≤ 3 / 2 - 2 * (1 / 4 : ℝ) ^ (j + 1) := by
    induction j with
    | zero => norm_num [M]
    | succ j ih =>
        rw [M]
        calc M j * (1 + (1 / 4 : ℝ) ^ (j + 1))
            ≤ (3 / 2 - 2 * (1 / 4 : ℝ) ^ (j + 1)) * (1 + (1 / 4 : ℝ) ^ (j + 1)) := by
                exact mul_le_mul_of_nonneg_right ih (by linarith [quarter_pos (j + 1)])
          _ = 3 / 2 - (1 / 2) * (1 / 4 : ℝ) ^ (j + 1) - 2 * ((1 / 4 : ℝ) ^ (j + 1)) ^ 2 := by ring
          _ ≤ 3 / 2 - 2 * (1 / 4 : ℝ) ^ (j + 2) := by
                rw [show (1 / 4 : ℝ) ^ (j + 2) = (1 / 4 : ℝ) ^ (j + 1) * (1 / 4 : ℝ) by rw [pow_succ]]
                have hsq : 0 ≤ ((1 / 4 : ℝ) ^ (j + 1)) ^ 2 := sq_nonneg _
                nlinarith
  have hp : 0 ≤ 2 * (1 / 4 : ℝ) ^ (j + 1) := by
    exact mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (le_of_lt (quarter_pos (j + 1)))
  nlinarith

lemma M_glue (j : ℕ) : M j * y j = M (j + 1) * x (j + 1) := by
  unfold y
  rw [show M (j + 1) = M j * (1 + (1 / 4 : ℝ) ^ (j + 1)) by rfl]
  ring

lemma B_nonneg (j : ℕ) : 0 ≤ B j := by
  unfold B
  exact mul_nonneg (le_of_lt (M_pos j)) (le_of_lt (y_pos j))

lemma B_le (j : ℕ) : B j ≤ (3 / 2) * x j := by
  unfold B
  calc M j * y j ≤ (3 / 2) * y j := mul_le_mul_of_nonneg_right (M_le_three_half j) (le_of_lt (y_pos j))
    _ ≤ (3 / 2) * x j := mul_le_mul_of_nonneg_left (le_of_lt (y_lt_x j)) (by norm_num : 0 ≤ (3 : ℝ) / 2)

lemma B_tendsto_zero : Tendsto B atTop (𝓝 0) := by
  have h : Tendsto (fun j => (3 / 2) * x j) atTop (𝓝 0) := by
    simpa using x_tendsto_zero.const_mul (3 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ))) h ?_ ?_
  · intro j
    exact B_nonneg j
  · intro j
    exact B_le j

end Stair

/-! ### Explicit polygon with a free vertex (`S = Fin 3`) -/

noncomputable def qv : Fin 3 → ℝ := ![2 / 5, 1 / 4, 7 / 20]
noncomputable def rv : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
noncomputable def sv : Fin 3 → ℝ := ![1 / 3, 1 / 6, 1 / 2]

noncomputable def triV : Finset (Fin 3 → ℝ) := {qv, rv, sv}
noncomputable def triC : Set (Fin 3 → ℝ) := convexHull ℝ (triV : Set (Fin 3 → ℝ))

lemma qv_prob : qv ∈ stdSimplex ℝ (Fin 3) := by
  constructor
  · intro i; fin_cases i <;> norm_num [qv]
  · rw [Fin.sum_univ_three]; norm_num [qv]

lemma rv_prob : rv ∈ stdSimplex ℝ (Fin 3) := by
  constructor
  · intro i; fin_cases i <;> norm_num [rv]
  · rw [Fin.sum_univ_three]; norm_num [rv]

lemma sv_prob : sv ∈ stdSimplex ℝ (Fin 3) := by
  constructor
  · intro i; fin_cases i <;> norm_num [sv]
  · rw [Fin.sum_univ_three]; norm_num [sv]

lemma qv_ne_rv : qv ≠ rv := by
  intro h
  have := congrFun h 2
  norm_num [qv, rv] at this

lemma qv_ne_sv : qv ≠ sv := by
  intro h
  have := congrFun h 1
  norm_num [qv, sv] at this

lemma rv_ne_sv : rv ≠ sv := by
  intro h
  have := congrFun h 1
  norm_num [rv, sv] at this

/-- The three vertices are affinely independent (`r - q` and `s - q` are linearly
independent); this is the nonempty-relative-interior content for the triangle `triC`. -/
theorem tri_nondeg (a b : ℝ) (h : a • (rv - qv) + b • (sv - qv) = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [qv, rv, sv] at h0 h1
  constructor <;> nlinarith

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `q` is pinned if some interior event `A` has `q` as the unique minimiser of `p ↦ p(A)`. -/
def Pinned (V : Finset (S → ℝ)) (q : S → ℝ) : Prop :=
  ∃ A : Finset S, A ≠ ∅ ∧ A ≠ univ ∧
    ∀ p ∈ convexHull ℝ (V : Set (S → ℝ)), p ≠ q → q ⬝ᵥ one A < p ⬝ᵥ one A

/-- `q` is free if no interior event `A` has `q` as the unique minimiser of `p ↦ p(A)`. -/
def Free (V : Finset (S → ℝ)) (q : S → ℝ) : Prop :=
  ∀ A : Finset S, A ≠ ∅ → A ≠ univ →
    ∃ p, p ∈ convexHull ℝ (V : Set (S → ℝ)) ∧ p ≠ q ∧ p ⬝ᵥ one A ≤ q ⬝ᵥ one A

/-- `free` is exactly `¬ pinned` (pure logic; the definition of `Free` spells out the
"not the unique minimiser" clause). -/
lemma not_pinned_iff_free (V : Finset (S → ℝ)) (q : S → ℝ) : ¬ Pinned V q ↔ Free V q := by
  constructor
  · intro hn A hA0 hA1
    by_contra h
    refine hn ⟨A, hA0, hA1, fun p hpC hpq => not_le.mp (fun hle => h ⟨p, hpC, hpq, hle⟩)⟩
  · intro hf hpin
    rcases hpin with ⟨A, hA0, hA1, hA⟩
    rcases hf A hA0 hA1 with ⟨p, hpC, hpq, hple⟩
    exact (not_lt_of_ge hple) (hA p hpC hpq)

/-- `p ⬝ᵥ one A` equals the sum of the coordinates of `p` on `A`. -/
lemma dot_one (p : Fin 3 → ℝ) (A : Finset (Fin 3)) : p ⬝ᵥ one A = ∑ i ∈ A, p i := by
  classical
  simp [one, dotProduct, Finset.sum_filter]

lemma rv_mem_triC : rv ∈ triC := subset_convexHull ℝ _ (by simp [triV])
lemma sv_mem_triC : sv ∈ triC := subset_convexHull ℝ _ (by simp [triV])

lemma finset3 : ∀ A : Finset (Fin 3), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨
    A = {0, 2} ∨ A = {1, 2} ∨ A = univ := by
  decide

/-- `q = (2/5, 1/4, 7/20)` is a free vertex of the triangle with vertices
`q, r = (1/2, 1/3, 1/6), s = (1/3, 1/6, 1/2)`: every interior event has a vertex `r` or `s`
with no larger value of `p ↦ p(A)` than `q`. -/
theorem qv_free : Free triV qv := by
  intro A hA0 hA1
  rcases finset3 A with h | h | h | h | h | h | h | h <;> subst h
  · exact absurd rfl hA0
  · exact ⟨sv, sv_mem_triC, qv_ne_sv.symm, by rw [dot_one, dot_one]; norm_num [qv, sv]⟩
  · exact ⟨sv, sv_mem_triC, qv_ne_sv.symm, by rw [dot_one, dot_one]; norm_num [qv, sv]⟩
  · exact ⟨rv, rv_mem_triC, qv_ne_rv.symm, by rw [dot_one, dot_one]; norm_num [qv, rv]⟩
  · exact ⟨sv, sv_mem_triC, qv_ne_sv.symm, by rw [dot_one, dot_one]; norm_num [qv, sv]⟩
  · exact ⟨rv, rv_mem_triC, qv_ne_rv.symm, by rw [dot_one, dot_one]; norm_num [qv, rv]⟩
  · exact ⟨rv, rv_mem_triC, qv_ne_rv.symm, by rw [dot_one, dot_one]; norm_num [qv, rv]⟩
  · exact absurd rfl hA1

/-- The free-vertex condition in the witness form (same statement). -/
theorem qv_free_witness : Free triV qv := qv_free

/-- The arithmetic behind "exactly one free vertex": `r` is strictly below `q` and `s` on the
coordinate functional `p ↦ p 2` (event `{2}`), and `s` is strictly below `q` and `r` on
`p ↦ p 1` (event `{1}`). -/
theorem rv_below_on_2 : rv 2 < qv 2 ∧ rv 2 < sv 2 := by
  norm_num [qv, rv, sv]

theorem sv_below_on_1 : sv 1 < qv 1 ∧ sv 1 < rv 1 := by
  norm_num [qv, rv, sv]

end AmbDim

#print axioms AmbDim.Stair.M_le_three_half
#print axioms AmbDim.Stair.B_tendsto_zero
#print axioms AmbDim.tri_nondeg
#print axioms AmbDim.qv_free
#print axioms AmbDim.qv_free_witness
