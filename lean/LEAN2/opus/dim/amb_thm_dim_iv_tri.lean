import amb_thm_dim2

/-!
Claim `amb:thm:dim`, part (iv), SPECIALISED to ONE polygon: the triangle
`C = conv{q, r, s}` in `Δ` (three states) with
`q = (2/5, 1/4, 7/20)`, `r = (1/2, 1/3, 1/6)`, `s = (1/3, 1/6, 1/2)`.
Here `q` is free and `r, s` are pinned.  The bet capacity is `v(A) = min_C p(A)`.

Document (APPROACH/claims/amb.tex, `amb:thm:dim`, item (iv); proof `ambP:dim`, item (iv)):
for n = 3, a polygon with nonempty relative interior, `v(A) = min_C p(A)`, and a free vertex,
`J(C,v)` has a second element.  This file proves the instance of ONE triangle (the claim for
every polygon is NOT done here).

What is proved (`AmbIV.dim_iv_triangle`, only propext/Classical.choice/Quot.sound):
  (a) `min_C` is in `J(C,v)` (the functional `minTri` is invariant biseparable, its revealed set
      is `C`, its bets are `min_C(1_A)`);
  (b) there is `I` in `J(C,v)` with `I ≠ minTri` (the second element).
  Also `qv_not_pinned` (q is free), `tri_nondeg` (C has nonempty relative interior: the vertices
  are affinely independent).

Definitions against the document:
* `IB I` (`Amb.IB`, band file): invariant biseparable = monotone, constant-additive
  (`I(φ+t1) = I φ + t`), positively homogeneous (`I(tφ) = tI φ`, `t ≥ 0`).  This is the
  document's definition in the section on bets and revealed priors.
* revealed set: the document's `∂I(0) = conv{lim ∇I(φ_i)}` is `convexHull ℝ (limSet I)`
  (`Amb.limSet`); equal to Lean's `Cset I = closure conv(gradients)` by `Amb.IB.clarke_eq`.
* bet capacity: `I(1_A)` (`Amb.one A` is the indicator of `A`).
* `min_C` = `minTri φ := sInf {p·φ : p ∈ C}`.  `v(A) = min_C p(A)` is written as
  `IsLeast {p·1_A : p ∈ C} (I 1_A)`.
* `J(C,v)`: the statement lists the two conditions (IB, revealed set `= C`, bets) for `minTri`
  and for `I`.
* `Fn φ := minV φ + (1/4) Beta φ`, the second element.  `minV φ = min over the 3 vertices`.
  `Beta φ = Psi (a⁺,c⁺)` with `a = (s-q)·φ`, `c = (r-q)·φ` (the document normalises these by
  `κ_a, κ_c`; this only rescales, the proof does not use the normalisation), and
  `Psi X Y = min(X, ⨅_j max((X+Y)B_j, M_j Y))`.  The document's staircase
  `g(τ) = M_j τ on [y_j,x_j], B_j on [x_{j+1},y_j], 1-τ on [1/2,1]`, `g(0)=0` with
  `x_j = 2^{-j-1}`, `y_j = x_{j+1}(1+4^{-j-1})`, `M_0=1`, `M_{j+1}=M_j(1+4^{-j-1})`, `B_j = M_j y_j`
  equals `Psi(X,Y) = (X+Y) g(Y/(X+Y))` (proved piecewise: `Psi_piece`, `Psi_top`, `inf_piece`).
  Difference: the document defines `g` piecewise; Lean uses the infimum form (a device giving a
  uniform Lipschitz bound, `Fn_lipschitz`).  Same function; no other difference.
  The constant `ε = 1/4` plays the role of the document's `ε = (1/3) min(κ_a, κ_c)`; the Lean
  proof uses the unnormalised `a, c`, so a different constant is used (any `ε` with `ε M_∞ ≤ 1/2`
  and `2ε ≤ 1/2` works in this proof; `1/4` is fixed).
* `Gc u v = q + u(r-q) + v(s-q)`: the gradients used.

Proof structure: local formulas on open cones (`flat_local`, `lin_local`, `top_local`,
`minV_vertex_local`, `Fn_vertex_local`), a.e. classification (`ae_good`, `classify`), gradients
a.e. in `C` (`grad_ae`), monotone via `line_bound` (`Fn_mono`), Clarke set `= C` (`Cset_Fn_eq`,
`Cset_minV_eq`), bets (`Fn_one`, `one_ok`).
-/

set_option linter.all false
open Finset MeasureTheory Filter Topology
open Matrix
open Amb

namespace AmbIV

/-! ## Staircase arithmetic -/

noncomputable def xs (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)
noncomputable def ys (j : ℕ) : ℝ := xs (j + 1) * (1 + (1 / 4 : ℝ) ^ (j + 1))
noncomputable def Ms : ℕ → ℝ
  | 0 => 1
  | n + 1 => Ms n * (1 + (1 / 4 : ℝ) ^ (n + 1))
noncomputable def Bs (j : ℕ) : ℝ := Ms j * ys j

lemma xs_pos (j : ℕ) : 0 < xs j := pow_pos (by norm_num) _

lemma xs_zero : xs 0 = 1 / 2 := by norm_num [xs]

lemma xs_le_half (j : ℕ) : xs j ≤ 1 / 2 := by
  unfold xs
  calc (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := by norm_num

lemma xs_two (j : ℕ) : xs j = 2 * xs (j + 1) := by
  unfold xs; ring

lemma xs_tendsto : Tendsto xs atTop (𝓝 0) := by
  unfold xs
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (Filter.tendsto_add_atTop_nat 1)

lemma quarter_pos (j : ℕ) : 0 < (1 / 4 : ℝ) ^ j := pow_pos (by norm_num) j

lemma quarter_le (j : ℕ) : (1 / 4 : ℝ) ^ (j + 1) ≤ 1 / 4 := by
  calc (1 / 4 : ℝ) ^ (j + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 4 := by norm_num

lemma ys_pos (j : ℕ) : 0 < ys j := by
  unfold ys
  exact mul_pos (xs_pos _) (by linarith [quarter_pos (j + 1)])

lemma xs_succ_lt_ys (j : ℕ) : xs (j + 1) < ys j := by
  unfold ys
  have := xs_pos (j + 1)
  have := quarter_pos (j + 1)
  nlinarith

lemma ys_lt_xs (j : ℕ) : ys j < xs j := by
  rw [xs_two j]
  unfold ys
  have := xs_pos (j + 1)
  have := quarter_le j
  nlinarith

lemma Ms_ge_one (j : ℕ) : 1 ≤ Ms j := by
  induction j with
  | zero => norm_num [Ms]
  | succ j ih =>
      have := quarter_pos (j + 1)
      show 1 ≤ Ms j * (1 + (1 / 4 : ℝ) ^ (j + 1))
      nlinarith

lemma Ms_succ (j : ℕ) : Ms (j + 1) = Ms j * (1 + (1 / 4 : ℝ) ^ (j + 1)) := rfl

lemma Ms_mono {j k : ℕ} (h : j ≤ k) : Ms j ≤ Ms k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
      rw [Ms_succ]
      have := quarter_pos (k + 1)
      have := Ms_ge_one k
      nlinarith

lemma Ms_le_three_half (j : ℕ) : Ms j ≤ 3 / 2 := by
  have h : Ms j ≤ 3 / 2 - 2 * (1 / 4 : ℝ) ^ (j + 1) := by
    induction j with
    | zero => norm_num [Ms]
    | succ j ih =>
        rw [Ms_succ]
        calc Ms j * (1 + (1 / 4 : ℝ) ^ (j + 1))
            ≤ (3 / 2 - 2 * (1 / 4 : ℝ) ^ (j + 1)) * (1 + (1 / 4 : ℝ) ^ (j + 1)) := by
                exact mul_le_mul_of_nonneg_right ih (by linarith [quarter_pos (j + 1)])
          _ = 3 / 2 - (1 / 2) * (1 / 4 : ℝ) ^ (j + 1) - 2 * ((1 / 4 : ℝ) ^ (j + 1)) ^ 2 := by ring
          _ ≤ 3 / 2 - 2 * (1 / 4 : ℝ) ^ (j + 1 + 1) := by
                rw [show (1 / 4 : ℝ) ^ (j + 1 + 1) = (1 / 4 : ℝ) ^ (j + 1) * (1 / 4 : ℝ) by
                  rw [pow_succ]]
                have hsq : 0 ≤ ((1 / 4 : ℝ) ^ (j + 1)) ^ 2 := sq_nonneg _
                nlinarith
  have hp := quarter_pos (j + 1)
  nlinarith

/-- glue: `B_j = M_{j+1} x_{j+1}` -/
lemma Bs_glue (j : ℕ) : Bs j = Ms (j + 1) * xs (j + 1) := by
  unfold Bs ys
  rw [Ms_succ]
  ring

lemma Bs_nonneg (j : ℕ) : 0 ≤ Bs j := by
  unfold Bs
  exact mul_nonneg (by linarith [Ms_ge_one j]) (ys_pos j).le

lemma Ms_mul_xs (j : ℕ) : Ms j * xs j ≤ 1 / 2 := by
  cases j with
  | zero => norm_num [Ms, xs]
  | succ k =>
      have h1 := Ms_le_three_half (k + 1)
      have h2 : xs (k + 1) ≤ 1 / 4 := by
        unfold xs
        calc (1 / 2 : ℝ) ^ (k + 1 + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      have h3 := xs_pos (k + 1)
      nlinarith

lemma Bs_le_half (j : ℕ) : Bs j ≤ 1 / 2 := by
  unfold Bs
  have := ys_lt_xs j
  have := Ms_mul_xs j
  have := Ms_ge_one j
  have := ys_pos j
  nlinarith

lemma Bs_anti {j k : ℕ} (h : j ≤ k) : Bs k ≤ Bs j := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
      have e1 : Bs (k + 1) ≤ Bs k := by
        rw [Bs_glue k]
        unfold Bs
        exact mul_le_mul_of_nonneg_left (ys_lt_xs (k + 1)).le (by linarith [Ms_ge_one (k + 1)])
      exact e1.trans ih

lemma Bs_tendsto : Tendsto Bs atTop (𝓝 0) := by
  have h : Tendsto (fun j => (3 / 2 : ℝ) * xs j) atTop (𝓝 0) := by
    simpa using xs_tendsto.const_mul (3 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ))) h ?_ ?_
  · intro j; exact Bs_nonneg j
  · intro j
    unfold Bs
    have := ys_lt_xs j
    have := Ms_le_three_half j
    have := ys_pos j
    have := xs_pos j
    nlinarith

/-! ## The infimum term and `Psi` -/

/-- the infimum over `j` of the pieces `max((X+Y) B_j, M_j Y)` -/
noncomputable def Psi (X Y : ℝ) : ℝ := min X (⨅ j : ℕ, max ((X + Y) * Bs j) (Ms j * Y))

lemma term_bdd (s Y : ℝ) (hs : 0 ≤ s) (hY : 0 ≤ Y) :
    BddBelow (Set.range fun j : ℕ => max (s * Bs j) (Ms j * Y)) :=
  ⟨0, by
    rintro _ ⟨j, rfl⟩
    exact le_max_of_le_left (mul_nonneg hs (Bs_nonneg j))⟩

lemma inf_nonneg (s Y : ℝ) (hs : 0 ≤ s) (hY : 0 ≤ Y) :
    0 ≤ ⨅ j : ℕ, max (s * Bs j) (Ms j * Y) :=
  le_ciInf fun j => le_max_of_le_left (mul_nonneg hs (Bs_nonneg j))

/-- on the piece `x_{J+1} s < Y ≤ x_J s` the infimum is the `J`-th term -/
lemma inf_piece (s Y : ℝ) (J : ℕ) (hs : 0 ≤ s) (hY : 0 ≤ Y)
    (h1 : xs (J + 1) * s < Y) (h2 : Y ≤ xs J * s) :
    (⨅ j : ℕ, max (s * Bs j) (Ms j * Y)) = max (s * Bs J) (Ms J * Y) := by
  apply le_antisymm
  · exact ciInf_le (term_bdd s Y hs hY) J
  · refine le_ciInf fun j => ?_
    rcases lt_trichotomy j J with hj | rfl | hj
    · -- j < J : write J = k + 1
      obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
      have hk : Bs k = Ms (k + 1) * xs (k + 1) := Bs_glue k
      have hBk : Bs k ≤ Bs j := Bs_anti (by omega)
      have hMY : Ms (k + 1) * Y ≤ s * Bs j := by
        have e1 : Ms (k + 1) * Y ≤ Ms (k + 1) * (xs (k + 1) * s) :=
          mul_le_mul_of_nonneg_left h2 (by linarith [Ms_ge_one (k + 1)])
        have e2 : Ms (k + 1) * (xs (k + 1) * s) = s * Bs k := by rw [hk]; ring
        have e3 : s * Bs k ≤ s * Bs j := mul_le_mul_of_nonneg_left hBk hs
        linarith
      have hsB : s * Bs (k + 1) ≤ s * Bs j :=
        mul_le_mul_of_nonneg_left (Bs_anti (by omega)) hs
      exact max_le (le_max_of_le_left hsB) (le_max_of_le_left hMY)
    · exact le_rfl
    · -- J < j
      have hMM : Ms J ≤ Ms j := Ms_mono hj.le
      have hB : s * Bs J ≤ Ms j * Y := by
        have hJ : Bs J = Ms (J + 1) * xs (J + 1) := Bs_glue J
        have e1 : s * Bs J = Ms (J + 1) * (xs (J + 1) * s) := by rw [hJ]; ring
        have e2 : Ms (J + 1) * (xs (J + 1) * s) ≤ Ms (J + 1) * Y :=
          mul_le_mul_of_nonneg_left h1.le (by linarith [Ms_ge_one (J + 1)])
        have e3 : Ms (J + 1) ≤ Ms j := Ms_mono (by omega)
        have e4 : Ms (J + 1) * Y ≤ Ms j * Y := mul_le_mul_of_nonneg_right e3 hY
        linarith
      exact max_le (le_max_of_le_right hB) (le_max_of_le_right (mul_le_mul_of_nonneg_right hMM hY))

lemma Psi_nonneg {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ Psi X Y :=
  le_min hX (inf_nonneg (X + Y) Y (by linarith) hY)

lemma Psi_left0 {Y : ℝ} (hY : 0 ≤ Y) : Psi 0 Y = 0 := by
  unfold Psi
  exact min_eq_left (inf_nonneg (0 + Y) Y (by linarith) hY)

lemma Psi_right0 {X : ℝ} (hX : 0 ≤ X) : Psi X 0 = 0 := by
  unfold Psi
  have h1 : ∀ j : ℕ, max ((X + 0) * Bs j) (Ms j * 0) = X * Bs j := by
    intro j
    rw [add_zero, mul_zero, max_eq_left (mul_nonneg hX (Bs_nonneg j))]
  have hinner : (⨅ j : ℕ, max ((X + 0) * Bs j) (Ms j * 0)) = 0 := by
    simp only [h1]
    have ht : Tendsto (fun j => X * Bs j) atTop (𝓝 0) := by
      simpa using Bs_tendsto.const_mul X
    apply le_antisymm
    · exact ge_of_tendsto' ht (fun j => ciInf_le ⟨0, by
        rintro _ ⟨k, rfl⟩; exact mul_nonneg hX (Bs_nonneg k)⟩ j)
    · exact le_ciInf fun j => mul_nonneg hX (Bs_nonneg j)
  rw [hinner]
  exact min_eq_right hX

lemma Psi_top {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X ≤ Y) : Psi X Y = X := by
  unfold Psi
  apply min_eq_left
  refine le_ciInf fun j => ?_
  have h1 : Y ≤ Ms j * Y := le_mul_of_one_le_left hY (Ms_ge_one j)
  exact hXY.trans (h1.trans (le_max_of_le_right le_rfl))

lemma flat_max {X Y : ℝ} (J : ℕ) (hs : 0 ≤ X + Y) (hY : 0 ≤ Y) (h : Y ≤ ys J * (X + Y)) :
    max ((X + Y) * Bs J) (Ms J * Y) = (X + Y) * Bs J := by
  apply max_eq_left
  have e1 : Ms J * Y ≤ Ms J * (ys J * (X + Y)) :=
    mul_le_mul_of_nonneg_left h (by linarith [Ms_ge_one J])
  have e2 : Ms J * (ys J * (X + Y)) = (X + Y) * Bs J := by unfold Bs; ring
  linarith

lemma lin_max {X Y : ℝ} (J : ℕ) (hs : 0 ≤ X + Y) (hY : 0 ≤ Y) (h : ys J * (X + Y) ≤ Y) :
    max ((X + Y) * Bs J) (Ms J * Y) = Ms J * Y := by
  apply max_eq_right
  have e1 : Ms J * (ys J * (X + Y)) ≤ Ms J * Y :=
    mul_le_mul_of_nonneg_left h (by linarith [Ms_ge_one J])
  have e2 : Ms J * (ys J * (X + Y)) = (X + Y) * Bs J := by unfold Bs; ring
  linarith

lemma Psi_piece {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hlt : Y < X) (J : ℕ)
    (h1 : xs (J + 1) * (X + Y) < Y) (h2 : Y ≤ xs J * (X + Y)) :
    Psi X Y = max ((X + Y) * Bs J) (Ms J * Y) := by
  unfold Psi
  rw [inf_piece (X + Y) Y J (by linarith) hY h1 h2]
  apply min_eq_right
  apply max_le
  · calc (X + Y) * Bs J ≤ (X + Y) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (Bs_le_half J) (by linarith)
      _ ≤ X := by linarith
  · have e1 : Ms J * Y ≤ Ms J * (xs J * (X + Y)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith [Ms_ge_one J])
    have e2 : Ms J * (xs J * (X + Y)) = (Ms J * xs J) * (X + Y) := by ring
    have e3 : (Ms J * xs J) * (X + Y) ≤ (1 / 2) * (X + Y) :=
      mul_le_mul_of_nonneg_right (Ms_mul_xs J) (by linarith)
    linarith

lemma abs_iInf_sub_le {f g : ℕ → ℝ} {K : ℝ} (hf : BddBelow (Set.range f))
    (hg : BddBelow (Set.range g)) (h : ∀ j, |f j - g j| ≤ K) :
    |(⨅ j, f j) - (⨅ j, g j)| ≤ K := by
  have hK : ∀ j, f j - K ≤ g j ∧ g j - K ≤ f j := fun j => by
    have := abs_le.mp (h j); constructor <;> linarith
  rw [abs_le]
  constructor
  · have : (⨅ j, g j) - K ≤ ⨅ j, f j :=
      le_ciInf fun j => by linarith [ciInf_le hg j, (hK j).2]
    linarith
  · have : (⨅ j, f j) - K ≤ ⨅ j, g j :=
      le_ciInf fun j => by linarith [ciInf_le hf j, (hK j).1]
    linarith

lemma max_term_lip {X Y X' Y' B M : ℝ} (hB : 0 ≤ B) (hB1 : B ≤ 1 / 2) (hM : 0 ≤ M)
    (hM1 : M ≤ 3 / 2) :
    |max ((X + Y) * B) (M * Y) - max ((X' + Y') * B) (M * Y')|
      ≤ 2 * (|X - X'| + |Y - Y'|) := by
  have e1 : |(X + Y) * B - (X' + Y') * B| ≤ 2 * (|X - X'| + |Y - Y'|) := by
    have : (X + Y) * B - (X' + Y') * B = ((X - X') + (Y - Y')) * B := by ring
    rw [this, abs_mul, abs_of_nonneg hB]
    have := abs_add_le (X - X') (Y - Y')
    nlinarith [abs_nonneg (X - X'), abs_nonneg (Y - Y')]
  have e2 : |M * Y - M * Y'| ≤ 2 * (|X - X'| + |Y - Y'|) := by
    have : M * Y - M * Y' = M * (Y - Y') := by ring
    rw [this, abs_mul, abs_of_nonneg hM]
    nlinarith [abs_nonneg (X - X'), abs_nonneg (Y - Y')]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le e1 e2)

lemma Psi_lip (X Y X' Y' : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hX' : 0 ≤ X') (hY' : 0 ≤ Y') :
    |Psi X Y - Psi X' Y'| ≤ 2 * (|X - X'| + |Y - Y'|) := by
  unfold Psi
  have hinf : |(⨅ j : ℕ, max ((X + Y) * Bs j) (Ms j * Y)) -
      (⨅ j : ℕ, max ((X' + Y') * Bs j) (Ms j * Y'))| ≤ 2 * (|X - X'| + |Y - Y'|) :=
    abs_iInf_sub_le (term_bdd (X + Y) Y (by linarith) hY) (term_bdd (X' + Y') Y' (by linarith) hY')
      (fun j => max_term_lip (Bs_nonneg j) (Bs_le_half j) (by linarith [Ms_ge_one j])
        (Ms_le_three_half j))
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ hinf)
  have := abs_nonneg (Y - Y')
  linarith [abs_nonneg (X - X')]

/-! ## The triangle and the functionals -/

noncomputable def qv : Fin 3 → ℝ := ![2 / 5, 1 / 4, 7 / 20]
noncomputable def rv : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
noncomputable def sv : Fin 3 → ℝ := ![1 / 3, 1 / 6, 1 / 2]

/-- the polygon `C` (a triangle in `Δ`): convex hull of the three vertices -/
def triC : Set (Fin 3 → ℝ) := convexHull ℝ {qv, rv, sv}

/-- `a(φ) = (s-q)·φ` -/
noncomputable def aF (φ : Fin 3 → ℝ) : ℝ := (sv - qv) ⬝ᵥ φ
/-- `c(φ) = (r-q)·φ` -/
noncomputable def cF (φ : Fin 3 → ℝ) : ℝ := (rv - qv) ⬝ᵥ φ
/-- min over the three vertices (`= min_C`, `minV_isLeast`) -/
noncomputable def minV (φ : Fin 3 → ℝ) : ℝ := min (qv ⬝ᵥ φ) (min (rv ⬝ᵥ φ) (sv ⬝ᵥ φ))
/-- the correction term -/
noncomputable def Beta (φ : Fin 3 → ℝ) : ℝ := Psi (max (aF φ) 0) (max (cF φ) 0)
/-- the document's `ε` -/
noncomputable def epsC : ℝ := 1 / 4
/-- the second element `I'` -/
noncomputable def Fn (φ : Fin 3 → ℝ) : ℝ := minV φ + epsC * Beta φ
/-- the linear gradient `q + u(r-q) + v(s-q)` -/
noncomputable def Gc (u v : ℝ) : Fin 3 → ℝ := qv + u • (rv - qv) + v • (sv - qv)
/-- the document's `min_C` as the infimum over the polygon -/
noncomputable def minTri (φ : Fin 3 → ℝ) : ℝ := sInf ((fun p => p ⬝ᵥ φ) '' triC)

lemma dot3 (w φ : Fin 3 → ℝ) : w ⬝ᵥ φ = w 0 * φ 0 + w 1 * φ 1 + w 2 * φ 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma dot_const3 (w : Fin 3 → ℝ) (t : ℝ) : w ⬝ᵥ (fun _ => t) = (w 0 + w 1 + w 2) * t := by
  simp [dot3]; ring

lemma rv_dot (φ : Fin 3 → ℝ) : rv ⬝ᵥ φ = qv ⬝ᵥ φ + cF φ := by
  unfold cF; rw [sub_dotProduct]; ring

lemma sv_dot (φ : Fin 3 → ℝ) : sv ⬝ᵥ φ = qv ⬝ᵥ φ + aF φ := by
  unfold aF; rw [sub_dotProduct]; ring

lemma aF_cont : Continuous aF := by unfold aF; exact cont_dot' _

lemma cF_cont : Continuous cF := by unfold cF; exact cont_dot' _

lemma dot_lip (w : Fin 3 → ℝ) (hw : |w 0| + |w 1| + |w 2| ≤ 1) (φ ψ : Fin 3 → ℝ) :
    |w ⬝ᵥ φ - w ⬝ᵥ ψ| ≤ dist φ ψ := by
  rw [dot3, dot3]
  have hD0 : 0 ≤ dist φ ψ := dist_nonneg
  have h0 : |φ 0 - ψ 0| ≤ dist φ ψ := by
    have := dist_le_pi_dist φ ψ 0; rwa [Real.dist_eq] at this
  have h1 : |φ 1 - ψ 1| ≤ dist φ ψ := by
    have := dist_le_pi_dist φ ψ 1; rwa [Real.dist_eq] at this
  have h2 : |φ 2 - ψ 2| ≤ dist φ ψ := by
    have := dist_le_pi_dist φ ψ 2; rwa [Real.dist_eq] at this
  have key : w 0 * φ 0 + w 1 * φ 1 + w 2 * φ 2 - (w 0 * ψ 0 + w 1 * ψ 1 + w 2 * ψ 2)
      = w 0 * (φ 0 - ψ 0) + w 1 * (φ 1 - ψ 1) + w 2 * (φ 2 - ψ 2) := by ring
  rw [key]
  calc |w 0 * (φ 0 - ψ 0) + w 1 * (φ 1 - ψ 1) + w 2 * (φ 2 - ψ 2)|
      ≤ |w 0 * (φ 0 - ψ 0) + w 1 * (φ 1 - ψ 1)| + |w 2 * (φ 2 - ψ 2)| := abs_add_le _ _
    _ ≤ |w 0 * (φ 0 - ψ 0)| + |w 1 * (φ 1 - ψ 1)| + |w 2 * (φ 2 - ψ 2)| :=
        add_le_add_left (abs_add_le _ _) _
    _ = |w 0| * |φ 0 - ψ 0| + |w 1| * |φ 1 - ψ 1| + |w 2| * |φ 2 - ψ 2| := by
        simp only [abs_mul]
    _ ≤ |w 0| * dist φ ψ + |w 1| * dist φ ψ + |w 2| * dist φ ψ := by gcongr
    _ = (|w 0| + |w 1| + |w 2|) * dist φ ψ := by ring
    _ ≤ 1 * dist φ ψ := mul_le_mul_of_nonneg_right hw hD0
    _ = dist φ ψ := one_mul _

lemma minV_lip (φ ψ : Fin 3 → ℝ) : |minV φ - minV ψ| ≤ dist φ ψ := by
  unfold minV
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (dot_lip qv ?_ φ ψ) ?_)
  · norm_num [qv, abs_of_nonneg]
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (dot_lip rv ?_ φ ψ) (dot_lip sv ?_ φ ψ))
    · norm_num [rv, abs_of_nonneg]
    · norm_num [sv, abs_of_nonneg]

lemma Beta_lip (φ ψ : Fin 3 → ℝ) : |Beta φ - Beta ψ| ≤ 4 * dist φ ψ := by
  unfold Beta
  have hA : |max (aF φ) 0 - max (aF ψ) 0| ≤ dist φ ψ :=
    (abs_max_sub_max_le_abs _ _ _).trans (dot_lip (sv - qv) (by norm_num [sv, qv, abs_of_nonneg, abs_of_nonpos]) φ ψ)
  have hC : |max (cF φ) 0 - max (cF ψ) 0| ≤ dist φ ψ :=
    (abs_max_sub_max_le_abs _ _ _).trans (dot_lip (rv - qv) (by norm_num [rv, qv, abs_of_nonneg, abs_of_nonpos]) φ ψ)
  have := Psi_lip (max (aF φ) 0) (max (cF φ) 0) (max (aF ψ) 0) (max (cF ψ) 0)
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  have hD0 : 0 ≤ dist φ ψ := dist_nonneg
  linarith

lemma Fn_lip (φ ψ : Fin 3 → ℝ) : |Fn φ - Fn ψ| ≤ 2 * dist φ ψ := by
  unfold Fn
  have e : minV φ + epsC * Beta φ - (minV ψ + epsC * Beta ψ)
      = (minV φ - minV ψ) + epsC * (Beta φ - Beta ψ) := by ring
  rw [e]
  have h2 : |epsC * (Beta φ - Beta ψ)| ≤ dist φ ψ := by
    rw [abs_mul, show |epsC| = 1 / 4 by unfold epsC; norm_num]
    linarith [Beta_lip φ ψ]
  have := abs_add_le (minV φ - minV ψ) (epsC * (Beta φ - Beta ψ))
  linarith [minV_lip φ ψ]

lemma Fn_lipschitz : LipschitzWith 2 Fn := by
  refine LipschitzWith.of_dist_le_mul fun φ ψ => ?_
  rw [Real.dist_eq]
  have := Fn_lip φ ψ
  norm_num
  linarith

lemma aF_smul (t : ℝ) (φ : Fin 3 → ℝ) : aF (t • φ) = t * aF φ := by
  unfold aF; rw [dotProduct_smul, smul_eq_mul]

lemma cF_smul (t : ℝ) (φ : Fin 3 → ℝ) : cF (t • φ) = t * cF φ := by
  unfold cF; rw [dotProduct_smul, smul_eq_mul]

lemma Psi_hom {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) : Psi (t * X) (t * Y) = t * Psi X Y := by
  unfold Psi
  have e : ∀ j : ℕ, max ((t * X + t * Y) * Bs j) (Ms j * (t * Y))
      = t * max ((X + Y) * Bs j) (Ms j * Y) := by
    intro j
    rw [mul_max_of_nonneg _ _ ht]
    congr 1 <;> ring
  simp only [e]
  rw [← Real.mul_iInf_of_nonneg ht, mul_min_of_nonneg _ _ ht]

lemma Beta_hom {t : ℝ} (ht : 0 ≤ t) (φ : Fin 3 → ℝ) : Beta (t • φ) = t * Beta φ := by
  have hmax : ∀ a : ℝ, max (t * a) 0 = t * max a 0 := fun a => by
    rw [mul_max_of_nonneg _ _ ht, mul_zero]
  unfold Beta
  rw [aF_smul, cF_smul, hmax, hmax, Psi_hom ht]

lemma minV_smul {t : ℝ} (ht : 0 ≤ t) (φ : Fin 3 → ℝ) : minV (t • φ) = t * minV φ := by
  unfold minV
  rw [dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_min_of_nonneg _ _ ht, mul_min_of_nonneg _ _ ht]

lemma Fn_smul {t : ℝ} (ht : 0 ≤ t) (φ : Fin 3 → ℝ) : Fn (t • φ) = t * Fn φ := by
  unfold Fn
  rw [minV_smul ht, Beta_hom ht]
  ring

lemma aF_const (φ : Fin 3 → ℝ) (t : ℝ) : aF (φ + fun _ => t) = aF φ := by
  unfold aF
  rw [dotProduct_add, dot_const3]
  have : (sv - qv) 0 + (sv - qv) 1 + (sv - qv) 2 = 0 := by norm_num [sv, qv]
  rw [this, zero_mul, add_zero]

lemma cF_const (φ : Fin 3 → ℝ) (t : ℝ) : cF (φ + fun _ => t) = cF φ := by
  unfold cF
  rw [dotProduct_add, dot_const3]
  have : (rv - qv) 0 + (rv - qv) 1 + (rv - qv) 2 = 0 := by norm_num [rv, qv]
  rw [this, zero_mul, add_zero]

lemma minV_const (φ : Fin 3 → ℝ) (t : ℝ) : minV (φ + fun _ => t) = minV φ + t := by
  have hq : qv ⬝ᵥ (φ + fun _ => t) = qv ⬝ᵥ φ + t := by
    rw [dotProduct_add, dot_const3]; norm_num [qv]
  have hr : rv ⬝ᵥ (φ + fun _ => t) = rv ⬝ᵥ φ + t := by
    rw [dotProduct_add, dot_const3]; norm_num [rv]
  have hs : sv ⬝ᵥ (φ + fun _ => t) = sv ⬝ᵥ φ + t := by
    rw [dotProduct_add, dot_const3]; norm_num [sv]
  unfold minV
  rw [hq, hr, hs, min_add_add_right, min_add_add_right]

lemma Fn_const (φ : Fin 3 → ℝ) (t : ℝ) : Fn (φ + fun _ => t) = Fn φ + t := by
  unfold Fn Beta
  rw [minV_const, aF_const, cF_const]
  ring

lemma minV_mono {φ ψ : Fin 3 → ℝ} (h : φ ≤ ψ) : minV φ ≤ minV ψ := by
  have dm : ∀ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) → w ⬝ᵥ φ ≤ w ⬝ᵥ ψ := fun w hw => by
    unfold dotProduct
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  have pq : ∀ i, 0 ≤ qv i := fun i => by fin_cases i <;> norm_num [qv]
  have pr : ∀ i, 0 ≤ rv i := fun i => by fin_cases i <;> norm_num [rv]
  have ps : ∀ i, 0 ≤ sv i := fun i => by fin_cases i <;> norm_num [sv]
  unfold minV
  exact min_le_min (dm qv pq) (min_le_min (dm rv pr) (dm sv ps))

lemma minV_eq_min3 (φ : Fin 3 → ℝ) : minV φ = min (qv ⬝ᵥ φ) (min (rv ⬝ᵥ φ) (sv ⬝ᵥ φ)) := rfl


/-! ## Local structure of `Fn` and `minV` -/

lemma ev_lt {f g : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) {x : Fin 3 → ℝ}
    (h : f x < g x) : ∀ᶠ y in 𝓝 x, f y < g y :=
  (hf.tendsto x).eventually_lt (hg.tendsto x) h

lemma three_min {p q r : ℝ} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) :
    (p < q ∧ p < r) ∨ (q < p ∧ q < r) ∨ (r < p ∧ r < q) := by
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
    rcases lt_or_gt_of_ne h3 with c | c <;>
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

lemma minV_loc_q {x : Fin 3 → ℝ} (h1 : qv ⬝ᵥ x < rv ⬝ᵥ x) (h2 : qv ⬝ᵥ x < sv ⬝ᵥ x) :
    ∀ᶠ y in 𝓝 x, minV y = qv ⬝ᵥ y := by
  filter_upwards [ev_lt (cont_dot' qv) (cont_dot' rv) h1,
    ev_lt (cont_dot' qv) (cont_dot' sv) h2] with y hy1 hy2
  unfold minV
  exact min_eq_left (le_min hy1.le hy2.le)

lemma minV_loc_r {x : Fin 3 → ℝ} (h1 : rv ⬝ᵥ x < qv ⬝ᵥ x) (h2 : rv ⬝ᵥ x < sv ⬝ᵥ x) :
    ∀ᶠ y in 𝓝 x, minV y = rv ⬝ᵥ y := by
  filter_upwards [ev_lt (cont_dot' rv) (cont_dot' qv) h1,
    ev_lt (cont_dot' rv) (cont_dot' sv) h2] with y hy1 hy2
  unfold minV
  rw [min_eq_left hy2.le, min_eq_right hy1.le]

lemma minV_loc_s {x : Fin 3 → ℝ} (h1 : sv ⬝ᵥ x < qv ⬝ᵥ x) (h2 : sv ⬝ᵥ x < rv ⬝ᵥ x) :
    ∀ᶠ y in 𝓝 x, minV y = sv ⬝ᵥ y := by
  filter_upwards [ev_lt (cont_dot' sv) (cont_dot' qv) h1,
    ev_lt (cont_dot' sv) (cont_dot' rv) h2] with y hy1 hy2
  unfold minV
  rw [min_eq_right hy2.le, min_eq_right hy1.le]

lemma Beta_zero_of_aF {x : Fin 3 → ℝ} (h : aF x < 0) : ∀ᶠ y in 𝓝 x, Beta y = 0 := by
  filter_upwards [ev_lt aF_cont continuous_const h] with y hy
  unfold Beta
  rw [max_eq_right hy.le]
  exact Psi_left0 (le_max_right _ _)

lemma Beta_zero_of_cF {x : Fin 3 → ℝ} (h : cF x < 0) : ∀ᶠ y in 𝓝 x, Beta y = 0 := by
  filter_upwards [ev_lt cF_cont continuous_const h] with y hy
  unfold Beta
  rw [max_eq_right hy.le]
  exact Psi_right0 (le_max_right _ _)

lemma minV_pos_eq {y : Fin 3 → ℝ} (ha : 0 < aF y) (hc : 0 < cF y) :
    minV y = qv ⬝ᵥ y := by
  unfold minV
  rw [rv_dot, sv_dot]
  exact min_eq_left (le_min (by linarith) (by linarith))

lemma beta_flat_val {x : Fin 3 → ℝ} (ha : 0 < aF x) (hc : 0 < cF x) (J : ℕ)
    (h1 : xs (J + 1) * (aF x + cF x) < cF x) (h2 : cF x < ys J * (aF x + cF x)) :
    Beta x = (aF x + cF x) * Bs J := by
  have hs : 0 < aF x + cF x := by linarith
  have hYX : cF x < aF x := by
    have : ys J ≤ 1 / 2 := (ys_lt_xs J).le.trans (xs_le_half J)
    nlinarith
  unfold Beta
  rw [max_eq_left ha.le, max_eq_left hc.le]
  rw [Psi_piece ha.le hc.le hYX J h1
    (le_of_lt (lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right (ys_lt_xs J).le hs.le)))]
  exact flat_max J hs.le hc.le h2.le

lemma flat_local {x : Fin 3 → ℝ} (ha : 0 < aF x) (hc : 0 < cF x) (J : ℕ)
    (h1 : xs (J + 1) * (aF x + cF x) < cF x) (h2 : cF x < ys J * (aF x + cF x)) :
    ∀ᶠ y in 𝓝 x, Fn y = Gc (epsC * Bs J) (epsC * Bs J) ⬝ᵥ y := by
  have c1 : ∀ᶠ y in 𝓝 x, 0 < aF y := ev_lt continuous_const aF_cont ha
  have c2 : ∀ᶠ y in 𝓝 x, 0 < cF y := ev_lt continuous_const cF_cont hc
  have c3 : ∀ᶠ y in 𝓝 x, xs (J + 1) * (aF y + cF y) < cF y :=
    ev_lt (continuous_const.mul (aF_cont.add cF_cont)) cF_cont h1
  have c4 : ∀ᶠ y in 𝓝 x, cF y < ys J * (aF y + cF y) :=
    ev_lt cF_cont (continuous_const.mul (aF_cont.add cF_cont)) h2
  filter_upwards [c1, c2, c3, c4] with y hy1 hy2 hy3 hy4
  unfold Fn
  rw [minV_pos_eq hy1 hy2, beta_flat_val hy1 hy2 J hy3 hy4]
  unfold Gc
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  unfold aF cF
  ring

lemma lin_local {x : Fin 3 → ℝ} (ha : 0 < aF x) (hc : 0 < cF x) (J : ℕ)
    (h1 : xs (J + 1) * (aF x + cF x) < cF x) (h2 : ys J * (aF x + cF x) < cF x)
    (h3 : cF x < xs J * (aF x + cF x)) :
    ∀ᶠ y in 𝓝 x, Fn y = Gc (epsC * Ms J) 0 ⬝ᵥ y := by
  have c1 : ∀ᶠ y in 𝓝 x, 0 < aF y := ev_lt continuous_const aF_cont ha
  have c2 : ∀ᶠ y in 𝓝 x, 0 < cF y := ev_lt continuous_const cF_cont hc
  have c3 : ∀ᶠ y in 𝓝 x, xs (J + 1) * (aF y + cF y) < cF y :=
    ev_lt (continuous_const.mul (aF_cont.add cF_cont)) cF_cont h1
  have c4 : ∀ᶠ y in 𝓝 x, ys J * (aF y + cF y) < cF y :=
    ev_lt (continuous_const.mul (aF_cont.add cF_cont)) cF_cont h2
  have c5 : ∀ᶠ y in 𝓝 x, cF y < xs J * (aF y + cF y) :=
    ev_lt cF_cont (continuous_const.mul (aF_cont.add cF_cont)) h3
  filter_upwards [c1, c2, c3, c4, c5] with y hy1 hy2 hy3 hy4 hy5
  have hs : 0 < aF y + cF y := by linarith
  have hYX : cF y < aF y := by
    have : xs J ≤ 1 / 2 := xs_le_half J
    nlinarith
  unfold Fn
  have hB : Beta y = Ms J * cF y := by
    unfold Beta
    rw [max_eq_left hy1.le, max_eq_left hy2.le]
    rw [Psi_piece hy1.le hy2.le hYX J hy3 (le_of_lt hy5)]
    exact lin_max J hs.le hy2.le hy4.le
  rw [minV_pos_eq hy1 hy2, hB]
  unfold Gc
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_smul, zero_dotProduct, add_zero]
  unfold cF
  ring

lemma top_local {x : Fin 3 → ℝ} (ha : 0 < aF x) (h : aF x < cF x) :
    ∀ᶠ y in 𝓝 x, Fn y = Gc 0 epsC ⬝ᵥ y := by
  filter_upwards [ev_lt continuous_const aF_cont ha, ev_lt aF_cont cF_cont h] with y hy1 hy2
  have hc : 0 < cF y := by linarith
  unfold Fn
  have hB : Beta y = aF y := by
    unfold Beta
    rw [max_eq_left hy1.le, max_eq_left hc.le]
    exact Psi_top hy1.le hc.le hy2.le
  rw [minV_pos_eq hy1 hc, hB]
  unfold Gc
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_smul, zero_dotProduct, zero_add]
  unfold aF
  ring

lemma Gc_one_zero : Gc 1 0 = rv := by unfold Gc; simp

lemma Gc_zero_one : Gc 0 1 = sv := by unfold Gc; simp

lemma Gc_zero_zero : Gc 0 0 = qv := by unfold Gc; simp

lemma Gc_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) : Gc u v ∈ triC := by
  have hs := (convex_convexHull ℝ ({qv, rv, sv} : Set (Fin 3 → ℝ))).sum_mem
    (t := (Finset.univ : Finset (Fin 3)))
    (w := fun i => ![1 - u - v, u, v] i) (z := fun i => ![qv, rv, sv] i)
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
  have key : Gc u v = ∑ i : Fin 3, (![1 - u - v, u, v] i) • (![qv, rv, sv] i) := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    unfold Gc
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [key]
  exact hs

/-- minimum over the three vertices is locally one linear piece when the minimiser is unique -/
lemma minV_vertex_local {x : Fin 3 → ℝ} (hqr : qv ⬝ᵥ x ≠ rv ⬝ᵥ x)
    (hqs : qv ⬝ᵥ x ≠ sv ⬝ᵥ x) (hrs : rv ⬝ᵥ x ≠ sv ⬝ᵥ x) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ ∀ᶠ y in 𝓝 x, minV y = Gc u v ⬝ᵥ y := by
  rcases three_min hqr hqs hrs with hq | hr | hs
  · refine ⟨0, 0, le_rfl, le_rfl, by norm_num, ?_⟩
    filter_upwards [minV_loc_q hq.1 hq.2] with y hy
    rw [hy, Gc_zero_zero]
  · refine ⟨1, 0, zero_le_one, le_rfl, by norm_num, ?_⟩
    filter_upwards [minV_loc_r hr.1 hr.2] with y hy
    rw [hy, Gc_one_zero]
  · refine ⟨0, 1, le_rfl, zero_le_one, by norm_num, ?_⟩
    filter_upwards [minV_loc_s hs.1 hs.2] with y hy
    rw [hy, Gc_zero_one]

lemma Fn_vertex_local {x : Fin 3 → ℝ} (hneg : aF x < 0 ∨ cF x < 0)
    (hqr : qv ⬝ᵥ x ≠ rv ⬝ᵥ x) (hqs : qv ⬝ᵥ x ≠ sv ⬝ᵥ x) (hrs : rv ⬝ᵥ x ≠ sv ⬝ᵥ x) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ ∀ᶠ y in 𝓝 x, Fn y = Gc u v ⬝ᵥ y := by
  have hB0 : ∀ᶠ y in 𝓝 x, Beta y = 0 :=
    hneg.elim Beta_zero_of_aF Beta_zero_of_cF
  obtain ⟨u, v, hu, hv, huv, hm⟩ := minV_vertex_local hqr hqs hrs
  exact ⟨u, v, hu, hv, huv, by
    filter_upwards [hm, hB0] with y hy1 hy2
    unfold Fn
    rw [hy1, hy2, mul_zero, add_zero]⟩

/-! ## Choosing the staircase piece -/

lemma exists_piece_tau {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1 / 2) (hne : ∀ J : ℕ, τ ≠ xs J) :
    ∃ J : ℕ, xs (J + 1) < τ ∧ τ < xs J := by
  have hex : ∃ k : ℕ, xs k < τ := by
    obtain ⟨n, hn⟩ := (xs_tendsto.eventually (Iio_mem_nhds h0)).exists
    exact ⟨n, hn⟩
  have hm := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0'
    rw [h0', xs_zero] at hm
    linarith
  obtain ⟨J, hJ⟩ : ∃ J, Nat.find hex = J + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨J, ?_, ?_⟩
  · rw [hJ] at hm; exact hm
  · have hlt : J < Nat.find hex := by omega
    have := Nat.find_min hex hlt
    exact lt_of_le_of_ne (not_lt.mp this) (hne J)

lemma exists_piece {Y s : ℝ} (hY : 0 < Y) (hs : 0 < s) (hYs : Y < s / 2)
    (hne : ∀ J : ℕ, Y ≠ xs J * s) : ∃ J : ℕ, xs (J + 1) * s < Y ∧ Y < xs J * s := by
  obtain ⟨J, h1, h2⟩ := exists_piece_tau (τ := Y / s) (div_pos hY hs)
    (by rw [div_lt_iff₀ hs]; linarith) (fun J h => hne J ((div_eq_iff hs.ne').mp h))
  exact ⟨J, (lt_div_iff₀ hs).mp h1, (div_lt_iff₀ hs).mp h2⟩

/-- the a.e. classification of `Fn` -/
lemma classify {x : Fin 3 → ℝ} (ha : aF x ≠ 0) (hc : cF x ≠ 0) (hqr : qv ⬝ᵥ x ≠ rv ⬝ᵥ x)
    (hqs : qv ⬝ᵥ x ≠ sv ⬝ᵥ x) (hrs : rv ⬝ᵥ x ≠ sv ⬝ᵥ x)
    (hB : ∀ J : ℕ, cF x ≠ xs J * (aF x + cF x) ∧ cF x ≠ ys J * (aF x + cF x))
    (hh : cF x ≠ 1 / 2 * (aF x + cF x)) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ ∀ᶠ y in 𝓝 x, Fn y = Gc u v ⬝ᵥ y := by
  by_cases hneg : aF x < 0 ∨ cF x < 0
  · exact Fn_vertex_local hneg hqr hqs hrs
  · simp only [not_or, not_lt] at hneg
    obtain ⟨ha0, hc0⟩ := hneg
    have ha' : 0 < aF x := lt_of_le_of_ne ha0 (Ne.symm ha)
    have hc' : 0 < cF x := lt_of_le_of_ne hc0 (Ne.symm hc)
    by_cases hτ : cF x < aF x
    · have hs : 0 < aF x + cF x := by linarith
      obtain ⟨J, h1, h2⟩ := exists_piece hc' hs (by linarith) (fun J => (hB J).1)
      rcases lt_or_gt_of_ne (hB J).2 with hlt | hgt
      · refine ⟨epsC * Bs J, epsC * Bs J, ?_, ?_, ?_, flat_local ha' hc' J h1 hlt⟩
        · unfold epsC; exact mul_nonneg (by norm_num) (Bs_nonneg J)
        · unfold epsC; exact mul_nonneg (by norm_num) (Bs_nonneg J)
        · unfold epsC; linarith [Bs_le_half J]
      · refine ⟨epsC * Ms J, 0, ?_, le_rfl, ?_, lin_local ha' hc' J h1 hgt h2⟩
        · unfold epsC; exact mul_nonneg (by norm_num) (by linarith [Ms_ge_one J])
        · unfold epsC; linarith [Ms_le_three_half J]
    · have hτ' : aF x < cF x := by
        rcases lt_or_eq_of_le (not_lt.mp hτ) with h | h
        · exact h
        · exact absurd (by rw [← h]; ring) hh
      refine ⟨0, epsC, le_rfl, ?_, ?_, top_local ha' hτ'⟩
      · unfold epsC; norm_num
      · unfold epsC; norm_num

lemma xs_le_one (j : ℕ) : xs j ≤ 1 := by linarith [xs_le_half j]

lemma ys_le_one (j : ℕ) : ys j ≤ 1 := by linarith [ys_lt_xs j, xs_le_half j]

lemma finset3_fin3 : ∀ A : Finset (Fin 3), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨
    A = {0, 2} ∨ A = {1, 2} ∨ A = univ := by
  decide

lemma aF_lin (a b : ℝ) (x y : Fin 3 → ℝ) : aF (a • x + b • y) = a * aF x + b * aF y := by
  unfold aF; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

lemma cF_lin (a b : ℝ) (x y : Fin 3 → ℝ) : cF (a • x + b • y) = a * cF x + b * cF y := by
  unfold cF; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- points on the flat pieces: `a = 1 - τ`, `c = τ` -/
noncomputable def tauJ (J : ℕ) : ℝ := (xs (J + 1) + ys J) / 2

noncomputable def ptFlat (J : ℕ) : Fin 3 → ℝ :=
  (1 - tauJ J) • (![30, -36, 0] : Fin 3 → ℝ) + tauJ J • (![30, -24, 0] : Fin 3 → ℝ)

lemma aF_xi : aF (![30, -36, 0] : Fin 3 → ℝ) = 1 := by
  unfold aF; rw [dot3]; norm_num [sv, qv]

lemma aF_eta : aF (![30, -24, 0] : Fin 3 → ℝ) = 0 := by
  unfold aF; rw [dot3]; norm_num [sv, qv]

lemma cF_xi : cF (![30, -36, 0] : Fin 3 → ℝ) = 0 := by
  unfold cF; rw [dot3]; norm_num [rv, qv]

lemma cF_eta : cF (![30, -24, 0] : Fin 3 → ℝ) = 1 := by
  unfold cF; rw [dot3]; norm_num [rv, qv]

lemma aF_ptFlat (J : ℕ) : aF (ptFlat J) = 1 - tauJ J := by
  unfold ptFlat; rw [aF_lin, aF_xi, aF_eta]; ring

lemma cF_ptFlat (J : ℕ) : cF (ptFlat J) = tauJ J := by
  unfold ptFlat; rw [cF_lin, cF_xi, cF_eta]; ring

lemma tauJ_le (J : ℕ) : tauJ J ≤ 1 / 2 := by
  unfold tauJ
  linarith [xs_le_half (J + 1), ys_lt_xs J, xs_le_half J]

lemma ptFlat_props (J : ℕ) : 0 < aF (ptFlat J) ∧ 0 < cF (ptFlat J) ∧
    xs (J + 1) * (aF (ptFlat J) + cF (ptFlat J)) < cF (ptFlat J) ∧
    cF (ptFlat J) < ys J * (aF (ptFlat J) + cF (ptFlat J)) := by
  have hτ := tauJ_le J
  have hτ0 : 0 < tauJ J := by
    unfold tauJ; linarith [xs_pos (J + 1), ys_pos J]
  have hsum : aF (ptFlat J) + cF (ptFlat J) = 1 := by rw [aF_ptFlat, cF_ptFlat]; ring
  rw [hsum, aF_ptFlat, cF_ptFlat]
  have hlo : xs (J + 1) < tauJ J := by unfold tauJ; linarith [xs_succ_lt_ys J]
  have hhi : tauJ J < ys J := by unfold tauJ; linarith [xs_succ_lt_ys J]
  refine ⟨by linarith, hτ0, by rw [mul_one]; exact hlo, by rw [mul_one]; exact hhi⟩

lemma gset_of_local {I : (Fin 3 → ℝ) → ℝ} {p x : Fin 3 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, I y = p ⬝ᵥ y) : p ∈ Gset I := by
  obtain ⟨hd, hg⟩ := grad_of_eventually_dot (I := I) p x 0 (h.mono fun y hy => by rw [hy, add_zero])
  exact ⟨x, hd, hg.symm⟩

lemma nz_of (w : Fin 3 → ℝ) (hw : w 0 ≠ 0) : w ≠ 0 := fun h => hw (by rw [h]; rfl)

lemma wB_dot (b : ℝ) (x : Fin 3 → ℝ) :
    (((1 - b) • (rv - qv)) - (b • (sv - qv))) ⬝ᵥ x = (1 - b) * cF x - b * aF x := by
  unfold cF aF
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

lemma wB_ne {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    ((1 - b) • (rv - qv)) - (b • (sv - qv)) ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [rv, qv, sv] at this
  linarith

lemma ae_good : ∀ᵐ x : Fin 3 → ℝ, aF x ≠ 0 ∧ cF x ≠ 0 ∧ qv ⬝ᵥ x ≠ rv ⬝ᵥ x ∧
    qv ⬝ᵥ x ≠ sv ⬝ᵥ x ∧ rv ⬝ᵥ x ≠ sv ⬝ᵥ x ∧
    (∀ J : ℕ, cF x ≠ xs J * (aF x + cF x) ∧ cF x ≠ ys J * (aF x + cF x)) ∧
    cF x ≠ 1 / 2 * (aF x + cF x) := by
  have ha : ∀ᵐ x : Fin 3 → ℝ, aF x ≠ 0 :=
    AmbDim.ae_dot_ne (sv - qv) (nz_of _ (by norm_num [sv, qv]))
  have hc : ∀ᵐ x : Fin 3 → ℝ, cF x ≠ 0 :=
    AmbDim.ae_dot_ne (rv - qv) (nz_of _ (by norm_num [rv, qv]))
  have hqr : ∀ᵐ x : Fin 3 → ℝ, qv ⬝ᵥ x ≠ rv ⬝ᵥ x :=
    (AmbDim.ae_dot_ne (qv - rv) (nz_of _ (by norm_num [rv, qv]))).mono
      fun x hx h => hx (by rw [sub_dotProduct, h, sub_self])
  have hqs : ∀ᵐ x : Fin 3 → ℝ, qv ⬝ᵥ x ≠ sv ⬝ᵥ x :=
    (AmbDim.ae_dot_ne (qv - sv) (nz_of _ (by norm_num [sv, qv]))).mono
      fun x hx h => hx (by rw [sub_dotProduct, h, sub_self])
  have hrs : ∀ᵐ x : Fin 3 → ℝ, rv ⬝ᵥ x ≠ sv ⬝ᵥ x :=
    (AmbDim.ae_dot_ne (rv - sv) (nz_of _ (by norm_num [rv, sv]))).mono
      fun x hx h => hx (by rw [sub_dotProduct, h, sub_self])
  have key : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ᵐ x : Fin 3 → ℝ, cF x ≠ b * (aF x + cF x) :=
    fun b h0 h1 => (AmbDim.ae_dot_ne _ (wB_ne h0 h1)).mono
      fun x hx h => hx (by rw [wB_dot]; linear_combination h)
  have hB : ∀ᵐ x : Fin 3 → ℝ, ∀ J : ℕ,
      cF x ≠ xs J * (aF x + cF x) ∧ cF x ≠ ys J * (aF x + cF x) :=
    ae_all_iff.mpr fun J => (key _ (xs_pos J).le (xs_le_one J)).and
      (key _ (ys_pos J).le (ys_le_one J))
  have hh := key (1 / 2) (by norm_num) (by norm_num)
  filter_upwards [ha, hc, hqr, hqs, hrs, hB, hh] with x h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

lemma grad_ae : ∀ᵐ x : Fin 3 → ℝ, DifferentiableAt ℝ Fn x → grad Fn x ∈ triC := by
  filter_upwards [ae_good] with x hx
  obtain ⟨ha, hc, h1, h2, h3, h4, h5⟩ := hx
  intro _
  obtain ⟨u, v, hu, hv, huv, hev⟩ := classify ha hc h1 h2 h3 h4 h5
  have hg := (grad_of_eventually_dot (I := Fn) (Gc u v) x 0
    (hev.mono fun y hy => by rw [hy, add_zero])).2
  rw [hg]
  exact Gc_mem hu hv huv

lemma grad_minV_ae : ∀ᵐ x : Fin 3 → ℝ, DifferentiableAt ℝ minV x → grad minV x ∈ triC := by
  filter_upwards [ae_good] with x hx
  obtain ⟨-, -, h1, h2, h3, -, -⟩ := hx
  intro _
  obtain ⟨u, v, hu, hv, huv, hev⟩ := minV_vertex_local h1 h2 h3
  have hg := (grad_of_eventually_dot (I := minV) (Gc u v) x 0
    (hev.mono fun y hy => by rw [hy, add_zero])).2
  rw [hg]
  exact Gc_mem hu hv huv

lemma triC_nonneg {p : Fin 3 → ℝ} (hp : p ∈ triC) (i : Fin 3) : 0 ≤ p i := by
  have hK : triC ⊆ {p : Fin 3 → ℝ | ∀ i, 0 ≤ p i} := by
    refine convexHull_min ?_ ?_
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      simp only [Set.mem_setOf_eq]
      rcases hp with rfl | rfl | rfl <;> intro i <;> fin_cases i <;> norm_num [qv, rv, sv]
    · intro x hx y hy a b ha hb _
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  exact hK hp i

lemma Fn_mono : Monotone Fn := by
  intro φ ψ hle
  have hd : ∀ᵐ x : Fin 3 → ℝ, DifferentiableAt ℝ Fn x → fderiv ℝ Fn x (φ - ψ) ≤ 0 := by
    filter_upwards [grad_ae] with x hx
    intro hdx
    rw [fderiv_eq_dot]
    have hg := hx hdx
    unfold dotProduct
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (triC_nonneg hg i) (sub_nonpos.mpr (hle i))
  have := line_bound Fn_lipschitz (φ - ψ) 0 hd ψ
  have e : ψ + (φ - ψ) = φ := by abel
  rw [e] at this
  linarith

lemma IB_Fn : IB Fn := ⟨Fn_mono, fun φ t => Fn_const φ t, fun t ht φ => Fn_smul ht φ⟩

lemma minV_mono' : Monotone minV := fun _ _ h => minV_mono h

lemma IB_minV : IB minV := ⟨minV_mono', fun φ t => minV_const φ t, fun t ht φ => minV_smul ht φ⟩

lemma triC_compact : IsCompact triC :=
  (Set.toFinite ({qv, rv, sv} : Set (Fin 3 → ℝ))).isCompact_convexHull ℝ

lemma triC_ne : triC.Nonempty := ⟨qv, subset_convexHull ℝ _ (by simp)⟩

lemma vq_mem : qv ∈ triC := subset_convexHull ℝ _ (by simp)
lemma vr_mem : rv ∈ triC := subset_convexHull ℝ _ (by simp)
lemma vs_mem : sv ∈ triC := subset_convexHull ℝ _ (by simp)

lemma Cset_Fn_sub : Cset Fn ⊆ triC :=
  IB.C_subset IB_Fn (convex_convexHull ℝ _) triC_compact triC_ne grad_ae

lemma Cset_minV_sub : Cset minV ⊆ triC :=
  IB.C_subset IB_minV (convex_convexHull ℝ _) triC_compact triC_ne grad_minV_ae

/-- the points used for the vertices -/
def ptR : Fin 3 → ℝ := ![0, 0, 1]
def ptS : Fin 3 → ℝ := ![0, 1, 0]
def ptQ : Fin 3 → ℝ := ![60, -60, 0]

lemma rv_lt_qv_ptR : rv ⬝ᵥ ptR < qv ⬝ᵥ ptR := by
  rw [dot3, dot3]; norm_num [ptR, rv, qv]
lemma rv_lt_sv_ptR : rv ⬝ᵥ ptR < sv ⬝ᵥ ptR := by
  rw [dot3, dot3]; norm_num [ptR, rv, sv]
lemma cF_ptR : cF ptR < 0 := by
  unfold cF; rw [dot3]; norm_num [ptR, rv, qv]
lemma sv_lt_qv_ptS : sv ⬝ᵥ ptS < qv ⬝ᵥ ptS := by
  rw [dot3, dot3]; norm_num [ptS, sv, qv]
lemma sv_lt_rv_ptS : sv ⬝ᵥ ptS < rv ⬝ᵥ ptS := by
  rw [dot3, dot3]; norm_num [ptS, sv, rv]
lemma aF_ptS : aF ptS < 0 := by
  unfold aF; rw [dot3]; norm_num [ptS, sv, qv]
lemma qv_lt_rv_ptQ : qv ⬝ᵥ ptQ < rv ⬝ᵥ ptQ := by
  rw [dot3, dot3]; norm_num [ptQ, qv, rv]
lemma qv_lt_sv_ptQ : qv ⬝ᵥ ptQ < sv ⬝ᵥ ptQ := by
  rw [dot3, dot3]; norm_num [ptQ, qv, sv]

lemma Fn_rv_mem : rv ∈ Gset Fn := by
  have hev : ∀ᶠ y in 𝓝 ptR, Fn y = rv ⬝ᵥ y := by
    filter_upwards [minV_loc_r rv_lt_qv_ptR rv_lt_sv_ptR, Beta_zero_of_cF cF_ptR] with y hy1 hy2
    unfold Fn
    rw [hy1, hy2, mul_zero, add_zero]
  exact gset_of_local hev

lemma Fn_sv_mem : sv ∈ Gset Fn := by
  have hev : ∀ᶠ y in 𝓝 ptS, Fn y = sv ⬝ᵥ y := by
    filter_upwards [minV_loc_s sv_lt_qv_ptS sv_lt_rv_ptS, Beta_zero_of_aF aF_ptS] with y hy1 hy2
    unfold Fn
    rw [hy1, hy2, mul_zero, add_zero]
  exact gset_of_local hev

lemma Fn_flat_mem (J : ℕ) : Gc (epsC * Bs J) (epsC * Bs J) ∈ Gset Fn := by
  obtain ⟨h1, h2, h3, h4⟩ := ptFlat_props J
  exact gset_of_local (flat_local h1 h2 J h3 h4)

lemma Fn_q_mem : qv ∈ closure (Gset Fn) := by
  have hu : Tendsto (fun J : ℕ => epsC * Bs J) atTop (𝓝 0) := by
    simpa using Bs_tendsto.const_mul epsC
  have ht : Tendsto (fun J : ℕ => Gc (epsC * Bs J) (epsC * Bs J)) atTop (𝓝 qv) := by
    have h := ((tendsto_const_nhds (x := qv)).add (hu.smul_const (rv - qv))).add
      (hu.smul_const (sv - qv))
    simpa [Gc] using h
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun J => Fn_flat_mem J)

lemma Cset_Fn_eq : Cset Fn = triC := by
  apply Set.Subset.antisymm Cset_Fn_sub
  refine convexHull_min ?_ C_convex
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact closure_mono (subset_convexHull ℝ _) Fn_q_mem
  · exact G_sub_C Fn_rv_mem
  · exact G_sub_C Fn_sv_mem

lemma minV_q_mem : qv ∈ Gset minV := gset_of_local (minV_loc_q qv_lt_rv_ptQ qv_lt_sv_ptQ)
lemma minV_r_mem : rv ∈ Gset minV := gset_of_local (minV_loc_r rv_lt_qv_ptR rv_lt_sv_ptR)
lemma minV_s_mem : sv ∈ Gset minV := gset_of_local (minV_loc_s sv_lt_qv_ptS sv_lt_rv_ptS)

lemma Cset_minV_eq : Cset minV = triC := by
  apply Set.Subset.antisymm Cset_minV_sub
  refine convexHull_min ?_ C_convex
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact G_sub_C minV_q_mem
  · exact G_sub_C minV_r_mem
  · exact G_sub_C minV_s_mem

lemma Beta_eq_zero_of_le {φ : Fin 3 → ℝ} (h : aF φ ≤ 0 ∨ cF φ ≤ 0) : Beta φ = 0 := by
  unfold Beta
  rcases h with h | h
  · rw [max_eq_right h]; exact Psi_left0 (le_max_right _ _)
  · rw [max_eq_right h]; exact Psi_right0 (le_max_right _ _)

lemma one_coord (A : Finset (Fin 3)) (i : Fin 3) : Amb.one A i = if i ∈ A then 1 else 0 := rfl

lemma one_ok (A : Finset (Fin 3)) : aF (Amb.one A) ≤ 0 ∨ cF (Amb.one A) ≤ 0 := by
  have ha : aF (Amb.one A) = (-1 / 15) * (if (0 : Fin 3) ∈ A then 1 else 0)
      + (-1 / 12) * (if (1 : Fin 3) ∈ A then 1 else 0) + (3 / 20) * (if (2 : Fin 3) ∈ A then 1 else 0) := by
    unfold aF; rw [dot3, one_coord, one_coord, one_coord]; norm_num [sv, qv]
  have hc : cF (Amb.one A) = (1 / 10) * (if (0 : Fin 3) ∈ A then 1 else 0)
      + (1 / 12) * (if (1 : Fin 3) ∈ A then 1 else 0) + (-11 / 60) * (if (2 : Fin 3) ∈ A then 1 else 0) := by
    unfold cF; rw [dot3, one_coord, one_coord, one_coord]; norm_num [rv, qv]
  rw [ha, hc]
  rcases finset3_fin3 A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma Fn_one (A : Finset (Fin 3)) : Fn (Amb.one A) = minV (Amb.one A) := by
  unfold Fn
  rw [Beta_eq_zero_of_le (one_ok A), mul_zero, add_zero]

lemma convex_ge_dot (φ : Fin 3 → ℝ) (r : ℝ) : Convex ℝ {p : Fin 3 → ℝ | r ≤ p ⬝ᵥ φ} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have e : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

lemma minV_isLeast (φ : Fin 3 → ℝ) : IsLeast ((fun p => p ⬝ᵥ φ) '' triC) (minV φ) := by
  constructor
  · rcases min_choice (qv ⬝ᵥ φ) (min (rv ⬝ᵥ φ) (sv ⬝ᵥ φ)) with h | h
    · exact ⟨qv, vq_mem, h.symm⟩
    · rcases min_choice (rv ⬝ᵥ φ) (sv ⬝ᵥ φ) with h' | h'
      · exact ⟨rv, vr_mem, by unfold minV; rw [h, h']⟩
      · exact ⟨sv, vs_mem, by unfold minV; rw [h, h']⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hK : triC ⊆ {p : Fin 3 → ℝ | minV φ ≤ p ⬝ᵥ φ} := by
      refine convexHull_min ?_ (convex_ge_dot φ _)
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      simp only [Set.mem_setOf_eq]
      rcases hp with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    exact hK hp

lemma minTri_eq : minTri = minV := funext fun φ => (minV_isLeast φ).csInf_eq

lemma Fn_ne_minV : Fn (ptFlat 0) ≠ minV (ptFlat 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := ptFlat_props 0
  have hB := beta_flat_val h1 h2 0 h3 h4
  have hsum : aF (ptFlat 0) + cF (ptFlat 0) = 1 := by rw [aF_ptFlat, cF_ptFlat]; ring
  have hpos : 0 < Bs 0 := by
    unfold Bs
    have : Ms 0 = 1 := rfl
    rw [this, one_mul]
    exact ys_pos 0
  intro h
  unfold Fn at h
  rw [hB, hsum, one_mul] at h
  have : 0 < epsC * Bs 0 := mul_pos (by unfold epsC; norm_num) hpos
  linarith

/-- the vertices of `C` are affinely independent, so `C` has nonempty relative interior -/
theorem tri_nondeg (a b : ℝ) (h : a • (rv - qv) + b • (sv - qv) = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  norm_num [rv, qv, sv] at h0 h1
  constructor <;> linarith

/-- the document's `pinned`: some interior event has `q` as its unique minimiser on `C` -/
def PinnedV (q : Fin 3 → ℝ) : Prop :=
  ∃ A : Finset (Fin 3), A ≠ ∅ ∧ A ≠ univ ∧ ∀ p ∈ triC, p ≠ q → q ⬝ᵥ Amb.one A < p ⬝ᵥ Amb.one A

/-- `q` is free (not pinned) -/
theorem qv_not_pinned : ¬ PinnedV qv := by
  rintro ⟨A, -, -, hA⟩
  have hc := one_ok A
  rcases hc with h | h
  · -- aF(1_A) ≤ 0 : s·1_A ≤ q·1_A, and s ≠ q
    have hs : qv ⬝ᵥ Amb.one A < sv ⬝ᵥ Amb.one A := hA sv vs_mem (fun h' => by
      have := congrFun h' 0
      norm_num [sv, qv] at this)
    have : aF (Amb.one A) = sv ⬝ᵥ Amb.one A - qv ⬝ᵥ Amb.one A := by
      unfold aF; rw [sub_dotProduct]
    linarith
  · have hr : qv ⬝ᵥ Amb.one A < rv ⬝ᵥ Amb.one A := hA rv vr_mem (fun h' => by
      have := congrFun h' 0
      norm_num [rv, qv] at this)
    have : cF (Amb.one A) = rv ⬝ᵥ Amb.one A - qv ⬝ᵥ Amb.one A := by
      unfold cF; rw [sub_dotProduct]
    linarith

/-- MAIN: the triangle `C` with the free vertex `q`.  `min_C` and a second element of `J(C,v)`. -/
theorem dim_iv_triangle :
    IB minTri ∧ convexHull ℝ (limSet minTri) = triC ∧
      (∀ A : Finset (Fin 3), IsLeast ((fun p => p ⬝ᵥ Amb.one A) '' triC) (minTri (Amb.one A))) ∧
    ∃ I : (Fin 3 → ℝ) → ℝ,
      (IB I ∧ convexHull ℝ (limSet I) = triC ∧
        (∀ A : Finset (Fin 3), IsLeast ((fun p => p ⬝ᵥ Amb.one A) '' triC) (I (Amb.one A))))
      ∧ I ≠ minTri := by
  refine ⟨?_, ?_, ?_, Fn, ⟨IB_Fn, ?_, ?_⟩, ?_⟩
  · rw [minTri_eq]; exact IB_minV
  · rw [minTri_eq, IB_minV.clarke_eq, Cset_minV_eq]
  · intro A; rw [minTri_eq]; exact minV_isLeast _
  · rw [IB_Fn.clarke_eq, Cset_Fn_eq]
  · intro A; rw [Fn_one]; exact minV_isLeast _
  · intro h
    apply Fn_ne_minV
    have := congrFun h (ptFlat 0)
    rw [minTri_eq] at this
    exact this

end AmbIV

#print axioms AmbIV.dim_iv_triangle
#print axioms AmbIV.Fn_ne_minV
#print axioms AmbIV.grad_ae
#print axioms AmbIV.Cset_Fn_eq
#print axioms AmbIV.Fn_mono
#print axioms AmbIV.Fn_lipschitz
#print axioms AmbIV.one_ok
#print axioms AmbIV.minV_isLeast
