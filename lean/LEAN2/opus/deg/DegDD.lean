import RmMainIf
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-!
# rm:prud:deg — divided differences (rm.tex, section rm:prud, "Simple variables, profiles")

* `dd k y f` = `[y_0,…,y_k] f` with the recursive definition of rm.tex:
  `[y_0] f = f(y_0)`, `[y_0,…,y_k] f = ([y_1,…,y_k] f - [y_0,…,y_{k-1}] f)/(y_k - y_0)`.
* `ConsecIn S y` : `y_0 < … < y_k` are points of `S` and no point of `S` lies strictly between two
  consecutive `y_j` (consecutive atoms when `S = supp X`).
* `DDNonneg n S φ` : `[y_0,…,y_k] φ ≥ 0` for every `k = 2,…,n-1` and every consecutive `y` in `S`
  ("non-negative divided differences of all orders 2,…,n-1 on supp X").
* `interp` : the interpolating polynomial of degree `≤ k` has leading coefficient `dd k y f`.
* `gen_rolle` : generalised Rolle theorem for a chain `F 0, F 1, …` of derivatives.
* `dd_chain` / `dd_nonneg_of_convex` / `dd_pos_of_strictConvex` / `dd_neg_of_strictConcave`:
  if `F (k-2)` (the `(k-2)`-th derivative of `F 0` on `[y_0, y_k]`) is convex then `dd k y (F 0) ≥ 0`.
* `dd_grid` : on a uniform grid, divided differences are scaled forward differences.
-/

open Polynomial Set Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

/-- divided difference `[y_0,…,y_k] f` (recursive definition of rm.tex) -/
def dd : (k : ℕ) → (Fin (k+1) → ℝ) → (ℝ → ℝ) → ℝ
  | 0, y, f => f (y 0)
  | k+1, y, f => (dd k (Fin.tail y) f - dd k (Fin.init y) f) / (y (Fin.last (k+1)) - y 0)

theorem dd_zero (y : Fin 1 → ℝ) (f : ℝ → ℝ) : dd 0 y f = f (y 0) := rfl

theorem dd_succ (k : ℕ) (y : Fin (k+2) → ℝ) (f : ℝ → ℝ) :
    dd (k+1) y f = (dd k (Fin.tail y) f - dd k (Fin.init y) f) / (y (Fin.last (k+1)) - y 0) := rfl

/-- consecutive points of `S` -/
def ConsecIn (S : Set ℝ) {k : ℕ} (y : Fin (k+1) → ℝ) : Prop :=
  StrictMono y ∧ (∀ j, y j ∈ S) ∧ ∀ j : Fin k, ∀ x ∈ S, ¬ (y j.castSucc < x ∧ x < y j.succ)

/-- non-negative divided differences of all orders `2,…,n-1` on `S` (at consecutive points) -/
def DDNonneg (n : ℕ) (S : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ k, 2 ≤ k → k ≤ n - 1 → ∀ y : Fin (k+1) → ℝ, ConsecIn S y → 0 ≤ dd k y φ

/-! ### linearity -/

theorem dd_congr : ∀ (k : ℕ) (y : Fin (k+1) → ℝ) (f g : ℝ → ℝ), (∀ i, f (y i) = g (y i)) →
    dd k y f = dd k y g
  | 0, y, f, g, h => h 0
  | k+1, y, f, g, h => by
    rw [dd_succ, dd_succ, dd_congr k (Fin.tail y) f g (fun i => h i.succ),
      dd_congr k (Fin.init y) f g (fun i => h i.castSucc)]

theorem dd_add : ∀ (k : ℕ) (y : Fin (k+1) → ℝ) (f g : ℝ → ℝ),
    dd k y (fun x => f x + g x) = dd k y f + dd k y g
  | 0, y, f, g => rfl
  | k+1, y, f, g => by
    rw [dd_succ, dd_succ, dd_succ, dd_add k (Fin.tail y) f g, dd_add k (Fin.init y) f g]
    ring

theorem dd_smul : ∀ (k : ℕ) (y : Fin (k+1) → ℝ) (c : ℝ) (f : ℝ → ℝ),
    dd k y (fun x => c * f x) = c * dd k y f
  | 0, y, c, f => rfl
  | k+1, y, c, f => by
    rw [dd_succ, dd_succ, dd_smul k (Fin.tail y) c f, dd_smul k (Fin.init y) c f]
    ring

theorem dd_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) : ∀ (k : ℕ) (y : Fin (k+1) → ℝ),
    dd k y (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, dd k y (F i)
  | 0, y => rfl
  | k+1, y => by
    rw [dd_succ, dd_sum s F k (Fin.tail y), dd_sum s F k (Fin.init y), ← sum_sub_distrib,
      sum_div]
    rfl

theorem dd_const_succ : ∀ (k : ℕ) (y : Fin (k+2) → ℝ) (c : ℝ), dd (k+1) y (fun _ => c) = 0
  | 0, y, c => by rw [dd_succ]; simp [dd_zero]
  | k+1, y, c => by
    rw [dd_succ, dd_const_succ k (Fin.tail y) c, dd_const_succ k (Fin.init y) c]; simp

theorem dd_const {k : ℕ} (hk : 1 ≤ k) (y : Fin (k+1) → ℝ) (c : ℝ) : dd k y (fun _ => c) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact dd_const_succ j y c

/-- `dd` of `α + β f` for orders `≥ 1` -/
theorem dd_affine {k : ℕ} (hk : 1 ≤ k) (y : Fin (k+1) → ℝ) (α β : ℝ) (f : ℝ → ℝ) :
    dd k y (fun x => α + β * f x) = β * dd k y f := by
  rw [dd_add k y (fun _ => α) (fun x => β * f x), dd_const hk, dd_smul]; ring

/-! ### interpolation -/

theorem interp : ∀ (k : ℕ) (y : Fin (k+1) → ℝ), Function.Injective y → ∀ f : ℝ → ℝ,
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.coeff k = dd k y f ∧ ∀ i, p.eval (y i) = f (y i)
  | 0, y, hy, f => ⟨C (f (y 0)), by simp, by simp [dd_zero], fun i => by
      have e : i = 0 := Fin.ext (by have := i.isLt; omega)
      rw [e]; simp⟩
  | k+1, y, hy, f => by
    obtain ⟨P, hPd, hPc, hPe⟩ := interp k (Fin.init y)
      (hy.comp (Fin.castSucc_injective _)) f
    obtain ⟨Q, hQd, hQc, hQe⟩ := interp k (Fin.tail y) (hy.comp (Fin.succ_injective _)) f
    set L := y (Fin.last (k+1)) - y 0
    have hL : L ≠ 0 := by
      simp only [L]; intro h
      have := hy (sub_eq_zero.mp h)
      exact absurd this (by simp [Fin.ext_iff])
    refine ⟨C L⁻¹ * ((X - C (y 0)) * Q - (X - C (y (Fin.last (k+1)))) * P), ?_, ?_, ?_⟩
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · exact (natDegree_mul_le).trans (by have := natDegree_X_sub_C_le (y 0); omega)
      · exact (natDegree_mul_le).trans
          (by have := natDegree_X_sub_C_le (y (Fin.last (k+1))); omega)
    · rw [coeff_C_mul, coeff_sub, coeff_X_sub_C_mul, coeff_X_sub_C_mul,
        coeff_eq_zero_of_natDegree_lt (show Q.natDegree < k + 1 by omega),
        coeff_eq_zero_of_natDegree_lt (show P.natDegree < k + 1 by omega), hPc, hQc, dd_succ]
      simp only [mul_zero, sub_zero]
      rw [div_eq_inv_mul]
    · intro j
      have h1 : (y j - y 0) * Q.eval (y j) = (y j - y 0) * f (y j) := by
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · have := hQe i; simp only [Fin.tail] at this; rw [this]
      have h2 : (y j - y (Fin.last (k+1))) * P.eval (y j) =
          (y j - y (Fin.last (k+1))) * f (y j) := by
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp
        · have := hPe i; simp only [Fin.init] at this; rw [this]
      simp only [eval_mul, eval_C, eval_sub, eval_X]
      rw [mul_sub, h1, h2]
      field_simp
      simp only [L]; ring

/-! ### generalised Rolle theorem -/

theorem gen_rolle (r : ℕ) : ∀ (m : ℕ) (F : ℕ → ℝ → ℝ) (p : ℝ[X]) (y : Fin (r + m + 1) → ℝ),
    StrictMono y →
    (∀ j < m, ∀ x ∈ Icc (y 0) (y (Fin.last _)), HasDerivAt (F j) (F (j+1) x) x) →
    (∀ i, F 0 (y i) = p.eval (y i)) →
    ∃ z : Fin (r+1) → ℝ, StrictMono z ∧ (∀ i, y 0 ≤ z i ∧ z i ≤ y (Fin.last _)) ∧
      ∀ i, F m (z i) = (derivative^[m] p).eval (z i)
  | 0, F, p, y, hy, hF, he => ⟨y, hy, fun i => ⟨hy.monotone (Fin.zero_le _),
      hy.monotone (Fin.le_last _)⟩, fun i => by simpa using he i⟩
  | m+1, F, p, y, hy, hF, he => by
    have hyb : ∀ i, y 0 ≤ y i ∧ y i ≤ y (Fin.last _) :=
      fun i => ⟨hy.monotone (Fin.zero_le _), hy.monotone (Fin.le_last _)⟩
    have hR : ∀ i : Fin (r + m + 1), ∃ w ∈ Ioo (y i.castSucc) (y i.succ),
        F 1 w - p.derivative.eval w = 0 := by
      intro i
      have hab : y i.castSucc < y i.succ := hy (Fin.castSucc_lt_succ (i := i))
      have hsub : Icc (y i.castSucc) (y i.succ) ⊆ Icc (y 0) (y (Fin.last _)) :=
        Icc_subset_Icc (hyb _).1 (hyb _).2
      refine exists_hasDerivAt_eq_zero (f := fun x => F 0 x - p.eval x) hab ?_ ?_ ?_
      · intro x hx
        exact ((hF 0 (Nat.succ_pos m) x (hsub hx)).continuousAt.sub
          (p.differentiableAt.continuousAt)).continuousWithinAt
      · rw [he, he]; simp
      · intro x hx
        exact (hF 0 (Nat.succ_pos m) x (hsub (Ioo_subset_Icc_self hx))).sub (p.hasDerivAt x)
    choose w hw hw0 using hR
    have hwm : StrictMono w := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      have a1 := (hw i.castSucc).2
      have a2 := (hw i.succ).1
      rw [Fin.succ_castSucc] at a1
      exact a1.trans a2
    have hwb : ∀ i, y 0 ≤ w i ∧ w i ≤ y (Fin.last _) := fun i =>
      ⟨(hyb _).1.trans (hw i).1.le, (hw i).2.le.trans (hyb _).2⟩
    obtain ⟨z, hz, hzb, hzF⟩ := gen_rolle r m (fun j => F (j+1)) (derivative p) w hwm
      (fun j hj x hx => hF (j+1) (by omega) x
        ⟨(hwb 0).1.trans hx.1, hx.2.trans (hwb _).2⟩)
      (fun i => by have := hw0 i; linarith)
    refine ⟨z, hz, fun i => ⟨(hwb 0).1.trans (hzb i).1, (hzb i).2.trans (hwb _).2⟩,
      fun i => ?_⟩
    rw [hzF i, Function.iterate_succ_apply]

/-! ### the chain lemma -/

/-- the second-order combination of three points -/
def comb3 (f : ℝ → ℝ) (z0 z1 z2 : ℝ) : ℝ := (z2 - z1) * f z0 + (z1 - z0) * f z2 - (z2 - z0) * f z1

theorem dd_chain (m : ℕ) (F : ℕ → ℝ → ℝ) (y : Fin (2 + m + 1) → ℝ) (hy : StrictMono y)
    (hF : ∀ j < m, ∀ x ∈ Icc (y 0) (y (Fin.last _)), HasDerivAt (F j) (F (j+1) x) x) :
    ∃ z0 z1 z2 : ℝ, y 0 ≤ z0 ∧ z0 < z1 ∧ z1 < z2 ∧ z2 ≤ y (Fin.last _) ∧
      ∃ C > 0, comb3 (F m) z0 z1 z2 = C * dd (2 + m) y (F 0) := by
  obtain ⟨p, hpd, hpc, hpe⟩ := interp (2 + m) y hy.injective (F 0)
  obtain ⟨z, hz, hzb, hzF⟩ := gen_rolle 2 m F p y hy hF (fun i => (hpe i).symm)
  set q := derivative^[m] p
  have hqd : q.natDegree < 3 := by
    dsimp [q]; have := natDegree_iterate_derivative p m; omega
  have hq : ∀ x, q.eval x = q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 := by
    intro x
    rw [eval_eq_sum_range' hqd]
    simp [Finset.sum_range_succ]
  have hq2 : q.coeff 2 = ((2 + m).descFactorial m : ℝ) * dd (2 + m) y (F 0) := by
    simp only [q]; rw [coeff_iterate_derivative, hpc, nsmul_eq_mul]
  have hdf : (0:ℝ) < ((2 + m).descFactorial m : ℝ) := by
    have : (2 + m).descFactorial m ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have z01 : z 0 < z 1 := hz (by decide)
  have z12 : z 1 < z 2 := hz (by decide)
  refine ⟨z 0, z 1, z 2, (hzb 0).1, z01, z12, (hzb 2).2,
    ((2 + m).descFactorial m : ℝ) * ((z 2 - z 1) * (z 1 - z 0) * (z 2 - z 0)), ?_, ?_⟩
  · have : 0 < (z 2 - z 1) * (z 1 - z 0) * (z 2 - z 0) := by
      exact mul_pos (mul_pos (sub_pos.2 z12) (sub_pos.2 z01)) (sub_pos.2 (z01.trans z12))
    positivity
  · simp only [comb3]
    rw [hzF 0, hzF 1, hzF 2, hq, hq, hq]
    have e : ((2 + m).descFactorial m : ℝ) * ((z 2 - z 1) * (z 1 - z 0) * (z 2 - z 0)) *
        dd (2 + m) y (F 0) = q.coeff 2 * ((z 2 - z 1) * (z 1 - z 0) * (z 2 - z 0)) := by
      rw [hq2]; ring
    rw [e]; ring

theorem comb3_nonneg_of_convex {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f) {z0 z1 z2 : ℝ}
    (h0 : z0 ∈ S) (h2 : z2 ∈ S) (h01 : z0 < z1) (h12 : z1 < z2) : 0 ≤ comb3 f z0 z1 z2 := by
  have := hf.slope_mono_adjacent h0 h2 h01 h12
  have a := sub_pos.2 h01; have b := sub_pos.2 h12
  rw [div_le_div_iff₀ a b] at this
  simp only [comb3]; nlinarith

theorem comb3_pos_of_strictConvex {S : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ S f)
    {z0 z1 z2 : ℝ} (h0 : z0 ∈ S) (h2 : z2 ∈ S) (h01 : z0 < z1) (h12 : z1 < z2) :
    0 < comb3 f z0 z1 z2 := by
  have := hf.slope_strict_mono_adjacent h0 h2 h01 h12
  have a := sub_pos.2 h01; have b := sub_pos.2 h12
  rw [div_lt_div_iff₀ a b] at this
  simp only [comb3]; nlinarith

theorem comb3_neg_of_strictConcave {S : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ S f)
    {z0 z1 z2 : ℝ} (h0 : z0 ∈ S) (h2 : z2 ∈ S) (h01 : z0 < z1) (h12 : z1 < z2) :
    comb3 f z0 z1 z2 < 0 := by
  have := hf.slope_anti_adjacent h0 h2 h01 h12
  have a := sub_pos.2 h01; have b := sub_pos.2 h12
  rw [div_lt_div_iff₀ b a] at this
  simp only [comb3]; nlinarith

/-- **divided differences of order `2+m` are `≥ 0` when the `m`-th derivative is convex** -/
theorem dd_nonneg_of_convex (m : ℕ) (F : ℕ → ℝ → ℝ) (y : Fin (2 + m + 1) → ℝ) (hy : StrictMono y)
    (hF : ∀ j < m, ∀ x ∈ Icc (y 0) (y (Fin.last _)), HasDerivAt (F j) (F (j+1) x) x)
    (hc : ConvexOn ℝ (Icc (y 0) (y (Fin.last _))) (F m)) : 0 ≤ dd (2 + m) y (F 0) := by
  obtain ⟨z0, z1, z2, h0, h01, h12, h2, C, hC, he⟩ := dd_chain m F y hy hF
  have := comb3_nonneg_of_convex hc ⟨h0, by linarith⟩ ⟨by linarith, h2⟩ h01 h12
  rw [he] at this
  exact nonneg_of_mul_nonneg_right (by linarith) hC

theorem dd_neg_of_strictConcave (m : ℕ) (F : ℕ → ℝ → ℝ) (y : Fin (2 + m + 1) → ℝ)
    (hy : StrictMono y)
    (hF : ∀ j < m, ∀ x ∈ Icc (y 0) (y (Fin.last _)), HasDerivAt (F j) (F (j+1) x) x)
    (hc : StrictConcaveOn ℝ (Icc (y 0) (y (Fin.last _))) (F m)) : dd (2 + m) y (F 0) < 0 := by
  obtain ⟨z0, z1, z2, h0, h01, h12, h2, C, hC, he⟩ := dd_chain m F y hy hF
  have := comb3_neg_of_strictConcave hc ⟨h0, by linarith⟩ ⟨by linarith, h2⟩ h01 h12
  rw [he] at this
  by_contra hn; push Not at hn
  have := mul_nonneg hC.le hn
  linarith

/-! ### polynomials and functions supported at the first node -/

/-- divided differences of order `k` of a polynomial of degree `< k` vanish -/
theorem dd_poly {k : ℕ} (y : Fin (k+1) → ℝ) (hy : Function.Injective y) (P : ℝ[X])
    (hP : P.natDegree < k) : dd k y (fun x => P.eval x) = 0 := by
  obtain ⟨p, hpd, hpc, hpe⟩ := interp k y hy (fun x => P.eval x)
  have h0 : p - P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - P) hy (fun i => ?_) ?_
    · rw [eval_sub, hpe i, sub_self]
    · simp only [Fintype.card_fin]
      exact (natDegree_sub_le _ _).trans_lt (by omega)
  have : p = P := sub_eq_zero.mp h0
  rw [← hpc, this, coeff_eq_zero_of_natDegree_lt hP]

/-- a function vanishing at all nodes but the first -/
theorem dd_first : ∀ (k : ℕ) (y : Fin (k+1) → ℝ) (f : ℝ → ℝ), (∀ i : Fin k, f (y i.succ) = 0) →
    dd k y f = f (y 0) / ∏ i : Fin k, (y 0 - y i.succ)
  | 0, y, f, h => by simp [dd_zero]
  | k+1, y, f, h => by
    rw [dd_succ]
    have ht : dd k (Fin.tail y) f = 0 := by
      have e : dd k (Fin.tail y) f = dd k (Fin.tail y) (fun _ => 0) :=
        dd_congr k _ f _ (fun i => h i)
      rw [e]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; rfl
      · exact dd_const hk _ 0
    rw [ht, dd_first k (Fin.init y) f (fun i => by
      have := h i.castSucc; simp only [Fin.init]; rwa [Fin.succ_castSucc] at this)]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.init, Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]
    rw [zero_sub, ← neg_div, div_div, neg_div, ← div_neg, ← mul_neg]
    congr 2
    ring


/-! ### uniform grids: divided differences are scaled forward differences -/

/-- forward difference on `ℕ` -/
def fd (φ : ℕ → ℝ) : ℕ → ℝ := fun i => φ (i+1) - φ i

theorem fd_iter_succ (k : ℕ) (φ : ℕ → ℝ) (i : ℕ) :
    (fd^[k+1] φ) i = (fd^[k] φ) (i+1) - (fd^[k] φ) i := by
  rw [Function.iterate_succ_apply']; rfl

theorem dd_grid (a w : ℝ) (hw : 0 < w) (φ : ℝ → ℝ) : ∀ (k i : ℕ),
    dd k (fun j : Fin (k+1) => a + ((i + j : ℕ) : ℝ) * w) φ =
      (fd^[k] (fun l => φ (a + l * w))) i / (k.factorial * w ^ k)
  | 0, i => by simp [dd_zero]
  | k+1, i => by
    rw [dd_succ]
    have et : Fin.tail (fun j : Fin (k+2) => a + ((i + j : ℕ) : ℝ) * w) =
        fun j : Fin (k+1) => a + (((i+1) + j : ℕ) : ℝ) * w := by
      funext j; simp only [Fin.tail, Fin.val_succ]; push_cast; ring
    have ei : Fin.init (fun j : Fin (k+2) => a + ((i + j : ℕ) : ℝ) * w) =
        fun j : Fin (k+1) => a + ((i + j : ℕ) : ℝ) * w := by
      funext j; simp only [Fin.init, Fin.val_castSucc]
    rw [et, ei, dd_grid a w hw φ k (i+1), dd_grid a w hw φ k i, fd_iter_succ]
    simp only [Fin.val_last, Fin.val_zero]
    push_cast
    rw [Nat.factorial_succ]; push_cast
    have : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have e : a + (↑i + (↑k + 1)) * w - (a + (↑i + 0) * w) = (↑k + 1) * w := by ring
    rw [e, pow_succ]
    rw [← sub_div, div_div]
    congr 1
    ring

/-! ### order 2 is convexity on the support -/

theorem dd2_eq (a b c : ℝ) (f : ℝ → ℝ) :
    dd 2 ![a, b, c] f = ((f c - f b) / (c - b) - (f b - f a) / (b - a)) / (c - a) := by
  simp [dd_succ, dd_zero, Fin.tail, Fin.init]

theorem convexOnSupp_of_dd {n : ℕ} (hn : 3 ≤ n) {S : Set ℝ} {φ : ℝ → ℝ} (h : DDNonneg n S φ) :
    RmMain.ConvexOnSupp S φ := by
  intro a b c ha hb hc hab hbc h1 h2
  have hy : ConsecIn S ![a, b, c] := by
    refine ⟨?_, ?_, ?_⟩
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i <;> simp [hab, hbc]
    · intro j; fin_cases j <;> simpa
    · intro j x hx
      fin_cases j
      · simpa using h1 x hx
      · simpa using h2 x hx
  have := h 2 le_rfl (by omega) _ hy
  rw [dd2_eq] at this
  have hca : 0 < c - a := by linarith
  have := (div_nonneg_iff.mp this)
  rcases this with ⟨h3, -⟩ | ⟨-, h4⟩
  · linarith
  · linarith

end RmDeg
end

#print axioms RmDeg.interp
#print axioms RmDeg.gen_rolle
#print axioms RmDeg.dd_nonneg_of_convex
#print axioms RmDeg.dd_neg_of_strictConcave
#print axioms RmDeg.dd_poly
#print axioms RmDeg.dd_first
#print axioms RmDeg.dd_grid
#print axioms RmDeg.convexOnSupp_of_dd
