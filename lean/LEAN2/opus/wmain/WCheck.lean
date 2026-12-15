/-
rdu:wmain, the exact rational checker, part 1: the instance `g` (truncated-power form of the
piecewise-quadratic `C¹` function with derivative interpolating the node values of `WData`), its
piece formulas, and the sound primitive `maxPW` (an exact upper bound of a piecewise quadratic
over an interval).
-/
import WData
import WPL
import WSplit1

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain.Chk
open WMain

def vq (j : ℕ) : ℚ := Dat.vals.getD j 0
def slpq (j : ℕ) : ℚ := (vq (j+1) - vq j) * 20
def Gq : ℕ → ℚ
  | 0 => 0
  | j+1 => Gq j + (vq j + vq (j+1)) / 40
def nuq (j : ℕ) : ℚ := (j : ℚ) / 20
def pc (j : ℕ) : ℚ × ℚ × ℚ := Dat.pcs.getD j (0, 0, 0)

theorem pcs_ok : ∀ j < 23, pc j =
    (slpq j / 2, vq j - slpq j * nuq j, Gq j - vq j * nuq j + slpq j * nuq j ^ 2 / 2) := by
  decide +kernel

theorem gB_ok : Dat.gB = Gq 23 := by decide +kernel

theorem slp_bd : ∀ j < 23, |slpq j| ≤ Dat.Lq := by decide +kernel

theorem v_bd : ∀ j < 24, |vq j| ≤ 5 := by decide +kernel

/-- the node values as reals -/
noncomputable def vR (j : ℕ) : ℝ := (vq j : ℝ)
/-- the perturbation `g` (piecewise quadratic, `C¹`) -/
noncomputable def gI : ℝ → ℝ := gT 23 (1/20) vR
/-- its derivative (piecewise linear) -/
noncomputable def gdI : ℝ → ℝ := gdT 23 (1/20) vR

lemma Gs_eq : ∀ j, Gs (1/20) vR j = (Gq j : ℝ) := by
  intro j
  induction j with
  | zero => simp [Gs, Gq]
  | succ j ih => simp only [Gs, Gq, ih, vR]; push_cast; ring

lemma slp_eq (j : ℕ) : slp (1/20) vR j = (slpq j : ℝ) := by
  unfold slp slpq vR; push_cast; ring

lemma nu_eq (j : ℕ) : ((nuq j : ℚ) : ℝ) = (j : ℝ) * (1/20) := by
  unfold nuq; push_cast; ring

lemma gI_piece (j : ℕ) (hj : j < 23) (y : ℝ) (h1 : ((nuq j : ℚ) : ℝ) ≤ y)
    (h2 : y ≤ ((nuq (j+1) : ℚ) : ℝ)) :
    gI y = ((pc j).1 : ℝ) * y ^ 2 + ((pc j).2.1 : ℝ) * y + ((pc j).2.2 : ℝ) := by
  rw [nu_eq] at h1 h2
  rw [pcs_ok j hj]
  unfold gI
  rw [gT_piece (by norm_num) hj h1 (by push_cast at h2 ⊢; linarith), Gs_eq, slp_eq]
  simp only [vR]
  push_cast [nuq]
  ring

lemma gdI_piece (j : ℕ) (hj : j < 23) (y : ℝ) (h1 : ((nuq j : ℚ) : ℝ) ≤ y)
    (h2 : y ≤ ((nuq (j+1) : ℚ) : ℝ)) :
    gdI y = 2 * ((pc j).1 : ℝ) * y + ((pc j).2.1 : ℝ) := by
  rw [nu_eq] at h1 h2
  rw [pcs_ok j hj]
  unfold gdI
  rw [gdT_piece (by norm_num) hj h1 (by push_cast at h2 ⊢; linarith), slp_eq]
  simp only [vR]
  push_cast [nuq]
  ring

lemma gI_deriv (y : ℝ) : HasDerivAt gI (gdI y) y := gT_hasDerivAt 23 (1/20) vR y

lemma gI_contDiff : ContDiff ℝ 1 gI := gT_contDiff 23 (1/20) vR

lemma gdI_lip : ∀ x ∈ Set.Icc (0:ℝ) (23/20), ∀ y ∈ Set.Icc (0:ℝ) (23/20),
    |gdI x - gdI y| ≤ (Dat.Lq : ℝ) * |x - y| := by
  have := gdT_lip (N := 23) (h := 1/20) (v := vR) (by norm_num) (by norm_num) (L := (Dat.Lq : ℝ))
    (fun j hj => by
      rw [slp_eq]
      have := slp_bd j hj
      exact_mod_cast this)
  intro x hx y hy
  exact this x (by norm_num at hx ⊢; exact hx) y (by norm_num at hy ⊢; exact hy)

lemma gdI_bd : ∀ x ∈ Set.Icc (0:ℝ) (23/20), |gdI x| ≤ 5 := by
  have := gdT_bound (N := 23) (h := 1/20) (v := vR) (by norm_num) (by norm_num) (M := 5)
    (fun j hj => by
      have := v_bd j (by omega)
      unfold vR; exact_mod_cast this)
  intro x hx
  exact this x (by norm_num at hx ⊢; exact hx)

lemma gB_val : gI (23/20) = (Dat.gB : ℝ) := by
  have := gI_piece 22 (by norm_num) (23/20) (by rw [nu_eq]; norm_num) (by rw [nu_eq]; norm_num)
  rw [this, pcs_ok 22 (by norm_num), gB_ok]
  simp only [Gq, slpq, vq, nuq]
  norm_num [Dat.vals]

/-! ### Exact maxima of piecewise quadratics -/

def qv (a b c y : ℚ) : ℚ := (a * y + b) * y + c

def quadMax (a b c l r : ℚ) : ℚ :=
  if 0 ≤ a then max (qv a b c l) (qv a b c r)
  else if -b / (2 * a) ≤ l then qv a b c l
  else if r ≤ -b / (2 * a) then qv a b c r
  else qv a b c (-b / (2 * a))

lemma qv_cast (a b c y : ℚ) : ((qv a b c y : ℚ) : ℝ) = (a:ℝ) * (y:ℝ) ^ 2 + b * y + c := by
  unfold qv; push_cast; ring

lemma quadMax_sound (a b c l r : ℚ) (y : ℝ) (hl : (l:ℝ) ≤ y) (hr : y ≤ (r:ℝ)) :
    (a:ℝ) * y ^ 2 + b * y + c ≤ ((quadMax a b c l r : ℚ) : ℝ) := by
  unfold quadMax
  split_ifs with h1 h2 h3
  · -- convex
    rw [Rat.cast_max, qv_cast, qv_cast]
    have ha : (0:ℝ) ≤ a := by exact_mod_cast h1
    have key : ((r:ℝ) - l) * ((a:ℝ) * y ^ 2 + b * y + c) ≤
        ((r:ℝ) - y) * ((a:ℝ) * (l:ℝ) ^ 2 + b * l + c) + (y - l) * ((a:ℝ) * (r:ℝ) ^ 2 + b * r + c) := by
      have : 0 ≤ (a:ℝ) * ((y - l) * (r - y)) := mul_nonneg ha (mul_nonneg (by linarith) (by linarith))
      nlinarith
    set M := max ((a:ℝ) * (l:ℝ) ^ 2 + b * l + c) ((a:ℝ) * (r:ℝ) ^ 2 + b * r + c)
    have m1 := le_max_left ((a:ℝ) * (l:ℝ) ^ 2 + b * l + c) ((a:ℝ) * (r:ℝ) ^ 2 + b * r + c)
    have m2 := le_max_right ((a:ℝ) * (l:ℝ) ^ 2 + b * l + c) ((a:ℝ) * (r:ℝ) ^ 2 + b * r + c)
    have k2 : ((r:ℝ) - y) * ((a:ℝ) * (l:ℝ) ^ 2 + b * l + c) + (y - l) * ((a:ℝ) * (r:ℝ) ^ 2 + b * r + c)
        ≤ ((r:ℝ) - l) * M := by
      have := mul_le_mul_of_nonneg_left m1 (by linarith : (0:ℝ) ≤ r - y)
      have := mul_le_mul_of_nonneg_left m2 (by linarith : (0:ℝ) ≤ y - l)
      nlinarith
    rcases eq_or_lt_of_le (le_trans hl hr) with heq | hlt
    · have hy : y = l := by linarith
      rw [hy]; exact m1
    · have hpos : (0:ℝ) < r - l := by linarith
      by_contra hc; push_neg at hc
      have := mul_lt_mul_of_pos_left hc hpos
      linarith
  · -- concave, vertex left of the interval
    rw [qv_cast]
    have ha : (a:ℝ) < 0 := by exact_mod_cast (not_le.1 h1)
    have hv : ((-b / (2 * a) : ℚ) : ℝ) ≤ l := by exact_mod_cast h2
    push_cast at hv
    have hb : (b:ℝ) = -2 * a * (-b / (2 * a)) := by
      have ha0 : (a:ℝ) ≠ 0 := ne_of_lt ha
      field_simp
    set ys := -(b:ℝ) / (2 * a)
    have h4 : 0 ≤ (a:ℝ) * (l + y - 2 * ys) * ((l:ℝ) - y) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha.le (by linarith)) (by linarith)
    have e : (a:ℝ) * (l:ℝ) ^ 2 + b * l + c - ((a:ℝ) * y ^ 2 + b * y + c) =
        (a:ℝ) * (l + y - 2 * ys) * ((l:ℝ) - y) := by rw [hb]; ring
    linarith
  · -- concave, vertex right of the interval
    rw [qv_cast]
    have ha : (a:ℝ) < 0 := by exact_mod_cast (not_le.1 h1)
    have hv : (r:ℝ) ≤ ((-b / (2 * a) : ℚ) : ℝ) := by exact_mod_cast h3
    push_cast at hv
    have hb : (b:ℝ) = -2 * a * (-b / (2 * a)) := by
      have ha0 : (a:ℝ) ≠ 0 := ne_of_lt ha
      field_simp
    set ys := -(b:ℝ) / (2 * a)
    have h4 : 0 ≤ (a:ℝ) * (r + y - 2 * ys) * ((r:ℝ) - y) :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha.le (by linarith)) (by linarith)
    have e : (a:ℝ) * (r:ℝ) ^ 2 + b * r + c - ((a:ℝ) * y ^ 2 + b * y + c) =
        (a:ℝ) * (r + y - 2 * ys) * ((r:ℝ) - y) := by rw [hb]; ring
    linarith
  · -- concave, vertex inside
    rw [qv_cast]
    have ha : (a:ℝ) < 0 := by exact_mod_cast (not_le.1 h1)
    push_cast
    have hb : (b:ℝ) = -2 * a * (-b / (2 * a)) := by
      have ha0 : (a:ℝ) ≠ 0 := ne_of_lt ha
      field_simp
    set ys := -(b:ℝ) / (2 * a)
    have h4 : 0 ≤ -(a:ℝ) * (y - ys) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have e : (a:ℝ) * ys ^ 2 + b * ys + c - ((a:ℝ) * y ^ 2 + b * y + c) = -(a:ℝ) * (y - ys) ^ 2 := by
      rw [hb]; ring
    linarith

def NEG : ℚ := -1000000

/-- exact upper bound over `[lo,hi]` of the piecewise quadratic with coefficients `T (pc j)` -/
def maxPW (T : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ) (lo hi : ℚ) : ℚ :=
  (List.range 23).foldl (fun acc j => if nuq (j+1) < lo ∨ hi < nuq j then acc else
    max acc (quadMax (T (pc j)).1 (T (pc j)).2.1 (T (pc j)).2.2 (max lo (nuq j)) (min hi (nuq (j+1)))))
    NEG

lemma foldl_ge (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℚ) :
    ∀ (Ls : List ℕ) (acc : ℚ), (acc ≤ Ls.foldl (fun a j => if P j then a else max a (F j)) acc) ∧
      ∀ j ∈ Ls, ¬ P j → F j ≤ Ls.foldl (fun a j => if P j then a else max a (F j)) acc := by
  intro Ls
  induction Ls with
  | nil => intro acc; simp
  | cons j t ih =>
    intro acc
    simp only [List.foldl_cons]
    set acc' := (if P j then acc else max acc (F j)) with hacc
    obtain ⟨h1, h2⟩ := ih acc'
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ h1
      rw [hacc]; split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    · intro i hi hP
      rcases List.mem_cons.1 hi with rfl | hi
      · refine le_trans ?_ h1
        rw [hacc, if_neg hP]; exact le_max_right _ _
      · exact h2 i hi hP

lemma exists_piece23 (y : ℝ) (h0 : 0 ≤ y) (hB : y ≤ 23/20) :
    ∃ j, j < 23 ∧ ((nuq j : ℚ) : ℝ) ≤ y ∧ y ≤ ((nuq (j+1) : ℚ) : ℝ) := by
  obtain ⟨j, hj, h1, h2⟩ := exists_piece (N := 23) (h := (1:ℝ)/20) (by norm_num) (by norm_num) h0
    (by norm_num; linarith)
  refine ⟨j, hj, ?_, ?_⟩
  · rw [nu_eq]; exact h1
  · rw [nu_eq]; push_cast; exact h2

/-- soundness of `maxPW` -/
theorem maxPW_sound (T : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ) (f : ℝ → ℝ)
    (hf : ∀ j < 23, ∀ y : ℝ, ((nuq j : ℚ) : ℝ) ≤ y → y ≤ ((nuq (j+1) : ℚ) : ℝ) →
      f y = ((T (pc j)).1 : ℝ) * y ^ 2 + ((T (pc j)).2.1 : ℝ) * y + ((T (pc j)).2.2 : ℝ))
    (lo hi : ℚ) (y : ℝ) (h1 : (lo:ℝ) ≤ y) (h2 : y ≤ (hi:ℝ)) (h0 : 0 ≤ y) (hB : y ≤ 23/20) :
    f y ≤ ((maxPW T lo hi : ℚ) : ℝ) := by
  obtain ⟨j, hj, hj1, hj2⟩ := exists_piece23 y h0 hB
  have hnot : ¬ (nuq (j+1) < lo ∨ hi < nuq j) := by
    rintro (h | h)
    · have : ((nuq (j+1) : ℚ) : ℝ) < lo := by exact_mod_cast h
      linarith
    · have : (hi : ℝ) < ((nuq j : ℚ) : ℝ) := by exact_mod_cast h
      linarith
  have hq := quadMax_sound (T (pc j)).1 (T (pc j)).2.1 (T (pc j)).2.2 (max lo (nuq j))
    (min hi (nuq (j+1))) y (by push_cast; exact max_le h1 hj1) (by push_cast; exact le_min h2 hj2)
  have hfold := (foldl_ge (fun j => nuq (j+1) < lo ∨ hi < nuq j)
    (fun j => quadMax (T (pc j)).1 (T (pc j)).2.1 (T (pc j)).2.2 (max lo (nuq j)) (min hi (nuq (j+1))))
    (List.range 23) NEG).2 j (List.mem_range.2 hj) hnot
  rw [hf j hj y hj1 hj2]
  refine le_trans hq ?_
  unfold maxPW
  exact_mod_cast hfold

end WMain.Chk
