/-
rdu:wmain, the checker, part 2: piece transformations, the bound `Rb` on
`Ψ(y) = g(B) - g(y) - (g'(y) + γ - δ)(B - y)`, and small real lemmas shared by the families.
-/
import WWalk

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain.Chk
open WMain

def aI : ℚ := Dat.cs - Dat.del * Dat.ts
def gp : ℚ := Dat.gam - Dat.del
def gp0 : ℚ := Dat.gam - Dat.del0
/-- decoding of a parameter token -/
def kq (k : ℕ) : ℚ := (((k : ℤ) - 1000000 : ℤ) : ℚ) / 1000

lemma c_aI : ((aI : ℚ) : ℝ) = 567/1000 - 1/50 * (3/10) := by
  unfold aI; push_cast; rw [Dat.c_cs, Dat.c_del, Dat.c_ts]
lemma c_gp : ((gp : ℚ) : ℝ) = 1693/500 - 1/50 := by
  unfold gp; push_cast; rw [Dat.c_gam, Dat.c_del]
lemma c_gp0 : ((gp0 : ℚ) : ℝ) = 1693/500 - 1/50 := by
  unfold gp0; push_cast; rw [Dat.c_gam, Dat.c_del0]
lemma c_gB : ((Dat.gB : ℚ) : ℝ) = gI (23/20) := gB_val.symm

/-- `w g(y) - β y` -/
def T1 (w β : ℚ) : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ := fun t => (w * t.1, w * t.2.1 - β, w * t.2.2)
/-- `Ψ(y)` -/
def TPsi : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ :=
  fun t => (t.1, gp - 2 * t.1 * Dat.Bq, Dat.gB - t.2.2 - t.2.1 * Dat.Bq - gp * Dat.Bq)
/-- `κ y_e - g(x) - g'(x)(y_e - x) - (γ - δ₀)(y_e - x)` as a function of `x` -/
def TH (ye κ : ℚ) : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ :=
  fun t => (t.1, gp0 - 2 * t.1 * ye, -t.2.2 - t.2.1 * ye + κ * ye - gp0 * ye)

lemma T1_sound (w β : ℚ) : ∀ j < 23, ∀ y : ℝ, ((nuq j : ℚ) : ℝ) ≤ y → y ≤ ((nuq (j+1) : ℚ) : ℝ) →
    (fun y => (w : ℝ) * gI y - (β : ℝ) * y) y = ((T1 w β (pc j)).1 : ℝ) * y ^ 2 +
      ((T1 w β (pc j)).2.1 : ℝ) * y + ((T1 w β (pc j)).2.2 : ℝ) := by
  intro j hj y h1 h2
  simp only [T1]
  rw [gI_piece j hj y h1 h2]
  push_cast; ring

/-- `Ψ(y)` as a real function -/
noncomputable def Psi (y : ℝ) : ℝ := gI (23/20) - gI y - (gdI y + ((gp : ℚ) : ℝ)) * (23/20 - y)

lemma TPsi_sound : ∀ j < 23, ∀ y : ℝ, ((nuq j : ℚ) : ℝ) ≤ y → y ≤ ((nuq (j+1) : ℚ) : ℝ) →
    Psi y = ((TPsi (pc j)).1 : ℝ) * y ^ 2 + ((TPsi (pc j)).2.1 : ℝ) * y + ((TPsi (pc j)).2.2 : ℝ) := by
  intro j hj y h1 h2
  simp only [TPsi, Psi]
  rw [gI_piece j hj y h1 h2, gdI_piece j hj y h1 h2, ← c_gB]
  push_cast; rw [Dat.c_B]; ring

/-- the H0 function of `x` for a fixed endpoint `y_e` -/
noncomputable def Hf (ye κ : ℝ) (x : ℝ) : ℝ :=
  κ * ye - gI x - gdI x * (ye - x) - ((gp0 : ℚ) : ℝ) * (ye - x)

lemma TH_sound (ye κ : ℚ) : ∀ j < 23, ∀ y : ℝ, ((nuq j : ℚ) : ℝ) ≤ y → y ≤ ((nuq (j+1) : ℚ) : ℝ) →
    Hf ye κ y = ((TH ye κ (pc j)).1 : ℝ) * y ^ 2 + ((TH ye κ (pc j)).2.1 : ℝ) * y +
      ((TH ye κ (pc j)).2.2 : ℝ) := by
  intro j hj y h1 h2
  simp only [TH, Hf]
  rw [gI_piece j hj y h1 h2, gdI_piece j hj y h1 h2]
  push_cast; ring

/-- `Rb`: an upper bound of `Ψ(y)/(B - y)` on `[lo,hi]` -/
def Rb (lo hi : ℚ) : ℚ :=
  if lo < Dat.Bq ∧ maxPW TPsi lo hi ≤ 0 then
    min (Dat.Lq / 2 * (Dat.Bq - lo) - gp) (maxPW TPsi lo hi / (Dat.Bq - lo))
  else Dat.Lq / 2 * (Dat.Bq - lo) - gp

lemma decide_cast {a b : ℚ} (h : decide (a ≤ b) = true) : (a : ℝ) ≤ (b : ℝ) := by
  exact_mod_cast of_decide_eq_true h

lemma taylorI_le (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (23/20)) (hy : y ∈ Set.Icc (0:ℝ) (23/20)) :
    gI y - gI x - gdI x * (y - x) ≤ 30 * (y - x) ^ 2 := by
  have := taylor_le gI_deriv gdI_lip x y hx hy
  rw [Dat.c_L] at this; linarith

lemma taylorI_ge (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (23/20)) (hy : y ∈ Set.Icc (0:ℝ) (23/20)) :
    -(30 * (y - x) ^ 2) ≤ gI y - gI x - gdI x * (y - x) := by
  have := taylor_ge gI_deriv gdI_lip x y hx hy
  rw [Dat.c_L] at this; linarith

lemma Rb_sound (lo hi : ℚ) (y : ℝ) (h1 : (lo : ℝ) ≤ y) (h2 : y ≤ (hi : ℝ)) (h0 : 0 ≤ (lo : ℝ))
    (hB : (hi : ℝ) ≤ 23/20) : Psi y ≤ (23/20 - y) * ((Rb lo hi : ℚ) : ℝ) := by
  have hy : y ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith, by linarith⟩
  have hBy : 0 ≤ 23/20 - y := by linarith
  -- bound 1 (Taylor)
  have hR1 : Psi y ≤ (23/20 - y) * (60 / 2 * (23/20 - lo) - ((gp : ℚ) : ℝ)) := by
    have t := taylorI_le y (23/20) hy ⟨by norm_num, le_rfl⟩
    have hsq : (23/20 - y) ^ 2 ≤ (23/20 - (lo:ℝ)) * (23/20 - y) := by nlinarith
    unfold Psi
    nlinarith
  unfold Rb
  split_ifs with hc
  · obtain ⟨hlt, hU⟩ := hc
    have hU' : ((maxPW TPsi lo hi : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hU
    have hlt' : (lo : ℝ) < 23/20 := by
      have : (lo : ℝ) < ((Dat.Bq : ℚ) : ℝ) := by exact_mod_cast hlt
      rwa [Dat.c_B] at this
    have hPU := maxPW_sound TPsi Psi TPsi_sound lo hi y h1 h2 hy.1 hy.2
    have hR2 : Psi y ≤ (23/20 - y) * (((maxPW TPsi lo hi : ℚ) : ℝ) / (23/20 - lo)) := by
      have hpos : (0:ℝ) < 23/20 - lo := by linarith
      have : ((maxPW TPsi lo hi : ℚ) : ℝ) ≤ (23/20 - y) * (((maxPW TPsi lo hi : ℚ) : ℝ) / (23/20 - lo)) := by
        rw [mul_div_assoc', le_div_iff₀ hpos]
        nlinarith
      linarith
    push_cast
    rw [Dat.c_L, Dat.c_B, mul_min_of_nonneg _ _ hBy]
    exact le_min (by linarith) hR2
  · push_cast; rw [Dat.c_L, Dat.c_B]; linarith

lemma affine_max (a b t t0 t1 : ℝ) (h0 : t0 ≤ t) (h1 : t ≤ t1) :
    a + b * t ≤ max (a + b * t0) (a + b * t1) := by
  rcases le_total 0 b with hb | hb
  · exact le_trans (by nlinarith) (le_max_right _ _)
  · exact le_trans (by nlinarith) (le_max_left _ _)

end WMain.Chk
