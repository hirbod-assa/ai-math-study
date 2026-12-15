/-
rdu:wmain, hypothesis (H0): `g(y) - g(x) - g'(x)(y - x) ≤ (γ - δ₀)(y - x)` for `0 ≤ x ≤ y ≤ B`;
box checks and soundness.
-/
import WFamIV

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain.Chk
open WMain

def CH0 (x : Fin 2 → ℝ) : Prop :=
  x 0 ≤ x 1 → gI (x 1) - gI (x 0) - gdI (x 0) * (x 1 - x 0) ≤
    (((Dat.gam : ℚ) : ℝ) - ((Dat.del0 : ℚ) : ℝ)) * (x 1 - x 0)

def DH0 (lo hi : Fin 2 → ℚ) : Bool := decide (hi 1 < lo 0)
def AH0 (lo hi : Fin 2 → ℚ) : Bool := decide (Dat.Lq / 2 * (hi 1 - lo 0) ≤ gp0)
def PH0B (lo hi : Fin 2 → ℚ) (κ : ℚ) : Bool :=
  decide (maxPW (T1 1 κ) (lo 1) (hi 1) +
    max (maxPW (TH (lo 1) κ) (lo 0) (hi 0)) (maxPW (TH (hi 1) κ) (lo 0) (hi 0)) ≤ 0)
def PH0 (lo hi : Fin 2 → ℚ) : List ℕ → Option (List ℕ)
  | k :: r => if PH0B lo hi (kq k) then some r else none
  | [] => none

lemma c_gp0' : ((gp0 : ℚ) : ℝ) = ((Dat.gam : ℚ) : ℝ) - ((Dat.del0 : ℚ) : ℝ) := by
  unfold gp0; push_cast; ring

lemma DH0_good (lo hi : Fin 2 → ℚ) (hd : DH0 lo hi = true) : Good rlo2 rhiIt CH0 lo hi := by
  intro hR x hx h01
  have : (hi 1 : ℝ) < lo 0 := by exact_mod_cast of_decide_eq_true hd
  linarith [(hx 0).1, (hx 1).2]

lemma AH0_good (lo hi : Fin 2 → ℚ) (ha : AH0 lo hi = true) : Good rlo2 rhiIt CH0 lo hi := by
  intro hR x hx h01
  obtain ⟨⟨a0, -, b0⟩, ⟨a1, -, b1⟩⟩ := root_bounds lo hi 0 0 (23/20) (23/20) hR
  push_cast at a0 a1 b0 b1
  have hc := decide_cast ha
  push_cast at hc
  rw [Dat.c_L, c_gp0'] at hc
  have hxI : x 0 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith [(hx 0).1], by linarith [(hx 0).2]⟩
  have hyI : x 1 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith [(hx 1).1], by linarith [(hx 1).2]⟩
  have t := taylorI_le (x 0) (x 1) hxI hyI
  have hΔ : 0 ≤ x 1 - x 0 := by linarith
  have hsq : (x 1 - x 0) ^ 2 ≤ ((hi 1 : ℝ) - lo 0) * (x 1 - x 0) := by
    have : x 1 - x 0 ≤ (hi 1 : ℝ) - lo 0 := by linarith [(hx 0).1, (hx 1).2]
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hc hΔ
  nlinarith

lemma PH0_good (lo hi : Fin 2 → ℚ) (r r' : List ℕ) (hp : PH0 lo hi r = some r') :
    Good rlo2 rhiIt CH0 lo hi := by
  intro hR x hx h01
  obtain ⟨⟨a0, -, b0⟩, ⟨a1, -, b1⟩⟩ := root_bounds lo hi 0 0 (23/20) (23/20) hR
  push_cast at a0 a1 b0 b1
  cases r with
  | nil => simp [PH0] at hp
  | cons k r =>
    simp only [PH0] at hp
    by_cases hb : PH0B lo hi (kq k) = true
    · set κ := kq k
      have hxI : x 0 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith [(hx 0).1], by linarith [(hx 0).2]⟩
      have hyI : x 1 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith [(hx 1).1], by linarith [(hx 1).2]⟩
      have e1 := maxPW_sound _ (fun y => ((1:ℚ):ℝ) * gI y - (κ:ℝ) * y) (T1_sound _ _) (lo 1) (hi 1)
        (x 1) (hx 1).1 (hx 1).2 hyI.1 hyI.2
      have eA := maxPW_sound _ (Hf (lo 1) κ) (TH_sound _ _) (lo 0) (hi 0) (x 0) (hx 0).1 (hx 0).2
        hxI.1 hxI.2
      have eB := maxPW_sound _ (Hf (hi 1) κ) (TH_sound _ _) (lo 0) (hi 0) (x 0) (hx 0).1 (hx 0).2
        hxI.1 hxI.2
      try simp only at e1
      push_cast at e1
      have hc : ((maxPW (T1 1 κ) (lo 1) (hi 1) + max (maxPW (TH (lo 1) κ) (lo 0) (hi 0))
          (maxPW (TH (hi 1) κ) (lo 0) (hi 0)) : ℚ) : ℝ) ≤ ((0:ℚ):ℝ) := by
        exact_mod_cast of_decide_eq_true hb
      rw [Rat.cast_add, Rat.cast_max, Rat.cast_zero] at hc
      have eH : ∀ ye : ℝ, Hf ye κ (x 0) = -gI (x 0) + gdI (x 0) * x 0 + ((gp0:ℚ):ℝ) * x 0 +
          ((κ:ℝ) - gdI (x 0) - ((gp0:ℚ):ℝ)) * ye := by
        intro ye; unfold Hf; ring
      have hA : Hf (x 1) κ (x 0) ≤ max (Hf (lo 1) κ (x 0)) (Hf (hi 1) κ (x 0)) := by
        rw [eH, eH, eH]; exact affine_max _ _ _ _ _ (hx 1).1 (hx 1).2
      have hm := max_le_max eA eB
      have hxv : Hf (x 1) κ (x 0) = (κ:ℝ) * x 1 - gI (x 0) - gdI (x 0) * (x 1 - x 0) -
          ((gp0:ℚ):ℝ) * (x 1 - x 0) := rfl
      rw [← c_gp0']
      linarith
    · simp [hb] at hp

theorem H0_of_walk (f : ℕ) (toks : List ℕ) (hw : walk DH0 AH0 PH0 f rlo2 rhiIt toks = some []) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 23/20 →
      gI y - gI x - gdI x * (y - x) ≤ (((Dat.gam : ℚ) : ℝ) - ((Dat.del0 : ℚ) : ℝ)) * (y - x) := by
  intro x y h0 h01 h1
  have := walk_good DH0 AH0 PH0 rlo2 rhiIt CH0 DH0_good AH0_good PH0_good f toks [] hw
    (by intro i; fin_cases i <;> simp [rlo2, rhiIt] <;> norm_num) ![x, y]
    (by
      intro i; fin_cases i
      · simp [rlo2, rhiIt]; constructor <;> linarith
      · simp [rlo2, rhiIt]; constructor <;> linarith)
  simpa using this h01

end WMain.Chk
