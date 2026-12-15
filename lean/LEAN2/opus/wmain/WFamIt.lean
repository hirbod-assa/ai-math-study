/-
rdu:wmain, family I(t*) (two values, level `t* = 3/10`; it also covers family II at level t*,
`x₁ = B`): box checks and their soundness.
-/
import WFamBase

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain.Chk
open WMain

/-- `F` of the two-value list `(x₀, x₁)` with level `t*` -/
noncomputable def FIt (x0 x1 : ℝ) : ℝ :=
  7/10 * gI x0 + 3/10 * gI x1 - gI (7/10 * x0 + 3/10 * x1) - ((Dat.cs : ℚ) : ℝ) * (x1 - x0)

def CIt (x : Fin 2 → ℝ) : Prop :=
  x 0 ≤ x 1 → FIt (x 0) (x 1) + ((Dat.del : ℚ) : ℝ) * (3/10) * (x 1 - x 0) ≤ 0

def rlo2 : Fin 2 → ℚ := ![0, 0]
def rhiIt : Fin 2 → ℚ := ![23/20, 23/20]

def DIt (lo hi : Fin 2 → ℚ) : Bool := decide (hi 1 < lo 0)
def AIt (lo hi : Fin 2 → ℚ) : Bool :=
  decide (Dat.Lq / 2 * Dat.ts * (1 - Dat.ts) * (hi 1 - lo 0) ≤ aI)
def PItB (lo hi : Fin 2 → ℚ) (κ : ℚ) : Bool :=
  decide (maxPW (T1 (1 - Dat.ts) ((1 - Dat.ts) * κ - aI)) (lo 0) (hi 0) +
    maxPW (T1 Dat.ts (Dat.ts * κ + aI)) (lo 1) (hi 1) +
    maxPW (T1 (-1) (-κ)) ((1 - Dat.ts) * lo 0 + Dat.ts * lo 1) ((1 - Dat.ts) * hi 0 + Dat.ts * hi 1)
    ≤ 0)
def PIt (lo hi : Fin 2 → ℚ) : List ℕ → Option (List ℕ)
  | k :: r => if PItB lo hi (kq k) then some r else none
  | [] => none

lemma root_bounds (lo hi : Fin 2 → ℚ) (a0 a1 b0 b1 : ℚ)
    (hR : InRoot ![a0, a1] ![b0, b1] lo hi) :
    ((a0 : ℝ) ≤ lo 0 ∧ (lo 0 : ℝ) ≤ hi 0 ∧ (hi 0 : ℝ) ≤ b0) ∧
      ((a1 : ℝ) ≤ lo 1 ∧ (lo 1 : ℝ) ≤ hi 1 ∧ (hi 1 : ℝ) ≤ b1) := by
  have r0 := hR 0
  have r1 := hR 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at r0 r1
  exact ⟨⟨by exact_mod_cast r0.1, by exact_mod_cast r0.2.1, by exact_mod_cast r0.2.2⟩,
    ⟨by exact_mod_cast r1.1, by exact_mod_cast r1.2.1, by exact_mod_cast r1.2.2⟩⟩

/-- analytic bound for nearly degenerate pairs -/
lemma It_A_real (x0 x1 D : ℝ) (h0 : 0 ≤ x0) (h01 : x0 ≤ x1) (h1 : x1 ≤ 23/20) (hD : x1 - x0 ≤ D)
    (hc : 30 * (3/10) * (1 - 3/10) * D ≤ ((aI : ℚ) : ℝ)) :
    FIt x0 x1 + ((Dat.del : ℚ) : ℝ) * (3/10) * (x1 - x0) ≤ 0 := by
  unfold FIt
  rw [Dat.c_cs, Dat.c_del]
  rw [c_aI] at hc
  have hx0 : x0 ∈ Set.Icc (0:ℝ) (23/20) := ⟨h0, by linarith⟩
  have hx1 : x1 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith, h1⟩
  have hμ : 7/10 * x0 + 3/10 * x1 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith, by linarith⟩
  have t1 := taylorI_le (7/10 * x0 + 3/10 * x1) x0 hμ hx0
  have t2 := taylorI_le (7/10 * x0 + 3/10 * x1) x1 hμ hx1
  have hΔ : 0 ≤ x1 - x0 := by linarith
  have hsq : (x1 - x0) ^ 2 ≤ D * (x1 - x0) := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hc hΔ
  nlinarith [t1, t2, hsq, hm]

lemma DIt_good (lo hi : Fin 2 → ℚ) (hd : DIt lo hi = true) : Good rlo2 rhiIt CIt lo hi := by
  intro hR x hx h01
  have : (hi 1 : ℝ) < lo 0 := by exact_mod_cast of_decide_eq_true hd
  linarith [(hx 0).1, (hx 1).2]

lemma AIt_good (lo hi : Fin 2 → ℚ) (ha : AIt lo hi = true) : Good rlo2 rhiIt CIt lo hi := by
  intro hR x hx h01
  obtain ⟨⟨a0, -, b0⟩, ⟨a1, -, b1⟩⟩ := root_bounds lo hi 0 0 (23/20) (23/20) hR
  have hc := decide_cast ha
  push_cast at hc
  rw [Dat.c_L, Dat.c_ts] at hc
  push_cast at a0 a1 b0 b1
  apply It_A_real (x 0) (x 1) ((hi 1 : ℝ) - lo 0) (by linarith [(hx 0).1]) h01
    (by linarith [(hx 1).2]) (by linarith [(hx 0).1, (hx 1).2])
  linarith

lemma It_P_real (lo0 hi0 lo1 hi1 κ : ℚ) (x0 x1 : ℝ)
    (hP : decide (maxPW (T1 (1 - Dat.ts) ((1 - Dat.ts) * κ - aI)) lo0 hi0 +
      maxPW (T1 Dat.ts (Dat.ts * κ + aI)) lo1 hi1 +
      maxPW (T1 (-1) (-κ)) ((1 - Dat.ts) * lo0 + Dat.ts * lo1) ((1 - Dat.ts) * hi0 + Dat.ts * hi1)
      ≤ 0) = true)
    (l0 : (lo0 : ℝ) ≤ x0) (u0 : x0 ≤ (hi0 : ℝ)) (l1 : (lo1 : ℝ) ≤ x1) (u1 : x1 ≤ (hi1 : ℝ))
    (z0 : 0 ≤ (lo0 : ℝ)) (z1 : 0 ≤ (lo1 : ℝ)) (B0 : (hi0 : ℝ) ≤ 23/20) (B1 : (hi1 : ℝ) ≤ 23/20) :
    FIt x0 x1 + ((Dat.del : ℚ) : ℝ) * (3/10) * (x1 - x0) ≤ 0 := by
  have e1 := maxPW_sound _ (fun y => ((1 - Dat.ts : ℚ) : ℝ) * gI y - (((1 - Dat.ts) * κ - aI : ℚ) : ℝ) * y)
    (T1_sound _ _) lo0 hi0 x0 l0 u0 (by linarith) (by linarith)
  have e2 := maxPW_sound _ (fun y => ((Dat.ts : ℚ) : ℝ) * gI y - ((Dat.ts * κ + aI : ℚ) : ℝ) * y)
    (T1_sound _ _) lo1 hi1 x1 l1 u1 (by linarith) (by linarith)
  have hts : ((Dat.ts : ℚ) : ℝ) = 3/10 := Dat.c_ts
  have e3 := maxPW_sound _ (fun y => ((-1 : ℚ) : ℝ) * gI y - ((-κ : ℚ) : ℝ) * y)
    (T1_sound _ _) ((1 - Dat.ts) * lo0 + Dat.ts * lo1) ((1 - Dat.ts) * hi0 + Dat.ts * hi1)
    (7/10 * x0 + 3/10 * x1) (by push_cast; rw [hts]; linarith) (by push_cast; rw [hts]; linarith)
    (by linarith) (by linarith)
  have hc := decide_cast hP
  try simp only at e1 e2 e3
  push_cast at e1 e2 e3 hc
  rw [hts, c_aI] at e1 e2
  unfold FIt
  rw [Dat.c_cs, Dat.c_del]
  linarith

lemma PIt_good (lo hi : Fin 2 → ℚ) (r r' : List ℕ) (hp : PIt lo hi r = some r') :
    Good rlo2 rhiIt CIt lo hi := by
  intro hR x hx h01
  obtain ⟨⟨a0, -, b0⟩, ⟨a1, -, b1⟩⟩ := root_bounds lo hi 0 0 (23/20) (23/20) hR
  push_cast at a0 a1 b0 b1
  cases r with
  | nil => simp [PIt] at hp
  | cons k r =>
    simp only [PIt] at hp
    by_cases hb : PItB lo hi (kq k) = true
    · exact It_P_real (lo 0) (hi 0) (lo 1) (hi 1) (kq k) (x 0) (x 1) hb (hx 0).1 (hx 0).2
        (hx 1).1 (hx 1).2 a0 a1 b0 b1
    · simp [hb] at hp

theorem It_of_walk (f : ℕ) (toks : List ℕ) (hw : walk DIt AIt PIt f rlo2 rhiIt toks = some []) :
    ∀ x0 x1 : ℝ, 0 ≤ x0 → x0 ≤ x1 → x1 ≤ 23/20 →
      FIt x0 x1 + ((Dat.del : ℚ) : ℝ) * (3/10) * (x1 - x0) ≤ 0 := by
  intro x0 x1 h0 h01 h1
  have := walk_good DIt AIt PIt rlo2 rhiIt CIt DIt_good AIt_good PIt_good f toks [] hw
    (by intro i; fin_cases i <;> simp [rlo2, rhiIt] <;> norm_num) ![x0, x1]
    (by
      intro i; fin_cases i
      · simp [rlo2, rhiIt]; constructor <;> linarith
      · simp [rlo2, rhiIt]; constructor <;> linarith)
  simpa using this h01

end WMain.Chk
