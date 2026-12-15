/-
rdu:wmain, family II (two values `(x₀, B)`, band level `s ∈ [0, p]`): box checks and soundness.
-/
import WFamIt

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain.Chk
open WMain

/-- `F` of the two-value list `(x₀, B)` with band level `s` -/
noncomputable def FII (x0 s : ℝ) : ℝ :=
  (1 - s) * gI x0 + s * gI (23/20) - gI ((1 - s) * x0 + s * (23/20)) -
    (((Dat.gam : ℚ) : ℝ) * s + 1/100 * s ^ 2) * (23/20 - x0)

def CII (x : Fin 2 → ℝ) : Prop :=
  FII (x 0) (x 1) + ((Dat.del : ℚ) : ℝ) * x 1 * (23/20 - x 0) ≤ 0

def rhiII : Fin 2 → ℚ := ![23/20, 1/10]

def DII (lo hi : Fin 2 → ℚ) : Bool := false
def AII (lo hi : Fin 2 → ℚ) : Bool :=
  decide (Rb (lo 0) (hi 0) + Dat.Lq / 2 * hi 1 * (Dat.Bq - lo 0) ≤ 0)
def EII (lo0 hi0 κ se : ℚ) : ℚ :=
  maxPW (T1 (1 - se) ((1 - se) * κ - gp * se)) lo0 hi0 + se * (Dat.gB - κ * Dat.Bq - gp * Dat.Bq)
def PIIB (lo hi : Fin 2 → ℚ) (κ : ℚ) : Bool :=
  decide (max (EII (lo 0) (hi 0) κ (lo 1)) (EII (lo 0) (hi 0) κ (hi 1)) +
    maxPW (T1 (-1) (-κ)) ((1 - lo 1) * lo 0 + lo 1 * Dat.Bq) ((1 - hi 1) * hi 0 + hi 1 * Dat.Bq) ≤ 0)
def PII (lo hi : Fin 2 → ℚ) : List ℕ → Option (List ℕ)
  | k :: r => if PIIB lo hi (kq k) then some r else none
  | [] => none


lemma II_A_real' (lo0 hi0 : ℚ) (x0 s s1 : ℝ) (l0 : (lo0 : ℝ) ≤ x0) (u0 : x0 ≤ (hi0 : ℝ))
    (z0 : 0 ≤ (lo0 : ℝ)) (B0 : (hi0 : ℝ) ≤ 23/20) (hs0 : 0 ≤ s) (hs1 : s ≤ s1) (Bs : s1 ≤ 1/10)
    (hc : ((Rb lo0 hi0 : ℚ) : ℝ) + 30 * s1 * (23/20 - lo0) ≤ 0) :
    FII x0 s + ((Dat.del : ℚ) : ℝ) * s * (23/20 - x0) ≤ 0 := by
  have hx0 : x0 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith, by linarith⟩
  have hs1' : s ≤ 1 := by linarith
  have hμ : (1 - s) * x0 + s * (23/20) ∈ Set.Icc (0:ℝ) (23/20) := by
    constructor <;> nlinarith
  have t := taylorI_ge x0 ((1 - s) * x0 + s * (23/20)) hx0 hμ
  rw [show (1 - s) * x0 + s * (23/20) - x0 = s * (23/20 - x0) by ring] at t
  have hR := Rb_sound lo0 hi0 x0 l0 u0 z0 B0
  set R := ((Rb lo0 hi0 : ℚ) : ℝ)
  have hw : 0 ≤ 23/20 - x0 := by linarith
  have hsw : 0 ≤ s * (23/20 - x0) := mul_nonneg hs0 hw
  have h30 : 30 * s * (23/20 - x0) ≤ 30 * s1 * (23/20 - lo0) := by
    have : s * (23/20 - x0) ≤ s1 * (23/20 - lo0) :=
      mul_le_mul hs1 (by linarith) hw (by linarith)
    linarith
  have hneg : s * (23/20 - x0) * (R + 30 * s * (23/20 - x0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsw (by linarith)
  have hP := mul_le_mul_of_nonneg_left hR hs0
  have hη : 0 ≤ 1/100 * s ^ 2 * (23/20 - x0) := by positivity
  unfold FII
  unfold Psi at hP
  rw [c_gp] at hP
  rw [Dat.c_gam, Dat.c_del]
  nlinarith [t, hP, hneg, hη]

lemma AII_good (lo hi : Fin 2 → ℚ) (ha : AII lo hi = true) : Good rlo2 rhiII CII lo hi := by
  intro hR x hx
  obtain ⟨⟨a0, -, b0⟩, ⟨a1, -, b1⟩⟩ := root_bounds lo hi 0 0 (23/20) (1/10) hR
  push_cast at a0 a1 b0 b1
  have hc := decide_cast ha
  push_cast at hc
  rw [Dat.c_L, Dat.c_B] at hc
  exact II_A_real' (lo 0) (hi 0) (x 0) (x 1) (hi 1) (hx 0).1 (hx 0).2 a0 b0
    (by linarith [(hx 1).1]) (hx 1).2 b1 (by linarith)

lemma II_P_real (lo0 hi0 s0 s1 κ : ℚ) (x0 s : ℝ)
    (hP : decide (max (EII lo0 hi0 κ s0) (EII lo0 hi0 κ s1) +
      maxPW (T1 (-1) (-κ)) ((1 - s0) * lo0 + s0 * Dat.Bq) ((1 - s1) * hi0 + s1 * Dat.Bq) ≤ 0) = true)
    (l0 : (lo0 : ℝ) ≤ x0) (u0 : x0 ≤ (hi0 : ℝ)) (ls : (s0 : ℝ) ≤ s) (us : s ≤ (s1 : ℝ))
    (z0 : 0 ≤ (lo0 : ℝ)) (zs : 0 ≤ (s0 : ℝ)) (B0 : (hi0 : ℝ) ≤ 23/20) (Bs : (s1 : ℝ) ≤ 1/10) :
    FII x0 s + ((Dat.del : ℚ) : ℝ) * s * (23/20 - x0) ≤ 0 := by
  have hx0 : x0 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith, by linarith⟩
  have hB : ((Dat.Bq : ℚ) : ℝ) = 23/20 := Dat.c_B
  have gpv := c_gp
  -- the affine function of the level
  set φ : ℝ → ℝ := fun se => (1 - se) * gI x0 - ((1 - se) * (κ:ℝ) - ((gp:ℚ):ℝ) * se) * x0 +
    se * (gI (23/20) - (κ:ℝ) * (23/20) - ((gp:ℚ):ℝ) * (23/20)) with hφ
  have hE : ∀ se : ℚ, φ se ≤ ((EII lo0 hi0 κ se : ℚ) : ℝ) := by
    intro se
    have e := maxPW_sound _ (fun y => ((1 - se : ℚ) : ℝ) * gI y - (((1 - se) * κ - gp * se : ℚ) : ℝ) * y)
      (T1_sound _ _) lo0 hi0 x0 l0 u0 hx0.1 hx0.2
    try simp only at e
    unfold EII
    push_cast at e ⊢
    rw [hB, c_gB]
    simp only [hφ]
    linarith
  have haff : φ s ≤ max (φ s0) (φ s1) := by
    have h := affine_max (gI x0 - (κ:ℝ) * x0)
      (-gI x0 + (κ:ℝ) * x0 + ((gp:ℚ):ℝ) * x0 + gI (23/20) - (κ:ℝ) * (23/20) - ((gp:ℚ):ℝ) * (23/20))
      s s0 s1 ls us
    have e : ∀ t : ℝ, φ t = gI x0 - (κ:ℝ) * x0 + (-gI x0 + (κ:ℝ) * x0 + ((gp:ℚ):ℝ) * x0 +
        gI (23/20) - (κ:ℝ) * (23/20) - ((gp:ℚ):ℝ) * (23/20)) * t := by
      intro t; simp only [hφ]; ring
    rw [e s, e s0, e s1]; exact h
  have hmax : max (φ s0) (φ s1) ≤ max ((EII lo0 hi0 κ s0 : ℚ) : ℝ) ((EII lo0 hi0 κ s1 : ℚ) : ℝ) :=
    max_le_max (hE s0) (hE s1)
  have hμ1 : (((1 - s0) * lo0 + s0 * Dat.Bq : ℚ) : ℝ) ≤ (1 - s) * x0 + s * (23/20) := by
    push_cast; rw [hB]; nlinarith
  have hμ2 : (1 - s) * x0 + s * (23/20) ≤ (((1 - s1) * hi0 + s1 * Dat.Bq : ℚ) : ℝ) := by
    push_cast; rw [hB]; nlinarith
  have e3 := maxPW_sound _ (fun y => ((-1 : ℚ) : ℝ) * gI y - ((-κ : ℚ) : ℝ) * y) (T1_sound _ _) _ _
    ((1 - s) * x0 + s * (23/20)) hμ1 hμ2 (by nlinarith) (by nlinarith)
  try simp only at e3
  push_cast at e3
  have hc := decide_cast hP
  rw [Rat.cast_add, Rat.cast_max, Rat.cast_zero] at hc
  have hη : 0 ≤ 1/100 * s ^ 2 * (23/20 - x0) := by
    have : 0 ≤ 23/20 - x0 := by linarith
    positivity
  have key : FII x0 s + ((Dat.del : ℚ) : ℝ) * s * (23/20 - x0) + 1/100 * s ^ 2 * (23/20 - x0) =
      φ s + (-1 * gI ((1 - s) * x0 + s * (23/20)) - -(κ:ℝ) * ((1 - s) * x0 + s * (23/20))) := by
    simp only [hφ, FII]; rw [gpv, Dat.c_gam, Dat.c_del]; ring
  linarith

lemma PII_good (lo hi : Fin 2 → ℚ) (r r' : List ℕ) (hp : PII lo hi r = some r') :
    Good rlo2 rhiII CII lo hi := by
  intro hR x hx
  obtain ⟨⟨a0, -, b0⟩, ⟨a1, -, b1⟩⟩ := root_bounds lo hi 0 0 (23/20) (1/10) hR
  push_cast at a0 a1 b0 b1
  cases r with
  | nil => simp [PII] at hp
  | cons k r =>
    simp only [PII] at hp
    by_cases hb : PIIB lo hi (kq k) = true
    · exact II_P_real (lo 0) (hi 0) (lo 1) (hi 1) (kq k) (x 0) (x 1) hb (hx 0).1 (hx 0).2
        (hx 1).1 (hx 1).2 a0 a1 b0 b1
    · simp [hb] at hp

lemma DII_good (lo hi : Fin 2 → ℚ) (hd : DII lo hi = true) : Good rlo2 rhiII CII lo hi := by
  simp [DII] at hd

theorem II_of_walk (f : ℕ) (toks : List ℕ) (hw : walk DII AII PII f rlo2 rhiII toks = some []) :
    ∀ x0 s : ℝ, 0 ≤ x0 → x0 ≤ 23/20 → 0 ≤ s → s ≤ 1/10 →
      FII x0 s + ((Dat.del : ℚ) : ℝ) * s * (23/20 - x0) ≤ 0 := by
  intro x0 s h0 h1 h2 h3
  have := walk_good DII AII PII rlo2 rhiII CII DII_good AII_good PII_good f toks [] hw
    (by intro i; fin_cases i <;> simp [rlo2, rhiII] <;> norm_num) ![x0, s]
    (by
      intro i; fin_cases i
      · simp [rlo2, rhiII]; constructor <;> linarith
      · simp [rlo2, rhiII]; constructor <;> linarith)
  simpa [CII] using this

end WMain.Chk
