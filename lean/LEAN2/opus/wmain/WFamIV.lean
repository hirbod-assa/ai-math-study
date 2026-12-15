/-
rdu:wmain, family IV (three values `(x₀, x₁, B)`, levels `(t*, q)`, `q ∈ [0, p]`): box checks and
soundness.
-/
import WFamII

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain.Chk
open WMain

/-- `F` of the three-value list `(x₀, x₁, B)` with levels `(t*, q)` -/
noncomputable def FIV (x0 x1 q : ℝ) : ℝ :=
  7/10 * gI x0 + (3/10 - q) * gI x1 + q * gI (23/20) - gI (7/10 * x0 + (3/10 - q) * x1 + q * (23/20))
    - ((Dat.cs : ℚ) : ℝ) * (x1 - x0) - (((Dat.gam : ℚ) : ℝ) * q + 1/100 * q ^ 2) * (23/20 - x1)

def CIV (x : Fin 3 → ℝ) : Prop :=
  x 0 ≤ x 1 → FIV (x 0) (x 1) (x 2) +
    ((Dat.del : ℚ) : ℝ) * (3/10 * (x 1 - x 0) + x 2 * (23/20 - x 1)) ≤ 0

def rlo3 : Fin 3 → ℚ := ![0, 0, 0]
def rhiIV : Fin 3 → ℚ := ![23/20, 23/20, 1/10]

def DIV (lo hi : Fin 3 → ℚ) : Bool := decide (hi 1 < lo 0)
def AIV (lo hi : Fin 3 → ℚ) : Bool :=
  decide (Dat.Lq / 2 * Dat.ts * (1 - Dat.ts) * (hi 1 - lo 0) ≤ aI ∧
    Rb (lo 1) (hi 1) + Dat.Lq * (1 - Dat.ts) * (hi 1 - lo 0) + Dat.Lq / 2 * hi 2 * (Dat.Bq - lo 1) ≤ 0)
def EIV (lo0 hi0 lo1 hi1 κ ν qe : ℚ) : ℚ :=
  maxPW (T1 (1 - Dat.ts) ((1 - Dat.ts) * κ - aI + ν)) lo0 hi0 +
    maxPW (T1 (Dat.ts - qe) ((Dat.ts - qe) * κ + aI - gp * qe - ν)) lo1 hi1 +
    qe * (Dat.gB - κ * Dat.Bq - gp * Dat.Bq)
def PIVB (lo hi : Fin 3 → ℚ) (κ ν : ℚ) : Bool :=
  decide (0 ≤ ν ∧ max (EIV (lo 0) (hi 0) (lo 1) (hi 1) κ ν (lo 2)) (EIV (lo 0) (hi 0) (lo 1) (hi 1) κ ν (hi 2)) +
    maxPW (T1 (-1) (-κ)) ((1 - Dat.ts) * lo 0 + (Dat.ts - lo 2) * lo 1 + lo 2 * Dat.Bq)
      ((1 - Dat.ts) * hi 0 + (Dat.ts - hi 2) * hi 1 + hi 2 * Dat.Bq) ≤ 0)
def PIV (lo hi : Fin 3 → ℚ) : List ℕ → Option (List ℕ)
  | k :: n :: r => if PIVB lo hi (kq k) (kq n) then some r else none
  | _ => none

lemma root3 (lo hi : Fin 3 → ℚ) (hR : InRoot rlo3 rhiIV lo hi) :
    (0 ≤ (lo 0 : ℝ) ∧ (hi 0 : ℝ) ≤ 23/20) ∧ (0 ≤ (lo 1 : ℝ) ∧ (hi 1 : ℝ) ≤ 23/20) ∧
      (0 ≤ (lo 2 : ℝ) ∧ (hi 2 : ℝ) ≤ 1/10) := by
  have r0 := hR 0
  have r1 := hR 1
  have r2 := hR 2
  simp [rlo3, rhiIV] at r0 r1 r2
  refine ⟨⟨by exact_mod_cast r0.1, ?_⟩, ⟨by exact_mod_cast r1.1, ?_⟩, ⟨by exact_mod_cast r2.1, ?_⟩⟩
  · have h := r0.2.2
    have : (hi 0 : ℝ) ≤ ((23/20 : ℚ) : ℝ) := by exact_mod_cast h
    have e : ((23/20 : ℚ) : ℝ) = 23/20 := by norm_num
    linarith
  · have h := r1.2.2
    have : (hi 1 : ℝ) ≤ ((23/20 : ℚ) : ℝ) := by exact_mod_cast h
    have e : ((23/20 : ℚ) : ℝ) = 23/20 := by norm_num
    linarith
  · have h := r2.2.2
    have : (hi 2 : ℝ) ≤ ((10⁻¹ : ℚ) : ℝ) := by exact_mod_cast h
    have e : ((10⁻¹ : ℚ) : ℝ) = 1/10 := by norm_num
    linarith

lemma IV_A_real (lo1 hi1 : ℚ) (x0 x1 q D q1 : ℝ) (h0 : 0 ≤ x0) (h01 : x0 ≤ x1) (hD : x1 - x0 ≤ D)
    (l1 : (lo1 : ℝ) ≤ x1) (u1 : x1 ≤ (hi1 : ℝ)) (z1 : 0 ≤ (lo1 : ℝ)) (B1 : (hi1 : ℝ) ≤ 23/20)
    (hq0 : 0 ≤ q) (hq1 : q ≤ q1) (Bq1 : q1 ≤ 1/10)
    (hc1 : 30 * (3/10) * (1 - 3/10) * D ≤ ((aI : ℚ) : ℝ))
    (hc2 : ((Rb lo1 hi1 : ℚ) : ℝ) + 60 * (1 - 3/10) * D + 30 * q1 * (23/20 - lo1) ≤ 0) :
    FIV x0 x1 q + ((Dat.del : ℚ) : ℝ) * (3/10 * (x1 - x0) + q * (23/20 - x1)) ≤ 0 := by
  have hIt := It_A_real x0 x1 D h0 h01 (by linarith) hD hc1
  have hx1 : x1 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith, by linarith⟩
  have hm1 : 7/10 * x0 + 3/10 * x1 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith, by linarith⟩
  have hm : 7/10 * x0 + (3/10 - q) * x1 + q * (23/20) ∈ Set.Icc (0:ℝ) (23/20) := by
    constructor <;> nlinarith
  have t := taylorI_ge (7/10 * x0 + 3/10 * x1) (7/10 * x0 + (3/10 - q) * x1 + q * (23/20)) hm1 hm
  rw [show 7/10 * x0 + (3/10 - q) * x1 + q * (23/20) - (7/10 * x0 + 3/10 * x1) = q * (23/20 - x1)
    by ring] at t
  have hlip := gdI_lip x1 hx1 (7/10 * x0 + 3/10 * x1) hm1
  rw [Dat.c_L, abs_of_nonneg (show (0:ℝ) ≤ x1 - (7/10 * x0 + 3/10 * x1) by linarith)] at hlip
  have lipf : gdI x1 - gdI (7/10 * x0 + 3/10 * x1) ≤ 60 * (7/10) * (x1 - x0) := by
    have := le_abs_self (gdI x1 - gdI (7/10 * x0 + 3/10 * x1)); linarith
  have hw : 0 ≤ 23/20 - x1 := by linarith
  have hqw : 0 ≤ q * (23/20 - x1) := mul_nonneg hq0 hw
  have f3 := mul_le_mul_of_nonneg_right lipf hqw
  have hR := Rb_sound lo1 hi1 x1 l1 u1 z1 B1
  have f1 := mul_le_mul_of_nonneg_left hR hq0
  set R := ((Rb lo1 hi1 : ℚ) : ℝ)
  have h30 : 30 * q * (23/20 - x1) ≤ 30 * q1 * (23/20 - lo1) := by
    have : q * (23/20 - x1) ≤ q1 * (23/20 - lo1) := mul_le_mul hq1 (by linarith) hw (by linarith)
    linarith
  have f4 : q * (23/20 - x1) * (R + 42 * (x1 - x0) + 30 * q * (23/20 - x1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hqw (by nlinarith)
  have f5 : 0 ≤ 1/100 * q ^ 2 * (23/20 - x1) := by positivity
  unfold FIV
  unfold FIt at hIt
  unfold Psi at f1
  rw [c_gp] at f1
  rw [Dat.c_cs, Dat.c_del] at hIt ⊢
  rw [Dat.c_gam]
  nlinarith [hIt, t, f1, f3, f4, f5]

lemma AIV_good (lo hi : Fin 3 → ℚ) (ha : AIV lo hi = true) : Good rlo3 rhiIV CIV lo hi := by
  intro hR x hx h01
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := root3 lo hi hR
  have hc := of_decide_eq_true ha
  obtain ⟨hc1, hc2⟩ := hc
  have hc1' : ((Dat.Lq / 2 * Dat.ts * (1 - Dat.ts) * (hi 1 - lo 0) : ℚ) : ℝ) ≤ ((aI : ℚ) : ℝ) := by
    exact_mod_cast hc1
  have hc2' : ((Rb (lo 1) (hi 1) + Dat.Lq * (1 - Dat.ts) * (hi 1 - lo 0) +
      Dat.Lq / 2 * hi 2 * (Dat.Bq - lo 1) : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) := by exact_mod_cast hc2
  push_cast at hc1' hc2'
  rw [Dat.c_L, Dat.c_ts] at hc1' hc2'
  rw [Dat.c_B] at hc2'
  exact IV_A_real (lo 1) (hi 1) (x 0) (x 1) (x 2) ((hi 1 : ℝ) - lo 0) (hi 2)
    (by linarith [(hx 0).1]) h01 (by linarith [(hx 0).1, (hx 1).2]) (hx 1).1 (hx 1).2 a1 b1
    (by linarith [(hx 2).1]) (hx 2).2 b2 (by linarith) (by linarith)

lemma IV_P_real (lo0 hi0 lo1 hi1 q0 q1 κ ν : ℚ) (x0 x1 q : ℝ)
    (hP : decide (0 ≤ ν ∧ max (EIV lo0 hi0 lo1 hi1 κ ν q0) (EIV lo0 hi0 lo1 hi1 κ ν q1) +
      maxPW (T1 (-1) (-κ)) ((1 - Dat.ts) * lo0 + (Dat.ts - q0) * lo1 + q0 * Dat.Bq)
        ((1 - Dat.ts) * hi0 + (Dat.ts - q1) * hi1 + q1 * Dat.Bq) ≤ 0) = true)
    (l0 : (lo0 : ℝ) ≤ x0) (u0 : x0 ≤ (hi0 : ℝ)) (l1 : (lo1 : ℝ) ≤ x1) (u1 : x1 ≤ (hi1 : ℝ))
    (lq : (q0 : ℝ) ≤ q) (uq : q ≤ (q1 : ℝ)) (z0 : 0 ≤ (lo0 : ℝ)) (z1 : 0 ≤ (lo1 : ℝ))
    (zq : 0 ≤ (q0 : ℝ)) (B0 : (hi0 : ℝ) ≤ 23/20) (B1 : (hi1 : ℝ) ≤ 23/20) (Bq : (q1 : ℝ) ≤ 1/10)
    (h01 : x0 ≤ x1) :
    FIV x0 x1 q + ((Dat.del : ℚ) : ℝ) * (3/10 * (x1 - x0) + q * (23/20 - x1)) ≤ 0 := by
  obtain ⟨hν, hP2⟩ := of_decide_eq_true hP
  have hν' : (0:ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hx0 : x0 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith, by linarith⟩
  have hx1 : x1 ∈ Set.Icc (0:ℝ) (23/20) := ⟨by linarith, by linarith⟩
  have hB : ((Dat.Bq : ℚ) : ℝ) = 23/20 := Dat.c_B
  have hts : ((Dat.ts : ℚ) : ℝ) = 3/10 := Dat.c_ts
  set φ : ℝ → ℝ := fun qe => (7/10 * gI x0 - (7/10 * (κ:ℝ) - ((aI:ℚ):ℝ) + ν) * x0) +
    ((3/10 - qe) * gI x1 - ((3/10 - qe) * (κ:ℝ) + ((aI:ℚ):ℝ) - ((gp:ℚ):ℝ) * qe - ν) * x1) +
    qe * (gI (23/20) - (κ:ℝ) * (23/20) - ((gp:ℚ):ℝ) * (23/20)) with hφ
  have hE : ∀ qe : ℚ, φ qe ≤ ((EIV lo0 hi0 lo1 hi1 κ ν qe : ℚ) : ℝ) := by
    intro qe
    have e0 := maxPW_sound _ (fun y => ((1 - Dat.ts : ℚ) : ℝ) * gI y -
      (((1 - Dat.ts) * κ - aI + ν : ℚ) : ℝ) * y) (T1_sound _ _) lo0 hi0 x0 l0 u0 hx0.1 hx0.2
    have e1 := maxPW_sound _ (fun y => ((Dat.ts - qe : ℚ) : ℝ) * gI y -
      (((Dat.ts - qe) * κ + aI - gp * qe - ν : ℚ) : ℝ) * y) (T1_sound _ _) lo1 hi1 x1 l1 u1 hx1.1 hx1.2
    try simp only at e0 e1
    unfold EIV
    push_cast at e0 e1 ⊢
    rw [hB, c_gB]
    rw [hts] at e0 e1
    simp only [hφ]
    linarith
  have haff : φ q ≤ max (φ q0) (φ q1) := by
    have e : ∀ t : ℝ, φ t = (7/10 * gI x0 - (7/10 * (κ:ℝ) - ((aI:ℚ):ℝ) + ν) * x0 + 3/10 * gI x1 -
        (3/10 * (κ:ℝ) + ((aI:ℚ):ℝ) - ν) * x1) + (-gI x1 + (κ:ℝ) * x1 + ((gp:ℚ):ℝ) * x1 + gI (23/20)
        - (κ:ℝ) * (23/20) - ((gp:ℚ):ℝ) * (23/20)) * t := by
      intro t; simp only [hφ]; ring
    rw [e q, e q0, e q1]; exact affine_max _ _ q q0 q1 lq uq
  have hmax := max_le_max (hE q0) (hE q1)
  have p1 : 0 ≤ (3/10 - q) * (x1 - lo1) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (q - q0) * (23/20 - lo1) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ (3/10 - q) * (hi1 - x1) := mul_nonneg (by linarith) (by linarith)
  have p4 : 0 ≤ (q1 - q) * (23/20 - hi1) := mul_nonneg (by linarith) (by linarith)
  have hμ1 : (((1 - Dat.ts) * lo0 + (Dat.ts - q0) * lo1 + q0 * Dat.Bq : ℚ) : ℝ) ≤
      7/10 * x0 + (3/10 - q) * x1 + q * (23/20) := by
    push_cast; rw [hts, hB]; nlinarith
  have hμ2 : 7/10 * x0 + (3/10 - q) * x1 + q * (23/20) ≤
      (((1 - Dat.ts) * hi0 + (Dat.ts - q1) * hi1 + q1 * Dat.Bq : ℚ) : ℝ) := by
    push_cast; rw [hts, hB]; nlinarith
  have e3 := maxPW_sound _ (fun y => ((-1 : ℚ) : ℝ) * gI y - ((-κ : ℚ) : ℝ) * y) (T1_sound _ _) _ _
    (7/10 * x0 + (3/10 - q) * x1 + q * (23/20)) hμ1 hμ2 (by nlinarith) (by nlinarith)
  try simp only at e3
  push_cast at e3
  have hc : ((max (EIV lo0 hi0 lo1 hi1 κ ν q0) (EIV lo0 hi0 lo1 hi1 κ ν q1) +
      maxPW (T1 (-1) (-κ)) ((1 - Dat.ts) * lo0 + (Dat.ts - q0) * lo1 + q0 * Dat.Bq)
        ((1 - Dat.ts) * hi0 + (Dat.ts - q1) * hi1 + q1 * Dat.Bq) : ℚ) : ℝ) ≤ ((0:ℚ) : ℝ) := by
    exact_mod_cast hP2
  rw [Rat.cast_add, Rat.cast_max, Rat.cast_zero] at hc
  have hη : 0 ≤ 1/100 * q ^ 2 * (23/20 - x1) := by
    have : 0 ≤ 23/20 - x1 := by linarith
    positivity
  have hνx : 0 ≤ (ν:ℝ) * (x1 - x0) := mul_nonneg hν' (by linarith)
  have key : FIV x0 x1 q + ((Dat.del : ℚ) : ℝ) * (3/10 * (x1 - x0) + q * (23/20 - x1)) +
      (ν:ℝ) * (x1 - x0) + 1/100 * q ^ 2 * (23/20 - x1) =
      φ q + (-1 * gI (7/10 * x0 + (3/10 - q) * x1 + q * (23/20)) -
        -(κ:ℝ) * (7/10 * x0 + (3/10 - q) * x1 + q * (23/20))) := by
    simp only [hφ, FIV]; rw [c_aI, c_gp, Dat.c_gam, Dat.c_del, Dat.c_cs]; ring
  linarith

lemma PIV_good (lo hi : Fin 3 → ℚ) (r r' : List ℕ) (hp : PIV lo hi r = some r') :
    Good rlo3 rhiIV CIV lo hi := by
  intro hR x hx h01
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := root3 lo hi hR
  match r, hp with
  | k :: n :: r, hp =>
    simp only [PIV] at hp
    by_cases hb : PIVB lo hi (kq k) (kq n) = true
    · exact IV_P_real (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (kq k) (kq n) (x 0) (x 1) (x 2) hb
        (hx 0).1 (hx 0).2 (hx 1).1 (hx 1).2 (hx 2).1 (hx 2).2 a0 a1 a2 b0 b1 b2 h01
    · simp [hb] at hp
  | [], hp => simp [PIV] at hp
  | [_], hp => simp [PIV] at hp

lemma DIV_good (lo hi : Fin 3 → ℚ) (hd : DIV lo hi = true) : Good rlo3 rhiIV CIV lo hi := by
  intro hR x hx h01
  have : (hi 1 : ℝ) < lo 0 := by exact_mod_cast of_decide_eq_true hd
  linarith [(hx 0).1, (hx 1).2]

theorem IV_of_walk (f : ℕ) (toks : List ℕ) (hw : walk DIV AIV PIV f rlo3 rhiIV toks = some []) :
    ∀ x0 x1 q : ℝ, 0 ≤ x0 → x0 ≤ x1 → x1 ≤ 23/20 → 0 ≤ q → q ≤ 1/10 →
      FIV x0 x1 q + ((Dat.del : ℚ) : ℝ) * (3/10 * (x1 - x0) + q * (23/20 - x1)) ≤ 0 := by
  intro x0 x1 q h0 h01 h1 h2 h3
  have := walk_good DIV AIV PIV rlo3 rhiIV CIV DIV_good AIV_good PIV_good f toks [] hw
    (by intro i; fin_cases i <;> simp [rlo3, rhiIV] <;> norm_num) ![x0, x1, q]
    (by
      intro i; fin_cases i
      · simp [rlo3, rhiIV]; constructor <;> linarith
      · simp [rlo3, rhiIV]; constructor <;> linarith
      · simp [rlo3, rhiIV]; constructor <;> linarith)
  simpa using this h01

end WMain.Chk
