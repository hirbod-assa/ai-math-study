import DegPath
import DegShift
import DegReg

/-!
# rm:prud:deg, "if" (Proposition rmP:prud:ifprop): the profile condition `CondG` gives `≤_n`-consistency

* `core_refined_n` : lattice variables on a grid `gz a w0 i`, `i ≤ Kp`, with the moment conditions
  `m_j(a) ≥ 0` (`j = 1,…,n-1`) and `Π_X ≤ Π_Y` (stop-loss of order `n-1` at all levels): refine the
  grid to spacing `w0/r²`, `δ = w0/r`, apply `regularise_n` and `path_bound_n`:
  `ρ X ≤ ρ Y + C/r` for all `r ≥ 2n`.
* `lattice_case_n` : lattice variables with `Π_X ≤ Π_Y`; truncation at the top atom of `Y`, and the
  polynomial shift of the origin (`shift_moments`, rm.tex Lemma rmP:prud:shift).
* `bdd_case_n` : bounded variables (`⌊kX⌋/k ≤ X`, `Y ≤ ⌈kY⌉/k`).
* `condG_cons_n` : law-invariant, monotone, cash-additive `ρ` on an atomless space with `CondG`
  is `≤_n`-consistent (`n ≥ 3`; convexity of `ρ` is not used).
-/

open MeasureTheory Set Filter Finset RmPrudP2 RmPrudQ RmMain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

theorem le_of_forall_nat_div' {x y C : ℝ} (r0 : ℕ) (hC : 0 ≤ C)
    (h : ∀ r : ℕ, r0 ≤ r → 1 ≤ r → x ≤ y + C / r) : x ≤ y := by
  refine le_of_forall_pos_lt_add fun e he => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (C / e + r0 + 1)
  have hC' : 0 ≤ C / e := div_nonneg hC he.le
  have hr0 : r0 ≤ r := by
    have : (r0 : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by
      have : (0:ℝ) ≤ r0 := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have hrp : (0:ℝ) < r := by linarith [(Nat.cast_nonneg r0 : (0:ℝ) ≤ r0)]
  have h1 := h r hr0 hr1
  have : C / r < e := by
    rw [div_lt_iff₀ hrp]
    have : C / e < r := by linarith [(Nat.cast_nonneg r0 : (0:ℝ) ≤ r0)]
    rw [div_lt_iff₀ he] at this; linarith
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem gz_refine' (a w0 : ℝ) (N : ℕ) (hN : 0 < N) (i : ℕ) :
    gz a w0 i = gz a (w0 / N) (i * N) := by
  simp only [gz]; push_cast
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem max_div_pow {w : ℝ} (hw : 0 < w) (u : ℝ) (m : ℕ) :
    (max (u / w) 0) ^ m = (max u 0) ^ m / w ^ m := by
  have := max_div_div_right (a := u) (b := 0) hw.le
  rw [zero_div] at this
  rw [this, div_pow]

theorem core_refined_n {n : ℕ} (hn : 3 ≤ n) {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P)
    (hl : LawInv P ρ) (hm : MonoRM ρ) (hc : CashRM ρ) (hG : CondG P n ρ) {X Y : Ω → ℝ}
    {a w0 : ℝ} {Kp i0 : ℕ}
    (hw0 : 0 < w0) (hXm : Measurable X) (hYm : Measurable Y)
    (hXv : ∀ ω, ∃ i ≤ Kp, X ω = gz a w0 i) (hYv : ∀ ω, ∃ i ≤ Kp, Y ω = gz a w0 i)
    (hmom : ∀ e : ℕ, 1 ≤ e → e ≤ n - 1 →
      ∫ ω, ((X ω - a) / w0) ^ e ∂P ≤ ∫ ω, ((Y ω - a) / w0) ^ e ∂P)
    (hsl : ∀ t : ℝ, ∫ ω, (max (X ω - t) 0) ^ (n - 1) ∂P ≤ ∫ ω, (max (Y ω - t) 0) ^ (n - 1) ∂P)
    (hi0 : i0 ≤ Kp) (hp0 : 0 < P.real (X ⁻¹' {gz a w0 i0}))
    (hθ : 0 < P.real (Y ⁻¹' {gz a w0 Kp})) : ρ X ≤ ρ Y := by
  set p0 := P.real (X ⁻¹' {gz a w0 i0})
  set θ := P.real (Y ⁻¹' {gz a w0 Kp})
  set m := min p0 θ
  have hm0 : 0 < m := lt_min hp0 hθ
  set Cn := Cd (n - 2) with hCn
  have hCn0 : 0 ≤ Cn := Cd_nonneg _
  refine le_of_forall_nat_div' (2 * n) (C := w0 + 2 * Cn * w0 * (Kp + 1) / m)
    (by positivity) fun r hr2 hr => ?_
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  set N := r * r
  have hN : 0 < N := Nat.mul_pos hr hr
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  set w := w0 / (N:ℝ)
  have hw : 0 < w := div_pos hw0 hNr
  have hXv' : ∀ ω, ∃ i ≤ Kp * N, X ω = gz a w i := fun ω => by
    obtain ⟨i, hi, h⟩ := hXv ω
    exact ⟨i * N, Nat.mul_le_mul_right N hi, by rw [h, gz_refine' a w0 N hN]⟩
  have hYv' : ∀ ω, ∃ i ≤ Kp * N, Y ω = gz a w i := fun ω => by
    obtain ⟨i, hi, h⟩ := hYv ω
    exact ⟨i * N, Nat.mul_le_mul_right N hi, by rw [h, gz_refine' a w0 N hN]⟩
  have hp0' : 0 < P.real (X ⁻¹' {gz a w (i0 * N)}) := by rw [← gz_refine' a w0 N hN]; exact hp0
  have hθ' : 0 < P.real (Y ⁻¹' {gz a w (Kp * N)}) := by rw [← gz_refine' a w0 N hN]; exact hθ
  -- the hypotheses on the fine grid
  have hscale : ∀ Z : Ω → ℝ, ∀ e : ℕ, ∫ ω, ((Z ω - a) / w) ^ e ∂P =
      (N : ℝ) ^ e * ∫ ω, ((Z ω - a) / w0) ^ e ∂P := by
    intro Z e
    rw [← integral_const_mul]
    congr 1; funext ω
    simp only [w]; rw [← mul_pow]; congr 1; field_simp
  have hmom' : ∀ e : ℕ, 1 ≤ e → e ≤ n - 1 →
      ∫ ω, ((X ω - a) / w) ^ e ∂P ≤ ∫ ω, ((Y ω - a) / w) ^ e ∂P := by
    intro e he1 he2
    rw [hscale X e, hscale Y e]
    exact mul_le_mul_of_nonneg_left (hmom e he1 he2) (pow_nonneg hNr.le _)
  have hsl' : ∀ c : ℕ, ∫ ω, (max ((X ω - a) / w - c) 0) ^ (n - 1) ∂P ≤
      ∫ ω, (max ((Y ω - a) / w - c) 0) ^ (n - 1) ∂P := by
    intro c
    have hs : ∀ Z : Ω → ℝ, ∫ ω, (max ((Z ω - a) / w - c) 0) ^ (n - 1) ∂P =
        (1 / w ^ (n - 1)) * ∫ ω, (max (Z ω - (a + c * w)) 0) ^ (n - 1) ∂P := by
      intro Z
      rw [← integral_const_mul]
      congr 1; funext ω
      have : (Z ω - a) / w - c = (Z ω - (a + c * w)) / w := by field_simp; ring
      rw [this, max_div_pow hw]; ring
    rw [hs X, hs Y]
    exact mul_le_mul_of_nonneg_left (hsl _) (by positivity)
  obtain ⟨fh, gh, hf0, hg0, hfs, hgs, hM, hT, hfK, hgK, hgmin, hA, hB⟩ :=
    regularise_n (n := n) (by omega) (a := a) ha hw hl hm hc (Kp := Kp * N) (d := r) (i0 := i0 * N)
      hr hXm hYm hXv' hYv' hmom' hsl' (Nat.mul_le_mul_right N hi0) hp0' hθ'
  rw [← gz_refine' a w0 N hN, ← gz_refine' a w0 N hN] at hfK hgK hgmin
  set ε := min p0 (θ * r / (2 * (((Kp * N : ℕ) : ℝ) + r)))
  have hε0 : 0 < ε := lt_min hp0 (by positivity)
  have hpath := path_bound_n (a := a) hn ha hw hl hm hc hG (by omega) hf0 hg0 hfs hgs hM hT hε0 hfK
    hgK (by intro i hi; have := hgmin i hi; push_cast at this ⊢; exact this) hA hB
  -- ε ≥ m / (2 (Kp r + 1))
  have hKr : (0:ℝ) < 2 * (Kp * r + 1) := by positivity
  have hεm : m / (2 * (Kp * r + 1)) ≤ ε := by
    refine le_min ?_ ?_
    · calc m / (2 * (Kp * r + 1)) ≤ m := by
            rw [div_le_iff₀ hKr]
            have : (1:ℝ) ≤ 2 * (Kp * r + 1) := by
              have : (0:ℝ) ≤ Kp * r := by positivity
              linarith
            nlinarith
        _ ≤ p0 := min_le_left _ _
    · have e : θ * r / (2 * (((Kp * N : ℕ) : ℝ) + r)) = θ / (2 * (Kp * r + 1)) := by
        simp only [N]; push_cast
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (min_le_right _ _) hKr.le
  have hmε : 0 < m / (2 * (Kp * r + 1)) := by positivity
  have hb1 : w * Cn / ε ≤ 2 * Cn * w0 * (Kp + 1) / m / r := by
    calc w * Cn / ε ≤ w * Cn / (m / (2 * (Kp * r + 1))) := by
          apply div_le_div_of_nonneg_left (by positivity) hmε hεm
      _ = 2 * Cn * w0 * (Kp * r + 1) / (m * (r * r)) := by
          simp only [w, N]; push_cast; field_simp
      _ ≤ 2 * Cn * w0 * ((Kp + 1) * r) / (m * (r * r)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (1:ℝ) ≤ r := by exact_mod_cast hr
          linarith
      _ = 2 * Cn * w0 * (Kp + 1) / m / r := by field_simp
  have hb2 : (r:ℝ) * w = w0 / r := by simp only [w, N]; push_cast; field_simp
  have : (w0 + 2 * Cn * w0 * (Kp + 1) / m) / r =
      w0 / r + 2 * Cn * w0 * (Kp + 1) / m / r := by ring
  rw [this]
  have hp := hpath
  have e : w * Cn / ε = w * Cd (n - 2) / ε := rfl
  linarith
end RmDeg
end

#print axioms RmDeg.core_refined_n
