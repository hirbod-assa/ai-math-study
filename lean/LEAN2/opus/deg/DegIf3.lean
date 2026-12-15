import DegIf2

/-!
# rm:prud:deg, "if" (end): bounded variables and the theorem `condG_cons_n`

`bdd_case_n` : bounded `X, Y` with `Π_X ≤ Π_Y` (stop-loss of order `n-1` at all levels) satisfy
`ρ X ≤ ρ Y` (`⌊kX⌋/k ≤ X`, `Y ≤ ⌈kY⌉/k`, rm.tex, last paragraph of Proposition rmP:prud:ifprop).
`condG_cons_n` : `n ≥ 3`, law-invariant, monotone, cash-additive `ρ` on an atomless space with
`CondG P n ρ` is `≤_n`-consistent (`leN_stoploss` turns `X ≤_n Y` into `Π_X ≤ Π_Y`).
-/

open MeasureTheory Set Filter Finset RmPrudP2 RmPrudQ RmMain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem bdd_case_n {n : ℕ} (hn : 3 ≤ n) {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P)
    (hl : LawInv P ρ) (hm : MonoRM ρ) (hc : CashRM ρ) (hG : CondG P n ρ) {X Y : Ω → ℝ}
    (hX : Bdd X) (hY : Bdd Y)
    (hPi : ∀ t : ℝ, ∫ ω, (max (X ω - t) 0) ^ (n - 1) ∂P ≤ ∫ ω, (max (Y ω - t) 0) ^ (n - 1) ∂P) :
    ρ X ≤ ρ Y := by
  have hcont : ∀ t : ℝ, Continuous fun x : ℝ => (max (x - t) 0) ^ (n - 1) := fun t => by fun_prop
  refine le_of_forall_nat_div (C := 2) (by norm_num) fun k hk => ?_
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨Xn, hXs, hXW, hXk⟩ := floor_approx hX hk
  obtain ⟨Vn, hVs, hVW, hVk⟩ := floor_approx (bdd_smul hY (-1)) hk
  set Yn : Ω → ℝ := fun ω => -Vn ω
  have hYnb : Bdd Yn := by
    have := bdd_smul hVs.1 (-1); convert this using 2; ring
  have hYk : ∀ ω, ∃ j : ℤ, Yn ω = j / k := fun ω => by
    obtain ⟨j, hj⟩ := hVk ω; exact ⟨-j, by simp only [Yn]; rw [hj]; push_cast; ring⟩
  have hXle : ∀ ω, Xn ω ≤ X ω := fun ω => (hXW ω).1
  have hYle : ∀ ω, Y ω ≤ Yn ω := fun ω => by
    have := (hVW ω).1; simp only [Yn]; linarith
  have h1 : ρ X ≤ ρ Xn + 1 / k := lip hm hc hX hXs.1 _ fun ω => (hXW ω).2
  have h2 : ρ Yn ≤ ρ Y + 1 / k := lip hm hc hYnb hY _ fun ω => by
    have := (hVW ω).2; simp only [Yn]; linarith
  have hPi' : ∀ t : ℝ, ∫ ω, (max (Xn ω - t) 0) ^ (n - 1) ∂P ≤
      ∫ ω, (max (Yn ω - t) 0) ^ (n - 1) ∂P := by
    intro t
    have a1 : ∫ ω, (max (Xn ω - t) 0) ^ (n - 1) ∂P ≤ ∫ ω, (max (X ω - t) 0) ^ (n - 1) ∂P :=
      integral_mono (intg1 (P := P) hXs.1 _ (hcont t)) (intg1 (P := P) hX _ (hcont t))
        fun ω => pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by linarith [hXle ω]) le_rfl) _
    have a2 : ∫ ω, (max (Y ω - t) 0) ^ (n - 1) ∂P ≤ ∫ ω, (max (Yn ω - t) 0) ^ (n - 1) ∂P :=
      integral_mono (intg1 (P := P) hY _ (hcont t)) (intg1 (P := P) hYnb _ (hcont t))
        fun ω => pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by linarith [hYle ω]) le_rfl) _
    exact a1.trans ((hPi t).trans a2)
  -- a common lattice
  obtain ⟨KX, hKX⟩ := hXs.1.2
  obtain ⟨KY, hKY⟩ := hYnb.2
  set B := |KX| + |KY|
  have hXB : ∀ ω, |Xn ω| ≤ B := fun ω => (hKX ω).trans (by simp only [B]; linarith [le_abs_self KX, abs_nonneg KY])
  have hYB : ∀ ω, |Yn ω| ≤ B := fun ω => (hKY ω).trans (by simp only [B]; linarith [le_abs_self KY, abs_nonneg KX])
  have hmain := lattice_case_n hn ha hl hm hc hG (w0 := 1 / k) (by positivity) hXs.1.1 hYnb.1
    (lattice_of_int hk hXk hXB) (lattice_of_int hk hYk hYB) hPi'
  have : (2:ℝ) / k = 1 / k + 1 / k := by ring
  linarith

/-- **`CondG` ⇒ `≤_n`-consistency** (rm.tex Proposition rmP:prud:ifprop; convexity not used). -/
theorem condG_cons_n {n : ℕ} (hn : 3 ≤ n) {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P)
    (hl : LawInv P ρ) (hm : MonoRM ρ) (hc : CashRM ρ) (hG : CondG P n ρ) : ConsN P n ρ :=
  fun X Y hX hY h => bdd_case_n hn ha hl hm hc hG hX hY (fun t => leN_stoploss (by omega) hX hY h t)

end RmDeg
end

#print axioms RmDeg.bdd_case_n
#print axioms RmDeg.condG_cons_n
