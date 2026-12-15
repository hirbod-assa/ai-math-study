import RmMainOnlyIf
import Mathlib.MeasureTheory.Function.Floor

/-!
# Discretisation `⌊nW⌋/n` and "(H) forces convexity" (rm.tex, Lemma rmP:prud:Hconv)

`floor_approx`: every bounded `W` has simple `V` on the lattice `ℤ/n` with `V ≤ W ≤ V + 1/n`.
`H_convex`: if `ρ` is monotone and cash-additive and (H) holds, then `ρ` is convex.  Proof: for
`W = lX + (1-l)Y` take the simple `W_n ≤ W ≤ W_n + 1/n` and a profile `φ` of (H) at `W_n`; adding
the two subgradient inequalities and using `φ(W_n) ≥ 0` a.s., `W - W_n ≥ 0`:
`lρ(X) + (1-l)ρ(Y) ≥ ρ(W_n) ≥ ρ(W) - 1/n`.  (Law invariance and atomlessness are not used.)
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmMain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem floor_approx {W : Ω → ℝ} (hW : Bdd W) {n : ℕ} (hn : 0 < n) :
    ∃ V : Ω → ℝ, IsSimple V ∧ (∀ ω, V ω ≤ W ω ∧ W ω ≤ V ω + 1 / n) ∧
      ∀ ω, ∃ k : ℤ, V ω = k / n := by
  obtain ⟨hWm, K, hK⟩ := hW
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  set V : Ω → ℝ := fun ω => (⌊(n:ℝ) * W ω⌋ : ℝ) / n
  have hfl : ∀ ω, (⌊(n:ℝ) * W ω⌋ : ℝ) ≤ n * W ω ∧ (n:ℝ) * W ω < ⌊(n:ℝ) * W ω⌋ + 1 :=
    fun ω => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hVW : ∀ ω, V ω ≤ W ω ∧ W ω ≤ V ω + 1 / n := by
    intro ω
    obtain ⟨h1, h2⟩ := hfl ω
    constructor
    · show (⌊(n:ℝ) * W ω⌋ : ℝ) / n ≤ W ω
      rw [div_le_iff₀ hn']; linarith
    · show W ω ≤ (⌊(n:ℝ) * W ω⌋ : ℝ) / n + 1 / n
      rw [← add_div, le_div_iff₀ hn']; linarith
  have hKab : ∀ ω, |W ω| ≤ K := hK
  have hVm : Measurable V := by
    have h1 : Measurable (fun ω => ⌊(n:ℝ) * W ω⌋) := Int.measurable_floor.comp (hWm.const_mul _)
    exact ((measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp h1).div_const _
  refine ⟨V, ⟨⟨hVm, |K| + 1, fun ω => ?_⟩, ?_⟩, hVW, fun ω => ⟨_, rfl⟩⟩
  · obtain ⟨a, b⟩ := hVW ω
    have := abs_le.mp (hK ω)
    have h1n : 1 / (n:ℝ) ≤ 1 := by rw [div_le_one hn']; exact hn1
    rw [abs_le]; constructor <;> linarith [le_abs_self K, neg_abs_le K]
  · set c : ℤ := ⌈(n:ℝ) * (|K| + 1)⌉
    refine ((Set.finite_Icc (-c) c).image (fun k : ℤ => (k : ℝ) / n)).subset ?_
    rintro _ ⟨ω, rfl⟩
    refine ⟨⌊(n:ℝ) * W ω⌋, ⟨?_, ?_⟩, rfl⟩
    · have hc : (n:ℝ) * (|K| + 1) ≤ c := Int.le_ceil _
      have := abs_le.mp (hK ω)
      obtain ⟨h1, h2⟩ := hfl ω
      have : -(c:ℝ) ≤ ⌊(n:ℝ) * W ω⌋ := by
        nlinarith [le_abs_self K, neg_abs_le K, mul_le_mul_of_nonneg_left (show -W ω ≤ |K| by linarith [le_abs_self K]) hn'.le]
      exact_mod_cast this
    · have hc : (n:ℝ) * (|K| + 1) ≤ c := Int.le_ceil _
      have := abs_le.mp (hK ω)
      obtain ⟨h1, h2⟩ := hfl ω
      have : (⌊(n:ℝ) * W ω⌋ : ℝ) ≤ c := by
        nlinarith [le_abs_self K, mul_le_mul_of_nonneg_left (show W ω ≤ |K| by linarith [le_abs_self K]) hn'.le]
      exact_mod_cast this

/-- a profile of (H) at a simple variable is non-negative a.s. along the variable -/
theorem prof_nonneg_ae {ρ : (Ω → ℝ) → ℝ} (hm : MonoRM ρ) {X : Ω → ℝ} (hXs : IsSimple X) {φ : ℝ → ℝ}
    (hW : Subgrad P ρ X (fun ω => φ (X ω))) : ∀ᵐ ω ∂P, 0 ≤ φ (X ω) := by
  classical
  obtain ⟨hX, hfin⟩ := hXs
  set R := hfin.toFinset
  have hR : ∀ ω, X ω ∈ R := fun ω => by simp [R]
  have hnull : P (⋃ x ∈ R.filter (fun x => P.real (X ⁻¹' {x}) = 0), X ⁻¹' {x}) = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun x hx => ?_
    have := (Finset.mem_filter.1 hx).2
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 this
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hnull
  simp only [mem_setOf_eq, not_le] at hω
  simp only [mem_iUnion, Finset.mem_filter, mem_preimage, mem_singleton_iff]
  refine ⟨X ω, ⟨hR ω, ?_⟩, rfl⟩
  by_contra hne
  have hpos : X ω ∈ supp P X :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  exact absurd (prof_nonneg hm hX hW hpos) (not_le.2 hω)

/-- **(H) forces convexity** (monotone, cash-additive `ρ`; law invariance not needed) -/
theorem H_convex {ρ : (Ω → ℝ) → ℝ} (hm : MonoRM ρ) (hc : CashRM ρ) (hH : CondH P ρ) :
    ConvexRM ρ := by
  intro X Y hX hY l hl0 hl1
  set W : Ω → ℝ := fun ω => l * X ω + (1 - l) * Y ω
  have hWb : Bdd W := bdd_add (bdd_smul hX l) (bdd_smul hY (1 - l))
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / e)
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn0
  have h1n : 1 / (n:ℝ) ≤ e := by
    rw [div_le_iff₀ hn']; rw [div_lt_iff₀ he] at hn; linarith
  obtain ⟨V, hVs, hVW, -⟩ := floor_approx hWb hn0
  obtain ⟨φ, -, hsub⟩ := hH V hVs
  have hφb : Bdd (fun ω => φ (V ω)) := by
    classical
    exact bdd_comp_fin hVs.1.1 (R := hVs.2.toFinset) (fun ω => by simp) φ
  have sX := hsub.2 X hX
  have sY := hsub.2 Y hY
  have iX : Integrable (fun ω => φ (V ω) * (X ω - V ω)) P := bdd_int (bdd_mul hφb (bdd_sub hX hVs.1))
  have iY : Integrable (fun ω => φ (V ω) * (Y ω - V ω)) P := bdd_int (bdd_mul hφb (bdd_sub hY hVs.1))
  have hcomb : l * ∫ ω, φ (V ω) * (X ω - V ω) ∂P + (1 - l) * ∫ ω, φ (V ω) * (Y ω - V ω) ∂P =
      ∫ ω, φ (V ω) * (W ω - V ω) ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iX.const_mul _) (iY.const_mul _)]
    congr 1; funext ω; simp only [W]; ring
  have hpos : 0 ≤ ∫ ω, φ (V ω) * (W ω - V ω) ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [prof_nonneg_ae hm hVs hsub] with ω hω
    exact mul_nonneg hω (by linarith [(hVW ω).1])
  have hWV : ρ W ≤ ρ V + 1 / n := lip hm hc hWb hVs.1 _ fun ω => (hVW ω).2
  have := mul_le_mul_of_nonneg_left sX hl0
  have := mul_le_mul_of_nonneg_left sY (by linarith : (0:ℝ) ≤ 1 - l)
  nlinarith

end RmMain
end

#print axioms RmMain.floor_approx
#print axioms RmMain.H_convex
