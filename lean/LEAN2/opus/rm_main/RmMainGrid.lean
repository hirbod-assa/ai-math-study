import RmMainHconv
import RmMainDisc

/-!
# Laws on a uniform grid and their realisations by random labels (atomless space)

`gz a w i = a + i w`.  `Realizes P a w K V q`: `V` measurable, takes only the values
`gz a w i`, `i ≤ K`, and `P(V = gz a w i) = q i`.  Two realisations of the same weights have the
same law, hence the same `ρ` (`real_rho`); on an atomless space every weight vector, and every
finite coupling, is realised by a random label (`exists_real`, `coupling`).
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmMain

def gz (a w : ℝ) (i : ℕ) : ℝ := a + i * w

theorem gz_inj {a w : ℝ} (hw : 0 < w) : Function.Injective (gz a w) := by
  intro i j h
  simp only [gz, add_right_inj] at h
  have : (i:ℝ) = j := mul_right_cancel₀ hw.ne' h
  exact_mod_cast this

theorem gz_le {a w : ℝ} (hw : 0 < w) {i j : ℕ} (h : i ≤ j) : gz a w i ≤ gz a w j := by
  simp only [gz]; have : (i:ℝ) ≤ j := by exact_mod_cast h
  nlinarith

theorem gz_lt {a w : ℝ} (hw : 0 < w) {i j : ℕ} (h : i < j) : gz a w i < gz a w j := by
  simp only [gz]; have : (i:ℝ) < j := by exact_mod_cast h
  nlinarith

theorem gz_succ (a w : ℝ) (j : ℕ) : gz a w (j+1) - gz a w j = w := by
  simp only [gz]; push_cast; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable (P) in
def Realizes (a w : ℝ) (K : ℕ) (V : Ω → ℝ) (q : ℕ → ℝ) : Prop :=
  Measurable V ∧ (∀ ω, ∃ i ≤ K, V ω = gz a w i) ∧ ∀ i ≤ K, P.real (V ⁻¹' {gz a w i}) = q i

def gridF (a w : ℝ) (K : ℕ) : Finset ℝ := (range (K+1)).image (gz a w)

variable {a w : ℝ} {K : ℕ} {V V' : Ω → ℝ} {q : ℕ → ℝ}

theorem real_mem (hV : Realizes P a w K V q) (ω : Ω) : V ω ∈ gridF a w K := by
  obtain ⟨i, hi, he⟩ := hV.2.1 ω
  exact mem_image.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le hi), he.symm⟩

theorem real_int (hw : 0 < w) (hV : Realizes P a w K V q) (h : ℝ → ℝ) :
    ∫ ω, h (V ω) ∂P = ∑ i ∈ range (K+1), q i * h (gz a w i) := by
  rw [int_fin hV.1 (real_mem hV) h, gridF, sum_image (fun i _ j _ hij => gz_inj hw hij)]
  exact sum_congr rfl fun i hi => by
    rw [hV.2.2 i (Nat.lt_succ_iff.mp (mem_range.mp hi))]

theorem real_bdd (hV : Realizes P a w K V q) : Bdd V :=
  bdd_comp_fin hV.1 (real_mem hV) id

theorem real_simple (hV : Realizes P a w K V q) : IsSimple V :=
  ⟨real_bdd hV, (gridF a w K).finite_toSet.subset (range_subset_iff.2 (real_mem hV))⟩

theorem real_rho {ρ : (Ω → ℝ) → ℝ} (hl : LawInv P ρ) (hV : Realizes P a w K V q)
    (hV' : Realizes P a w K V' q) : ρ V = ρ V' := by
  refine hl V V' (real_bdd hV) (real_bdd hV')
    (map_eq_of_masses hV.1 hV'.1 (real_mem hV) (real_mem hV') fun x hx => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [hV.2.2 i hi', hV'.2.2 i hi']

theorem real_sum (hw : 0 < w) (hV : Realizes P a w K V q) : ∑ i ∈ range (K+1), q i = 1 := by
  have := real_int hw hV (fun _ => 1)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
  exact this.symm

theorem real_nonneg (hV : Realizes P a w K V q) {i : ℕ} (hi : i ≤ K) : 0 ≤ q i := by
  rw [← hV.2.2 i hi]; exact measureReal_nonneg

/-- Kronecker delta on indices -/
def dl (i k : ℕ) : ℝ := if i = k then 1 else 0

/-- the weights of `gz ∘ b` under a label with masses `μ` -/
def marg {ι : Type*} [Fintype ι] (μ : ι → ℝ) (b : ι → ℕ) (k : ℕ) : ℝ :=
  ∑ i, μ i * dl (b i) k

theorem real_label (hw : 0 < w) {ι : Type*} [Fintype ι] {Z : Ω → ι} {μ : ι → ℝ}
    (hZm : ∀ f : ι → ℝ, Measurable (fun ω => f (Z ω)))
    (hint : ∀ F : ι → ℝ, ∫ ω, F (Z ω) ∂P = ∑ i, μ i * F i) (b : ι → ℕ) (hb : ∀ i, b i ≤ K) :
    Realizes P a w K (fun ω => gz a w (b (Z ω))) (marg μ b) := by
  refine ⟨hZm (fun i => gz a w (b i)), fun ω => ⟨b (Z ω), hb _, rfl⟩, fun k hk => ?_⟩
  rw [label_mass hint (f := fun i => gz a w (b i)) (hZm (fun i => gz a w (b i)))]
  exact sum_congr rfl fun i _ => by simp only [dl, (gz_inj hw).eq_iff]

theorem exists_real (ha : EqAtomless.Atomless P) (hw : 0 < w) (hq : ∀ i ≤ K, 0 ≤ q i)
    (hs : ∑ i ∈ range (K+1), q i = 1) : ∃ V, Realizes P a w K V q := by
  classical
  obtain ⟨Z, hZm, hint⟩ := exists_label_ft (P := P) ha (ι := Fin (K+1)) (fun i => q i)
    (fun i => hq i (Nat.lt_succ_iff.mp i.2))
    (by rw [Fin.sum_univ_eq_sum_range (fun i => q i) (K+1)]; exact hs)
  have h := real_label (a := a) hw hZm hint (fun i => (i : ℕ)) (fun i => Nat.lt_succ_iff.mp i.2)
  refine ⟨_, h.1, h.2.1, fun k hk => ?_⟩
  rw [h.2.2 k hk]
  simp only [marg]
  rw [Fin.sum_univ_eq_sum_range (fun i => q i * dl i k) (K+1)]
  simp only [dl, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (range (K+1)) k q, if_pos (mem_range.2 (Nat.lt_succ_of_le hk))]

/-- a finite coupling realised by a label: both marginals and the cross integral -/
theorem coupling (ha : EqAtomless.Atomless P) (hw : 0 < w) {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (b c : ι → ℕ) (hb : ∀ i, b i ≤ K)
    (hc : ∀ i, c i ≤ K) :
    ∃ X Y : Ω → ℝ, Realizes P a w K X (marg μ b) ∧ Realizes P a w K Y (marg μ c) ∧
      (∀ ω, ∃ i, X ω = gz a w (b i) ∧ Y ω = gz a w (c i)) ∧
      ∀ F : ℝ → ℝ → ℝ, ∫ ω, F (X ω) (Y ω) ∂P = ∑ i, μ i * F (gz a w (b i)) (gz a w (c i)) := by
  obtain ⟨Z, hZm, hint⟩ := exists_label_ft (P := P) ha μ hμ hs
  exact ⟨_, _, real_label hw hZm hint b hb, real_label hw hZm hint c hc,
    fun ω => ⟨Z ω, rfl, rfl⟩, fun F => hint (fun i => F (gz a w (b i)) (gz a w (c i)))⟩

/-- a coupling with `b ≤ c` gives `ρ(law of b) ≤ ρ(law of c)` -/
theorem mono_coupling {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hw : 0 < w)
    (hm : MonoRM ρ) (hl : LawInv P ρ) {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (b c : ι → ℕ) (hb : ∀ i, b i ≤ K)
    (hc : ∀ i, c i ≤ K) (hbc : ∀ i, b i ≤ c i)
    (hV : Realizes P a w K V (marg μ b)) (hV' : Realizes P a w K V' (marg μ c)) : ρ V ≤ ρ V' := by
  obtain ⟨X, Y, hX, hY, hXY, -⟩ := coupling (a := a) ha hw μ hμ hs b c hb hc
  rw [real_rho hl hV hX, real_rho hl hV' hY]
  refine hm X Y (real_bdd hX) (real_bdd hY) fun ω => ?_
  obtain ⟨i, h1, h2⟩ := hXY ω
  rw [h1, h2]; exact gz_le hw (hbc i)

end RmMain
end

#print axioms RmMain.real_rho
#print axioms RmMain.coupling
#print axioms RmMain.mono_coupling
