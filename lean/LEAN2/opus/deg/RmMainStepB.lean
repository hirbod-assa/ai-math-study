import RmMainStepA

/-!
# The first piece `[0, h0]` of the mixture path (replaces the Lipschitz lemma rmP:prud:three:lip)

`prod_step`: with `q' = (1-h0) F̂ + h0 Ĝ` and `F̂_K ≥ ε`,
`ρ(q') ≥ ρ(F̂) - h0 K w / ε`.  Coupling: keep `X ~ F̂` with probability `1 - h0`, otherwise draw
independently from `Ĝ`; the profile at `X` lies in `[0, 1/ε]` on `supp F̂`.
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmMain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {a w : ℝ} {K : ℕ}

theorem sum_dl_one (K i : ℕ) (hi : i < K + 1) : ∑ j ∈ range (K+1), dl i j = 1 := by
  simp only [dl]; rw [sum_ite_eq (range (K+1)) i (fun _ => (1:ℝ))]; simp [hi]

theorem prod_step {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hw : 0 < w) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) (hH : CondH P ρ) {fh gh : ℕ → ℝ}
    (hf0 : ∀ i ≤ K, 0 ≤ fh i) (hg0 : ∀ i ≤ K, 0 ≤ gh i)
    (hfs : ∑ i ∈ range (K+1), fh i = 1) (hgs : ∑ i ∈ range (K+1), gh i = 1)
    {ε h0 : ℝ} (hε : 0 < ε) (hfK : ε ≤ fh K) (h00 : 0 ≤ h0) (h01 : h0 ≤ 1) {V V' : Ω → ℝ}
    (hV : Realizes P a w K V fh)
    (hV' : Realizes P a w K V' (fun i => (1 - h0) * fh i + h0 * gh i)) :
    ρ V - h0 * (K * w) / ε ≤ ρ V' := by
  classical
  let ι := Fin (K+1) × Fin (K+1)
  let μ : ι → ℝ := fun p => (1 - h0) * fh p.1 * dl p.1 p.2 + h0 * fh p.1 * gh p.2
  let b : ι → ℕ := fun p => (p.1 : ℕ)
  let c : ι → ℕ := fun p => (p.2 : ℕ)
  have hsum2 : ∀ G : ℕ → ℕ → ℝ, ∑ p : ι, G p.1 p.2 =
      ∑ i ∈ range (K+1), ∑ j ∈ range (K+1), G i j := by
    intro G
    rw [Fintype.sum_prod_type]
    rw [fin_sum (K+1) (fun i => ∑ j : Fin (K+1), G i j)]
    exact sum_congr rfl fun i _ => fin_sum (K+1) (fun j => G i j)
  have hrow : ∀ i < K + 1, ∑ j ∈ range (K+1), ((1 - h0) * fh i * dl i j + h0 * fh i * gh j) =
      fh i := by
    intro i hi
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_dl_one K i hi, hgs]; ring
  have hμ0 : ∀ p, 0 ≤ μ p := by
    intro p
    have h1 := hf0 p.1 (Nat.lt_succ_iff.mp p.1.2)
    have h2 := hg0 p.2 (Nat.lt_succ_iff.mp p.2.2)
    have h3 : 0 ≤ dl (p.1 : ℕ) (p.2 : ℕ) := by simp only [dl]; split_ifs <;> norm_num
    have : 0 ≤ 1 - h0 := by linarith
    positivity
  have hμs : ∑ p, μ p = 1 := by
    rw [hsum2 (fun i j => (1 - h0) * fh i * dl i j + h0 * fh i * gh j)]
    rw [sum_congr rfl fun i hi => hrow i (mem_range.mp hi), hfs]
  have hmb : ∀ k ≤ K, marg μ b k = fh k := by
    intro k hk
    simp only [marg]
    rw [hsum2 (fun i j => ((1 - h0) * fh i * dl i j + h0 * fh i * gh j) * dl i k)]
    rw [sum_congr rfl fun i hi => by rw [← sum_mul, hrow i (mem_range.mp hi)]]
    rw [sum_ind_eq, if_pos (Nat.lt_succ_of_le hk)]
  have hmc : ∀ k ≤ K, marg μ c k = (1 - h0) * fh k + h0 * gh k := by
    intro k hk
    simp only [marg]
    rw [hsum2 (fun i j => ((1 - h0) * fh i * dl i j + h0 * fh i * gh j) * dl j k)]
    have e : ∀ i ∈ range (K+1), ∑ j ∈ range (K+1),
        ((1 - h0) * fh i * dl i j + h0 * fh i * gh j) * dl j k =
        (1 - h0) * fh i * dl i k + h0 * gh k * fh i := by
      intro i hi
      rw [sum_congr rfl fun j _ => add_mul _ _ _, sum_add_distrib]
      have e1 := sum_ind_eq (fun j => (1 - h0) * fh i * dl i j) (K+1) k
      have e2 := sum_ind_eq (fun j => h0 * fh i * gh j) (K+1) k
      rw [if_pos (Nat.lt_succ_of_le hk)] at e1 e2
      rw [e1, e2]
      have : dl i k = dl k i := by simp only [dl]; split_ifs <;> first | rfl | omega
      ring
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, hfs]
    have e3 := sum_ind_eq (fun i => (1 - h0) * fh i) (K+1) k
    rw [if_pos (Nat.lt_succ_of_le hk)] at e3
    rw [show ∑ i ∈ range (K+1), (1 - h0) * fh i * dl i k = (1 - h0) * fh k from e3]
    ring
  have hbK : ∀ p, b p ≤ K := fun p => Nat.lt_succ_iff.mp p.1.2
  have hcK : ∀ p, c p ≤ K := fun p => Nat.lt_succ_iff.mp p.2.2
  have : Nonempty ι := ⟨(0, 0)⟩
  obtain ⟨X, Y, hX, hY, -, hF⟩ := coupling (a := a) ha hw μ hμ0 hμs b c hbK hcK
  have hXq : Realizes P a w K X fh := real_congr hX hmb
  have hYq : Realizes P a w K Y (fun i => (1 - h0) * fh i + h0 * gh i) := real_congr hY hmc
  rw [real_rho hl hV hXq, real_rho hl hV' hYq]
  obtain ⟨φ, -, hsub⟩ := hH X (real_simple hXq)
  have hfKp : 0 < fh K := lt_of_lt_of_le hε hfK
  have hph0 : ∀ i ≤ K, 0 < fh i → 0 ≤ φ (gz a w i) := fun i hi hp =>
    prof_nonneg hm (real_bdd hXq) hsub (real_supp hXq hi hp)
  have hphK : ∀ i ≤ K, 0 < fh i → φ (gz a w i) ≤ φ (gz a w K) := fun i hi hp =>
    prof_mono ha hl (real_bdd hXq) hsub (real_supp hXq hi hp) (real_supp hXq le_rfl hfKp)
      (gz_le hw hi)
  have hmean : ∑ i ∈ range (K+1), fh i * φ (gz a w i) = 1 := by
    rw [← subgrad_mean hc (real_bdd hXq) hsub, real_int hw hXq]
  have hterm0 : ∀ i ≤ K, 0 ≤ fh i * φ (gz a w i) := by
    intro i hi
    rcases eq_or_lt_of_le (hf0 i hi) with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg h0.le (hph0 i hi h0)
  have hφK : φ (gz a w K) ≤ 1 / ε := by
    have : fh K * φ (gz a w K) ≤ 1 := by
      rw [← hmean]
      exact single_le_sum (f := fun i => fh i * φ (gz a w i))
        (fun i hi => hterm0 i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (mem_range.2 (Nat.lt_succ_self K))
    rw [le_div_iff₀ hε]
    have := hph0 K le_rfl hfKp
    nlinarith
  have hs := hsub.2 Y (real_bdd hYq)
  rw [hF (fun x y => φ x * (y - x)), hsum2 (fun i j => ((1 - h0) * fh i * dl i j + h0 * fh i * gh j) *
    (φ (gz a w i) * (gz a w j - gz a w i)))] at hs
  have hKw : (0:ℝ) ≤ K * w := by positivity
  have hbound : ∀ i ∈ range (K+1), ∀ j ∈ range (K+1),
      h0 * fh i * gh j * (-(K * w) / ε) ≤
        ((1 - h0) * fh i * dl i j + h0 * fh i * gh j) * (φ (gz a w i) * (gz a w j - gz a w i)) := by
    intro i hi j hj
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hdl : dl i j * (gz a w j - gz a w i) = 0 := by
      simp only [dl]; split_ifs with he
      · rw [he]; ring
      · ring
    have e : ((1 - h0) * fh i * dl i j + h0 * fh i * gh j) * (φ (gz a w i) * (gz a w j - gz a w i)) =
        (1 - h0) * fh i * φ (gz a w i) * (dl i j * (gz a w j - gz a w i)) +
          h0 * fh i * gh j * (φ (gz a w i) * (gz a w j - gz a w i)) := by ring
    rw [e, hdl, mul_zero, zero_add]
    have hhg : 0 ≤ h0 * fh i * gh j := mul_nonneg (mul_nonneg h00 (hf0 i hi')) (hg0 j hj')
    rcases eq_or_lt_of_le (hf0 i hi') with h0' | h0'
    · rw [← h0']; simp
    · refine mul_le_mul_of_nonneg_left ?_ hhg
      have p0 := hph0 i hi' h0'
      have p1 := (hphK i hi' h0').trans hφK
      have d1 : -(K * w) ≤ gz a w j - gz a w i := by
        have := gz_le (a := a) hw (Nat.zero_le j)
        have := gz_le (a := a) hw hi'
        simp only [gz, CharP.cast_eq_zero, zero_mul, add_zero] at *
        linarith
      have : -(K * w) / ε = (1 / ε) * (-(K * w)) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left d1 p0]
  have hlow := sum_le_sum fun i hi => sum_le_sum fun j hj => hbound i hi j hj
  have hval : ∑ i ∈ range (K+1), ∑ j ∈ range (K+1), h0 * fh i * gh j * (-(K * w) / ε) =
      -(h0 * (K * w) / ε) := by
    have : ∀ i ∈ range (K+1), ∑ j ∈ range (K+1), h0 * fh i * gh j * (-(K * w) / ε) =
        h0 * fh i * (-(K * w) / ε) := fun i _ => by
      rw [← sum_mul, ← mul_sum, hgs]; ring
    rw [sum_congr rfl this, ← sum_mul, ← mul_sum, hfs]; ring
  rw [hval] at hlow
  linarith

end RmMain
end

#print axioms RmMain.prod_step
