import DegStep

open MeasureTheory Set Filter RmPrudP2 RmPrudQ Finset RmMain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {a w : ℝ} {K : ℕ}

theorem path_bound_n {n : ℕ} (hn : 3 ≤ n) {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hw : 0 < w) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) (hG : CondG P n ρ) (hK : 2 * (n - 2) + 2 ≤ K) {fh gh : ℕ → ℝ}
    (hf0 : ∀ i ≤ K, 0 ≤ fh i) (hg0 : ∀ i ≤ K, 0 ≤ gh i)
    (hfs : ∑ i ∈ range (K+1), fh i = 1) (hgs : ∑ i ∈ range (K+1), gh i = 1)
    (hM : ∀ e, 1 ≤ e → e ≤ n - 1 → 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * (i:ℝ) ^ e)
    (hT : ∀ c : ℕ, c < K → 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * (max ((i:ℝ) - c) 0) ^ (n - 1))
    {ε : ℝ} (hε : 0 < ε) (hfK : ε ≤ fh K) (hgK : ε ≤ gh K) (hgmin : ∀ i ≤ K, ε / (K+1) ≤ gh i)
    {A B : ℝ} (hA : ∀ V, Realizes P a w K V fh → A ≤ ρ V)
    (hB : ∀ V, Realizes P a w K V gh → ρ V ≤ B) : A ≤ B + w * Cd (n - 2) / ε := by
  have hK1 : (0:ℝ) < K + 1 := by positivity
  set C := K * w / ε
  have hC : 0 ≤ C := by positivity
  -- the bound for every h0 ∈ (0,1)
  have key : ∀ h0 : ℝ, 0 < h0 → h0 < 1 → A ≤ B + w * Cd (n - 2) / ε + h0 * C := by
    intro h0 hh0 hh1
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (K + 1) / (h0 * ε))
    have hn0 : (0:ℝ) < N := lt_trans (by positivity) hN
    set h := (1 - h0) / N
    have hh : 0 < h := div_pos (by linarith) hn0
    have hnh : N * h = 1 - h0 := by simp only [h]; field_simp
    have h2h : 2 * h ≤ h0 * (ε / (K + 1)) := by
      have hlt : 2 * (K + 1) < N * (h0 * ε) := by rwa [div_lt_iff₀ (by positivity)] at hN
      have t1 : 2 * h ≤ 2 / N := by
        simp only [h]; rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) hn0.le
      have t2 : 2 / (N:ℝ) ≤ h0 * (ε / (K + 1)) := by
        rw [div_le_iff₀ hn0]
        have e : h0 * (ε / (K + 1)) * N = (N * (h0 * ε)) / (K + 1) := by ring
        rw [e, le_div_iff₀ hK1]; linarith
      linarith
    let s : ℕ → ℝ := fun k => h0 + k * h
    let q : ℕ → ℕ → ℝ := fun k i => (1 - s k) * fh i + s k * gh i
    have hs0 : ∀ k, h0 ≤ s k := fun k => by simp only [s]; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have hs1 : ∀ k ≤ N, s k ≤ 1 := fun k hk => by
      simp only [s]
      have : (k:ℝ) ≤ N := by exact_mod_cast hk
      nlinarith
    have hq0 : ∀ k ≤ N, ∀ i ≤ K, 0 ≤ q k i := fun k hk i hi => by
      simp only [q]
      have := hs1 k hk; have := hs0 k
      exact add_nonneg (mul_nonneg (by linarith) (hf0 i hi)) (mul_nonneg (by linarith) (hg0 i hi))
    have hqs : ∀ k, ∑ i ∈ range (K+1), q k i = 1 := fun k => by
      simp only [q]; rw [sum_add_distrib, ← mul_sum, ← mul_sum, hfs, hgs]; ring
    obtain ⟨V0, hV0⟩ := exists_real (a := a) ha hw (hq0 0 (Nat.zero_le _)) (hqs 0)
    -- telescoping
    have tele : ∀ k ≤ N, ∀ V, Realizes P a w K V (q k) → ρ V0 - k * (h * w * Cd (n - 2) / ε) ≤ ρ V := by
      intro k
      induction k with
      | zero => intro _ V hV; rw [real_rho hl hV0 hV]; simp
      | succ m ih =>
        intro hm1 V hV
        have hmn : m < N := Nat.lt_of_succ_le hm1
        obtain ⟨U, hU⟩ := exists_real (a := a) ha hw (hq0 m hmn.le) (hqs m)
        have hIH := ih hmn.le U hU
        have hsm1 : s m + h ≤ 1 := by
          have := hs1 (m+1) hm1; simp only [s] at this ⊢; push_cast at this; linarith
        have hst := adj_step_n (a := a) hn ha hw hl hm hc hG hK hf0 hg0 hfs hgs hM hT (q := q m) hh
          (fun i hi => by
            have g1 := hgmin i hi
            have : h0 * (ε / (K+1)) ≤ s m * gh i :=
              mul_le_mul (hs0 m) g1 (by positivity) (hh0.le.trans (hs0 m))
            simp only [q]
            have := mul_nonneg (show 0 ≤ 1 - s m by linarith) (hf0 i hi)
            linarith)
          (hqs m) hε (by
            simp only [q]
            have := hs0 m
            nlinarith [mul_le_mul_of_nonneg_left hfK (show 0 ≤ 1 - s m by linarith),
              mul_le_mul_of_nonneg_left hgK (show 0 ≤ s m by linarith)])
          hU (real_congr hV fun i hi => by simp only [q, s]; push_cast; ring)
        push_cast
        linarith
    -- the two ends
    obtain ⟨Vf, hVf⟩ := exists_real (a := a) ha hw hf0 hfs
    obtain ⟨Vg, hVg⟩ := exists_real (a := a) ha hw hg0 hgs
    have h1 := hA Vf hVf
    have h2 := prod_step (a := a) ha hw hl hm hc (condG_H hn hG) hf0 hg0 hfs hgs hε hfK hh0.le hh1.le hVf
      (real_congr hV0 fun i hi => by simp only [q, s]; ring)
    have h3 := tele N le_rfl Vg (real_congr hVg fun i hi => by
      simp only [q, s]; rw [hnh]; ring)
    have h4 := hB Vg hVg
    have e : (N:ℝ) * (h * w * Cd (n - 2) / ε) = (1 - h0) * (w * Cd (n - 2) / ε) := by
      rw [← hnh]; ring
    rw [e] at h3
    have hw2 : 0 ≤ w * Cd (n - 2) / ε := div_nonneg (mul_nonneg hw.le (Cd_nonneg _)) hε.le
    have : h0 * (K * w) / ε = h0 * C := by simp only [C]; ring
    nlinarith
  -- let h0 → 0
  refine le_of_forall_pos_lt_add fun e he => ?_
  set h0 := min (1/2) (e / (2 * (C + 1)))
  have hh0 : 0 < h0 := lt_min (by norm_num) (by positivity)
  have hh1 : h0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hC' : h0 * C < e := by
    have : h0 ≤ e / (2 * (C + 1)) := min_le_right _ _
    calc h0 * C ≤ e / (2 * (C + 1)) * C := mul_le_mul_of_nonneg_right this hC
      _ < e := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith [key h0 hh0 hh1]

end RmDeg
end

#print axioms RmDeg.path_bound_n
