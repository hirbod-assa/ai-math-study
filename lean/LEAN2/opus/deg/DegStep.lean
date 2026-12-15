import DegOnlyIf
import DegDisc

/-!
# rm:prud:deg, "if": one step of the mixture path, degree `n` (rm.tex Lemmas rmP:prud:path(ii),
# rmP:prud:mach)

`CondG P n ρ` : every simple `X` has a subgradient profile with non-negative divided differences of
orders `2,…,n-1` on `supp X` (the profile condition of the claim).

`adj_step_n` is `RmMain.adj_step` (opus/rm_main) with `(H)` replaced by `CondG` and the n = 3
local-utility bound replaced by `disc_n`: if `F̂ ⪯_n Ĝ` in integer form on the grid
`gz a w 0..K` (moments `Σ (ĝ-f̂)_i i^e ≥ 0`, `e = 1..n-1`; stop-loss `Σ (ĝ-f̂)_i ((i-c)_+)^{n-1} ≥ 0`,
`c < K`), `q_i ≥ 2h`, `q_K ≥ ε`, `q' = q + h(Ĝ - F̂)`, then `ρ(q') ≥ ρ(q) - h w Cd(n-2)/ε`.
Convexity of `ρ` is not used.
-/

open MeasureTheory Set Filter Finset RmPrudP2 RmPrudQ RmMain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable (P) in
/-- the profile condition of rm:prud:deg -/
def CondG (n : ℕ) (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X : Ω → ℝ, IsSimple X → ∃ φ : ℝ → ℝ, Subgrad P ρ X (fun ω => φ (X ω)) ∧ DDNonneg n (supp P X) φ

/-- `CondG` (n ≥ 3) gives (H) -/
theorem condG_H {n : ℕ} (hn : 3 ≤ n) {ρ : (Ω → ℝ) → ℝ} (hG : CondG P n ρ) : CondH P ρ :=
  fun X hX => by
    obtain ⟨φ, hs, hd⟩ := hG X hX
    exact ⟨φ, convexOnSupp_of_dd hn hd, hs⟩

variable {a w : ℝ} {K : ℕ}

theorem adj_step_n {n : ℕ} (hn : 3 ≤ n) {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hw : 0 < w)
    (hl : LawInv P ρ) (hm : MonoRM ρ) (hc : CashRM ρ) (hG : CondG P n ρ) (hK : 2 * (n - 2) + 2 ≤ K)
    {fh gh : ℕ → ℝ}
    (hf0 : ∀ i ≤ K, 0 ≤ fh i) (hg0 : ∀ i ≤ K, 0 ≤ gh i)
    (hfs : ∑ i ∈ range (K+1), fh i = 1) (hgs : ∑ i ∈ range (K+1), gh i = 1)
    (hM : ∀ e, 1 ≤ e → e ≤ n - 1 → 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * (i:ℝ) ^ e)
    (hT : ∀ c : ℕ, c < K → 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * (max ((i:ℝ) - c) 0) ^ (n - 1))
    {q : ℕ → ℝ} {h ε : ℝ} (hh : 0 < h) (hq0 : ∀ i ≤ K, 2 * h ≤ q i)
    (hqs : ∑ i ∈ range (K+1), q i = 1) (hε : 0 < ε) (hqK : ε ≤ q K) {V V' : Ω → ℝ}
    (hV : Realizes P a w K V q) (hV' : Realizes P a w K V' (fun i => q i + h * (gh i - fh i))) :
    ρ V - h * w * Cd (n - 2) / ε ≤ ρ V' := by
  classical
  set κ : ℕ → ℝ := fun j => ∑ i ∈ range (j+1), (fh i - gh i)
  have hκK : κ K = 0 := by simp only [κ]; rw [sum_sub_distrib, hfs, hgs, sub_self]
  have hκ1 : ∀ j ≤ K, |κ j| ≤ 1 := by
    intro j hj
    have hsub : range (j+1) ⊆ range (K+1) := range_subset_range.mpr (by omega)
    have pf : 0 ≤ ∑ i ∈ range (j+1), fh i := sum_nonneg fun i hi =>
      hf0 i (by have := mem_range.mp hi; omega)
    have pg : 0 ≤ ∑ i ∈ range (j+1), gh i := sum_nonneg fun i hi =>
      hg0 i (by have := mem_range.mp hi; omega)
    have pf1 : ∑ i ∈ range (j+1), fh i ≤ 1 := hfs ▸ sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hf0 i (by have := mem_range.mp hi; omega))
    have pg1 : ∑ i ∈ range (j+1), gh i ≤ 1 := hgs ▸ sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hg0 i (by have := mem_range.mp hi; omega))
    simp only [κ]; rw [sum_sub_distrib, abs_le]; constructor <;> linarith
  have hκrec : ∀ k, κ k = (if k = 0 then 0 else κ (k - 1)) + (fh k - gh k) := by
    intro k
    rcases k with _ | m
    · simp [κ]
    · simp only [κ, Nat.succ_ne_zero, if_false, add_tsub_cancel_right]
      rw [sum_range_succ]
  -- the joint law
  set up : ℕ → ℝ := fun j => h * max (κ j) 0
  set dn : ℕ → ℝ := fun j => h * max (-κ j) 0
  set st : ℕ → ℝ := fun j => q j - up j - (if j = 0 then 0 else dn (j - 1))
  have hupK : up K = 0 := by simp [up, hκK]
  have hdnK : dn K = 0 := by simp [dn, hκK]
  let ι := Fin (K+1) ⊕ (Fin K ⊕ Fin K)
  let μ : ι → ℝ := Sum.elim (fun j => st j) (Sum.elim (fun j => up j) (fun j => dn j))
  let b : ι → ℕ := Sum.elim (fun j => (j : ℕ)) (Sum.elim (fun j => (j : ℕ)) (fun j => (j : ℕ) + 1))
  let c : ι → ℕ := Sum.elim (fun j => (j : ℕ)) (Sum.elim (fun j => (j : ℕ) + 1) (fun j => (j : ℕ)))
  have hsum3 : ∀ G : ι → ℝ, ∑ i, G i = ∑ j : Fin (K+1), G (Sum.inl j) +
      (∑ j : Fin K, G (Sum.inr (Sum.inl j)) + ∑ j : Fin K, G (Sum.inr (Sum.inr j))) := by
    intro G; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hup0 : ∀ j, 0 ≤ up j := fun j => mul_nonneg hh.le (le_max_right _ _)
  have hdn0 : ∀ j, 0 ≤ dn j := fun j => mul_nonneg hh.le (le_max_right _ _)
  have hupl : ∀ j ≤ K, up j ≤ h := fun j hj => by
    have := abs_le.mp (hκ1 j hj)
    simp only [up]; nlinarith [max_le (show κ j ≤ 1 by linarith) zero_le_one]
  have hdnl : ∀ j ≤ K, dn j ≤ h := fun j hj => by
    have := abs_le.mp (hκ1 j hj)
    simp only [dn]; nlinarith [max_le (show -κ j ≤ 1 by linarith) zero_le_one]
  have hμ0 : ∀ i, 0 ≤ μ i := by
    intro i
    rcases i with j | (j | j)
    · show 0 ≤ st j
      have hj : (j:ℕ) ≤ K := Nat.lt_succ_iff.mp j.2
      have := hq0 j hj
      have := hupl j hj
      simp only [st]
      split_ifs with h0
      · linarith
      · have := hdnl ((j:ℕ) - 1) (by omega); linarith
    · exact hup0 j
    · exact hdn0 j
  -- marginals
  have hmb : ∀ k ≤ K, marg μ b k = q k := by
    intro k hk
    simp only [marg]
    rw [hsum3]
    simp only [μ, b, Sum.elim_inl, Sum.elim_inr]
    rw [fin_sum (K+1) (fun j => st j * dl j k),
      fin_sum K (fun j => up j * dl j k),
      fin_sum K (fun j => dn j * dl (j + 1) k), sum_ind_eq, sum_ind_eq, sum_ind_succ,
      if_pos (Nat.lt_succ_of_le hk)]
    have e2 : (if k < K then up k else 0) = up k := by
      split_ifs with h2
      · rfl
      · rw [show k = K by omega, hupK]
    rw [e2]
    simp only [st]
    split_ifs with h3 h4 <;> first | ring1 | (exfalso; omega)
  have hmc : ∀ k ≤ K, marg μ c k = q k + h * (gh k - fh k) := by
    intro k hk
    simp only [marg]
    rw [hsum3]
    simp only [μ, c, Sum.elim_inl, Sum.elim_inr]
    rw [fin_sum (K+1) (fun j => st j * dl j k),
      fin_sum K (fun j => up j * dl (j + 1) k),
      fin_sum K (fun j => dn j * dl j k), sum_ind_eq, sum_ind_succ, sum_ind_eq,
      if_pos (Nat.lt_succ_of_le hk)]
    have e2 : (if k < K then dn k else 0) = dn k := by
      split_ifs with h2
      · rfl
      · rw [show k = K by omega, hdnK]
    rw [e2]
    have hr := hκrec k
    have hm1 : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    simp only [st, up, dn]
    split_ifs with h3 h4
    · subst h3; simp only [if_true] at hr
      linear_combination (-h) * hm1 (κ 0) - h * hr
    · rw [if_neg h3] at hr
      linear_combination (-h) * hm1 (κ k) + h * hm1 (κ (k-1)) - h * hr
    · exfalso; omega
  have hμs : ∑ i, μ i = 1 := by
    have : ∑ i, μ i = ∑ k ∈ range (K+1), marg μ b k := by
      simp only [marg]
      rw [sum_comm]
      refine Fintype.sum_congr _ _ fun i => ?_
      rw [← mul_sum]
      simp only [dl]
      rw [sum_ite_eq (range (K+1)) (b i) (fun _ => (1:ℝ))]
      have hb : b i < K + 1 := by
        rcases i with j | (j | j)
        · exact j.2
        · exact Nat.lt_succ_of_lt j.2
        · exact Nat.succ_lt_succ j.2
      rw [if_pos (mem_range.2 hb), mul_one]
    rw [this, sum_congr rfl fun k hk => hmb k (Nat.lt_succ_iff.mp (mem_range.mp hk)), hqs]
  have hbK : ∀ i, b i ≤ K := by
    intro i; rcases i with j | (j | j)
    · exact Nat.lt_succ_iff.mp j.2
    · exact j.2.le
    · exact j.2
  have hcK : ∀ i, c i ≤ K := by
    intro i; rcases i with j | (j | j)
    · exact Nat.lt_succ_iff.mp j.2
    · exact j.2
    · exact j.2.le
  have : Nonempty ι := ⟨Sum.inl 0⟩
  obtain ⟨X, Y, hX, hY, -, hF⟩ := coupling (a := a) ha hw μ hμ0 hμs b c hbK hcK
  have hXq : Realizes P a w K X q := real_congr hX hmb
  have hYq : Realizes P a w K Y (fun i => q i + h * (gh i - fh i)) := real_congr hY hmc
  rw [real_rho hl hV hXq, real_rho hl hV' hYq]
  -- the profile at X
  obtain ⟨φ, hsub, hφd⟩ := hG X (real_simple hXq)
  have hqpos : ∀ i ≤ K, 0 < q i := fun i hi => by linarith [hq0 i hi]
  set ph : ℕ → ℝ := fun i => φ (gz a w i)
  have hph0 : ∀ i ≤ K, 0 ≤ ph i := fun i hi =>
    prof_nonneg hm (real_bdd hXq) hsub (real_supp hXq hi (hqpos i hi))
  have hphm : ∀ j < K, ph j ≤ ph (j+1) := fun j hj =>
    prof_mono ha hl (real_bdd hXq) hsub (real_supp hXq hj.le (hqpos j hj.le))
      (real_supp hXq hj (hqpos _ hj)) (gz_le hw (Nat.le_succ j))
  have hfd : ∀ k ≤ (n - 2) + 1, ∀ i, i + k ≤ K → 0 ≤ (fd^[k] ph) i := by
    intro k hk i hik
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · simpa using hph0 i (by omega)
      · simp only [Function.iterate_one, fd]; linarith [hphm i (by omega)]
    · have hy : ConsecIn (supp P X) (fun j : Fin (k+1) => a + ((i + j : ℕ) : ℝ) * w) := by
        refine ⟨fun j1 j2 h12 => ?_, fun j => ?_, fun j x hx ⟨h1, h2⟩ => ?_⟩
        · have : ((i + j1 : ℕ) : ℝ) < ((i + j2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_lt_add_left (Fin.lt_def.mp h12) i
          simp only; nlinarith
        · exact real_supp hXq (by have := j.2; omega) (hqpos _ (by have := j.2; omega))
        · obtain ⟨l, -, rfl⟩ := supp_real hXq hx
          have e1 : a + ((i + (j.castSucc : ℕ) : ℕ) : ℝ) * w = gz a w (i + j) := by
            simp [gz, Fin.coe_castSucc]
          have e2 : a + ((i + (j.succ : ℕ) : ℕ) : ℝ) * w = gz a w (i + j + 1) := by
            simp only [gz, Fin.val_succ]; push_cast; ring
          have h1 : gz a w (i + j) < gz a w l := by rw [← e1]; exact h1
          have h2 : gz a w l < gz a w (i + j + 1) := by rw [← e2]; exact h2
          have a1 : i + j < l := by
            by_contra hc; push Not at hc; exact absurd (gz_le hw hc) (not_le.2 h1)
          have a2 : l < i + j + 1 := by
            by_contra hc; push Not at hc; exact absurd (gz_le hw hc) (not_le.2 h2)
          omega
      have h := hφd k hk2 (by omega) _ hy
      rw [dd_grid a w hw φ k i] at h
      have hpos : (0:ℝ) < k.factorial * w ^ k := by positivity
      have := (div_nonneg_iff.mp h)
      rcases this with ⟨h3, -⟩ | ⟨-, h4⟩
      · exact h3
      · linarith
  have hmean : ∑ i ∈ range (K+1), q i * ph i = 1 := by
    rw [← subgrad_mean hc (real_bdd hXq) hsub, real_int hw hXq]
  have hphK : ph K ≤ 1 / ε := by
    have : q K * ph K ≤ 1 := by
      rw [← hmean]
      exact single_le_sum (f := fun i => q i * ph i)
        (fun i hi => mul_nonneg (hqpos i (Nat.lt_succ_iff.mp (mem_range.mp hi))).le
          (hph0 i (Nat.lt_succ_iff.mp (mem_range.mp hi)))) (mem_range.2 (Nat.lt_succ_self K))
    rw [le_div_iff₀ hε]
    nlinarith [hph0 K le_rfl]
  -- the discrete local-utility bound of degree n
  have hstep := disc_n (d := n - 2) (K := K) (φ := ph) (by omega) hfd hK (D := fun i => gh i - fh i)
    (κ := κ) (by rw [sum_sub_distrib, hfs, hgs, sub_self])
    (fun e he1 he2 => hM e he1 (by omega))
    (fun c hc' => by have := hT c hc'; rwa [show n - 1 = n - 2 + 1 by omega] at this)
    (fun j => by simp only [κ]; rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring)
    (fun j hj => hκ1 j hj.le)
  -- the subgradient inequality along the coupling
  have hs := hsub.2 Y (real_bdd hYq)
  have hint : ∫ ω, φ (X ω) * (Y ω - X ω) ∂P =
      h * w * ∑ j ∈ range K, (max (κ j) 0 * ph j - max (-κ j) 0 * ph (j+1)) := by
    rw [hF (fun x y => φ x * (y - x)), hsum3]
    simp only [μ, b, c, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero, zero_add]
    rw [fin_sum K (fun j => up j * (φ (gz a w j) * (gz a w (j+1) - gz a w j))),
      fin_sum K (fun j => dn j * (φ (gz a w (j+1)) * (gz a w j - gz a w (j+1))))]
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have e : gz a w j - gz a w (j+1) = -w := by have := gz_succ a w j; linarith
    rw [gz_succ a w j, e]
    simp only [up, dn, ph]; ring
  rw [hint] at hs
  have hhw : 0 ≤ h * w := mul_nonneg hh.le hw.le
  have hCd := Cd_nonneg (n - 2)
  have hb2 : -(Cd (n - 2) / ε) ≤
      ∑ j ∈ range K, (max (κ j) 0 * ph j - max (-κ j) 0 * ph (j+1)) := by
    have : Cd (n - 2) * ph K ≤ Cd (n - 2) * (1 / ε) := mul_le_mul_of_nonneg_left hphK hCd
    have e : Cd (n - 2) * (1 / ε) = Cd (n - 2) / ε := by ring
    linarith
  have : h * w * (-(Cd (n - 2) / ε)) ≤
      h * w * ∑ j ∈ range K, (max (κ j) 0 * ph j - max (-κ j) 0 * ph (j+1)) :=
    mul_le_mul_of_nonneg_left hb2 hhw
  have e : h * w * (-(Cd (n - 2) / ε)) = -(h * w * Cd (n - 2) / ε) := by ring
  linarith

end RmDeg
end

#print axioms RmDeg.adj_step_n
