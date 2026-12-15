import RmMainGrid

/-!
# One step of the mixture path (rm.tex Lemmas rmP:prud:three:coupling and :dini)

`adj_step`: let `F̂, Ĝ` be weight vectors on the grid `gz a w 0..K` with `F̂ ⪯ Ĝ` in the integer
form (`Σ (ĝ-f̂)_i i ≥ 0`, `Σ (ĝ-f̂)_i ((i-k)_+)^2 ≥ 0`), let `q` be weights with `q_i ≥ 2h` for all
`i ≤ K` and `q_K ≥ ε`, and `q' = q + h(Ĝ - F̂)`.  Under law invariance, monotonicity, cash
additivity and (H) (convexity of `ρ` NOT assumed) on an atomless space,
`ρ(q') ≥ ρ(q) - h w/(2ε)`.  The coupling moves mass `h κ_j^±` between adjacent grid points
(this is the quantile coupling of rm.tex, written as an explicit finite joint law).
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmMain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {a w : ℝ} {K : ℕ}

theorem real_congr {V : Ω → ℝ} {q q' : ℕ → ℝ} (hV : Realizes P a w K V q)
    (h : ∀ i ≤ K, q i = q' i) : Realizes P a w K V q' :=
  ⟨hV.1, hV.2.1, fun i hi => by rw [hV.2.2 i hi, h i hi]⟩

theorem real_supp {V : Ω → ℝ} {q : ℕ → ℝ} (hV : Realizes P a w K V q) {i : ℕ} (hi : i ≤ K)
    (hq : 0 < q i) : gz a w i ∈ supp P V := by
  show 0 < P.real (V ⁻¹' {gz a w i}); rw [hV.2.2 i hi]; exact hq

theorem supp_real {V : Ω → ℝ} {q : ℕ → ℝ} (hV : Realizes P a w K V q) {x : ℝ}
    (hx : x ∈ supp P V) : ∃ i ≤ K, x = gz a w i := by
  by_contra hn
  push Not at hn
  have he : V ⁻¹' {x} = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨i, hi, he⟩ := hV.2.1 ω
    exact hn i hi (h ▸ he)
  have : (0:ℝ) < P.real (V ⁻¹' {x}) := hx
  rw [he] at this; simp at this

theorem sum_ind_eq (F : ℕ → ℝ) (n k : ℕ) :
    ∑ j ∈ range n, F j * dl j k = if k < n then F k else 0 := by
  simp only [dl, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (range n) k F]; simp [Finset.mem_range]

theorem sum_ind_succ (F : ℕ → ℝ) (n k : ℕ) :
    ∑ j ∈ range n, F j * dl (j + 1) k =
      if k = 0 then 0 else if k - 1 < n then F (k - 1) else 0 := by
  rcases k with _ | m
  · simp [dl]
  · simp only [Nat.succ_ne_zero, if_false, add_tsub_cancel_right]
    rw [← sum_ind_eq F n m]
    exact sum_congr rfl fun j _ => by simp only [dl, Nat.add_right_cancel_iff]

theorem fin_sum (n : ℕ) (F : ℕ → ℝ) : ∑ j : Fin n, F j = ∑ j ∈ range n, F j :=
  Fin.sum_univ_eq_sum_range F n

/-- convexity on consecutive grid atoms -/
theorem grid_convex (hw : 0 < w) {V : Ω → ℝ} {q : ℕ → ℝ} (hV : Realizes P a w K V q) {φ : ℝ → ℝ}
    (hφ : ConvexOnSupp (supp P V) φ) {j : ℕ} (hj : j + 2 ≤ K) (hq : ∀ i ≤ K, 0 < q i) :
    φ (gz a w (j+1)) - φ (gz a w j) ≤ φ (gz a w (j+2)) - φ (gz a w (j+1)) := by
  have h := hφ (gz a w j) (gz a w (j+1)) (gz a w (j+2))
    (real_supp hV (by omega) (hq _ (by omega))) (real_supp hV (by omega) (hq _ (by omega)))
    (real_supp hV hj (hq _ hj)) (gz_lt hw (by omega)) (gz_lt hw (by omega))
    (fun x hx ⟨h1, h2⟩ => by
      obtain ⟨i, -, rfl⟩ := supp_real hV hx
      have a1 : j < i := by
        by_contra hc; push Not at hc; exact absurd (gz_le hw hc) (not_le.2 h1)
      have a2 : i < j + 1 := by
        by_contra hc; push Not at hc; exact absurd (gz_le hw hc) (not_le.2 h2)
      omega)
    (fun x hx ⟨h1, h2⟩ => by
      obtain ⟨i, -, rfl⟩ := supp_real hV hx
      have a1 : j + 1 < i := by
        by_contra hc; push Not at hc; exact absurd (gz_le hw hc) (not_le.2 h1)
      have a2 : i < j + 2 := by
        by_contra hc; push Not at hc; exact absurd (gz_le hw hc) (not_le.2 h2)
      omega)
  rw [gz_succ, show gz a w (j+2) - gz a w (j+1) = w from gz_succ a w (j+1)] at h
  rwa [div_le_div_iff_of_pos_right hw] at h

theorem adj_step {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hw : 0 < w) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) (hH : CondH P ρ) {fh gh : ℕ → ℝ}
    (hf0 : ∀ i ≤ K, 0 ≤ fh i) (hg0 : ∀ i ≤ K, 0 ≤ gh i)
    (hfs : ∑ i ∈ range (K+1), fh i = 1) (hgs : ∑ i ∈ range (K+1), gh i = 1)
    (hS1 : 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * i)
    (hS2 : ∀ k < K, 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * (max ((i:ℝ) - k) 0) ^ 2)
    {q : ℕ → ℝ} {h ε : ℝ} (hh : 0 < h) (hq0 : ∀ i ≤ K, 2 * h ≤ q i)
    (hqs : ∑ i ∈ range (K+1), q i = 1) (hε : 0 < ε) (hqK : ε ≤ q K) {V V' : Ω → ℝ}
    (hV : Realizes P a w K V q) (hV' : Realizes P a w K V' (fun i => q i + h * (gh i - fh i))) :
    ρ V - h * w / (2 * ε) ≤ ρ V' := by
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
  obtain ⟨φ, hφc, hsub⟩ := hH X (real_simple hXq)
  have hqpos : ∀ i ≤ K, 0 < q i := fun i hi => by linarith [hq0 i hi]
  set ph : ℕ → ℝ := fun i => φ (gz a w i)
  have hph0 : ∀ i ≤ K, 0 ≤ ph i := fun i hi =>
    prof_nonneg hm (real_bdd hXq) hsub (real_supp hXq hi (hqpos i hi))
  have hphm : ∀ j < K, ph j ≤ ph (j+1) := fun j hj =>
    prof_mono ha hl (real_bdd hXq) hsub (real_supp hXq hj.le (hqpos j hj.le))
      (real_supp hXq hj (hqpos _ hj)) (gz_le hw (Nat.le_succ j))
  have hphc : ∀ k < K, 0 ≤ secDiff ph k := by
    intro k hk
    simp only [secDiff]
    split_ifs with h0
    · subst h0; linarith [hphm 0 hk]
    · have := grid_convex hw hXq hφc (j := k - 1) (by omega) hqpos
      rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at this
      simp only [ph]; linarith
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
  -- the discrete local utility and the one-step bound
  have hloc := disc_local K (fun i => gh i - fh i) ph
    (by rw [sum_sub_distrib, hfs, hgs, sub_self]) hS1 hS2 (hph0 0 (Nat.zero_le _)) hphc
  have hloc' : 0 ≤ ∑ j ∈ range K, κ j * (ph j + ph (j+1)) := by
    convert hloc using 2 with j
    simp only [κ]; rw [← sum_neg_distrib]; congr 1; exact sum_congr rfl fun i _ => by ring
  have hstep := disc_step K κ ph (fun j hj => hκ1 j hj.le) hphm hloc'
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
  have hb2 : -(1 / ε) / 2 ≤ ∑ j ∈ range K, (max (κ j) 0 * ph j - max (-κ j) 0 * ph (j+1)) := by
    have := hph0 0 (Nat.zero_le _); linarith
  have : h * w * (-(1 / ε) / 2) ≤
      h * w * ∑ j ∈ range K, (max (κ j) 0 * ph j - max (-κ j) 0 * ph (j+1)) :=
    mul_le_mul_of_nonneg_left hb2 hhw
  have e : h * w * (-(1 / ε) / 2) = -(h * w / (2 * ε)) := by field_simp
  linarith

end RmMain
end

#print axioms RmMain.adj_step
