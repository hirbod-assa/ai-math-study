import Mathlib

/-!
Claim `amb:thm:nec` (5): two degenerate instances with `n = 2` which are convex (hence AC convex)
for every `λ > 0` while (iii) (and `λ ≥ 1`) fails.  Parts (1)-(3) are `nec_i`, `nec_ii`,
`nec_iii_a`, `nec_iii_b` (PROOF/LEAN/LP-F/F634, repeated below); part (4) is `LPF.nec_four` in
`amb_thm_suff.lean`.

D1: `v+ = p1` (1 on `S`, else 0), `v- = m1 = |A|/2`.  D2: `v+ = v- = d2` (point mass at state 0;
states are numbered 0,1 here, 1,2 in the document).  `Convex'` : all upper contour sets of `V` are
convex.  For D1, (iii)(a) fails at `B = {0}` when `λ < 2`; for D2 both (iii)(a) and (iii)(b) fail
at the event `{0}` when `λ < 1` (confirming the repaired sentence of the document).
-/

set_option linter.all false

open Finset MeasureTheory

namespace LPF

section Choquet

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- strict upper level set `{X > t}` -/
noncomputable def upper (X : S → ℝ) (t : ℝ) : Finset S := univ.filter (fun s => t < X s)

/-- Choquet integral of a game, CREDIT's integral formula. -/
noncomputable def choquet (W : Finset S → ℝ) (X : S → ℝ) : ℝ :=
  (∫ t in Set.Ioi (0:ℝ), W (upper X t)) + ∫ t in Set.Iic (0:ℝ), (W (upper X t) - W univ)

lemma upper_anti (X : S → ℝ) {t t' : ℝ} (h : t ≤ t') : upper X t' ⊆ upper X t := by
  intro s hs; simp only [upper, mem_filter, mem_univ, true_and] at hs ⊢; linarith

lemma ii_indicator (T : Set ℝ) (hT : MeasurableSet T) (w a b : ℝ) :
    IntervalIntegrable (T.indicator (fun _ => w)) volume a b := by
  constructor <;> exact (integrableOn_const (by simp) (by simp)).indicator hT

lemma ii_upper (W : Finset S → ℝ) (X : S → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => W (upper X t)) volume a b := by
  have hfun : (fun t => W (upper X t)) =
      ∑ A : Finset S, ({t | upper X t = A} : Set ℝ).indicator (fun _ => W A) := by
    funext t
    simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite_eq]; simp
  rw [hfun]
  refine IntervalIntegrable.sum _ (fun A _ => ii_indicator _ ?_ _ _ _)
  apply Set.OrdConnected.measurableSet
  refine ⟨fun x hx y hy t ht => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  apply le_antisymm
  · rw [← hx]; exact upper_anti X ht.1
  · rw [← hy]; exact upper_anti X ht.2

lemma integral_const_of_Ioo {f : ℝ → ℝ} {a b w : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Ioo a b, f t = w) : ∫ t in a..b, f t = (b - a) * w := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hf, setIntegral_const]
  simp [Real.volume_real_Ioo_of_le hab]

/-- The Choquet integral as `a W(S) + ∫_a^b W(X>t) dt` for any `a < min X`, `b ≥ max X` -/
theorem choquet_eq_interval (W : Finset S → ℝ) (hW : W ∅ = 0) (X : S → ℝ) (a b : ℝ)
    (ha : ∀ s, a < X s) (hb : ∀ s, X s ≤ b) :
    choquet W X = a * W univ + ∫ t in a..b, W (upper X t) := by
  have hlow : ∀ t, t ≤ a → upper X t = univ := by
    intro t ht; ext s; simp only [upper, mem_filter, mem_univ, true_and, iff_true]; linarith [ha s]
  have hhigh : ∀ t, b ≤ t → upper X t = ∅ := by
    intro t ht; ext s; simp only [upper, mem_filter, mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]; linarith [hb s]
  set a' := min a 0 with ha'
  set b' := max b 0 with hb'
  have ha'a : a' ≤ a := min_le_left _ _
  have hbb' : b ≤ b' := le_max_left _ _
  have ha'0 : a' ≤ 0 := min_le_right _ _
  have h0b' : 0 ≤ b' := le_max_right _ _
  have I1 : (∫ t in Set.Ioi (0:ℝ), W (upper X t)) = ∫ t in (0:ℝ)..b', W (upper X t) := by
    rw [intervalIntegral.integral_of_le h0b']
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hx
    rw [hhigh x (by linarith [hx.2 hx.1])]; exact hW
  have I2 : (∫ t in Set.Iic (0:ℝ), (W (upper X t) - W univ))
      = ∫ t in a'..0, (W (upper X t) - W univ) := by
    rw [intervalIntegral.integral_of_le ha'0]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic Set.Ioc_subset_Iic_self
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and, not_le] at hx
    have : x ≤ a' := by
      by_contra h; push Not at h; exact absurd (hx.2 h) (not_lt.mpr hx.1)
    rw [hlow x (by linarith)]; ring
  have I3 : ∫ t in a'..0, (W (upper X t) - W univ)
      = (∫ t in a'..0, W (upper X t)) - (0 - a') * W univ := by
    rw [intervalIntegral.integral_sub (ii_upper W X _ _) intervalIntegrable_const]
    simp
  have I4 : ∫ t in a'..a, W (upper X t) = (a - a') * W univ := by
    apply integral_const_of_Ioo ha'a
    intro t ht; rw [hlow t ht.2.le]
  have I5 : ∫ t in b..b', W (upper X t) = (b' - b) * 0 := by
    apply integral_const_of_Ioo hbb'
    intro t ht; rw [hhigh t ht.1.le]; exact hW
  have hii := ii_upper W X
  unfold choquet
  rw [I1, I2, I3]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hii a' 0) (hii 0 b')
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hii a' a) (hii a b')
  have e3 := intervalIntegral.integral_add_adjacent_intervals (hii a b) (hii b b')
  linarith

end Choquet

section Runs

variable {n : ℕ}

/-- pseudo-convexity, CREDIT form: `W A ≤ W (A ∪ B) - W B ≤ W S - W (S \ A)` for disjoint `A, B`. -/
def PseudoConvex {S : Type*} [Fintype S] [DecidableEq S] (W : Finset S → ℝ) : Prop :=
  ∀ A B : Finset S, Disjoint A B → W A ≤ W (A ∪ B) - W B ∧ W (A ∪ B) - W B ≤ W univ - W (univ \ A)

lemma PseudoConvex.super {S : Type*} [Fintype S] [DecidableEq S] {W : Finset S → ℝ}
    (h : PseudoConvex W) {A B : Finset S} (hAB : Disjoint A B) : W A + W B ≤ W (A ∪ B) := by
  have := (h A B hAB).1; linarith

lemma PseudoConvex.cover {S : Type*} [Fintype S] [DecidableEq S] {W : Finset S → ℝ}
    (h : PseudoConvex W) {A B : Finset S} (hAB : A ∪ B = univ) :
    W A + W B ≤ W univ + W (A ∩ B) := by
  have hd : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_sdiff, mem_inter] at hx1 hx2; exact hx1.2 hx2.2
  have h2 := (h (A \ B) (A ∩ B) hd).2
  have e1 : A \ B ∪ A ∩ B = A := Finset.sdiff_union_inter A B
  have e2 : univ \ (A \ B) = B := by
    ext x; simp only [mem_sdiff, mem_univ, true_and, not_and, not_not]
    constructor
    · intro hx
      by_contra hxB
      have : x ∈ A ∪ B := by rw [hAB]; exact mem_univ x
      rcases mem_union.mp this with hA | hB
      · exact hxB (hx hA)
      · exact hxB hB
    · intro hx _; exact hx
  rw [e1, e2] at h2; linarith

/-- the run bound `R(A)` on `Fin (n+1)` -/
noncomputable def Rb (W : Finset (Fin (n+1)) → ℝ) (A : Finset (Fin (n+1))) : ℝ :=
  (∑ g : Fin n, if g.castSucc ∉ A ∧ g.succ ∈ A then W (Finset.Ici g.succ) - W univ else 0)
  + (∑ g : Fin n, if g.castSucc ∈ A ∧ g.succ ∉ A then W (Finset.Iic g.castSucc) else 0)
  + (if Fin.last n ∈ A then W univ else 0)

lemma Rb_union (W : Finset (Fin (n+1)) → ℝ) (B C : Finset (Fin (n+1))) (hBC : Disjoint B C)
    (h1 : ∀ g : Fin n, ¬ (g.castSucc ∈ B ∧ g.succ ∈ C))
    (h2 : ∀ g : Fin n, ¬ (g.castSucc ∈ C ∧ g.succ ∈ B)) :
    Rb W (B ∪ C) = Rb W B + Rb W C := by
  have hd : ∀ x, x ∈ B → x ∉ C := fun x hx hxC => Finset.disjoint_left.mp hBC hx hxC
  unfold Rb
  have s1 : (∑ g : Fin n, if g.castSucc ∉ B ∪ C ∧ g.succ ∈ B ∪ C then
        W (Finset.Ici g.succ) - W univ else 0)
      = (∑ g : Fin n, if g.castSucc ∉ B ∧ g.succ ∈ B then W (Finset.Ici g.succ) - W univ else 0)
        + ∑ g : Fin n, if g.castSucc ∉ C ∧ g.succ ∈ C then W (Finset.Ici g.succ) - W univ else 0 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro g _
    have := h1 g; have := h2 g; have := hd g.castSucc; have := hd g.succ
    by_cases a1 : g.castSucc ∈ B <;> by_cases a2 : g.castSucc ∈ C <;>
      by_cases a3 : g.succ ∈ B <;> by_cases a4 : g.succ ∈ C <;> simp_all
  have s2 : (∑ g : Fin n, if g.castSucc ∈ B ∪ C ∧ g.succ ∉ B ∪ C then
        W (Finset.Iic g.castSucc) else 0)
      = (∑ g : Fin n, if g.castSucc ∈ B ∧ g.succ ∉ B then W (Finset.Iic g.castSucc) else 0)
        + ∑ g : Fin n, if g.castSucc ∈ C ∧ g.succ ∉ C then W (Finset.Iic g.castSucc) else 0 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro g _
    have := h1 g; have := h2 g; have := hd g.castSucc; have := hd g.succ
    by_cases a1 : g.castSucc ∈ B <;> by_cases a2 : g.castSucc ∈ C <;>
      by_cases a3 : g.succ ∈ B <;> by_cases a4 : g.succ ∈ C <;> simp_all
  have s3 : (if Fin.last n ∈ B ∪ C then W univ else 0)
      = (if Fin.last n ∈ B then W univ else 0) + (if Fin.last n ∈ C then W univ else 0) := by
    have := hd (Fin.last n)
    by_cases a1 : Fin.last n ∈ B <;> by_cases a2 : Fin.last n ∈ C <;> simp_all
  rw [s1, s2, s3]; ring

/-- `R` of an interval `[l, r]` -/
lemma Rb_Icc (W : Finset (Fin (n+1)) → ℝ) (l r : Fin (n+1)) (hlr : l ≤ r) :
    Rb W (Finset.Icc l r) = (if l.val = 0 then 0 else W (Finset.Ici l) - W univ)
      + (if r = Fin.last n then 0 else W (Finset.Iic r))
      + (if r = Fin.last n then W univ else 0) := by
  unfold Rb
  have hlr' : l.val ≤ r.val := hlr
  congr 1; congr 1
  · by_cases hl : l.val = 0
    · rw [if_pos hl]; apply Finset.sum_eq_zero; intro g _
      rw [if_neg]; intro hc
      simp only [Finset.mem_Icc, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hc; omega
    · rw [if_neg hl]
      have hg0 : l.val - 1 < n := by have := r.isLt; omega
      rw [Finset.sum_eq_single ⟨l.val - 1, hg0⟩]
      · have hs : (⟨l.val - 1, hg0⟩ : Fin n).succ = l := by ext; simp only [Fin.val_succ]; omega
        rw [if_pos, hs]
        rw [hs]; simp only [Finset.mem_Icc, Fin.le_def, Fin.val_castSucc]; omega
      · intro g _ hg; rw [if_neg]; intro hc
        simp only [Finset.mem_Icc, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hc
        apply hg; ext; simp only; omega
      · simp
  · by_cases hr : r = Fin.last n
    · rw [if_pos hr]; apply Finset.sum_eq_zero; intro g _
      rw [if_neg]; subst hr; intro hc
      simp only [Finset.mem_Icc, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hc
      have := g.isLt; omega
    · rw [if_neg hr]
      have hrv : r.val < n := by
        have := r.isLt
        rcases Nat.lt_or_ge r.val n with h | h
        · exact h
        · exact absurd (Fin.ext (by simp only [Fin.val_last]; omega)) hr
      rw [Finset.sum_eq_single ⟨r.val, hrv⟩]
      · rw [if_pos]
        · rfl
        · simp only [Finset.mem_Icc, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
      · intro g _ hg; rw [if_neg]; intro hc
        simp only [Finset.mem_Icc, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hc
        apply hg; ext; simp only; omega
      · simp
  · by_cases hr : r = Fin.last n
    · subst hr; simp [Finset.mem_Icc, hlr]
    · rw [if_neg hr, if_neg]
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _
      exact lt_of_le_of_ne (Fin.le_last r) hr

lemma Rb_empty (W : Finset (Fin (n+1)) → ℝ) : Rb W ∅ = 0 := by
  simp [Rb]

/-- interval bound: `R([l,r]) ≤ W([l,r])`, with equality if the interval touches an end. -/
lemma Rb_Icc_le (W : Finset (Fin (n+1)) → ℝ) (hpc : PseudoConvex W) (l r : Fin (n+1))
    (hlr : l ≤ r) : Rb W (Finset.Icc l r) ≤ W (Finset.Icc l r) ∧
      (l.val = 0 ∨ r = Fin.last n → Rb W (Finset.Icc l r) = W (Finset.Icc l r)) := by
  rw [Rb_Icc W l r hlr]
  have hlr' : l.val ≤ r.val := hlr
  by_cases hl : l.val = 0 <;> by_cases hr : r = Fin.last n
  · have e : Finset.Icc l r = univ := by
      ext x; simp only [Finset.mem_Icc, Fin.le_def, mem_univ, iff_true]; subst hr
      simp only [Fin.val_last]; have := x.isLt; omega
    rw [e]; simp [hl, hr]
  · have e : Finset.Icc l r = Finset.Iic r := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Iic, Fin.le_def]; omega
    simp [hl, hr, e]
  · have e : Finset.Icc l r = Finset.Ici l := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_def]; subst hr
      simp only [Fin.val_last]; have := x.isLt; omega
    rw [e]; simp [hl, hr]
  · rw [if_neg hl, if_neg hr, if_neg hr]
    have e1 : Finset.Ici l ∪ Finset.Iic r = univ := by
      ext x; simp only [mem_union, Finset.mem_Ici, Finset.mem_Iic, Fin.le_def, mem_univ, iff_true]
      omega
    have e2 : Finset.Ici l ∩ Finset.Iic r = Finset.Icc l r := by
      ext x; simp only [mem_inter, Finset.mem_Ici, Finset.mem_Iic, Finset.mem_Icc]
    have := hpc.cover e1
    rw [e2] at this
    refine ⟨by linarith, ?_⟩
    rintro (h | h)
    · exact absurd h hl
    · exact absurd h hr

/-- **Run lemma**: for a pseudo-convex game, `R(A) ≤ W(A)` for every `A ⊆ Fin (n+1)`. -/
theorem Rb_le (W : Finset (Fin (n+1)) → ℝ) (hW0 : W ∅ = 0) (hpc : PseudoConvex W) :
    ∀ A : Finset (Fin (n+1)), Rb W A ≤ W A := by
  intro A
  induction' hc : A.card using Nat.strong_induction_on with k ih generalizing A
  rcases A.eq_empty_or_nonempty with hA | hne
  · subst hA; rw [Rb_empty, hW0]
  set r := A.max' hne with hr
  set T := univ.filter (fun s : Fin (n+1) => s ≤ r ∧ Finset.Icc s r ⊆ A) with hT
  have hrT : r ∈ T := by
    simp only [hT, mem_filter, mem_univ, true_and]
    refine ⟨le_refl r, ?_⟩
    rw [Finset.Icc_self]; exact Finset.singleton_subset_iff.mpr (A.max'_mem hne)
  set l := T.min' ⟨r, hrT⟩ with hl
  have hlT : l ∈ T := T.min'_mem _
  simp only [hT, mem_filter, mem_univ, true_and] at hlT
  obtain ⟨hlr, hIA⟩ := hlT
  have hAr : ∀ s ∈ A, s ≤ r := fun s hs => A.le_max' s hs
  have hsep : ∀ s ∈ A, s < l → s.val + 1 < l.val := by
    intro s hs hsl
    have hsl' : s.val < l.val := hsl
    by_contra hcon
    have heq : s.val + 1 = l.val := by omega
    have hsT : s ∈ T := by
      simp only [hT, mem_filter, mem_univ, true_and]
      refine ⟨le_trans (le_of_lt hsl) hlr, ?_⟩
      intro x hx
      simp only [Finset.mem_Icc, Fin.le_def] at hx
      by_cases hxs : x = s
      · rw [hxs]; exact hs
      · apply hIA; simp only [Finset.mem_Icc, Fin.le_def]
        have : x.val ≠ s.val := fun h => hxs (Fin.ext h)
        constructor <;> omega
    have := T.min'_le s hsT
    rw [← hl] at this
    exact absurd hsl (not_lt.mpr this)
  set A' := A.filter (fun s => s < l) with hA'
  have hAdec : A = A' ∪ Finset.Icc l r := by
    ext x; simp only [hA', mem_union, mem_filter, Finset.mem_Icc]
    constructor
    · intro hx
      by_cases hxl : x < l
      · exact Or.inl ⟨hx, hxl⟩
      · exact Or.inr ⟨not_lt.mp hxl, hAr x hx⟩
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hIA (Finset.mem_Icc.mpr hx)
  have hdisj : Disjoint A' (Finset.Icc l r) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [hA', mem_filter] at hx1; simp only [Finset.mem_Icc] at hx2
    exact absurd hx2.1 (not_le.mpr hx1.2)
  have hcard : A'.card < k := by
    rw [← hc]; apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    have hlA : l ∈ A := hIA (Finset.mem_Icc.mpr ⟨le_refl l, hlr⟩)
    have := hsub hlA
    simp only [hA', mem_filter, lt_irrefl, and_false] at this
  have hRb : Rb W A = Rb W A' + Rb W (Finset.Icc l r) := by
    rw [hAdec]
    apply Rb_union W _ _ hdisj
    · rintro g ⟨h1, h2⟩
      simp only [hA', mem_filter] at h1; simp only [Finset.mem_Icc, Fin.le_def] at h2
      have := hsep _ h1.1 h1.2
      simp only [Fin.val_castSucc] at this; simp only [Fin.val_succ] at h2; omega
    · rintro g ⟨h1, h2⟩
      simp only [hA', mem_filter] at h2; simp only [Finset.mem_Icc, Fin.le_def] at h1
      have h3 : g.succ.val < l.val := h2.2
      simp only [Fin.val_castSucc] at h1; simp only [Fin.val_succ] at h3; omega
  have hW : W A' + W (Finset.Icc l r) ≤ W A := by
    rw [hAdec]; exact hpc.super hdisj
  have h1 := ih A'.card hcard A' rfl
  have h2 := (Rb_Icc_le W hpc l r hlr).1
  linarith

/-- equality for up-closed sets (upper level sets of nondecreasing acts) -/
lemma Rb_upclosed (W : Finset (Fin (n+1)) → ℝ) (hW0 : W ∅ = 0) (hpc : PseudoConvex W)
    (A : Finset (Fin (n+1))) (hA : ∀ x ∈ A, ∀ y, x ≤ y → y ∈ A) : Rb W A = W A := by
  rcases A.eq_empty_or_nonempty with he | hne
  · subst he; rw [Rb_empty, hW0]
  have e : A = Finset.Icc (A.min' hne) (Fin.last n) := by
    ext x; simp only [Finset.mem_Icc]
    constructor
    · intro hx; exact ⟨A.min'_le x hx, Fin.le_last x⟩
    · intro hx; exact hA _ (A.min'_mem hne) x hx.1
  rw [e]; exact (Rb_Icc_le W hpc _ _ (Fin.le_last _)).2 (Or.inr rfl)

/-- equality for down-closed sets (upper level sets of nonincreasing acts) -/
lemma Rb_downclosed (W : Finset (Fin (n+1)) → ℝ) (hW0 : W ∅ = 0) (hpc : PseudoConvex W)
    (A : Finset (Fin (n+1))) (hA : ∀ x ∈ A, ∀ y, y ≤ x → y ∈ A) : Rb W A = W A := by
  rcases A.eq_empty_or_nonempty with he | hne
  · subst he; rw [Rb_empty, hW0]
  have e : A = Finset.Icc 0 (A.max' hne) := by
    ext x; simp only [Finset.mem_Icc]
    constructor
    · intro hx; exact ⟨Fin.zero_le x, A.le_max' x hx⟩
    · intro hx; exact hA _ (A.max'_mem hne) x hx.2
  rw [e]; exact (Rb_Icc_le W hpc _ _ (Fin.zero_le _)).2 (Or.inl rfl)

lemma ite_Ico_eq (c d w : ℝ) :
    (fun t : ℝ => if c ≤ t ∧ t < d then w else 0) = (Set.Ico c d).indicator (fun _ => w) := by
  funext t; simp [Set.indicator_apply, Set.mem_Ico]

lemma ite_Iio_eq (d w : ℝ) :
    (fun t : ℝ => if t < d then w else 0) = (Set.Iio d).indicator (fun _ => w) := by
  funext t; simp [Set.indicator_apply, Set.mem_Iio]

lemma ii_Ico (c d w a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => if c ≤ t ∧ t < d then w else 0) volume a b := by
  rw [ite_Ico_eq]; exact ii_indicator _ measurableSet_Ico _ _ _

lemma ii_Iio (d w a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t < d then w else 0) volume a b := by
  rw [ite_Iio_eq]; exact ii_indicator _ measurableSet_Iio _ _ _

lemma int_Ico (c d w a b : ℝ) (hac : a ≤ c) (hcb : c ≤ b) (had : a ≤ d) (hdb : d ≤ b) :
    ∫ t in a..b, (if c ≤ t ∧ t < d then w else 0) = max (d - c) 0 * w := by
  rcases le_or_gt d c with hdc | hcd
  · rw [max_eq_right (by linarith)]
    have : (fun t : ℝ => if c ≤ t ∧ t < d then w else 0) = fun _ => 0 := by
      funext t; rw [if_neg]; rintro ⟨h1, h2⟩; linarith
    rw [this]; simp
  · rw [max_eq_left (by linarith)]
    have e1 := intervalIntegral.integral_add_adjacent_intervals (ii_Ico c d w a c) (ii_Ico c d w c b)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (ii_Ico c d w c d) (ii_Ico c d w d b)
    have i1 : ∫ t in a..c, (if c ≤ t ∧ t < d then w else 0) = (c - a) * 0 :=
      integral_const_of_Ioo hac (fun t ht => by rw [if_neg]; rintro ⟨h1, _⟩; linarith [ht.2])
    have i2 : ∫ t in c..d, (if c ≤ t ∧ t < d then w else 0) = (d - c) * w :=
      integral_const_of_Ioo hcd.le (fun t ht => by rw [if_pos]; exact ⟨ht.1.le, ht.2⟩)
    have i3 : ∫ t in d..b, (if c ≤ t ∧ t < d then w else 0) = (b - d) * 0 :=
      integral_const_of_Ioo hdb (fun t ht => by rw [if_neg]; rintro ⟨_, h2⟩; linarith [ht.1])
    linarith

lemma int_Iio (d w a b : ℝ) (had : a ≤ d) (hdb : d ≤ b) :
    ∫ t in a..b, (if t < d then w else 0) = (d - a) * w := by
  have e1 := intervalIntegral.integral_add_adjacent_intervals (ii_Iio d w a d) (ii_Iio d w d b)
  have i1 : ∫ t in a..d, (if t < d then w else 0) = (d - a) * w :=
    integral_const_of_Ioo had (fun t ht => by rw [if_pos ht.2])
  have i2 : ∫ t in d..b, (if t < d then w else 0) = (b - d) * 0 :=
    integral_const_of_Ioo hdb (fun t ht => by rw [if_neg]; linarith [ht.1])
  linarith

/-- explicit value of `∫_a^b R({Z > t}) dt` -/
noncomputable def Eint (W : Finset (Fin (n+1)) → ℝ) (Z : Fin (n+1) → ℝ) (a : ℝ) : ℝ :=
  (∑ g : Fin n, max (Z g.succ - Z g.castSucc) 0 * (W (Finset.Ici g.succ) - W univ))
  + (∑ g : Fin n, max (Z g.castSucc - Z g.succ) 0 * W (Finset.Iic g.castSucc))
  + (Z (Fin.last n) - a) * W univ

lemma int_Rb (W : Finset (Fin (n+1)) → ℝ) (Z : Fin (n+1) → ℝ) (a b : ℝ)
    (ha : ∀ i, a ≤ Z i) (hb : ∀ i, Z i ≤ b) :
    ∫ t in a..b, Rb W (upper Z t) = Eint W Z a := by
  have hfun : (fun t => Rb W (upper Z t)) = fun t =>
      (∑ g : Fin n, (if Z g.castSucc ≤ t ∧ t < Z g.succ then W (Finset.Ici g.succ) - W univ else 0))
      + (∑ g : Fin n, (if Z g.succ ≤ t ∧ t < Z g.castSucc then W (Finset.Iic g.castSucc) else 0))
      + (if t < Z (Fin.last n) then W univ else 0) := by
    funext t
    unfold Rb
    simp only [upper, mem_filter, mem_univ, true_and, not_lt]
    congr 2
    apply Finset.sum_congr rfl; intro g _
    congr 1; exact propext and_comm
  rw [hfun]
  have iA : IntervalIntegrable (fun t => ∑ g : Fin n,
      (if Z g.castSucc ≤ t ∧ t < Z g.succ then W (Finset.Ici g.succ) - W univ else 0)) volume a b := by
    have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (univ : Finset (Fin n))
      (f := fun g t => if Z g.castSucc ≤ t ∧ t < Z g.succ then W (Finset.Ici g.succ) - W univ else 0)
      (fun g _ => ii_Ico _ _ _ _ _)
    convert this using 1; funext t; simp [Finset.sum_apply]
  have iB : IntervalIntegrable (fun t => ∑ g : Fin n,
      (if Z g.succ ≤ t ∧ t < Z g.castSucc then W (Finset.Iic g.castSucc) else 0)) volume a b := by
    have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (univ : Finset (Fin n))
      (f := fun g t => if Z g.succ ≤ t ∧ t < Z g.castSucc then W (Finset.Iic g.castSucc) else 0)
      (fun g _ => ii_Ico _ _ _ _ _)
    convert this using 1; funext t; simp [Finset.sum_apply]
  rw [intervalIntegral.integral_add (iA.add iB) (ii_Iio _ _ _ _),
    intervalIntegral.integral_add iA iB,
    intervalIntegral.integral_finsetSum (fun g _ => ii_Ico _ _ _ _ _),
    intervalIntegral.integral_finsetSum (fun g _ => ii_Ico _ _ _ _ _),
    int_Iio _ _ _ _ (ha _) (hb _)]
  unfold Eint
  congr 2
  · apply Finset.sum_congr rfl; intro g _
    exact int_Ico _ _ _ _ _ (ha _) (hb _) (ha _) (hb _)
  · apply Finset.sum_congr rfl; intro g _
    exact int_Ico _ _ _ _ _ (ha _) (hb _) (ha _) (hb _)

lemma key_gap (x1 x2 y1 y2 U L WS : ℝ) (hx : x1 ≤ x2) (hy : y2 ≤ y1) (h : U + L ≤ WS) :
    max (x2 - x1) 0 * (U - WS) + max (x1 - x2) 0 * L
      + (max (y2 - y1) 0 * (U - WS) + max (y1 - y2) 0 * L)
      ≤ max ((x2 + y2) - (x1 + y1)) 0 * (U - WS) + max ((x1 + y1) - (x2 + y2)) 0 * L := by
  rw [max_eq_left (by linarith : (0:ℝ) ≤ x2 - x1), max_eq_right (by linarith : x1 - x2 ≤ 0),
    max_eq_right (by linarith : y2 - y1 ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ y1 - y2)]
  rcases le_total (x2 - x1) (y1 - y2) with hc | hc
  · rw [max_eq_right (by linarith : (x2 + y2) - (x1 + y1) ≤ 0),
      max_eq_left (by linarith : (0:ℝ) ≤ (x1 + y1) - (x2 + y2))]
    nlinarith
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ (x2 + y2) - (x1 + y1)),
      max_eq_right (by linarith : (x1 + y1) - (x2 + y2) ≤ 0)]
    nlinarith

/-- **Lemma 6.32 on ordered states**: `X` nondecreasing, `Y` nonincreasing on `Fin (n+1)`. -/
theorem acs_ordered (W : Finset (Fin (n+1)) → ℝ) (hW0 : W ∅ = 0) (hpc : PseudoConvex W)
    (X Y : Fin (n+1) → ℝ) (hX : Monotone X) (hY : Antitone Y) :
    choquet W X + choquet W Y ≤ choquet W (X + Y) := by
  set B : ℝ := ∑ i, (|X i| + |Y i|) + 1 with hB
  have hXi : ∀ i, |X i| + |Y i| ≤ ∑ j, (|X j| + |Y j|) := fun i =>
    Finset.single_le_sum (f := fun j => |X j| + |Y j|) (fun j _ => by positivity) (mem_univ i)
  have bX : ∀ i, -B < X i ∧ X i ≤ B := by
    intro i; have := hXi i; have := abs_nonneg (Y i)
    constructor <;> [linarith [neg_abs_le (X i)]; linarith [le_abs_self (X i)]]
  have bY : ∀ i, -B < Y i ∧ Y i ≤ B := by
    intro i; have := hXi i; have := abs_nonneg (X i)
    constructor <;> [linarith [neg_abs_le (Y i)]; linarith [le_abs_self (Y i)]]
  have bZ : ∀ i, -B < (X + Y) i ∧ (X + Y) i ≤ B := by
    intro i; have := hXi i; simp only [Pi.add_apply]
    constructor <;> [linarith [neg_abs_le (Y i), neg_abs_le (X i)];
      linarith [le_abs_self (X i), le_abs_self (Y i)]]
  have hBpos : -B ≤ B := by
    have : (0:ℝ) ≤ ∑ i, (|X i| + |Y i|) := Finset.sum_nonneg (fun j _ => by positivity)
    linarith
  -- X
  have cX : choquet W X = -B * W univ + Eint W X (-B) := by
    rw [choquet_eq_interval W hW0 X (-B) B (fun i => (bX i).1) (fun i => (bX i).2),
      ← int_Rb W X (-B) B (fun i => (bX i).1.le) (fun i => (bX i).2)]
    congr 1
    apply intervalIntegral.integral_congr; intro t _
    simp only
    rw [Rb_upclosed W hW0 hpc]
    intro x hx y hxy
    simp only [upper, mem_filter, mem_univ, true_and] at hx ⊢
    exact lt_of_lt_of_le hx (hX hxy)
  have cY : choquet W Y = -B * W univ + Eint W Y (-B) := by
    rw [choquet_eq_interval W hW0 Y (-B) B (fun i => (bY i).1) (fun i => (bY i).2),
      ← int_Rb W Y (-B) B (fun i => (bY i).1.le) (fun i => (bY i).2)]
    congr 1
    apply intervalIntegral.integral_congr; intro t _
    simp only
    rw [Rb_downclosed W hW0 hpc]
    intro x hx y hxy
    simp only [upper, mem_filter, mem_univ, true_and] at hx ⊢
    exact lt_of_lt_of_le hx (hY hxy)
  have cZ : -B * W univ + Eint W (X + Y) (-B) ≤ choquet W (X + Y) := by
    rw [choquet_eq_interval W hW0 (X + Y) (-B) B (fun i => (bZ i).1) (fun i => (bZ i).2),
      ← int_Rb W (X + Y) (-B) B (fun i => (bZ i).1.le) (fun i => (bZ i).2)]
    have := intervalIntegral.integral_mono_on hBpos (ii_upper (Rb W) (X + Y) (-B) B)
      (ii_upper W (X + Y) (-B) B) (fun t _ => Rb_le W hW0 hpc (upper (X + Y) t))
    linarith
  rw [cX, cY]
  have hE : Eint W X (-B) + Eint W Y (-B) + (-B) * W univ ≤ Eint W (X + Y) (-B) := by
    unfold Eint
    simp only [Pi.add_apply]
    have hsum : (∑ g : Fin n, max (X g.succ - X g.castSucc) 0 * (W (Finset.Ici g.succ) - W univ))
        + (∑ g : Fin n, max (X g.castSucc - X g.succ) 0 * W (Finset.Iic g.castSucc))
        + ((∑ g : Fin n, max (Y g.succ - Y g.castSucc) 0 * (W (Finset.Ici g.succ) - W univ))
        + (∑ g : Fin n, max (Y g.castSucc - Y g.succ) 0 * W (Finset.Iic g.castSucc)))
        ≤ (∑ g : Fin n, max ((X g.succ + Y g.succ) - (X g.castSucc + Y g.castSucc)) 0
              * (W (Finset.Ici g.succ) - W univ))
          + (∑ g : Fin n, max ((X g.castSucc + Y g.castSucc) - (X g.succ + Y g.succ)) 0
              * W (Finset.Iic g.castSucc)) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro g _
      have hdis : Disjoint (Finset.Ici g.succ) (Finset.Iic g.castSucc) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_Ici, Finset.mem_Iic, Fin.le_def, Fin.val_succ,
          Fin.val_castSucc] at h1 h2; omega
      have hun : Finset.Ici g.succ ∪ Finset.Iic g.castSucc = univ := by
        ext x; simp only [mem_union, Finset.mem_Ici, Finset.mem_Iic, Fin.le_def, Fin.val_succ,
          Fin.val_castSucc, mem_univ, iff_true]; omega
      have hsup := hpc.super hdis
      rw [hun] at hsup
      have := key_gap (X g.castSucc) (X g.succ) (Y g.castSucc) (Y g.succ)
        (W (Finset.Ici g.succ)) (W (Finset.Iic g.castSucc)) (W univ)
        (hX (Fin.castSucc_le_succ g)) (hY (Fin.castSucc_le_succ g)) hsup
      linarith
    linarith
  linarith

end Runs

section General

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- comonotonic vectors (CREDIT l.12) -/
def Comonotonic (X Y : S → ℝ) : Prop := ∀ s t, 0 ≤ (X s - X t) * (Y s - Y t)

/-- anticomonotonic: `X` and `-Y` comonotonic (CREDIT l.12) -/
def AntiComonotonic (X Y : S → ℝ) : Prop := Comonotonic X (fun s => -Y s)

lemma choquet_relabel {T : Type*} [Fintype T] [DecidableEq T] (e : T ≃ S)
    (W : Finset S → ℝ) (X : S → ℝ) :
    choquet (fun A : Finset T => W (A.map e.toEmbedding)) (X ∘ e) = choquet W X := by
  have hu : ∀ t, (upper (X ∘ e) t).map e.toEmbedding = upper X t := by
    intro t; ext s
    simp only [upper, mem_map_equiv, mem_filter, mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply]
  unfold choquet
  simp only [hu, Finset.map_univ_equiv]

lemma pseudoConvex_relabel {T : Type*} [Fintype T] [DecidableEq T] (e : T ≃ S)
    (W : Finset S → ℝ) (hpc : PseudoConvex W) :
    PseudoConvex (fun A : Finset T => W (A.map e.toEmbedding)) := by
  intro A B hAB
  have hd : Disjoint (A.map e.toEmbedding) (B.map e.toEmbedding) :=
    (Finset.disjoint_map e.toEmbedding).mpr hAB
  have h := hpc _ _ hd
  simp only [Finset.map_union, Finset.map_sdiff, Finset.map_univ_equiv] at h ⊢
  exact h

/-- **Lemma 6.32 (pF:lem:acv)**: for a game `W` (`W ∅ = 0`, no monotonicity) on a finite set that is
pseudo-convex, `C_W(X + Y) ≥ C_W(X) + C_W(Y)` for all anticomonotonic `X, Y`. -/
theorem pseudoConvex_AC_superadditive (W : Finset S → ℝ) (hW0 : W ∅ = 0) (hpc : PseudoConvex W)
    (X Y : S → ℝ) (hAC : AntiComonotonic X Y) :
    choquet W X + choquet W Y ≤ choquet W (X + Y) := by
  rcases Nat.eq_zero_or_pos (Fintype.card S) with h0 | hpos
  · have hE : IsEmpty S := Fintype.card_eq_zero_iff.mp h0
    have hz : ∀ Z : S → ℝ, choquet W Z = 0 := by
      intro Z
      have h1 : ∀ t, upper Z t = ∅ := fun t => by ext s; exact (IsEmpty.false s).elim
      have h2 : (univ : Finset S) = ∅ := by ext s; exact (IsEmpty.false s).elim
      simp [choquet, h1, h2, hW0]
    rw [hz, hz, hz]; norm_num
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card S = n + 1 := ⟨Fintype.card S - 1, by omega⟩
  let e0 : S ≃ Fin (n+1) := Fintype.equivFinOfCardEq hn
  let f : Fin (n+1) → Lex (ℝ × ℝ) := fun i => toLex (X (e0.symm i), -Y (e0.symm i))
  let σ := Tuple.sort f
  let e : Fin (n+1) ≃ S := σ.trans e0.symm
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have he : ∀ i, e i = e0.symm (σ i) := fun i => rfl
  have hXm : Monotone (X ∘ e) := by
    intro i j hij
    have := Prod.Lex.monotone_fst _ _ (hmono hij)
    simpa [f, he] using this
  have hYa : Antitone (Y ∘ e) := by
    intro i j hij
    have h := Prod.Lex.le_iff.mp (hmono hij)
    simp only [Function.comp_apply, f, ofLex_toLex] at h
    simp only [Function.comp_apply, he]
    rcases h with h | ⟨_, h⟩
    · have hac := hAC (e0.symm (σ i)) (e0.symm (σ j))
      nlinarith
    · linarith
  have key := acs_ordered (fun A : Finset (Fin (n+1)) => W (A.map e.toEmbedding))
    (by simp [hW0]) (pseudoConvex_relabel e W hpc) (X ∘ e) (Y ∘ e) hXm hYa
  have hsum : (X ∘ e) + (Y ∘ e) = (X + Y) ∘ e := by funext i; simp
  rw [hsum, choquet_relabel, choquet_relabel, choquet_relabel] at key
  exact key

end General

section Prospect

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- capacity (CREDIT l.12): `v ∅ = 0`, `v S = 1`, monotone (values in `[0,1]` follow) -/
structure IsCapacity (v : Finset S → ℝ) : Prop where
  empty : v ∅ = 0
  univ : v univ = 1
  mono : ∀ A B, A ⊆ B → v A ≤ v B

lemma IsCapacity.nonneg {v : Finset S → ℝ} (hv : IsCapacity v) (A : Finset S) : 0 ≤ v A :=
  hv.empty ▸ hv.mono ∅ A (empty_subset A)

lemma IsCapacity.le_one {v : Finset S → ℝ} (hv : IsCapacity v) (A : Finset S) : v A ≤ 1 :=
  hv.univ ▸ hv.mono A Finset.univ (subset_univ A)

/-- conjugate `v̄(A) = 1 - v(S \ A)` -/
def conj (v : Finset S → ℝ) (A : Finset S) : ℝ := 1 - v (univ \ A)

/-- indicator `1_A` -/
def ind (A : Finset S) (s : S) : ℝ := if s ∈ A then 1 else 0

/-- prospect theory under uncertainty, linear utility: `V(X) = C_{v+}(X^+) - λ C_{v-}(X^-)` -/
noncomputable def PT (vp vm : Finset S → ℝ) (lam : ℝ) (X : S → ℝ) : ℝ :=
  choquet vp (fun s => max (X s) 0) - lam * choquet vm (fun s => max (-X s) 0)

/-- AC convexity (CREDIT l.247) -/
def ACConvex (V : (S → ℝ) → ℝ) : Prop :=
  ∀ X Y : S → ℝ, AntiComonotonic X Y → V X = V Y → ∀ α : ℝ, 0 < α → α < 1 →
    V X ≤ V (fun s => α * X s + (1 - α) * Y s)

/-- AC superadditivity (CREDIT l.247) -/
def ACSuperadditive (V : (S → ℝ) → ℝ) : Prop :=
  ∀ X Y : S → ℝ, AntiComonotonic X Y → V X + V Y ≤ V (X + Y)

lemma compl_compl' (A : Finset S) : univ \ (univ \ A) = A := by
  rw [sdiff_sdiff_right_self, inf_eq_inter, univ_inter]

lemma ind_nonneg (A : Finset S) (s : S) : 0 ≤ ind A s := by unfold ind; split_ifs <;> norm_num

lemma ind_union {A B : Finset S} (hAB : Disjoint A B) (s : S) :
    ind (A ∪ B) s = ind A s + ind B s := by
  unfold ind
  by_cases ha : s ∈ A
  · have hb : s ∉ B := Finset.disjoint_left.mp hAB ha
    simp [ha, hb]
  · by_cases hb : s ∈ B <;> simp [ha, hb]

lemma ind_compl (A : Finset S) (s : S) : ind (univ \ A) s = 1 - ind A s := by
  unfold ind; by_cases ha : s ∈ A <;> simp [ha]

/-! ### Choquet integrals of two-valued acts -/

lemma choquet_tv (W : Finset S → ℝ) (hW : W ∅ = 0) (A : Finset S) (x y : ℝ) (hxy : y ≤ x) :
    choquet W (fun s => if s ∈ A then x else y) = y * W univ + (x - y) * W A := by
  set X : S → ℝ := fun s => if s ∈ A then x else y with hXdef
  have ha : ∀ s, y - 1 < X s := by intro s; simp only [X]; split_ifs <;> linarith
  have hb : ∀ s, X s ≤ x := by intro s; simp only [X]; split_ifs <;> linarith
  rw [choquet_eq_interval W hW X (y-1) x ha hb]
  have hii := ii_upper W X
  have e := intervalIntegral.integral_add_adjacent_intervals (hii (y-1) y) (hii y x)
  have I1 : ∫ t in (y-1)..y, W (upper X t) = (y - (y-1)) * W univ := by
    apply integral_const_of_Ioo (by linarith)
    intro t ht; congr 1; ext s
    simp only [upper, X, mem_filter, mem_univ, true_and, iff_true]
    split_ifs <;> linarith [ht.2]
  have I2 : ∫ t in y..x, W (upper X t) = (x - y) * W A := by
    apply integral_const_of_Ioo hxy
    intro t ht; congr 1; ext s
    simp only [upper, X, mem_filter, mem_univ, true_and]
    split_ifs with h
    · simp only [h, iff_true]; linarith [ht.2]
    · simp only [h, iff_false, not_lt]; linarith [ht.1]
  rw [← e, I1, I2]; ring

lemma choquet_const (W : Finset S → ℝ) (hW : W ∅ = 0) (c : ℝ) :
    choquet W (fun _ => c) = c * W univ := by
  have := choquet_tv W hW ∅ c c le_rfl
  simpa [hW] using this

lemma choquet_up (W : Finset S → ℝ) (hW : IsCapacity W) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (ha : 0 ≤ a) (hX : ∀ s, X s = c + a * ind A s) : choquet W X = c + a * W A := by
  have : X = fun s => if s ∈ A then c + a else c := by
    funext s; rw [hX]; simp only [ind]; split_ifs <;> ring
  rw [this, choquet_tv W hW.empty A _ _ (by linarith), hW.univ]; ring

lemma choquet_dn (W : Finset S → ℝ) (hW : IsCapacity W) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (ha : 0 ≤ a) (hX : ∀ s, X s = c + (-a) * ind A s) : choquet W X = c - a * conj W A := by
  have : X = fun s => if s ∈ univ \ A then c else c - a := by
    funext s; rw [hX]; simp only [ind, mem_sdiff, mem_univ, true_and]
    by_cases h : s ∈ A <;> simp [h] <;> ring
  rw [this, choquet_tv W hW.empty _ _ _ (by linarith), hW.univ]; unfold conj; ring

/-! ### The functional `V` on simple acts -/

variable {vp vm : Finset S → ℝ} {lam : ℝ}

lemma PT_nonneg (hvm : vm ∅ = 0) (X : S → ℝ) (hX : ∀ s, 0 ≤ X s) :
    PT vp vm lam X = choquet vp X := by
  unfold PT
  have h1 : (fun s => max (X s) 0) = X := funext fun s => max_eq_left (hX s)
  have h2 : (fun s => max (-X s) 0) = fun _ => (0:ℝ) :=
    funext fun s => max_eq_right (by linarith [hX s])
  rw [h1, h2, choquet_const vm hvm]; ring

lemma PT_nonpos (hvp : vp ∅ = 0) (X Z : S → ℝ) (hZ : ∀ s, 0 ≤ Z s) (hX : ∀ s, X s = - Z s) :
    PT vp vm lam X = - lam * choquet vm Z := by
  unfold PT
  have h1 : (fun s => max (X s) 0) = fun _ => (0:ℝ) :=
    funext fun s => max_eq_right (by rw [hX]; linarith [hZ s])
  have h2 : (fun s => max (-X s) 0) = Z := funext fun s => by rw [hX, neg_neg]; exact max_eq_left (hZ s)
  rw [h1, h2, choquet_const vp hvp]; ring

lemma PT_up (hvp : IsCapacity vp) (hvm : IsCapacity vm) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hX : ∀ s, X s = c + a * ind A s) :
    PT vp vm lam X = c + a * vp A := by
  rw [PT_nonneg hvm.empty X (fun s => by rw [hX]; have := ind_nonneg A s; positivity)]
  exact choquet_up vp hvp A X c a ha hX

lemma PT_dn (hvp : IsCapacity vp) (hvm : IsCapacity vm) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (ha : 0 ≤ a) (hac : a ≤ c) (hX : ∀ s, X s = c + (-a) * ind A s) :
    PT vp vm lam X = c - a * conj vp A := by
  rw [PT_nonneg hvm.empty X (fun s => by
    rw [hX]; unfold ind; split_ifs <;> linarith)]
  exact choquet_dn vp hvp A X c a ha hX

lemma PT_nup (hvp : IsCapacity vp) (hvm : IsCapacity vm) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hX : ∀ s, X s = -(c + a * ind A s)) :
    PT vp vm lam X = - lam * (c + a * vm A) := by
  rw [PT_nonpos hvp.empty X (fun s => c + a * ind A s)
    (fun s => by have := ind_nonneg A s; positivity) hX]
  rw [choquet_up vm hvm A _ c a ha (fun s => rfl)]

lemma PT_ndn (hvp : IsCapacity vp) (hvm : IsCapacity vm) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (ha : 0 ≤ a) (hac : a ≤ c) (hX : ∀ s, X s = -(c + (-a) * ind A s)) :
    PT vp vm lam X = - lam * (c - a * conj vm A) := by
  rw [PT_nonpos hvp.empty X (fun s => c + (-a) * ind A s)
    (fun s => by unfold ind; split_ifs <;> linarith) hX]
  rw [choquet_dn vm hvm A _ c a ha (fun s => rfl)]

lemma PT_mixed (hvp : IsCapacity vp) (hvm : IsCapacity vm) (A : Finset S) (X : S → ℝ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : ∀ s, X s = if s ∈ A then x else -y) :
    PT vp vm lam X = x * vp A - lam * (y * vm (univ \ A)) := by
  unfold PT
  rw [choquet_up vp hvp A _ 0 x hx (fun s => by
        rw [hX]; unfold ind; split_ifs
        · rw [max_eq_left hx]; ring
        · rw [max_eq_right (by linarith)]; ring),
      choquet_up vm hvm (univ \ A) _ 0 y hy (fun s => by
        rw [hX, ind_compl]; unfold ind; split_ifs
        · rw [max_eq_right (by linarith)]; ring
        · rw [max_eq_left (by linarith)]; ring)]
  ring

/-! ### Test pairs -/

lemma ac_ind (A B : Finset S) (hAB : Disjoint A B) (X Y : S → ℝ) (c d a b : ℝ) (hab : 0 ≤ a * b)
    (hX : ∀ s, X s = c + a * ind A s) (hY : ∀ s, Y s = d + b * ind B s) : AntiComonotonic X Y := by
  unfold AntiComonotonic Comonotonic
  intro s t
  have h1 : ¬ (s ∈ A ∧ s ∈ B) := fun h => Finset.disjoint_left.mp hAB h.1 h.2
  have h2 : ¬ (t ∈ A ∧ t ∈ B) := fun h => Finset.disjoint_left.mp hAB h.1 h.2
  have key : (ind A s - ind A t) * (ind B s - ind B t) ≤ 0 := by
    unfold ind
    by_cases hs : s ∈ A <;> by_cases ht : t ∈ A <;> by_cases hs' : s ∈ B <;> by_cases ht' : t ∈ B <;>
      simp only [hs, ht, hs', ht', ↓reduceIte] <;> (try norm_num) <;> tauto
  show 0 ≤ (X s - X t) * (-Y s - -Y t)
  rw [hX, hX, hY, hY]
  have e : (c + a * ind A s - (c + a * ind A t)) * (-(d + b * ind B s) - -(d + b * ind B t))
      = - (a * b) * ((ind A s - ind A t) * (ind B s - ind B t)) := by ring
  rw [e]; nlinarith

lemma ac_const (X Y : S → ℝ) (c : ℝ) (hX : ∀ s, X s = c) : AntiComonotonic X Y := by
  unfold AntiComonotonic Comonotonic; intro s t; rw [hX, hX]; simp

/-- one AC-convexity test with `α = 1/2` -/
lemma acc_half {V : (S → ℝ) → ℝ} (hV : ACConvex V) (X Y M : S → ℝ) (hAC : AntiComonotonic X Y)
    (heq : V X = V Y) (hM : ∀ s, M s = 1/2 * X s + 1/2 * Y s) : V X ≤ V M := by
  have := hV X Y hAC heq (1/2) (by norm_num) (by norm_num)
  have e : (fun s => 1/2 * X s + (1 - 1/2) * Y s) = M := by funext s; rw [hM]; norm_num
  rwa [e] at this

/-! ### Theorem 6.33 (necessary conditions), the parts used below -/

section Nec

variable (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
  (hV : ACConvex (PT vp vm lam))
include hvp hvm hV

/-- `v+` superadditive on disjoint events -/
theorem nec_vp_super (A B : Finset S) (hAB : Disjoint A B) : vp A + vp B ≤ vp (A ∪ B) := by
  have hA := hvp.nonneg A; have hB := hvp.nonneg B
  have h := acc_half hV (fun s => vp B + 1 * ind A s) (fun s => vp A + 1 * ind B s)
    (fun s => (vp A + vp B)/2 + (1/2) * ind (A ∪ B) s)
    (ac_ind A B hAB _ _ _ _ 1 1 (by norm_num) (fun _ => rfl) (fun _ => rfl))
    (by rw [PT_up hvp hvm A _ _ 1 hB (by norm_num) (fun _ => rfl),
            PT_up hvp hvm B _ _ 1 hA (by norm_num) (fun _ => rfl)]; ring)
    (fun s => by simp only [ind_union hAB]; ring)
  rw [PT_up hvp hvm A _ _ 1 hB (by norm_num) (fun _ => rfl),
    PT_up hvp hvm (A ∪ B) _ _ (1/2) (by positivity) (by norm_num) (fun _ => rfl)] at h
  linarith

/-- `conj v+` subadditive on disjoint events -/
theorem nec_vp_conj_sub (P Q : Finset S) (hPQ : Disjoint P Q) :
    conj vp (P ∪ Q) ≤ conj vp P + conj vp Q := by
  have cp0 : 0 ≤ conj vp P := by unfold conj; linarith [hvp.le_one (univ \ P)]
  have cq0 : 0 ≤ conj vp Q := by unfold conj; linarith [hvp.le_one (univ \ Q)]
  have h := acc_half hV (fun s => (1 + conj vp P) + (-1) * ind P s)
    (fun s => (1 + conj vp Q) + (-1) * ind Q s)
    (fun s => (1 + (conj vp P + conj vp Q)/2) + (-(1/2)) * ind (P ∪ Q) s)
    (ac_ind P Q hPQ _ _ _ _ (-1) (-1) (by norm_num) (fun _ => rfl) (fun _ => rfl))
    (by rw [PT_dn hvp hvm P _ _ 1 (by norm_num) (by linarith) (fun _ => rfl),
            PT_dn hvp hvm Q _ _ 1 (by norm_num) (by linarith) (fun _ => rfl)]; ring)
    (fun s => by simp only [ind_union hPQ]; ring)
  rw [PT_dn hvp hvm P _ _ 1 (by norm_num) (by linarith) (fun _ => rfl),
    PT_dn hvp hvm (P ∪ Q) _ _ (1/2) (by norm_num) (by linarith) (fun _ => rfl)] at h
  linarith

include hlam in
/-- `v-` subadditive on disjoint events -/
theorem nec_vm_sub (P Q : Finset S) (hPQ : Disjoint P Q) : vm (P ∪ Q) ≤ vm P + vm Q := by
  have hP := hvm.nonneg P; have hQ := hvm.nonneg Q
  have h := acc_half hV (fun s => -(vm Q + 1 * ind P s)) (fun s => -(vm P + 1 * ind Q s))
    (fun s => -((vm P + vm Q)/2 + (1/2) * ind (P ∪ Q) s))
    (ac_ind P Q hPQ _ _ (-vm Q) (-vm P) (-1) (-1) (by norm_num) (fun s => by ring)
      (fun s => by ring))
    (by rw [PT_nup hvp hvm P _ _ 1 hQ (by norm_num) (fun _ => rfl),
            PT_nup hvp hvm Q _ _ 1 hP (by norm_num) (fun _ => rfl)]; ring)
    (fun s => by simp only [ind_union hPQ]; ring)
  rw [PT_nup hvp hvm P _ _ 1 hQ (by norm_num) (fun _ => rfl),
    PT_nup hvp hvm (P ∪ Q) _ _ (1/2) (by positivity) (by norm_num) (fun _ => rfl)] at h
  nlinarith

include hlam in
/-- `conj v-` superadditive on disjoint events -/
theorem nec_vm_conj_super (P Q : Finset S) (hPQ : Disjoint P Q) :
    conj vm P + conj vm Q ≤ conj vm (P ∪ Q) := by
  have cp0 : 0 ≤ conj vm P := by unfold conj; linarith [hvm.le_one (univ \ P)]
  have cq0 : 0 ≤ conj vm Q := by unfold conj; linarith [hvm.le_one (univ \ Q)]
  have h := acc_half hV (fun s => -((1 + conj vm P) + (-1) * ind P s))
    (fun s => -((1 + conj vm Q) + (-1) * ind Q s))
    (fun s => -((1 + (conj vm P + conj vm Q)/2) + (-(1/2)) * ind (P ∪ Q) s))
    (ac_ind P Q hPQ _ _ (-(1 + conj vm P)) (-(1 + conj vm Q)) 1 1 (by norm_num)
      (fun s => by ring) (fun s => by ring))
    (by rw [PT_ndn hvp hvm P _ _ 1 (by norm_num) (by linarith) (fun _ => rfl),
            PT_ndn hvp hvm Q _ _ 1 (by norm_num) (by linarith) (fun _ => rfl)]; ring)
    (fun s => by simp only [ind_union hPQ]; ring)
  rw [PT_ndn hvp hvm P _ _ 1 (by norm_num) (by linarith) (fun _ => rfl),
    PT_ndn hvp hvm (P ∪ Q) _ _ (1/2) (by norm_num) (by linarith) (fun _ => rfl)] at h
  nlinarith

omit hvp hvm hV in
lemma sdiff_union_eq' (A B : Finset S) (hAB : Disjoint A B) :
    univ \ ((univ \ (A ∪ B)) ∪ A) = B := by
  ext s; simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or, not_not]
  have hd' : s ∈ A → s ∉ B := fun h => Finset.disjoint_left.mp hAB h
  tauto

/-- **Theorem 6.33(1), (i)**: `v+` is pseudo-convex. -/
theorem nec_i : PseudoConvex vp := by
  intro A B hAB
  constructor
  · have := nec_vp_super hvp hvm hV A B hAB; linarith
  · have hd : Disjoint (univ \ (A ∪ B)) A := by
      rw [Finset.disjoint_left]; intro s hs hA
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at hs; exact hs.1 hA
    have h := nec_vp_conj_sub hvp hvm hV _ _ hd
    unfold conj at h
    rw [sdiff_union_eq' A B hAB, compl_compl'] at h
    rw [hvp.univ]; linarith

include hlam in
/-- **Theorem 6.33(1), (ii)**: `conj v-` is pseudo-convex. -/
theorem nec_ii : PseudoConvex (conj vm) := by
  intro A B hAB
  constructor
  · have := nec_vm_conj_super hvp hvm hlam hV A B hAB; linarith
  · have hd : Disjoint A (univ \ (A ∪ B)) := by
      rw [Finset.disjoint_left]; intro s hA hs
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at hs; exact hs.1 hA
    have h := nec_vm_sub hvp hvm hlam hV _ _ hd
    have e : A ∪ (univ \ (A ∪ B)) = univ \ B := by
      ext s; simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or]
      have hd' : s ∈ A → s ∉ B := fun h => Finset.disjoint_left.mp hAB h
      tauto
    rw [e] at h
    unfold conj
    rw [compl_compl', sdiff_self, Finset.bot_eq_empty, hvm.empty]
    linarith

include hlam in
/-- **Theorem 6.33(2)**: (iii)(a) at every `B` with `v+(S \ B) > 0`. -/
theorem nec_iii_a (B : Finset S) (hB : 0 < vp (univ \ B)) : 1 - vp (univ \ B) ≤ lam * vm B := by
  set p := vp (univ \ B)
  have hvmB := hvm.nonneg B
  set y1 := (1 + lam * vm B) / p with hy1
  have hy1p : y1 * p = 1 + lam * vm B := by rw [hy1]; field_simp
  have hy1n : 0 ≤ y1 := by rw [hy1]; positivity
  have hY : PT vp vm lam (fun s => if s ∈ univ \ B then y1 else -1) = 1 := by
    rw [PT_mixed hvp hvm _ _ y1 1 hy1n (by norm_num) (fun _ => rfl), compl_compl']
    linarith
  have hX : PT vp vm lam (fun _ => (1:ℝ)) = 1 := by
    rw [PT_nonneg hvm.empty _ (fun _ => by norm_num), choquet_const vp hvp.empty, hvp.univ]; ring
  have h := acc_half hV (fun _ => (1:ℝ)) (fun s => if s ∈ univ \ B then y1 else -1)
    (fun s => 0 + ((1 + y1)/2) * ind (univ \ B) s)
    (ac_const _ _ 1 (fun _ => rfl)) (by rw [hX, hY])
    (fun s => by unfold ind; split_ifs <;> ring)
  rw [hX, PT_up hvp hvm _ _ 0 _ le_rfl (by positivity) (fun _ => rfl)] at h
  nlinarith

include hlam in
/-- **Theorem 6.33(3)**: (iii)(b) at every `A` with `v-(S \ A) > 0`. -/
theorem nec_iii_b (A : Finset S) (hA : 0 < vm (univ \ A)) : vp A ≤ lam * (1 - vm (univ \ A)) := by
  set q := vm (univ \ A)
  have hvpA := hvp.nonneg A
  set y2 := (lam + vp A) / (lam * q) with hy2
  have hy2q : lam * (y2 * q) = lam + vp A := by
    rw [hy2]; field_simp
  have hy2n : 0 ≤ y2 := by rw [hy2]; positivity
  have hY : PT vp vm lam (fun s => if s ∈ A then 1 else -y2) = -lam := by
    rw [PT_mixed hvp hvm _ _ 1 y2 (by norm_num) hy2n (fun _ => rfl)]
    linarith
  have hX : PT vp vm lam (fun _ => (-1:ℝ)) = -lam := by
    rw [PT_nonpos hvp.empty _ (fun _ => (1:ℝ)) (fun _ => by norm_num) (fun _ => rfl),
      choquet_const vm hvm.empty, hvm.univ]; ring
  have h := acc_half hV (fun _ => (-1:ℝ)) (fun s => if s ∈ A then 1 else -y2)
    (fun s => -(0 + ((1 + y2)/2) * ind (univ \ A) s))
    (ac_const _ _ (-1) (fun _ => rfl)) (by rw [hX, hY])
    (fun s => by rw [ind_compl]; unfold ind; split_ifs <;> ring)
  rw [hX, PT_nup hvp hvm _ _ 0 _ le_rfl (by positivity) (fun _ => rfl)] at h
  -- h : -lam ≤ -lam * (0 + (1+y2)/2 * q)
  have h2 : (1 + y2) / 2 * q ≤ 1 := by
    by_contra hc; push Not at hc; nlinarith
  nlinarith

end Nec

/-! ### Corollary 6.34 -/

section Cor634

variable (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
  (hV : ACConvex (PT vp vm lam))
include hvp hvm hlam hV

/-- **Corollary 6.34(1)**: if some `A` has `v+(A) > 0` and `v-(S \ A) > 0`, then `λ ≥ 1`. -/
theorem cor634_1 (A : Finset S) (h1 : 0 < vp A) (h2 : 0 < vm (univ \ A)) : 1 ≤ lam := by
  have ha := nec_iii_a hvp hvm hlam hV (univ \ A) (by rw [compl_compl']; exact h1)
  have hb := nec_iii_b hvp hvm hlam hV A h2
  rw [compl_compl'] at ha
  linarith

/-- **Corollary 6.34(2), first sentence** (with the conjugate, as in the note): at `λ = 1`,
`v- ≤ conj v+`, with equality at every `B` with `v+(S \ B) > 0`. -/
theorem cor634_2_le (h1 : lam = 1) (B : Finset S) : vm B ≤ conj vp B := by
  unfold conj
  rcases (hvm.nonneg B).lt_or_eq with hpos | hzero
  · have := nec_iii_b hvp hvm hlam hV (univ \ B) (by rw [compl_compl']; exact hpos)
    rw [compl_compl', h1] at this; linarith
  · rw [← hzero]; linarith [hvp.le_one (univ \ B)]

theorem cor634_2_eq (h1 : lam = 1) (B : Finset S) (hB : 0 < vp (univ \ B)) :
    vm B = conj vp B := by
  have h := nec_iii_a hvp hvm hlam hV B hB
  have := cor634_2_le hvp hvm hlam hV h1 B
  unfold conj at this ⊢; rw [h1] at h; linarith

/-- **Corollary 6.34(2), second sentence, first part**: at `λ = 1` with `v+({s}) > 0` for all `s`,
`v- = conj v+` and `v+` is pseudo-convex. -/
theorem cor634_2_pos (h1 : lam = 1) (hpos : ∀ s, 0 < vp {s}) :
    vm = conj vp ∧ PseudoConvex vp := by
  refine ⟨funext fun B => ?_, nec_i hvp hvm hV⟩
  by_cases hB : B = univ
  · subst hB; unfold conj; rw [sdiff_self, Finset.bot_eq_empty, hvp.empty, hvm.univ]; ring
  · obtain ⟨s, hs⟩ : ∃ s, s ∉ B := by
      by_contra hc; push Not at hc; exact hB (eq_univ_of_forall hc)
    apply cor634_2_eq hvp hvm hlam hV h1 B
    exact lt_of_lt_of_le (hpos s) (hvp.mono _ _ (by simp [hs]))

end Cor634

/-! ### `V = C_{v+}` when `λ = 1` and `v- = conj v+` -/

lemma choquet_bounds (X : S → ℝ) : ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ s, a < X s) ∧ (∀ s, X s ≤ b) ∧
    (∀ s, X s < -a) ∧ (∀ s, -b ≤ X s) := by
  refine ⟨-(∑ s, |X s|) - 1, ∑ s, |X s| + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ ∑ s, |X s| := Finset.sum_nonneg (fun s _ => abs_nonneg _); linarith
  · have : 0 ≤ ∑ s, |X s| := Finset.sum_nonneg (fun s _ => abs_nonneg _); linarith
  all_goals intro s
  all_goals have h1 : |X s| ≤ ∑ s, |X s| :=
    Finset.single_le_sum (f := fun s => |X s|) (fun s _ => abs_nonneg _) (mem_univ s)
  all_goals have h2 := abs_le.mp (le_refl |X s|)
  all_goals have h3 := le_abs_self (X s)
  all_goals have h4 := neg_abs_le (X s)
  all_goals linarith

theorem PT_eq_choquet (hvp : IsCapacity vp) (X : S → ℝ) :
    PT vp (conj vp) 1 X = choquet vp X := by
  obtain ⟨a, b, ha0, hb0, ha, hb, ha', hb'⟩ := choquet_bounds X
  have hc0 : conj vp ∅ = 0 := by unfold conj; rw [sdiff_empty, hvp.univ]; ring
  have hcu : conj vp univ = 1 := by unfold conj; rw [sdiff_self, Finset.bot_eq_empty, hvp.empty]; ring
  -- `C(X)`
  have E0 := choquet_eq_interval vp hvp.empty X a b ha hb
  have hiiX := ii_upper vp X
  have eX := intervalIntegral.integral_add_adjacent_intervals (hiiX a 0) (hiiX 0 b)
  -- `C(X^+)`
  set Xp : S → ℝ := fun s => max (X s) 0
  have E1 := choquet_eq_interval vp hvp.empty Xp a b
    (fun s => lt_of_lt_of_le ha0 (le_max_right _ _)) (fun s => max_le (hb s) hb0.le)
  have hiiP := ii_upper vp Xp
  have eP := intervalIntegral.integral_add_adjacent_intervals (hiiP a 0) (hiiP 0 b)
  have P1 : ∫ t in a..0, vp (upper Xp t) = (0 - a) * vp univ := by
    apply integral_const_of_Ioo ha0.le
    intro t ht; congr 1; ext s
    simp only [upper, Xp, mem_filter, mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le ht.2 (le_max_right _ _)
  have P2 : ∫ t in (0:ℝ)..b, vp (upper Xp t) = ∫ t in (0:ℝ)..b, vp (upper X t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hb0.le] at ht
    simp only
    congr 1; ext s
    simp only [upper, Xp, mem_filter, mem_univ, true_and, lt_max_iff]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (not_lt.mpr ht.1)
    · intro h; exact Or.inl h
  -- `C_{conj}(X^-)`
  set Xm : S → ℝ := fun s => max (-X s) 0
  have E2 := choquet_eq_interval (conj vp) hc0 Xm (-1) (-a)
    (fun s => lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    (fun s => max_le (by linarith [ha s]) (by linarith))
  have hiiM := ii_upper (conj vp) Xm
  have eM := intervalIntegral.integral_add_adjacent_intervals (hiiM (-1) 0) (hiiM 0 (-a))
  have M1 : ∫ t in (-1:ℝ)..0, conj vp (upper Xm t) = (0 - (-1)) * conj vp univ := by
    apply integral_const_of_Ioo (by norm_num)
    intro t ht; congr 1; ext s
    simp only [upper, Xm, mem_filter, mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le ht.2 (le_max_right _ _)
  -- lower level sets `{X ≥ u}`
  let Lw : ℝ → Finset S := fun u => univ.filter (fun s => u ≤ X s)
  have M2 : ∫ t in (0:ℝ)..(-a), conj vp (upper Xm t) = ∫ t in (0:ℝ)..(-a), (1 - vp (Lw (-t))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [conj]
    congr 2; ext s
    simp only [upper, Xm, Lw, mem_sdiff, mem_filter, mem_univ, true_and, lt_max_iff, not_or,
      not_lt]
    constructor
    · intro h; linarith [h.1]
    · intro h; exact ⟨by linarith, ht.1⟩
  have M3 : ∫ t in (0:ℝ)..(-a), (1 - vp (Lw (-t))) = ∫ u in a..0, (1 - vp (Lw u)) := by
    have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := -a) (fun u => 1 - vp (Lw u))
    simpa using this
  have M4 : ∫ u in a..0, (1 - vp (Lw u)) = ∫ u in a..0, (1 - vp (upper X u)) := by
    apply intervalIntegral.integral_congr_ae
    have hc := (Set.finite_range X).countable.ae_notMem (MeasureTheory.volume : Measure ℝ)
    filter_upwards [hc] with u hu _
    congr 2; ext s
    simp only [Lw, upper, mem_filter, mem_univ, true_and]
    have hne : X s ≠ u := fun h => hu ⟨s, h⟩
    constructor
    · intro h; exact lt_of_le_of_ne h (Ne.symm hne)
    · intro h; exact h.le
  have M5 : ∫ u in a..0, (1 - vp (upper X u)) = (0 - a) - ∫ u in a..0, vp (upper X u) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hiiX a 0)]; simp
  unfold PT
  change choquet vp Xp - 1 * choquet (conj vp) Xm = choquet vp X
  rw [E0, E1, E2, ← eP, P1, P2, ← eM, M1, M2, M3, M4, M5, ← eX, hvp.univ, hcu]
  ring

/-- positive homogeneity of the Choquet integral -/
lemma choquet_smul (W : Finset S → ℝ) (hW : W ∅ = 0) (X : S → ℝ) (α : ℝ) (hα : 0 < α) :
    choquet W (fun s => α * X s) = α * choquet W X := by
  obtain ⟨a, b, -, -, ha, hb, -, -⟩ := choquet_bounds X
  rw [choquet_eq_interval W hW X a b ha hb,
    choquet_eq_interval W hW (fun s => α * X s) (α * a) (α * b)
      (fun s => by have := ha s; nlinarith) (fun s => by have := hb s; nlinarith)]
  have h1 : ∫ u in a..b, W (upper X u) = ∫ u in a..b, W (upper (fun s => α * X s) (α * u)) := by
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    congr 1; ext s
    simp only [upper, mem_filter, mem_univ, true_and]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have h2 := intervalIntegral.integral_comp_mul_left
    (fun t => W (upper (fun s => α * X s) t)) (a := a) (b := b) hα.ne'
  rw [h1, h2, smul_eq_mul]
  field_simp

lemma ac_smul (X Y : S → ℝ) (hAC : AntiComonotonic X Y) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    AntiComonotonic (fun s => α * X s) (fun s => β * Y s) := by
  unfold AntiComonotonic Comonotonic at *
  intro s t
  have := hAC s t
  have e : (α * X s - α * X t) * (-(β * Y s) - -(β * Y t)) =
      (α * β) * ((X s - X t) * (-Y s - -Y t)) := by ring
  rw [e]; exact mul_nonneg (mul_nonneg hα hβ) this

/-- **Corollary 6.34(2), converse**: `λ = 1`, `v- = conj v+`, `v+` pseudo-convex ⇒ AC convex
(uses Lemma 6.32, proved above in this file). -/
theorem cor634_2_converse (hvp : IsCapacity vp) (hpc : PseudoConvex vp) :
    ACConvex (PT vp (conj vp) 1) := by
  intro X Y hAC heq α hα0 hα1
  rw [PT_eq_choquet hvp, PT_eq_choquet hvp] at heq ⊢
  have hsup := pseudoConvex_AC_superadditive vp hvp.empty hpc (fun s => α * X s)
    (fun s => (1 - α) * Y s) (ac_smul X Y hAC α (1 - α) hα0.le (by linarith))
  have e : (fun s => α * X s) + (fun s => (1 - α) * Y s) = fun s => α * X s + (1 - α) * Y s := by
    funext s; simp
  rw [e, choquet_smul vp hvp.empty X α hα0, choquet_smul vp hvp.empty Y (1 - α) (by linarith),
    ← heq] at hsup
  linarith

/-- **Corollary 6.34(2), last sentence**: under positivity of `v+` on singletons, at `λ = 1`,
AC convex iff `v- = conj v+` and `v+` pseudo-convex; and then `V = C_{v+}`. -/
theorem cor634_2_iff (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hpos : ∀ s, 0 < vp {s}) :
    ACConvex (PT vp vm 1) ↔ vm = conj vp ∧ PseudoConvex vp := by
  constructor
  · intro hV; exact cor634_2_pos hvp hvm one_pos hV rfl hpos
  · rintro ⟨rfl, hpc⟩; exact cor634_2_converse hvp hpc

theorem cor634_2_CEU (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hpos : ∀ s, 0 < vp {s})
    (hV : ACConvex (PT vp vm 1)) : ∀ X, PT vp vm 1 X = choquet vp X := by
  obtain ⟨rfl, -⟩ := cor634_2_pos hvp hvm one_pos hV rfl hpos
  exact PT_eq_choquet hvp

/-! ### Corollary 6.34(3): reflection -/

/-- reflection: `X ≿ Y ⟺ -Y ≿ -X` -/
def Reflection (V : (S → ℝ) → ℝ) : Prop :=
  ∀ X Y : S → ℝ, V Y ≤ V X ↔ V (fun s => - X s) ≤ V (fun s => - Y s)

/-- additive set function (CREDIT l.12) -/
def Additive (P : Finset S → ℝ) : Prop := ∀ A : Finset S, P A = ∑ x ∈ A, P {x}

lemma additive_of_disjoint (P : Finset S → ℝ) (h0 : P ∅ = 0)
    (h : ∀ A B, Disjoint A B → P (A ∪ B) = P A + P B) : Additive P := by
  intro A
  induction A using Finset.induction_on with
  | empty => simp [h0]
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, ← ih, Finset.insert_eq]
    exact h _ _ (Finset.disjoint_singleton_left.mpr ha)

/-- Choquet integral w.r.t. an additive capacity is the expectation -/
lemma choquet_additive (P : Finset S → ℝ) (hP : IsCapacity P) (hadd : Additive P) (X : S → ℝ) :
    choquet P X = ∑ s, P {s} * X s := by
  obtain ⟨a, b, -, -, ha, hb, -, -⟩ := choquet_bounds X
  rw [choquet_eq_interval P hP.empty X a b ha hb]
  have hU : ∀ t, P (upper X t) = ∑ s, P {s} * (Set.Iio (X s)).indicator (fun _ => (1:ℝ)) t := by
    intro t
    rw [hadd, upper, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro s _
    simp only [Set.indicator_apply, Set.mem_Iio]
    split_ifs <;> ring
  simp_rw [hU]
  rw [intervalIntegral.integral_finsetSum (fun s _ =>
    (ii_indicator _ measurableSet_Iio _ _ _).const_mul _)]
  have hI : ∀ s, ∫ t in a..b, P {s} * (Set.Iio (X s)).indicator (fun _ => (1:ℝ)) t
      = P {s} * (X s - a) := by
    intro s
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hii := fun u v => ii_indicator (Set.Iio (X s)) measurableSet_Iio 1 u v
    have e := intervalIntegral.integral_add_adjacent_intervals (hii a (X s)) (hii (X s) b)
    have i1 : ∫ t in a..X s, (Set.Iio (X s)).indicator (fun _ => (1:ℝ)) t = (X s - a) * 1 := by
      apply integral_const_of_Ioo (ha s).le
      intro t ht; simp [Set.indicator_apply, ht.2]
    have i2 : ∫ t in X s..b, (Set.Iio (X s)).indicator (fun _ => (1:ℝ)) t = (b - X s) * 0 := by
      apply integral_const_of_Ioo (hb s)
      intro t ht; simp [Set.indicator_apply, not_lt.mpr ht.1.le]
    rw [← e, i1, i2]; ring
  simp_rw [hI]
  have hsum : ∑ s, P {s} = 1 := by rw [← hadd univ, hP.univ]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
  rw [hP.univ]; ring

lemma max_sub_max (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

section Cor634_3

variable (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
  (hV : ACConvex (PT vp vm lam)) (hR : Reflection (PT vp vm lam))
include hvp hvm hlam hR

/-- **Corollary 6.34(3)**, `v+ = v-` (reflection alone, no AC convexity needed for this step) -/
theorem cor634_3_eq : vp = vm := by
  funext A
  have h1 : PT vp vm lam (fun s => 0 + 1 * ind A s) = vp A := by
    rw [PT_up hvp hvm A _ 0 1 le_rfl (by norm_num) (fun _ => rfl)]; ring
  have h2 : PT vp vm lam (fun s => vp A + 0 * ind A s) = vp A := by
    rw [PT_up hvp hvm A _ _ 0 (hvp.nonneg A) le_rfl (fun _ => rfl)]; ring
  have h3 : PT vp vm lam (fun s => -(0 + 1 * ind A s)) = - lam * vm A := by
    rw [PT_nup hvp hvm A _ 0 1 le_rfl (by norm_num) (fun _ => rfl)]; ring
  have h4 : PT vp vm lam (fun s => -(vp A + 0 * ind A s)) = - lam * vp A := by
    rw [PT_nup hvp hvm A _ _ 0 (hvp.nonneg A) le_rfl (fun _ => rfl)]; ring
  have r1 := (hR (fun s => 0 + 1 * ind A s) (fun s => vp A + 0 * ind A s)).mp (by rw [h1, h2])
  have r2 := (hR (fun s => vp A + 0 * ind A s) (fun s => 0 + 1 * ind A s)).mp (by rw [h1, h2])
  rw [h3, h4] at r1 r2
  have : lam * vm A = lam * vp A := by linarith
  exact (mul_left_cancel₀ hlam.ne' this).symm

include hV in
/-- **Corollary 6.34(3)**: `v+ = v- =: P` is additive (`P(A) = Σ_{x∈A} P{x}`). -/
theorem cor634_3_additive : vp = vm ∧ Additive vp := by
  have heq := cor634_3_eq hvp hvm hlam hR
  refine ⟨heq, additive_of_disjoint vp hvp.empty (fun A B hAB => ?_)⟩
  have h1 := nec_vp_super hvp hvm hV A B hAB
  have h2 := nec_vm_sub hvp hvm hlam hV A B hAB
  rw [← heq] at h2
  linarith

include hV in
/-- **Corollary 6.34(3)**: if `0 < P(A) < 1` for some `A`, then `λ = 1` and `V(X) = Σ P{s} X_s`. -/
theorem cor634_3_SEU (A : Finset S) (hA0 : 0 < vp A) (hA1 : vp A < 1) :
    lam = 1 ∧ ∀ X, PT vp vm lam X = ∑ s, vp {s} * X s := by
  obtain ⟨heq, hadd⟩ := cor634_3_additive hvp hvm hlam hV hR
  subst heq
  have hcA : vp (univ \ A) = 1 - vp A := by
    have := (additive_of_disjoint vp hvp.empty (fun A' B' h => by
      rw [hadd (A' ∪ B'), hadd A', hadd B', Finset.sum_union h])) univ
    have hs := Finset.sum_sdiff (f := fun x => vp {x}) (subset_univ A)
    rw [hadd (univ \ A)]; rw [← hadd A, ← hadd univ, hvp.univ] at hs; linarith
  set x := lam * (1 - vp A); set y := vp A
  have hx : 0 ≤ x := by have : 0 < 1 - vp A := by linarith
                        positivity
  have hX : PT vp vp lam (fun s => if s ∈ A then x else -y) = 0 := by
    rw [PT_mixed hvp hvp A _ x y hx hA0.le (fun _ => rfl), hcA]; ring
  have h0 : PT vp vp lam (fun _ => (0:ℝ)) = 0 := by
    rw [PT_nonneg hvp.empty _ (fun _ => le_rfl), choquet_const vp hvp.empty]; ring
  have r := (hR (fun s => if s ∈ A then x else -y) (fun _ => 0)).mp (by rw [hX, h0])
  have hmX : PT vp vp lam (fun s => - (if s ∈ A then x else -y)) = y * (1 - vp A) - lam * (x * vp A) := by
    rw [PT_mixed hvp hvp (univ \ A) _ y x hA0.le hx (fun s => by
      simp only [mem_sdiff, mem_univ, true_and]; split_ifs <;> simp), hcA, compl_compl']
  have hm0 : PT vp vp lam (fun _ => -(0:ℝ)) = 0 := by
    rw [neg_zero, h0]
  rw [hmX, hm0] at r
  have r2 := (hR (fun _ => 0) (fun s => if s ∈ A then x else -y)).mp (by rw [hX, h0])
  rw [hmX] at r2
  simp only [neg_zero] at r2; rw [h0] at r2
  -- y(1-P)(1 - λ²) = 0
  have hval : vp A * (1 - vp A) * (1 - lam ^ 2) = 0 := by simp only [x, y] at r r2; nlinarith
  have hpos : 0 < vp A * (1 - vp A) := mul_pos hA0 (by linarith)
  have hl2 : lam ^ 2 = 1 := by
    rcases mul_eq_zero.mp hval with h | h
    · exact absurd h hpos.ne'
    · linarith
  have hl1 : lam = 1 := by nlinarith
  refine ⟨hl1, fun X => ?_⟩
  unfold PT
  rw [choquet_additive vp hvp hadd, choquet_additive vp hvp hadd, hl1, one_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro s _
  rw [← mul_sub, max_sub_max]

include hV in
/-- **Corollary 6.34(3)**: if `P` is a point mass at `s0`, `V` is a strictly increasing function
of `x_{s0}`. -/
theorem cor634_3_point (s0 : S) (hs0 : vp {s0} = 1) :
    ∃ g : ℝ → ℝ, StrictMono g ∧ ∀ X, PT vp vm lam X = g (X s0) := by
  obtain ⟨heq, hadd⟩ := cor634_3_additive hvp hvm hlam hV hR
  subst heq
  have hzero : ∀ s, s ≠ s0 → vp {s} = 0 := by
    intro s hs
    have h2 : vp {s0, s} = vp {s0} + vp {s} := by
      rw [hadd {s0, s}, Finset.sum_pair (Ne.symm hs)]
    have := hvp.le_one {s0, s}
    linarith [hvp.nonneg {s}]
  refine ⟨fun x => max x 0 - lam * max (-x) 0, ?_, fun X => ?_⟩
  · intro x y hxy
    simp only [max_def]
    split_ifs <;> nlinarith
  · unfold PT
    rw [choquet_additive vp hvp hadd, choquet_additive vp hvp hadd]
    rw [Finset.sum_eq_single s0 (fun s _ hs => by rw [hzero s hs]; ring) (fun h => absurd (mem_univ _) h),
      Finset.sum_eq_single s0 (fun s _ hs => by rw [hzero s hs]; ring) (fun h => absurd (mem_univ _) h),
      hs0]
    ring

end Cor634_3

/-! ### Corollary 6.38 (sharp loss-aversion threshold) -/

/-- AC superadditivity implies (iii) in full (note, proof of Thm 6.35, (B)⇒(A)). -/
theorem acs_iii (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hS : ACSuperadditive (PT vp vm lam)) :
    (∀ B, 1 - vp (univ \ B) ≤ lam * vm B) ∧ (∀ A, vp A ≤ lam * (1 - vm (univ \ A))) := by
  constructor
  · intro B
    have h := hS (fun _ => 1) (fun s => -(0 + 1 * ind B s)) (ac_const _ _ 1 (fun _ => rfl))
    have e : (fun _ => (1:ℝ)) + (fun s => -(0 + 1 * ind B s)) = fun s => 0 + 1 * ind (univ \ B) s := by
      funext s; simp only [Pi.add_apply, ind_compl]; ring
    rw [e, PT_up hvp hvm _ _ 0 1 le_rfl (by norm_num) (fun _ => rfl),
      PT_nup hvp hvm B _ 0 1 le_rfl (by norm_num) (fun _ => rfl),
      PT_nonneg hvm.empty _ (fun _ => by norm_num), choquet_const vp hvp.empty, hvp.univ] at h
    linarith
  · intro A
    have h := hS (fun _ => -1) (fun s => 0 + 1 * ind A s) (ac_const _ _ (-1) (fun _ => rfl))
    have e : (fun _ => (-1:ℝ)) + (fun s => 0 + 1 * ind A s) = fun s => -(0 + 1 * ind (univ \ A) s) := by
      funext s; simp only [Pi.add_apply, ind_compl]; ring
    rw [e, PT_up hvp hvm _ _ 0 1 le_rfl (by norm_num) (fun _ => rfl),
      PT_nup hvp hvm _ _ 0 1 le_rfl (by norm_num) (fun _ => rfl),
      PT_nonpos hvp.empty _ (fun _ => (1:ℝ)) (fun _ => by norm_num) (fun _ => rfl),
      choquet_const vm hvm.empty, hvm.univ] at h
    linarith

/-- `x / y` with `x/0 = +∞` for `x > 0` and `0/0 = 0` (CREDIT Cor 6.38), in `EReal` -/
noncomputable def ratio (x y : ℝ) : EReal :=
  if y = 0 then (if 0 < x then ⊤ else 0) else ((x / y : ℝ) : EReal)

/-- `Λ*(v+, v-)` -/
noncomputable def LamStar (vp vm : Finset S → ℝ) : EReal :=
  max ((univ.filter (fun B : Finset S => B ≠ ∅)).sup (fun B => ratio (1 - vp (univ \ B)) (vm B)))
      ((univ.filter (fun A : Finset S => A ≠ univ)).sup (fun A => ratio (vp A) (1 - vm (univ \ A))))

lemma ratio_le_iff (x y l : ℝ) (hl : 0 < l) (hy : 0 ≤ y) : ratio x y ≤ (l : EReal) ↔ x ≤ l * y := by
  unfold ratio
  split_ifs with h1 h2
  · subst h1; simp only [top_le_iff, EReal.coe_ne_top, false_iff, not_le, mul_zero]; exact h2
  · subst h1; simp only [mul_zero]; push Not at h2
    simp only [h2, iff_true]; exact_mod_cast hl.le
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h1)
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hy']

/-- `λ ≥ Λ*` iff (iii) holds in full (for capacities and `λ > 0`) -/
theorem lamStar_le_iff (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam) :
    LamStar vp vm ≤ (lam : EReal) ↔
      (∀ B, 1 - vp (univ \ B) ≤ lam * vm B) ∧ (∀ A, vp A ≤ lam * (1 - vm (univ \ A))) := by
  unfold LamStar
  rw [max_le_iff, Finset.sup_le_iff, Finset.sup_le_iff]
  have hc : ∀ A, 0 ≤ 1 - vm (univ \ A) := fun A => by linarith [hvm.le_one (univ \ A)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun B => ?_, fun A => ?_⟩
    · by_cases hB : B = ∅
      · subst hB; rw [sdiff_empty, hvp.univ, hvm.empty]; simp
      · exact (ratio_le_iff _ _ _ hlam (hvm.nonneg B)).mp (h1 B (by simp [hB]))
    · by_cases hA : A = univ
      · subst hA
        have hne : (univ : Finset S) ≠ ∅ := by
          intro h; have h0 : vp univ = 0 := by rw [h, hvp.empty]
          rw [hvp.univ] at h0; norm_num at h0
        have := (ratio_le_iff _ _ _ hlam (hvm.nonneg univ)).mp (h1 univ (by simp [hne]))
        rw [sdiff_self, Finset.bot_eq_empty, hvp.empty, hvm.univ] at this
        rw [sdiff_self, Finset.bot_eq_empty, hvm.empty, hvp.univ]; linarith
      · exact (ratio_le_iff _ _ _ hlam (hc A)).mp (h2 A (by simp [hA]))
  · rintro ⟨h1, h2⟩
    exact ⟨fun B _ => (ratio_le_iff _ _ _ hlam (hvm.nonneg B)).mpr (h1 B),
      fun A _ => (ratio_le_iff _ _ _ hlam (hc A)).mpr (h2 A)⟩

/-- `Λ* ≥ 1` -/
theorem one_le_lamStar (hvp : IsCapacity vp) (hvm : IsCapacity vm) : (1 : EReal) ≤ LamStar vp vm := by
  have hne : (univ : Finset S) ≠ ∅ := by
    intro h; have h0 : vp univ = 0 := by rw [h, hvp.empty]
    rw [hvp.univ] at h0; norm_num at h0
  unfold LamStar
  apply le_max_of_le_left
  have : ratio (1 - vp (univ \ univ)) (vm univ) = 1 := by
    rw [sdiff_self, Finset.bot_eq_empty, hvp.empty, hvm.univ]; unfold ratio; norm_num
  rw [← this]
  exact Finset.le_sup (f := fun B => ratio (1 - vp (univ \ B)) (vm B)) (by simp [hne])

/-- `Λ* = 1` iff `v- = conj v+` -/
theorem lamStar_eq_one_iff (hvp : IsCapacity vp) (hvm : IsCapacity vm) :
    LamStar vp vm = 1 ↔ vm = conj vp := by
  rw [le_antisymm_iff, and_iff_left (one_le_lamStar hvp hvm)]
  have := lamStar_le_iff (lam := 1) hvp hvm one_pos
  simp only [EReal.coe_one, one_mul] at this
  rw [this]
  constructor
  · rintro ⟨h1, h2⟩
    funext B
    have a := h1 B; have b := h2 (univ \ B)
    rw [compl_compl'] at b
    unfold conj; linarith
  · rintro rfl
    refine ⟨fun B => ?_, fun A => ?_⟩
    · unfold conj; linarith
    · unfold conj; rw [compl_compl']; linarith

/-- **Corollary 6.38, direction (⇒)**: AC superadditivity implies `λ ≥ Λ*`. -/
theorem cor638_forward (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
    (hS : ACSuperadditive (PT vp vm lam)) : LamStar vp vm ≤ (lam : EReal) :=
  (lamStar_le_iff hvp hvm hlam).mpr (acs_iii hvp hvm hS)

end Prospect

/-! ### Evidence: CREDIT's printed Corollary 6.34(2) (without the conjugate) is false -/

section Printed

lemma conj_isCapacity {S : Type*} [Fintype S] [DecidableEq S] {v : Finset S → ℝ}
    (hv : IsCapacity v) : IsCapacity (conj v) where
  empty := by unfold conj; rw [sdiff_empty, hv.univ]; ring
  univ := by unfold conj; rw [sdiff_self, Finset.bot_eq_empty, hv.empty]; ring
  mono := fun A B hAB => by
    unfold conj; linarith [hv.mono _ _ (sdiff_subset_sdiff (le_refl univ) hAB)]

/-- `v(A) = (|A|/2)^2` on two states: a convex, hence pseudo-convex, capacity -/
noncomputable def vsq (A : Finset (Fin 2)) : ℝ := ((A.card : ℝ) / 2) ^ 2

lemma vsq_cap : IsCapacity vsq where
  empty := by simp [vsq]
  univ := by simp [vsq]
  mono := fun A B h => by
    unfold vsq
    have : (A.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card h
    have : (0:ℝ) ≤ A.card := by positivity
    gcongr

lemma vsq_pc : PseudoConvex vsq := by
  intro A B hAB
  have hU : (A ∪ B).card ≤ 2 := by
    have := card_le_card (subset_univ (A ∪ B)); simpa using this
  have hA : A.card ≤ 2 := by have := card_le_card (subset_univ A); simpa using this
  unfold vsq
  rw [card_union_of_disjoint hAB] at hU ⊢
  rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
  have hAr : (A.card : ℝ) ≤ 2 := by exact_mod_cast hA
  have hUr : (A.card : ℝ) + B.card ≤ 2 := by exact_mod_cast hU
  have h0 : (0:ℝ) ≤ A.card := by positivity
  have h1 : (0:ℝ) ≤ B.card := by positivity
  push_cast [Nat.cast_sub hA]
  constructor <;> nlinarith

/-- The printed CREDIT text of Corollary 6.34(2) says: at `λ = 1`, `v- ≤ v+`, and under positivity
`v- = v+` and "AC convex iff `v- = v+` and `v+` pseudo-convex". This is false: `v+ = vsq`,
`v- = conj vsq`, `λ = 1` is AC convex with positive singletons, but `v-({0}) = 3/4 > 1/4 = v+({0})`.
The note's version (with `conj v+`) is the one proved above. -/
theorem cor634_2_printed_false :
    ∃ vp vm : Finset (Fin 2) → ℝ, IsCapacity vp ∧ IsCapacity vm ∧ (∀ s, 0 < vp {s}) ∧
      ACConvex (PT vp vm 1) ∧ ¬ (∀ B, vm B ≤ vp B) := by
  refine ⟨vsq, conj vsq, vsq_cap, conj_isCapacity vsq_cap, fun s => by simp [vsq],
    cor634_2_converse vsq_cap vsq_pc, fun h => ?_⟩
  have := h {0}
  have e : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
  simp only [conj, e, vsq, card_singleton] at this
  norm_num at this

end Printed

end LPF


namespace LPF.NecFive

lemma two (W : Finset (Fin 2) → ℝ) (hW : W ∅ = 0) (f : Fin 2 → ℝ) :
    choquet W f = if f 1 ≤ f 0 then f 1 * W univ + (f 0 - f 1) * W {0}
      else f 0 * W univ + (f 1 - f 0) * W {1} := by
  split_ifs with h
  · have e : f = fun s => if s ∈ ({0} : Finset (Fin 2)) then f 0 else f 1 := by
      funext s; fin_cases s <;> simp
    conv_lhs => rw [e]
    rw [choquet_tv W hW {0} (f 0) (f 1) h]
  · have e : f = fun s => if s ∈ ({1} : Finset (Fin 2)) then f 1 else f 0 := by
      funext s; fin_cases s <;> simp
    conv_lhs => rw [e]
    rw [choquet_tv W hW {1} (f 1) (f 0) (le_of_not_ge h)]

def p1 (A : Finset (Fin 2)) : ℝ := if A = univ then 1 else 0
noncomputable def m1 (A : Finset (Fin 2)) : ℝ := (A.card : ℝ) / 2
def d2 (A : Finset (Fin 2)) : ℝ := if (0 : Fin 2) ∈ A then 1 else 0

lemma p1_cap : IsCapacity p1 where
  empty := if_neg (by decide)
  univ := if_pos rfl
  mono A B h := by
    unfold p1
    by_cases a : A = univ
    · rw [if_pos a, if_pos (univ_subset_iff.mp (a ▸ h))]
    · rw [if_neg a]; split_ifs <;> norm_num
lemma m1_cap : IsCapacity m1 where
  empty := by simp [m1]
  univ := by simp [m1]
  mono A B h := by
    unfold m1; have := card_le_card h; gcongr
lemma d2_cap : IsCapacity d2 where
  empty := by simp [d2]
  univ := by simp [d2]
  mono A B h := by
    unfold d2
    by_cases a : (0 : Fin 2) ∈ A
    · rw [if_pos a, if_pos (h a)]
    · rw [if_neg a]; split_ifs <;> norm_num

lemma V1 (lam : ℝ) (X : Fin 2 → ℝ) :
    PT p1 m1 lam X = max (min (X 0) (X 1)) 0 + lam / 2 * (min (X 0) 0 + min (X 1) 0) := by
  unfold PT
  rw [two p1 p1_cap.empty, two m1 m1_cap.empty]
  have a : p1 {0} = 0 := if_neg (by decide)
  have b : p1 {1} = 0 := if_neg (by decide)
  have c : m1 {0} = 1/2 := by simp [m1]
  have d : m1 {1} = 1/2 := by simp [m1]
  have n : ∀ x : ℝ, max (-x) 0 = -min x 0 := by
    intro x; rw [← neg_zero, max_neg_neg]; simp
  have e1 : (if max (X 1) 0 ≤ max (X 0) 0 then max (X 1) 0 * p1 univ + (max (X 0) 0 - max (X 1) 0) * p1 {0}
      else max (X 0) 0 * p1 univ + (max (X 1) 0 - max (X 0) 0) * p1 {1})
      = max (min (X 0) (X 1)) 0 := by
    rw [p1_cap.univ, a, b, max_min_distrib_right]
    split_ifs with h
    · rw [min_eq_right h]; ring
    · rw [min_eq_left (le_of_not_ge h)]; ring
  have e2 : (if max (-X 1) 0 ≤ max (-X 0) 0 then max (-X 1) 0 * m1 univ + (max (-X 0) 0 - max (-X 1) 0) * m1 {0}
      else max (-X 0) 0 * m1 univ + (max (-X 1) 0 - max (-X 0) 0) * m1 {1})
      = -(min (X 0) 0 + min (X 1) 0) / 2 := by
    rw [m1_cap.univ, c, d, n, n]; split_ifs <;> ring
  rw [e1, e2]; ring

lemma V2 (lam : ℝ) (X : Fin 2 → ℝ) :
    PT d2 d2 lam X = max (X 0) 0 - lam * max (-X 0) 0 := by
  unfold PT
  rw [two d2 d2_cap.empty, two d2 d2_cap.empty]
  have a : d2 {0} = 1 := by simp [d2]
  have b : d2 {1} = 0 := by simp [d2]
  rw [d2_cap.univ, a, b]
  congr 1
  · split_ifs <;> ring
  · congr 1; split_ifs <;> ring

/-- convexity of the preference -/
def Convex' (V : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ X Y : Fin 2 → ℝ, ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ c, c ≤ V X → c ≤ V Y →
    c ≤ V (fun s => α * X s + (1 - α) * Y s)

lemma convex_AC (V : (Fin 2 → ℝ) → ℝ) (h : Convex' V) : ACConvex V :=
  fun X Y _ e α a b => h X Y α a.le b.le _ le_rfl e.le

theorem D1_convex (lam : ℝ) (hlam : 0 < lam) : Convex' (PT p1 m1 lam) := by
  intro X Y α a0 a1 c hX hY
  have b0 : 0 ≤ 1 - α := by linarith
  rw [V1] at hX hY ⊢
  set W : (Fin 2 → ℝ) → ℝ := fun Z => lam / 2 * (min (Z 0) 0 + min (Z 1) 0) with hW
  have Wle : ∀ Z, W Z ≤ 0 := fun Z => by
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (add_nonpos (min_le_right _ _) (min_le_right _ _))
  change c ≤ max (min (X 0) (X 1)) 0 + W X at hX
  change c ≤ max (min (Y 0) (Y 1)) 0 + W Y at hY
  show c ≤ max (min (α * X 0 + (1 - α) * Y 0) (α * X 1 + (1 - α) * Y 1)) 0
    + W (fun s => α * X s + (1 - α) * Y s)
  rcases lt_or_ge 0 c with hc | hc
  · have big : ∀ Z : Fin 2 → ℝ, c ≤ max (min (Z 0) (Z 1)) 0 + W Z → c ≤ Z 0 ∧ c ≤ Z 1 := by
      intro Z h
      have m : 0 < min (Z 0) (Z 1) := by
        by_contra k; push Not at k
        rw [max_eq_right k] at h; linarith [Wle Z]
      have w : W Z = 0 := by
        simp only [hW]
        rw [min_eq_right (le_trans m.le (min_le_left _ _)),
          min_eq_right (le_trans m.le (min_le_right _ _))]; ring
      rw [max_eq_left m.le, w, add_zero] at h
      exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
    obtain ⟨x0, x1⟩ := big X hX
    obtain ⟨y0, y1⟩ := big Y hY
    have mix : ∀ x y : ℝ, c ≤ x → c ≤ y → c ≤ α * x + (1 - α) * y := by
      intro x y hx hy
      nlinarith [mul_le_mul_of_nonneg_left hx a0, mul_le_mul_of_nonneg_left hy b0]
    have m := le_min (mix _ _ x0 y0) (mix _ _ x1 y1)
    have w : W (fun s => α * X s + (1 - α) * Y s) = 0 := by
      simp only [hW]
      rw [min_eq_right (le_trans (hc.le.trans m) (min_le_left _ _)),
        min_eq_right (le_trans (hc.le.trans m) (min_le_right _ _))]; ring
    rw [w, add_zero]; exact m.trans (le_max_left _ _)
  · have big : ∀ Z : Fin 2 → ℝ, c ≤ max (min (Z 0) (Z 1)) 0 + W Z → c ≤ W Z := by
      intro Z h
      rcases le_or_gt 0 (min (Z 0) (Z 1)) with m | m
      · have w : W Z = 0 := by
          simp only [hW]
          rw [min_eq_right (le_trans m (min_le_left _ _)),
            min_eq_right (le_trans m (min_le_right _ _))]; ring
        rw [w]; exact hc
      · rwa [max_eq_right m.le, zero_add] at h
    have x := big X hX
    have y := big Y hY
    have conc : ∀ x y : ℝ, α * min x 0 + (1 - α) * min y 0 ≤ min (α * x + (1 - α) * y) 0 := by
      intro x y
      refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) a0)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) b0)) ?_
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos a0 (min_le_right _ _))
        (mul_nonpos_of_nonneg_of_nonpos b0 (min_le_right _ _))
    have Wc : α * W X + (1 - α) * W Y ≤ W (fun s => α * X s + (1 - α) * Y s) := by
      simp only [hW]
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add (conc (X 0) (Y 0)) (conc (X 1) (Y 1)))
        (show 0 ≤ lam / 2 by linarith)]
    have : c ≤ α * W X + (1 - α) * W Y := by
      nlinarith [mul_le_mul_of_nonneg_left x a0, mul_le_mul_of_nonneg_left y b0]
    linarith [le_max_right (min (α * X 0 + (1 - α) * Y 0) (α * X 1 + (1 - α) * Y 1)) 0]

theorem D2_convex (lam : ℝ) (hlam : 0 < lam) : Convex' (PT d2 d2 lam) := by
  intro X Y α a0 a1 c hX hY
  have mono : Monotone (fun x : ℝ => max x 0 - lam * max (-x) 0) := by
    intro x y h
    have h1 := max_le_max h (le_refl (0:ℝ))
    have h2 := mul_le_mul_of_nonneg_left (max_le_max (neg_le_neg h) (le_refl (0:ℝ))) hlam.le
    show max x 0 - lam * max (-x) 0 ≤ max y 0 - lam * max (-y) 0
    linarith
  rw [V2] at hX hY ⊢
  have : min (X 0) (Y 0) ≤ α * X 0 + (1 - α) * Y 0 := by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (X 0) (Y 0)) a0,
      mul_le_mul_of_nonneg_left (min_le_right (X 0) (Y 0)) (show 0 ≤ 1 - α by linarith)]
  refine le_trans ?_ (mono this)
  rcases le_total (X 0) (Y 0) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- **(5), first instance** -/
theorem D1 (lam : ℝ) (hlam : 0 < lam) :
    IsCapacity p1 ∧ IsCapacity m1 ∧ Convex' (PT p1 m1 lam) ∧ ACConvex (PT p1 m1 lam) ∧
    (lam < 2 → ¬ (1 - p1 (univ \ {0}) ≤ lam * m1 {0})) ∧ p1 (univ \ {0}) = 0 := by
  have e : p1 (univ \ {0}) = 0 := if_neg (by decide)
  refine ⟨p1_cap, m1_cap, D1_convex lam hlam, convex_AC _ (D1_convex lam hlam), fun h k => ?_, e⟩
  have c : m1 {0} = 1/2 := by simp [m1]
  rw [e, c] at k; linarith

/-- **(5), second instance** -/
theorem D2 (lam : ℝ) (hlam : 0 < lam) :
    IsCapacity d2 ∧ Convex' (PT d2 d2 lam) ∧ ACConvex (PT d2 d2 lam) ∧
    (lam < 1 → ¬ (d2 {0} ≤ lam * (1 - d2 (univ \ {0}))) ∧ ¬ (1 - d2 (univ \ {0}) ≤ lam * d2 {0})) ∧
    d2 (univ \ {0}) = 0 := by
  have e : d2 (univ \ {0}) = 0 := by simp [d2]
  have a : d2 {0} = 1 := by simp [d2]
  refine ⟨d2_cap, D2_convex lam hlam, convex_AC _ (D2_convex lam hlam), fun h => ⟨?_, ?_⟩, e⟩
  · rw [e, a]; intro k; linarith
  · rw [e, a]; intro k; linarith

end LPF.NecFive

#print axioms LPF.NecFive.D1
#print axioms LPF.NecFive.D2

