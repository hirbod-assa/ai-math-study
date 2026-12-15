import Mathlib

/-!
Claim `amb:prop:neo` (neo-additive capacities).  `n ≥ 3`, `P` a probability, `0 < d ≤ 1`,
`0 ≤ η ≤ 1`, `v(A) = (1-d)P(A) + dη` on interior events, `I = C_v`, `C = ∂I(0)`.  Then
`I = (1-d) P· + d J` with `J = η max + (1-η) min`; `C = (1-d)P + d D_η`; the attitude is that of
`(D_η, J)` and depends neither on `P` nor on `d`; and the printed case formula on bets.

Definitions.  `LPF.choquet` is the Choquet integral by the integral formula; `neo` the capacity;
`Cset` the revealed set (equal to the printed Clarke differential by `Amb.IB.clarke_eq`);
`gen`, `Dset` = generators and `D_η`; `att C I φ = (max_C φ - I φ)/(max_C φ - min_C φ)`;
`one A` the indicator.  No difference; the case `j = n-1`, `η = 0` (value 1) is stated separately,
and the repaired first line (`j = 1`, `η ≥ 1/2`, value 0) is confirmed.
-/

set_option linter.all false
open Finset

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


open Matrix MeasureTheory Filter Topology
open scoped Pointwise

namespace Amb

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### support functions -/

noncomputable def supp (K : Set (S → ℝ)) (φ : S → ℝ) : ℝ := sSup ((fun p => p ⬝ᵥ φ) '' K)

lemma cont_dot (φ : S → ℝ) : Continuous (fun p : S → ℝ => p ⬝ᵥ φ) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

lemma cont_dot' (p : S → ℝ) : Continuous (fun φ : S → ℝ => p ⬝ᵥ φ) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

lemma le_supp {K : Set (S → ℝ)} (hK : IsCompact K) {p : S → ℝ} (hp : p ∈ K) (φ : S → ℝ) :
    p ⬝ᵥ φ ≤ supp K φ :=
  le_csSup (hK.image (cont_dot φ)).bddAbove ⟨p, hp, rfl⟩

lemma supp_le {K : Set (S → ℝ)} (ne : K.Nonempty) {φ : S → ℝ} {r : ℝ} (h : ∀ p ∈ K, p ⬝ᵥ φ ≤ r) :
    supp K φ ≤ r := csSup_le (ne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

lemma exists_max {K : Set (S → ℝ)} (hK : IsCompact K) (ne : K.Nonempty) (φ : S → ℝ) :
    ∃ p ∈ K, p ⬝ᵥ φ = supp K φ := by
  obtain ⟨p, hp, h⟩ := hK.exists_isMaxOn ne (cont_dot φ).continuousOn
  exact ⟨p, hp, le_antisymm (le_supp hK hp φ) (supp_le ne (fun q hq => h hq))⟩

lemma functional_eq_dot (f : (S → ℝ) →L[ℝ] ℝ) (x : S → ℝ) :
    f x = x ⬝ᵥ (fun i => f (Pi.single i 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])

lemma mem_of_le_supp {K : Set (S → ℝ)} (hc : Convex ℝ K) (hK : IsCompact K) (ne : K.Nonempty)
    {p : S → ℝ} (h : ∀ φ, p ⬝ᵥ φ ≤ supp K φ) : p ∈ K := by
  by_contra hp
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point hc hK.isClosed hp
  have : supp K (fun i => f (Pi.single i 1)) ≤ u :=
    supp_le ne (fun q hq => (functional_eq_dot f q) ▸ (h1 q hq).le)
  have h3 := h (fun i => f (Pi.single i 1))
  rw [← functional_eq_dot f p] at h3
  linarith

lemma subset_of_supp_le {K L : Set (S → ℝ)} (hKc : IsCompact K) (hc : Convex ℝ L)
    (hL : IsCompact L) (ne : L.Nonempty) (h : ∀ φ, supp K φ ≤ supp L φ) : K ⊆ L :=
  fun p hp => mem_of_le_supp hc hL ne (fun φ => (le_supp hKc hp φ).trans (h φ))

lemma eq_of_supp_eq {K L : Set (S → ℝ)} (hKc : Convex ℝ K) (hK : IsCompact K) (neK : K.Nonempty)
    (hc : Convex ℝ L) (hL : IsCompact L) (ne : L.Nonempty) (h : ∀ φ, supp K φ = supp L φ) :
    K = L :=
  Set.Subset.antisymm (subset_of_supp_le hK hc hL ne (fun φ => (h φ).le))
    (subset_of_supp_le hL hKc hK neK (fun φ => (h φ).ge))

/-- the convex hull of a compact set is compact -/
lemma isCompact_convexHull' {K : Set (S → ℝ)} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  set N := Fintype.card S + 1 with hN
  rcases K.eq_empty_or_nonempty with e | ⟨k0, hk0⟩
  · rw [e, convexHull_empty]; exact isCompact_empty
  set F : (Fin N → ℝ) × (Fin N → S → ℝ) → (S → ℝ) := fun q => ∑ i, q.1 i • q.2 i with hF
  have cF : Continuous F :=
    continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_fst).smul
      ((continuous_apply i).comp continuous_snd))
  have e : convexHull ℝ K = F '' (stdSimplex ℝ (Fin N) ×ˢ Set.univ.pi (fun _ => K)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, ai, hw, hw1, hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have card : Fintype.card ι ≤ N := by
        refine ai.card_le_finrank_succ.trans (Nat.succ_le_succ ?_)
        exact (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le
      obtain ⟨g⟩ : Nonempty (ι ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using card)
      set w' : Fin N → ℝ := Function.extend g w 0 with hw'
      set z' : Fin N → S → ℝ := Function.extend g z (fun _ => k0) with hz'
      have wg : ∀ i, w' (g i) = w i := fun i => g.injective.extend_apply _ _ i
      have zg : ∀ i, z' (g i) = z i := fun i => g.injective.extend_apply _ _ i
      have w0 : ∀ j, j ∉ univ.map g → w' j = 0 := by
        intro j hj
        rw [hw', Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hj (mem_map.mpr ⟨i, mem_univ i, hi⟩))]
        rfl
      have s1 : ∑ j, w' j = 1 := by
        rw [← sum_subset (subset_univ (univ.map g)) (fun j _ hj => w0 j hj), sum_map]
        simp only [wg]; exact hw1
      have s2 : ∑ j, w' j • z' j = x := by
        rw [← sum_subset (subset_univ (univ.map g)) (fun j _ hj => by rw [w0 j hj, zero_smul]),
          sum_map]
        simp only [wg, zg]; exact hx'
      refine ⟨(w', z'), ⟨⟨fun j => ?_, s1⟩, fun j _ => ?_⟩, s2⟩
      · by_cases hj : ∃ i, g i = j
        · obtain ⟨i, rfl⟩ := hj
          show 0 ≤ w' (g i)
          rw [wg]; exact (hw i).le
        · show 0 ≤ w' j
          rw [hw', Function.extend_apply' _ _ _ hj]; exact le_rfl
      · show z' j ∈ K
        by_cases hj : ∃ i, g i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [zg]; exact hz ⟨i, rfl⟩
        · rw [hz', Function.extend_apply' _ _ _ hj]; exact hk0
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ K (hz i (Set.mem_univ i)))
  rw [e]
  exact ((isCompact_stdSimplex ℝ (Fin N)).prod (isCompact_univ_pi (fun _ => hK))).image cF

/-! ### a line integral bound -/

lemma line_bound {f : (S → ℝ) → ℝ} {L : NNReal} (hf : LipschitzWith L f) (ξ : S → ℝ) (h : ℝ)
    (hd : ∀ᵐ x, DifferentiableAt ℝ f x → fderiv ℝ f x ξ ≤ h) (ψ : S → ℝ) :
    f (ψ + ξ) - f ψ ≤ h := by
  set N0 := {x : S → ℝ | ¬ (DifferentiableAt ℝ f x ∧ fderiv ℝ f x ξ ≤ h)} with hN0
  set N := toMeasurable volume N0 with hN
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have nN : volume N = 0 := by
    rw [hN, measure_toMeasurable]
    refine ae_iff.mp ?_
    filter_upwards [hd, hf.ae_differentiableAt (μ := volume)] with x h1 h2
    exact ⟨h2, h1 h2⟩
  have out : ∀ x, x ∉ N → DifferentiableAt ℝ f x ∧ fderiv ℝ f x ξ ≤ h :=
    fun x hx => not_not.mp (fun c => hx (subset_toMeasurable _ _ c))
  set T : Set ((S → ℝ) × ℝ) := {q | q.1 + q.2 • ξ ∈ N} with hT
  have cm : Continuous (fun q : (S → ℝ) × ℝ => q.1 + q.2 • ξ) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have mT : MeasurableSet T := mN.preimage cm.measurable
  have T0 : (volume.prod (volume.restrict (Set.Icc (0:ℝ) 1))) T = 0 := by
    rw [Measure.prod_apply_symm mT]
    have : ∀ t : ℝ, volume ((fun x : S → ℝ => (x, t)) ⁻¹' T) = 0 := by
      intro t
      have : (fun x : S → ℝ => (x, t)) ⁻¹' T = (fun x => x + t • ξ) ⁻¹' N := rfl
      rw [this, measure_preimage_add_right]; exact nN
    simp only [this, lintegral_zero]
  have good : ∀ᵐ x : S → ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) 1)),
      DifferentiableAt ℝ f (x + t • ξ) ∧ fderiv ℝ f (x + t • ξ) ξ ≤ h := by
    have : ∀ᵐ q ∂(volume.prod (volume.restrict (Set.Icc (0:ℝ) 1))), q ∉ T :=
      measure_eq_zero_iff_ae_notMem.mp T0
    filter_upwards [Measure.ae_ae_of_ae_prod this] with x hx
    filter_upwards [hx] with t ht
    exact out _ ht
  have at_good : ∀ x : S → ℝ, (∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) 1)),
      DifferentiableAt ℝ f (x + t • ξ) ∧ fderiv ℝ f (x + t • ξ) ξ ≤ h) → f (x + ξ) - f x ≤ h := by
    intro x hx
    set g : ℝ → ℝ := fun t => f (x + t • ξ) with hg
    have lg : LipschitzWith (L * ‖ξ‖₊) g := by
      refine hf.comp (LipschitzWith.of_dist_le_mul (fun a b => ?_))
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, coe_nnnorm, mul_comm, ← dist_eq_norm]
    have ac : AbsolutelyContinuousOnInterval g 0 1 :=
      (lg.lipschitzOnWith).absolutelyContinuousOnInterval
    have ftc := ac.integral_deriv_eq_sub
    have g1 : g 1 = f (x + ξ) := by simp [hg]
    have g0 : g 0 = f x := by simp [hg]
    rw [g1, g0] at ftc
    rw [← ftc]
    have le : ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) 1)), deriv g t ≤ h := by
      filter_upwards [hx] with t ht
      have l1 : HasDerivAt (fun s : ℝ => x + s • ξ) ξ t := by
        simpa using ((hasDerivAt_id t).smul_const ξ).const_add x
      have : HasDerivAt g (fderiv ℝ f (x + t • ξ) ξ) t := ht.1.hasFDerivAt.comp_hasDerivAt t l1
      rw [this.deriv]; exact ht.2
    have := intervalIntegral.integral_mono_ae_restrict zero_le_one ac.intervalIntegrable_deriv
      (intervalIntegrable_const (c := h)) le
    simpa using this
  have closed : IsClosed {x : S → ℝ | f (x + ξ) - f x ≤ h} :=
    isClosed_le ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous)
      continuous_const
  have dense : Dense {x : S → ℝ | f (x + ξ) - f x ≤ h} :=
    Measure.dense_of_ae (by filter_upwards [good] with x hx using at_good x hx)
  have := dense.closure_eq
  rw [closed.closure_eq] at this
  exact (this.symm ▸ Set.mem_univ ψ : ψ ∈ {x : S → ℝ | f (x + ξ) - f x ≤ h})

/-! ### invariant biseparable functionals -/

structure IB (I : (S → ℝ) → ℝ) : Prop where
  mono : Monotone I
  cadd : ∀ (φ : S → ℝ) (t : ℝ), I (φ + fun _ => t) = I φ + t
  hom : ∀ t : ℝ, 0 ≤ t → ∀ φ : S → ℝ, I (t • φ) = t * I φ

variable {I : (S → ℝ) → ℝ}

noncomputable def grad (I : (S → ℝ) → ℝ) (ψ : S → ℝ) : S → ℝ :=
  fun x => fderiv ℝ I ψ (Pi.single x 1)

lemma fderiv_eq_dot (ψ ξ : S → ℝ) : fderiv ℝ I ψ ξ = grad I ψ ⬝ᵥ ξ := by
  rw [functional_eq_dot (fderiv ℝ I ψ) ξ, dotProduct_comm]; rfl

def Gset (I : (S → ℝ) → ℝ) : Set (S → ℝ) :=
  {g | ∃ ψ, DifferentiableAt ℝ I ψ ∧ g = grad I ψ}

/-- the revealed set of priors (closed convex hull of the gradients; see `clarke_eq`) -/
def Cset (I : (S → ℝ) → ℝ) : Set (S → ℝ) := closure (convexHull ℝ (Gset I))

lemma IB.zero (h : IB I) : I 0 = 0 := by
  have := h.hom 0 le_rfl 0
  simpa using this

lemma IB.const (h : IB I) (t : ℝ) : I (fun _ => t) = t := by
  have := h.cadd 0 t
  rwa [zero_add, h.zero, zero_add] at this

lemma IB.lip (h : IB I) : LipschitzWith 1 I := by
  refine LipschitzWith.of_le_add (fun a b => ?_)
  have : a ≤ b + fun _ => dist a b := by
    intro x
    have h1 := dist_le_pi_dist a b x
    rw [Real.dist_eq] at h1
    show a x ≤ b x + dist a b
    linarith [le_abs_self (a x - b x)]
  exact (h.mono this).trans_eq (h.cadd _ _)

lemma line_deriv (ψ ξ : S → ℝ) (hd : DifferentiableAt ℝ I ψ) :
    HasDerivAt (fun t : ℝ => I (ψ + t • ξ)) (grad I ψ ⬝ᵥ ξ) 0 := by
  have l1 : HasDerivAt (fun s : ℝ => ψ + s • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add ψ
  have e : ψ + (0:ℝ) • ξ = ψ := by simp
  have := (e.symm ▸ hd.hasFDerivAt : HasFDerivAt I (fderiv ℝ I ψ) (ψ + (0:ℝ) • ξ)).comp_hasDerivAt
    (0:ℝ) l1
  rw [fderiv_eq_dot] at this
  exact this

lemma IB.grad_mem (h : IB I) (ψ : S → ℝ) (hd : DifferentiableAt ℝ I ψ) :
    grad I ψ ∈ stdSimplex ℝ S := by
  constructor
  · intro x
    have d := line_deriv ψ (Pi.single x 1) hd
    rw [dotProduct_single, mul_one] at d
    have m : Monotone (fun t : ℝ => I (ψ + t • Pi.single x 1)) := by
      intro a b hab
      refine h.mono (add_le_add le_rfl (fun y => ?_))
      refine mul_le_mul_of_nonneg_right hab ?_
      by_cases e : y = x
      · subst e; simp
      · simp [e]
    rw [← d.deriv]; exact m.deriv_nonneg
  · have d := line_deriv ψ (fun _ => 1) hd
    have e : (fun t : ℝ => I (ψ + t • fun _ => (1:ℝ))) = fun t => I ψ + t := by
      funext t
      have : (t • fun _ : S => (1:ℝ)) = fun _ => t := by funext x; simp
      rw [this, h.cadd]
    rw [e] at d
    have := d.unique ((hasDerivAt_id (0:ℝ)).const_add (I ψ))
    simpa [dotProduct] using this

lemma IB.G_sub (h : IB I) : Gset I ⊆ stdSimplex ℝ S := by
  rintro _ ⟨ψ, hd, rfl⟩; exact h.grad_mem ψ hd

lemma IB.G_ne (h : IB I) : (Gset I).Nonempty := by
  obtain ⟨ψ, hψ⟩ := (h.lip.ae_differentiableAt (μ := volume)).exists
  exact ⟨_, ψ, hψ, rfl⟩

lemma IB.C_sub (h : IB I) : Cset I ⊆ stdSimplex ℝ S :=
  closure_minimal (convexHull_min h.G_sub (convex_stdSimplex ℝ S)) (isClosed_stdSimplex ℝ S)

lemma IB.C_compact (h : IB I) : IsCompact (Cset I) :=
  (isCompact_stdSimplex ℝ S).of_isClosed_subset isClosed_closure h.C_sub

lemma C_convex : Convex ℝ (Cset I) := (convex_convexHull ℝ _).closure

lemma G_sub_C : Gset I ⊆ Cset I := (subset_convexHull ℝ _).trans subset_closure

lemma IB.C_ne (h : IB I) : (Cset I).Nonempty := h.G_ne.mono G_sub_C

lemma supp_hull_le {A : Set (S → ℝ)} (ne : A.Nonempty) {ξ : S → ℝ} {r : ℝ}
    (h : ∀ a ∈ A, a ⬝ᵥ ξ ≤ r) : supp (closure (convexHull ℝ A)) ξ ≤ r := by
  refine supp_le (ne.convexHull.closure) (fun p hp => ?_)
  have cv : Convex ℝ {p : S → ℝ | p ⬝ᵥ ξ ≤ r} := by
    refine convex_halfSpace_le (f := fun p : S → ℝ => p ⬝ᵥ ξ) ⟨fun a b => ?_, fun c a => ?_⟩ r
    · exact add_dotProduct _ _ _
    · exact smul_dotProduct _ _ _
  exact closure_minimal (convexHull_min h cv) (isClosed_le (cont_dot ξ) continuous_const) hp

/-- **mean value inequality** (N5) -/
theorem IB.mv_upper (h : IB I) (φ ψ : S → ℝ) : I φ - I ψ ≤ supp (Cset I) (φ - ψ) := by
  have := line_bound h.lip (φ - ψ) (supp (Cset I) (φ - ψ)) (Eventually.of_forall (fun x hx => by
    rw [fderiv_eq_dot]
    exact le_supp h.C_compact (G_sub_C ⟨x, hx, rfl⟩) _)) ψ
  rwa [add_sub_cancel] at this

theorem IB.mv_lower (h : IB I) (φ ψ : S → ℝ) : -supp (Cset I) (ψ - φ) ≤ I φ - I ψ := by
  have := h.mv_upper ψ φ; linarith

/-! ### the definition through limits of gradients (N3) -/

lemma IB.grad_scale (h : IB I) (ψ : S → ℝ) (hd : DifferentiableAt ℝ I ψ) (t : ℝ) (ht : 0 < t) :
    DifferentiableAt ℝ I (t • ψ) ∧ grad I (t • ψ) = grad I ψ := by
  have e : I = fun y => t * I (t⁻¹ • y) := by
    funext y
    rw [← h.hom t ht.le, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have p : t⁻¹ • (t • ψ) = ψ := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have d1 : HasFDerivAt (fun y : S → ℝ => t⁻¹ • y) (t⁻¹ • ContinuousLinearMap.id ℝ (S → ℝ))
      (t • ψ) := (hasFDerivAt_id (𝕜 := ℝ) (t • ψ)).const_smul t⁻¹
  have d2 : HasFDerivAt I (fderiv ℝ I ψ) (t⁻¹ • (t • ψ)) := by rw [p]; exact hd.hasFDerivAt
  have d3 := (d2.comp (t • ψ) d1).const_mul t
  have d4 : HasFDerivAt I (fderiv ℝ I ψ) (t • ψ) := by
    have eL : t • (fderiv ℝ I ψ).comp (t⁻¹ • ContinuousLinearMap.id ℝ (S → ℝ))
        = fderiv ℝ I ψ := by
      ext v
      simp [mul_inv_cancel_left₀ ht.ne']
    rw [eL] at d3
    have : (fun y : S → ℝ => t * (I ∘ fun y => t⁻¹ • y) y) = I := e.symm
    rwa [this] at d3
  refine ⟨d4.differentiableAt, ?_⟩
  funext x
  simp only [grad, d4.fderiv]

def limSet (I : (S → ℝ) → ℝ) : Set (S → ℝ) :=
  {g | ∃ φ : ℕ → S → ℝ, Tendsto φ atTop (𝓝 0) ∧ (∀ i, DifferentiableAt ℝ I (φ i)) ∧
    Tendsto (fun i => grad I (φ i)) atTop (𝓝 g)}

lemma IB.limSet_eq (h : IB I) : limSet I = closure (Gset I) := by
  apply Set.Subset.antisymm
  · rintro g ⟨φ, _, hd, hg⟩
    exact mem_closure_of_tendsto hg (Eventually.of_forall (fun i => ⟨_, hd i, rfl⟩))
  · intro g hg
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hg
    choose ψ hd he using hu
    set t : ℕ → ℝ := fun i => 1 / (((i:ℝ) + 1) * (‖ψ i‖ + 1)) with ht
    have tp : ∀ i, 0 < t i := fun i => by simp only [ht]; positivity
    refine ⟨fun i => t i • ψ i, ?_, fun i => (h.grad_scale _ (hd i) _ (tp i)).1, ?_⟩
    · refine squeeze_zero_norm (fun i => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tp i)]
      simp only [ht]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      nlinarith [norm_nonneg (ψ i), Nat.cast_nonneg (α := ℝ) i]
    · have : (fun i => grad I (t i • ψ i)) = u := by
        funext i
        rw [(h.grad_scale _ (hd i) _ (tp i)).2, he i]
      rw [this]; exact hlim

/-- the Clarke differential at `0` as in the document equals `Cset` -/
theorem IB.clarke_eq (h : IB I) : convexHull ℝ (limSet I) = Cset I := by
  rw [h.limSet_eq]
  have cpt : IsCompact (closure (Gset I)) :=
    (isCompact_stdSimplex ℝ S).of_isClosed_subset isClosed_closure
      (closure_minimal h.G_sub (isClosed_stdSimplex ℝ S))
  apply Set.Subset.antisymm
  · exact convexHull_min (closure_mono (subset_convexHull ℝ _)) C_convex
  · exact closure_minimal (convexHull_mono subset_closure) (isCompact_convexHull' cpt).isClosed

lemma supp_smul_le {K : Set (S → ℝ)} (hK : IsCompact K) (ne : K.Nonempty) (t : ℝ) (ht : 0 ≤ t)
    (φ : S → ℝ) : supp K (t • φ) ≤ t * supp K φ :=
  supp_le ne (fun p hp => by
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_supp hK hp φ) ht)

/-- if all increments of `I` are bounded by the support function of `K`, gradients lie in `K` -/
lemma grad_mem_of_increment {K : Set (S → ℝ)} (hc : Convex ℝ K) (hK : IsCompact K)
    (ne : K.Nonempty) (h : ∀ ψ ξ, I (ψ + ξ) - I ψ ≤ supp K ξ) (ψ : S → ℝ)
    (hd : DifferentiableAt ℝ I ψ) : grad I ψ ∈ K := by
  refine mem_of_le_supp hc hK ne (fun ξ => ?_)
  have d := (line_deriv ψ ξ hd).tendsto_slope_zero_right
  refine le_of_tendsto d ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, zero_smul, add_zero, smul_eq_mul]
  have := (h ψ (t • ξ)).trans (supp_smul_le hK ne t ht.le ξ)
  have := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr ht.le)
  rwa [inv_mul_cancel_left₀ ht.ne'] at this

/-- **gradient formula** (N2): gradients off a null set suffice -/
theorem IB.C_subset (h : IB I) {K : Set (S → ℝ)} (hc : Convex ℝ K) (hK : IsCompact K)
    (ne : K.Nonempty) (hae : ∀ᵐ x : S → ℝ, DifferentiableAt ℝ I x → grad I x ∈ K) :
    Cset I ⊆ K := by
  have inc : ∀ ψ ξ, I (ψ + ξ) - I ψ ≤ supp K ξ := by
    intro ψ ξ
    refine line_bound h.lip ξ _ ?_ ψ
    filter_upwards [hae] with x hx hd
    rw [fderiv_eq_dot]
    exact le_supp hK (hx hd) ξ
  refine closure_minimal (convexHull_min ?_ hc) hK.isClosed
  rintro _ ⟨ψ, hd, rfl⟩
  exact grad_mem_of_increment hc hK ne inc ψ hd

lemma C_eq_of_ae (h : IB I) {A : Set (S → ℝ)} (hA : A ⊆ Gset I) (ne : A.Nonempty)
    (hae : ∀ᵐ x : S → ℝ, DifferentiableAt ℝ I x → grad I x ∈ A) :
    Cset I = closure (convexHull ℝ A) := by
  apply Set.Subset.antisymm
  · have sub : closure (convexHull ℝ A) ⊆ stdSimplex ℝ S :=
      closure_minimal (convexHull_min (hA.trans h.G_sub) (convex_stdSimplex ℝ S))
        (isClosed_stdSimplex ℝ S)
    refine h.C_subset (convex_convexHull ℝ _).closure
      ((isCompact_stdSimplex ℝ S).of_isClosed_subset isClosed_closure sub) ne.convexHull.closure ?_
    filter_upwards [hae] with x hx hd
    exact subset_closure (subset_convexHull ℝ _ (hx hd))
  · exact closure_mono (convexHull_mono hA)

/-- almost every act has distinct coordinates -/
lemma ae_injective : ∀ᵐ φ : S → ℝ, Function.Injective φ := by
  have one : ∀ x y : S, x ≠ y → ∀ᵐ φ : S → ℝ, φ x ≠ φ y := by
    intro x y hxy
    set V : Submodule ℝ (S → ℝ) := LinearMap.ker
      ((LinearMap.proj x : (S → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj y) with hV
    have ne : V ≠ ⊤ := by
      intro c
      have : (Pi.single x 1 : S → ℝ) ∈ V := c ▸ Submodule.mem_top
      simp [hV, LinearMap.mem_ker, hxy, hxy.symm] at this
    have := Measure.addHaar_submodule volume V ne
    refine ae_iff.mpr (measure_mono_null (fun φ hφ => ?_) this)
    have e : φ x = φ y := not_not.mp hφ
    simp [hV, LinearMap.mem_ker, e]
  have all : ∀ᵐ φ : S → ℝ, ∀ x y : S, x ≠ y → φ x ≠ φ y := by
    refine ae_all_iff.mpr (fun x => ae_all_iff.mpr (fun y => ?_))
    by_cases h : x = y
    · exact Eventually.of_forall (fun _ c => absurd h c)
    · filter_upwards [one x y h] with φ hφ _ using hφ
  filter_upwards [all] with φ hφ x y e
  by_contra c
  exact hφ x y c e

lemma grad_of_eventually_dot (p ψ : S → ℝ) (c : ℝ) (h : ∀ᶠ y in 𝓝 ψ, I y = p ⬝ᵥ y + c) :
    DifferentiableAt ℝ I ψ ∧ grad I ψ = p := by
  set L : (S → ℝ) →L[ℝ] ℝ := ∑ i, p i • ContinuousLinearMap.proj i with hL
  have Lv : ∀ y, L y = p ⬝ᵥ y := by
    intro y; simp [hL, dotProduct, _root_.sum_apply]
  have d : HasFDerivAt I L ψ := by
    refine (L.hasFDerivAt.add_const c).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    rw [hy, Lv]
  refine ⟨d.differentiableAt, ?_⟩
  funext x
  rw [grad, d.fderiv, Lv, dotProduct_single, mul_one]

/-- indicator of an event -/
def one (A : Finset S) : S → ℝ := fun x => if x ∈ A then 1 else 0

end Amb

namespace Amb

variable {S : Type*} [Fintype S] [DecidableEq S] {C : Set (S → ℝ)}

/-- `a min_C + (1-a) max_C` -/
noncomputable def Imm (a : ℝ) (C : Set (S → ℝ)) (φ : S → ℝ) : ℝ :=
  (1 - a) * supp C φ - a * supp C (-φ)

lemma dot_const (q : S → ℝ) (hq : q ∈ stdSimplex ℝ S) (t : ℝ) : q ⬝ᵥ (fun _ => t) = t := by
  simp only [dotProduct, ← sum_mul, hq.2, one_mul]

lemma abs_dot_le (q : S → ℝ) (hq : q ∈ stdSimplex ℝ S) (ξ : S → ℝ) : |q ⬝ᵥ ξ| ≤ ‖ξ‖ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |q i * ξ i| ≤ ∑ i, q i * ‖ξ‖ := by
        refine sum_le_sum (fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hq.1 i), ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ξ i) (hq.1 i)
    _ = ‖ξ‖ := by rw [← sum_mul, hq.2, one_mul]

lemma supp_IB (hC : IsCompact C) (ne : C.Nonempty) (sub : C ⊆ stdSimplex ℝ S) : IB (supp C) where
  mono := fun φ ψ h => supp_le ne (fun p hp => le_trans
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) ((sub hp).1 i))) (le_supp hC hp ψ))
  cadd := fun φ t => by
    have e : ∀ p ∈ C, p ⬝ᵥ (φ + fun _ => t) = p ⬝ᵥ φ + t := fun p hp => by
      rw [dotProduct_add, dot_const p (sub hp)]
    apply le_antisymm
    · exact supp_le ne (fun p hp => by rw [e p hp]; linarith [le_supp hC hp φ])
    · obtain ⟨p, hp, h⟩ := exists_max hC ne φ
      rw [← h, ← e p hp]; exact le_supp hC hp _
  hom := fun t ht φ => by
    apply le_antisymm (supp_smul_le hC ne t ht φ)
    obtain ⟨p, hp, h⟩ := exists_max hC ne φ
    have := le_supp hC hp (t • φ)
    rwa [dotProduct_smul, smul_eq_mul, h] at this

lemma Imm_IB (hC : IsCompact C) (ne : C.Nonempty) (sub : C ⊆ stdSimplex ℝ S) (a : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) : IB (Imm a C) := by
  have h := supp_IB hC ne sub
  refine ⟨fun φ ψ le => ?_, fun φ t => ?_, fun t ht φ => ?_⟩
  · unfold Imm
    exact sub_le_sub (mul_le_mul_of_nonneg_left (h.mono le) (by linarith))
      (mul_le_mul_of_nonneg_left (h.mono (neg_le_neg le)) a0)
  · unfold Imm
    have : -(φ + fun _ : S => t) = -φ + fun _ => -t := by
      funext x; simp; ring
    rw [h.cadd, this, h.cadd]; ring
  · unfold Imm
    rw [← smul_neg, h.hom t ht, h.hom t ht]; ring

/-- `p` is the unique maximiser of `φ` on `C` -/
def UMax (C : Set (S → ℝ)) (φ p : S → ℝ) : Prop :=
  p ∈ C ∧ p ⬝ᵥ φ = supp C φ ∧ ∀ q ∈ C, q ⬝ᵥ φ = supp C φ → q = p

noncomputable def dotL (p : S → ℝ) : (S → ℝ) →L[ℝ] ℝ := ∑ i, p i • ContinuousLinearMap.proj i

lemma dotL_apply (p y : S → ℝ) : dotL p y = p ⬝ᵥ y := by
  simp [dotL, dotProduct, _root_.sum_apply]

lemma hasFDeriv_supp (hC : IsCompact C) (ne : C.Nonempty) (sub : C ⊆ stdSimplex ℝ S)
    (φ p : S → ℝ) (u : UMax C φ p) : HasFDerivAt (supp C) (dotL p) φ := by
  obtain ⟨pC, pv, uniq⟩ := u
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have cl : Continuous (fun q : S → ℝ => ∑ i, |q i - p i|) :=
    continuous_finsetSum _ (fun i _ => ((continuous_apply i).sub continuous_const).abs)
  set K := C ∩ {q | c ≤ ∑ i, |q i - p i|} with hK
  have Kc : IsCompact K := hC.inter_right (isClosed_le continuous_const cl)
  obtain ⟨γ, γ0, sep⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ q ∈ K, q ⬝ᵥ φ ≤ supp C φ - γ := by
    rcases K.eq_empty_or_nonempty with e | kne
    · exact ⟨1, one_pos, fun q hq => by rw [e] at hq; exact absurd hq (Set.notMem_empty q)⟩
    obtain ⟨m, hm, h⟩ := exists_max Kc kne φ
    have lt : m ⬝ᵥ φ < supp C φ := by
      refine lt_of_le_of_ne (le_supp hC hm.1 φ) (fun e => ?_)
      have := uniq m hm.1 e
      have z : c ≤ ∑ i, |m i - p i| := hm.2
      rw [this] at z; simp at z; linarith
    exact ⟨supp C φ - m ⬝ᵥ φ, by linarith, fun q hq => by
      have := le_supp Kc hq φ; rw [← h] at this; linarith⟩
  filter_upwards [Metric.ball_mem_nhds φ (half_pos γ0)] with ψ hψ
  rw [Metric.mem_ball, dist_eq_norm] at hψ
  obtain ⟨q, qC, qv⟩ := exists_max hC ne ψ
  have move : ∀ r ∈ C, |r ⬝ᵥ ψ - r ⬝ᵥ φ| ≤ ‖ψ - φ‖ := by
    intro r hr
    rw [← dotProduct_sub]; exact abs_dot_le r (sub hr) _
  have qK : q ∉ K := by
    intro h
    have h1 := sep q h
    have h2 := (abs_le.mp (move q qC)).2
    have h3 := (abs_le.mp (move p pC)).1
    have h4 := le_supp hC pC ψ
    rw [← qv] at h4
    linarith
  have small : ∑ i, |q i - p i| ≤ c := by
    by_contra h
    exact qK ⟨qC, (not_le.mp h).le⟩
  rw [dotL_apply, ← qv, ← pv]
  have lo : 0 ≤ q ⬝ᵥ ψ - p ⬝ᵥ φ - p ⬝ᵥ (ψ - φ) := by
    rw [dotProduct_sub]
    have := le_supp hC pC ψ
    rw [← qv] at this; linarith
  have hi : q ⬝ᵥ ψ - p ⬝ᵥ φ - p ⬝ᵥ (ψ - φ) ≤ (q - p) ⬝ᵥ (ψ - φ) := by
    have := le_supp hC qC φ
    rw [← pv] at this
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]; linarith
  have bnd : (q - p) ⬝ᵥ (ψ - φ) ≤ c * ‖ψ - φ‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small (norm_nonneg _))
    rw [sum_mul]
    refine sum_le_sum (fun i _ => (le_abs_self _).trans ?_)
    rw [abs_mul, ← Real.norm_eq_abs ((ψ - φ) i)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (ψ - φ) i) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg lo]
  exact hi.trans bnd

lemma umax_of_diff (hC : IsCompact C) (ne : C.Nonempty) (φ : S → ℝ)
    (hd : DifferentiableAt ℝ (supp C) φ) : ∃ p, UMax C φ p ∧ p = grad (supp C) φ := by
  have key : ∀ p ∈ C, p ⬝ᵥ φ = supp C φ → p = grad (supp C) φ := by
    intro p pC pv
    have ge : ∀ ξ, p ⬝ᵥ ξ ≤ grad (supp C) φ ⬝ᵥ ξ := by
      intro ξ
      have d := (line_deriv φ ξ hd).tendsto_slope_zero_right
      refine ge_of_tendsto d ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, zero_smul, add_zero, smul_eq_mul]
      have h := le_supp hC pC (φ + t • ξ)
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, pv] at h
      have := mul_le_mul_of_nonneg_left
        (show t * (p ⬝ᵥ ξ) ≤ supp C (φ + t • ξ) - supp C φ by linarith) (inv_nonneg.mpr ht.le)
      rwa [inv_mul_cancel_left₀ ht.ne'] at this
    funext i
    have h1 := ge (Pi.single i 1)
    have h2 := ge (-Pi.single i 1)
    rw [dotProduct_neg, dotProduct_neg] at h2
    rw [dotProduct_single, mul_one, dotProduct_single, mul_one] at h1 h2
    linarith
  obtain ⟨p, pC, pv⟩ := exists_max hC ne φ
  exact ⟨p, ⟨pC, pv, fun q qC qv => (key q qC qv).trans (key p pC pv).symm⟩, key p pC pv⟩

/-- generators of `D_a(C)` -/
def Ga (a : ℝ) (C : Set (S → ℝ)) : Set (S → ℝ) :=
  {g | ∃ φ pmin pmax, UMax C (-φ) pmin ∧ UMax C φ pmax ∧ g = a • pmin + (1 - a) • pmax}

def Da (a : ℝ) (C : Set (S → ℝ)) : Set (S → ℝ) := closure (convexHull ℝ (Ga a C))

lemma grad_Imm (hC : IsCompact C) (ne : C.Nonempty) (sub : C ⊆ stdSimplex ℝ S) (a : ℝ)
    (φ pmin pmax : S → ℝ) (u1 : UMax C (-φ) pmin) (u2 : UMax C φ pmax) :
    DifferentiableAt ℝ (Imm a C) φ ∧ grad (Imm a C) φ = a • pmin + (1 - a) • pmax := by
  have d2 := (hasFDeriv_supp hC ne sub φ pmax u2).const_mul (1 - a)
  have d1 := ((hasFDeriv_supp hC ne sub (-φ) pmin u1).comp φ
    (hasFDerivAt_id (𝕜 := ℝ) φ).neg).const_mul a
  have d : HasFDerivAt (Imm a C) ((1 - a) • dotL pmax
      - a • (dotL pmin).comp (-ContinuousLinearMap.id ℝ (S → ℝ))) φ := d2.sub d1
  refine ⟨d.differentiableAt, ?_⟩
  funext i
  rw [grad, d.fderiv]
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    _root_.neg_apply, ContinuousLinearMap.id_apply, dotL_apply, dotProduct_neg,
    dotProduct_single, mul_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  ring

lemma ae_unique (hC : IsCompact C) (ne : C.Nonempty) (sub : C ⊆ stdSimplex ℝ S) :
    ∀ᵐ φ : S → ℝ, (∃ p, UMax C (-φ) p) ∧ (∃ q, UMax C φ q) := by
  have h := (supp_IB hC ne sub).lip.ae_differentiableAt (μ := volume)
  have h' : ∀ᵐ φ : S → ℝ, DifferentiableAt ℝ (supp C) (-φ) :=
    (Measure.measurePreserving_neg (volume : Measure (S → ℝ))).quasiMeasurePreserving.ae h
  filter_upwards [h, h'] with φ h1 h2
  obtain ⟨p, up, _⟩ := umax_of_diff hC ne _ h2
  obtain ⟨q, uq, _⟩ := umax_of_diff hC ne _ h1
  exact ⟨⟨p, up⟩, q, uq⟩

lemma Ga_sub (hc : Convex ℝ C) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) : Ga a C ⊆ C := by
  rintro _ ⟨φ, p, q, u1, u2, rfl⟩
  exact hc u1.1 u2.1 a0 (by linarith) (by ring)

/-- **(1)** the revealed set of `a min_C + (1-a) max_C` is `D_a(C)`, a subset of `C` -/
theorem clarke_one (hC : IsCompact C) (ne : C.Nonempty) (hc : Convex ℝ C)
    (sub : C ⊆ stdSimplex ℝ S) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    Cset (Imm a C) = Da a C ∧ Da a C ⊆ C := by
  have h := Imm_IB hC ne sub a a0 a1
  have AG : Ga a C ⊆ Gset (Imm a C) := by
    rintro _ ⟨φ, p, q, u1, u2, rfl⟩
    obtain ⟨d, e⟩ := grad_Imm hC ne sub a φ p q u1 u2
    exact ⟨φ, d, e.symm⟩
  have au := ae_unique hC ne sub
  have Ane : (Ga a C).Nonempty := by
    obtain ⟨φ, ⟨p, u1⟩, q, u2⟩ := au.exists
    exact ⟨_, φ, p, q, u1, u2, rfl⟩
  refine ⟨C_eq_of_ae h AG Ane ?_,
    closure_minimal (convexHull_min (Ga_sub hc a a0 a1) hc) hC.isClosed⟩
  filter_upwards [au] with φ ⟨⟨p, u1⟩, q, u2⟩ _
  exact ⟨φ, p, q, u1, u2, (grad_Imm hC ne sub a φ p q u1 u2).2⟩

/-- strictly antipodal pair of points of `V` for the polytope `conv V` -/
def Antipodal (V : Finset (S → ℝ)) (p q : S → ℝ) : Prop :=
  p ∈ V ∧ q ∈ V ∧ ∃ φ, UMax (convexHull ℝ (V : Set (S → ℝ))) (-φ) p ∧
    UMax (convexHull ℝ (V : Set (S → ℝ))) φ q

lemma umax_mem_vertex (V : Finset (S → ℝ)) (φ p : S → ℝ)
    (u : UMax (convexHull ℝ (V : Set (S → ℝ))) φ p) : p ∈ V := by
  obtain ⟨pC, pv, uniq⟩ := u
  have cpt := V.finite_toSet.isCompact_convexHull ℝ
  by_contra h
  have lt : ∀ v ∈ (V : Set (S → ℝ)), v ⬝ᵥ φ < supp (convexHull ℝ (V : Set (S → ℝ))) φ := by
    intro v hv
    refine lt_of_le_of_ne (le_supp cpt (subset_convexHull ℝ _ hv) φ) (fun e => h ?_)
    rw [← uniq v (subset_convexHull ℝ _ hv) e]; exact hv
  have cv : Convex ℝ {x : S → ℝ | x ⬝ᵥ φ < supp (convexHull ℝ (V : Set (S → ℝ))) φ} :=
    convex_halfSpace_lt (f := fun p : S → ℝ => p ⬝ᵥ φ)
      ⟨fun a b => add_dotProduct _ _ _, fun c a => smul_dotProduct _ _ _⟩ _
  have := convexHull_min lt cv pC
  exact absurd pv (ne_of_lt this)

/-- **(2)** for a polytope `D_a(C)` is the hull of the mixtures over strictly antipodal pairs -/
theorem clarke_two (V : Finset (S → ℝ)) (a : ℝ) :
    Da a (convexHull ℝ (V : Set (S → ℝ)))
      = convexHull ℝ {g | ∃ p q, Antipodal V p q ∧ g = a • p + (1 - a) • q} := by
  have e : Ga a (convexHull ℝ (V : Set (S → ℝ)))
      = {g | ∃ p q, Antipodal V p q ∧ g = a • p + (1 - a) • q} := by
    ext g
    constructor
    · rintro ⟨φ, p, q, u1, u2, rfl⟩
      exact ⟨p, q, ⟨umax_mem_vertex V _ p u1, umax_mem_vertex V _ q u2, φ, u1, u2⟩, rfl⟩
    · rintro ⟨p, q, ⟨_, _, φ, u1, u2⟩, rfl⟩
      exact ⟨φ, p, q, u1, u2, rfl⟩
  have fin : {g | ∃ p q, Antipodal V p q ∧ g = a • p + (1 - a) • q}.Finite := by
    refine Set.Finite.subset ((V.finite_toSet.prod V.finite_toSet).image
      (fun x : (S → ℝ) × (S → ℝ) => a • x.1 + (1 - a) • x.2)) ?_
    rintro _ ⟨p, q, ⟨hp, hq, _⟩, rfl⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  unfold Da
  rw [e, (fin.isClosed_convexHull ℝ).closure_eq]

/-- **(3)** for `0 < a < 1` and `C` not a singleton, `D_a(C)` contains no extreme point of `C` -/
theorem clarke_three (hC : IsCompact C) (hc : Convex ℝ C) (nt : C.Nontrivial)
    (a : ℝ) (a0 : 0 < a) (a1 : a < 1) (e : S → ℝ) (he : e ∈ C.extremePoints ℝ) : e ∉ Da a C := by
  intro heD
  have eC : e ∈ C := he.1
  have GC := Ga_sub hc a a0.le a1.le
  have clG : closure (Ga a C) ⊆ C := closure_minimal GC hC.isClosed
  have cpt : IsCompact (closure (Ga a C)) := hC.of_isClosed_subset isClosed_closure clG
  have sub1 : Da a C ⊆ convexHull ℝ (closure (Ga a C)) :=
    closure_minimal (convexHull_mono subset_closure) (isCompact_convexHull' cpt).isClosed
  have sub2 : convexHull ℝ (closure (Ga a C)) ⊆ C := convexHull_min clG hc
  have ext : e ∈ (convexHull ℝ (closure (Ga a C))).extremePoints ℝ :=
    ⟨sub1 heD, fun x hx y hy h => he.2 (sub2 hx) (sub2 hy) h⟩
  have ecl := extremePoints_convexHull_subset ext
  obtain ⟨u, hu, ulim⟩ := mem_closure_iff_seq_limit.mp ecl
  choose φ p q u1 u2 hg using hu
  obtain ⟨⟨p0, q0⟩, ⟨hp0, hq0⟩, σ, σm, lim⟩ :=
    (hC.prod hC).tendsto_subseq (x := fun k => (p k, q k)) (fun k => ⟨(u1 k).1, (u2 k).1⟩)
  have lp : Tendsto (fun k => p (σ k)) atTop (𝓝 p0) := (continuous_fst.tendsto _).comp lim
  have lq : Tendsto (fun k => q (σ k)) atTop (𝓝 q0) := (continuous_snd.tendsto _).comp lim
  have mix : a • p0 + (1 - a) • q0 = e := by
    have l1 := (lp.const_smul a).add (lq.const_smul (1 - a))
    have l2 : Tendsto (fun k => a • p (σ k) + (1 - a) • q (σ k)) atTop (𝓝 e) := by
      refine (ulim.comp σm.tendsto_atTop).congr (fun k => ?_)
      exact hg (σ k)
    exact tendsto_nhds_unique l1 l2
  have seg : e ∈ openSegment ℝ p0 q0 := ⟨a, 1 - a, a0, by linarith, by ring, mix⟩
  have pe : p0 = e := he.2 hp0 hq0 seg
  have qe : q0 = e := by
    have seg' : e ∈ openSegment ℝ q0 p0 := by rw [openSegment_symm]; exact seg
    exact he.2 hq0 hp0 seg'
  rw [pe] at lp; rw [qe] at lq
  set V := Submodule.span ℝ ((fun c => c - e) '' C) with hV
  have memV : ∀ c ∈ C, c - e ∈ V := fun c hcC => Submodule.subset_span ⟨c, hcC, rfl⟩
  set d : C → V := fun c => ⟨c.1 - e, memV c.1 c.2⟩ with hd
  set ℓ : ℕ → (V →L[ℝ] ℝ) := fun k => (dotL (φ k)).comp V.subtypeL with hℓ
  have ℓv : ∀ k (v : V), ℓ k v = (v : S → ℝ) ⬝ᵥ φ k := by
    intro k v
    show dotL (φ k) (v : S → ℝ) = _
    rw [dotL_apply, dotProduct_comm]
  have ℓne : ∀ k, ℓ k ≠ 0 := by
    intro k h0
    have flat : ∀ c ∈ C, c ⬝ᵥ φ k = e ⬝ᵥ φ k := by
      intro c hcC
      have := ℓv k (d ⟨c, hcC⟩)
      rw [h0] at this
      simp only [_root_.zero_apply, hd, sub_dotProduct] at this
      linarith
    have all : ∀ c ∈ C, c = q k := by
      intro c hcC
      refine (u2 k).2.2 c hcC ?_
      rw [flat c hcC, ← (u2 k).2.1, flat _ (u2 k).1]
    obtain ⟨x, hx, y, hy, ne⟩ := nt
    exact ne ((all x hx).trans (all y hy).symm)
  set bs := Module.finBasis ℝ V with hbs
  set w : ℕ → (Fin (Module.finrank ℝ V) → ℝ) := fun k i => ℓ (σ k) (bs i) with hw
  have rep : ∀ k (v : V), ℓ (σ k) v = ∑ i, bs.coord i v * w k i := by
    intro k v
    conv_lhs => rw [← bs.sum_repr v]
    rw [map_sum]
    exact sum_congr rfl (fun i _ => by rw [map_smul]; rfl)
  have wne : ∀ k, w k ≠ 0 := by
    intro k h0
    refine ℓne (σ k) (ContinuousLinearMap.ext (fun v => ?_))
    rw [rep, h0]; simp
  set u0 : ℕ → (Fin (Module.finrank ℝ V) → ℝ) := fun k => ‖w k‖⁻¹ • w k with hu0
  have msph : ∀ k, u0 k ∈ Metric.sphere (0 : Fin (Module.finrank ℝ V) → ℝ) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, hu0]
    simp only
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (wne _))]
  obtain ⟨w0, hw0, τ, τm, mlim⟩ := (isCompact_sphere _ 1).tendsto_subseq msph
  set m : ℕ → V → ℝ := fun k v => ∑ i, bs.coord i v * u0 k i with hm
  set m0 : V →ₗ[ℝ] ℝ := ∑ i, w0 i • bs.coord i with hm0def
  have m0v : ∀ v, m0 v = ∑ i, bs.coord i v * w0 i := by
    intro v
    rw [hm0def, LinearMap.sum_apply]
    exact sum_congr rfl (fun i _ => by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm])
  have pos : ∀ k (v : V), 0 ≤ (v : S → ℝ) ⬝ᵥ φ (σ k) → 0 ≤ m k v := by
    intro k v h
    have e : m k v = ‖w k‖⁻¹ * ℓ (σ k) v := by
      rw [rep, mul_sum]
      exact sum_congr rfl (fun i _ => by simp only [hu0, Pi.smul_apply, smul_eq_mul]; ring)
    rw [e, ℓv]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) h
  have evlim : ∀ (v : ℕ → V) (v0 : V), Tendsto v atTop (𝓝 v0) →
      Tendsto (fun k => m (τ k) (v k)) atTop (𝓝 (m0 v0)) := by
    intro v v0 hv
    rw [m0v]
    refine tendsto_finsetSum _ (fun i _ => Tendsto.mul ?_ ?_)
    · exact ((bs.coord i).continuous_of_finiteDimensional.tendsto _).comp hv
    · exact (tendsto_pi_nhds.mp mlim) i
  have vlim : ∀ (r : ℕ → S → ℝ) (hr : ∀ k, r k ∈ C), Tendsto r atTop (𝓝 e) →
      Tendsto (fun k => d ⟨r k, hr k⟩) atTop (𝓝 (d ⟨e, eC⟩)) := by
    intro r hr h
    exact tendsto_subtype_rng.mpr (h.sub_const e)
  have d0 : d ⟨e, eC⟩ = 0 := Subtype.ext (sub_self e)
  have zero : ∀ c : C, m0 (d c) = 0 := by
    intro c
    have h1 : 0 ≤ m0 (d c) := by
      have l := evlim (fun k => d c - d ⟨p (σ (τ k)), (u1 _).1⟩) (d c - d ⟨e, eC⟩)
        (tendsto_const_nhds.sub (vlim _ (fun k => (u1 _).1) (lp.comp τm.tendsto_atTop)))
      rw [d0, sub_zero] at l
      refine ge_of_tendsto l (Eventually.of_forall (fun k => pos (τ k) _ ?_))
      have h := le_supp hC c.2 (-φ (σ (τ k)))
      rw [← (u1 _).2.1, dotProduct_neg, dotProduct_neg] at h
      show 0 ≤ ((c.1 - e) - (p (σ (τ k)) - e)) ⬝ᵥ φ (σ (τ k))
      rw [sub_sub_sub_cancel_right, sub_dotProduct]; linarith
    have h2 : m0 (d c) ≤ 0 := by
      have l := evlim (fun k => d ⟨q (σ (τ k)), (u2 _).1⟩ - d c) (d ⟨e, eC⟩ - d c)
        ((vlim _ (fun k => (u2 _).1) (lq.comp τm.tendsto_atTop)).sub tendsto_const_nhds)
      rw [d0, zero_sub, map_neg] at l
      -- limit of nonnegative numbers
      have : 0 ≤ -(m0 (d c)) := by
        refine ge_of_tendsto l (Eventually.of_forall (fun k => pos (τ k) _ ?_))
        have h := le_supp hC c.2 (φ (σ (τ k)))
        rw [← (u2 _).2.1] at h
        show 0 ≤ ((q (σ (τ k)) - e) - (c.1 - e)) ⬝ᵥ φ (σ (τ k))
        rw [sub_sub_sub_cancel_right, sub_dotProduct]; linarith
      linarith
    exact le_antisymm h2 h1
  have all0 : ∀ v : V, m0 v = 0 := by
    rintro ⟨v, hv⟩
    refine Submodule.span_induction (p := fun v hv => m0 ⟨v, hv⟩ = 0) ?_ ?_ ?_ ?_ hv
    · rintro x ⟨c, hcC, rfl⟩
      exact zero ⟨c, hcC⟩
    · exact map_zero m0
    · intro x y hx hy px py
      have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : V) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, px, py, add_zero]
    · intro c x hx px
      have : (⟨c • x, Submodule.smul_mem _ c hx⟩ : V) = c • ⟨x, hx⟩ := rfl
      rw [this, map_smul, px, smul_zero]
  have z0 : w0 = 0 := by
    funext i
    have h := all0 (bs i)
    rw [m0v] at h
    simpa [Module.Basis.coord_apply, bs.repr_self, Finsupp.single_apply] using h
  rw [z0, mem_sphere_zero_iff_norm, norm_zero] at hw0
  exact one_ne_zero hw0.symm

end Amb


namespace Amb

variable {S : Type*} [Fintype S] [DecidableEq S] {C E : Set (S → ℝ)}

noncomputable def Op (C : Set (S → ℝ)) (φ : S → ℝ) : ℝ := (supp C φ - supp C (-φ)) / 2
noncomputable def Wp (C : Set (S → ℝ)) (φ : S → ℝ) : ℝ := (supp C φ + supp C (-φ)) / 2
noncomputable def hk (C : Set (S → ℝ)) (κ : ℝ) (φ : S → ℝ) : ℝ := Op C φ + κ * Wp C φ
def Ek (C : Set (S → ℝ)) (κ : ℝ) : Set (S → ℝ) := {p | ∀ φ, p ⬝ᵥ φ ≤ hk C κ φ}

/-- the hypotheses on a set of priors -/
structure Priors (C : Set (S → ℝ)) : Prop where
  cpt : IsCompact C
  cvx : Convex ℝ C
  ne : C.Nonempty
  sub : C ⊆ stdSimplex ℝ S

lemma Op_neg (φ : S → ℝ) : Op C (-φ) = -Op C φ := by unfold Op; rw [neg_neg]; ring
lemma Wp_neg (φ : S → ℝ) : Wp C (-φ) = Wp C φ := by unfold Wp; rw [neg_neg]; ring
lemma Imm_OW (a : ℝ) (φ : S → ℝ) : Imm a C φ = Op C φ + (1 - 2 * a) * Wp C φ := by
  unfold Imm Op Wp; ring
lemma supp_OW (φ : S → ℝ) : supp C φ = Op C φ + Wp C φ := by unfold Op Wp; ring

lemma Wp_nonneg (hC : Priors C) (φ : S → ℝ) : 0 ≤ Wp C φ := by
  obtain ⟨p, hp⟩ := hC.ne
  have a := le_supp hC.cpt hp φ
  have b := le_supp hC.cpt hp (-φ)
  rw [dotProduct_neg] at b
  unfold Wp; linarith

lemma Wp_pos (hC : Priors C) (nt : C.Nontrivial) : ∃ φ, 0 < Wp C φ := by
  obtain ⟨x, hx, y, hy, ne⟩ := nt
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp ne
  refine ⟨Pi.single i 1, ?_⟩
  have a := le_supp hC.cpt hx (Pi.single i 1)
  have b := le_supp hC.cpt hy (Pi.single i 1)
  have c := le_supp hC.cpt hx (-Pi.single i 1)
  have d := le_supp hC.cpt hy (-Pi.single i 1)
  rw [dotProduct_single, mul_one] at a b
  rw [dotProduct_neg, dotProduct_single, mul_one] at c d
  unfold Wp
  rcases lt_or_gt_of_ne hi with h | h <;> linarith

/-- **(1)** -/
theorem equiv_iff (hC : Priors C) (nt : C.Nontrivial) (hE : Priors E) (a b : ℝ) (ha : a ≠ 1/2) :
    Imm a C = Imm b E ↔ b ≠ 1/2 ∧ 0 < (1 - 2 * a) / (1 - 2 * b) ∧
      supp E = hk C ((1 - 2 * a) / (1 - 2 * b)) := by
  have a2 : (1 - 2 * a) ≠ 0 := fun h => ha (by linarith)
  constructor
  · intro h
    have parts : ∀ φ, Op C φ = Op E φ ∧ (1 - 2 * a) * Wp C φ = (1 - 2 * b) * Wp E φ := by
      intro φ
      have h1 := congrFun h φ
      have h2 := congrFun h (-φ)
      rw [Imm_OW, Imm_OW] at h1 h2
      rw [Op_neg, Op_neg, Wp_neg, Wp_neg] at h2
      constructor <;> linarith
    obtain ⟨φ0, h0⟩ := Wp_pos hC nt
    have bne : (1 - 2 * b) ≠ 0 := by
      intro c
      have := (parts φ0).2
      rw [c, zero_mul] at this
      rcases mul_eq_zero.mp this with k | k
      · exact a2 k
      · exact h0.ne' k
    have WE : ∀ φ, Wp E φ = (1 - 2 * a) / (1 - 2 * b) * Wp C φ := by
      intro φ
      rw [div_mul_eq_mul_div, (parts φ).2, mul_div_cancel_left₀ _ bne]
    refine ⟨fun c => bne (by linarith), ?_, funext fun φ => ?_⟩
    · have k0 : (1 - 2 * a) / (1 - 2 * b) ≠ 0 := div_ne_zero a2 bne
      refine lt_of_le_of_ne ?_ k0.symm
      by_contra c
      have := Wp_nonneg hE φ0
      rw [WE] at this
      nlinarith [mul_neg_of_neg_of_pos (not_le.mp c) h0]
    · rw [supp_OW, hk, ← (parts φ).1, WE]
  · rintro ⟨hb, _, h⟩
    have bne : (1 - 2 * b) ≠ 0 := fun c => hb (by linarith)
    funext φ
    rw [Imm_OW]
    unfold Imm
    rw [h]
    unfold hk
    rw [Op_neg, Wp_neg]
    field_simp
    ring

/-! ### sublinear functions are support functions -/

lemma sublinear_support (h : (S → ℝ) → ℝ) (cv : ConvexOn ℝ Set.univ h)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ φ, h (t • φ) = t * h φ) (nz : ∃ φ : S → ℝ, φ ≠ 0) :
    ∃ E : Set (S → ℝ), E = {p | ∀ φ, p ⬝ᵥ φ ≤ h φ} ∧ IsCompact E ∧ Convex ℝ E ∧ E.Nonempty ∧
      supp E = h := by
  set E := {p : S → ℝ | ∀ φ, p ⬝ᵥ φ ≤ h φ} with hE
  have h0 : h 0 = 0 := by simpa using hom 0 le_rfl 0
  have add : ∀ x y, h (x + y) ≤ h x + h y := by
    intro x y
    have := cv.2 (Set.mem_univ x) (Set.mem_univ y) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) + 1/2 = 1 by norm_num)
    have e : x + y = (2:ℝ) • ((1/2:ℝ) • x + (1/2:ℝ) • y) := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    rw [e, hom 2 (by norm_num)]
    simp only [smul_eq_mul] at this
    linarith
  have attain : ∀ φ0 : S → ℝ, φ0 ≠ 0 → ∃ p ∈ E, p ⬝ᵥ φ0 = h φ0 := by
    intro φ0 ne
    set f : (S → ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton φ0 (h φ0) ne with hf
    have le : ∀ x : f.domain, f x ≤ h x := by
      rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have v : f ⟨c • φ0, hx⟩ = c • h φ0 := LinearPMap.mkSpanSingleton'_apply _ _ _ _ _
      rw [v, smul_eq_mul]
      show c * h φ0 ≤ h (c • φ0)
      rcases le_total 0 c with k | k
      · rw [hom c k]
      · have e : c • φ0 = (-c) • (-φ0) := by rw [neg_smul_neg]
        have s := add φ0 (-φ0)
        rw [add_neg_cancel, h0] at s
        rw [e, hom (-c) (by linarith)]
        nlinarith [mul_nonneg (show 0 ≤ -c by linarith) s]
    obtain ⟨g, g1, g2⟩ := exists_extension_of_le_sublinear f h
      (fun c hc x => hom c hc.le x) add le
    set p : S → ℝ := fun i => g (Pi.single i 1) with hp
    have gv : ∀ x, g x = p ⬝ᵥ x := by
      intro x
      rw [dotProduct_comm]
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]
      exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
    refine ⟨p, fun φ => (gv φ) ▸ g2 φ, ?_⟩
    have mem : φ0 ∈ f.domain := Submodule.mem_span_singleton_self φ0
    have := g1 ⟨φ0, mem⟩
    have v : f ⟨φ0, mem⟩ = h φ0 := LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
    rw [v] at this
    rw [← gv]; exact this
  have Ene : E.Nonempty := by
    obtain ⟨φ, hφ⟩ := nz
    obtain ⟨p, hp, _⟩ := attain φ hφ
    exact ⟨p, hp⟩
  have closed : IsClosed E := by
    have : E = ⋂ φ, {p : S → ℝ | p ⬝ᵥ φ ≤ h φ} := by
      ext p; simp [hE]
    rw [this]
    exact isClosed_iInter (fun φ => isClosed_le (cont_dot φ) continuous_const)
  have cpt : IsCompact E := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi (fun i : S =>
      isCompact_Icc (a := -h (-Pi.single i 1)) (b := h (Pi.single i 1)))) closed ?_
    intro p hp i _
    have a := hp (Pi.single i 1)
    have b := hp (-Pi.single i 1)
    rw [dotProduct_single, mul_one] at a
    rw [dotProduct_neg, dotProduct_single, mul_one] at b
    exact ⟨by linarith, a⟩
  have cvx : Convex ℝ E := by
    intro x hx y hy s t hs ht hst φ
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have := add_le_add (mul_le_mul_of_nonneg_left (hx φ) hs) (mul_le_mul_of_nonneg_left (hy φ) ht)
    rwa [← add_mul, hst, one_mul] at this
  refine ⟨E, rfl, cpt, cvx, Ene, funext fun φ => ?_⟩
  refine le_antisymm (supp_le Ene (fun p hp => hp φ)) ?_
  by_cases z : φ = 0
  · obtain ⟨p, hp⟩ := Ene
    have := le_supp cpt hp φ
    rw [z, h0] at *; simpa using this
  · obtain ⟨p, hp, e⟩ := attain φ z
    rw [← e]; exact le_supp cpt hp φ

lemma supp_convexOn (hK : IsCompact E) (ne : E.Nonempty) : ConvexOn ℝ Set.univ (supp E) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => supp_le ne (fun p hp => ?_)⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_supp hK hp x) ha)
    (mul_le_mul_of_nonneg_left (le_supp hK hp y) hb)

lemma self_eq_of_supp (hE : Priors E) : E = {p | ∀ φ, p ⬝ᵥ φ ≤ supp E φ} :=
  Set.Subset.antisymm (fun p hp φ => le_supp hE.cpt hp φ)
    (fun p hp => mem_of_le_supp hE.cvx hE.cpt hE.ne hp)

lemma hk_hom (hC : Priors C) (κ t : ℝ) (ht : 0 ≤ t) (φ : S → ℝ) :
    hk C κ (t • φ) = t * hk C κ φ := by
  have h := supp_IB hC.cpt hC.ne hC.sub
  unfold hk Op Wp
  rw [← smul_neg, h.hom t ht, h.hom t ht]; ring

lemma hk_one (C : Set (S → ℝ)) : hk C 1 = supp C := by
  funext φ; unfold hk; rw [one_mul, ← supp_OW]

/-! ### the threshold of convexity -/

def Kset (C : Set (S → ℝ)) : Set ℝ := {κ | κ ∈ Set.Icc (0:ℝ) 1 ∧ ConvexOn ℝ Set.univ (hk C κ)}
noncomputable def kmin (C : Set (S → ℝ)) : ℝ := sInf (Kset C)

lemma one_mem_K (hC : Priors C) : (1:ℝ) ∈ Kset C :=
  ⟨⟨zero_le_one, le_rfl⟩, by rw [hk_one]; exact supp_convexOn hC.cpt hC.ne⟩

lemma K_closed : IsClosed (Kset C) := by
  have e : Kset C = Set.Icc (0:ℝ) 1 ∩ ⋂ x : S → ℝ, ⋂ y : S → ℝ, ⋂ a : ℝ, ⋂ b : ℝ,
      ⋂ _ : 0 ≤ a, ⋂ _ : 0 ≤ b, ⋂ _ : a + b = 1,
      {κ | hk C κ (a • x + b • y) ≤ a * hk C κ x + b * hk C κ y} := by
    ext κ
    simp only [Kset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun x y a b ha hb hab => h2.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, convex_univ, fun x _ y _ a b ha hb hab => h2 x y a b ha hb hab⟩
  rw [e]
  refine isClosed_Icc.inter ?_
  refine isClosed_iInter (fun x => isClosed_iInter (fun y => isClosed_iInter (fun a =>
    isClosed_iInter (fun b => isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
    isClosed_iInter (fun _ => ?_)))))))
  have c : ∀ z : S → ℝ, Continuous (fun κ => hk C κ z) := fun z =>
    continuous_const.add (continuous_id.mul continuous_const)
  exact isClosed_le (c _) ((continuous_const.mul (c x)).add (continuous_const.mul (c y)))

lemma kmin_mem (hC : Priors C) : kmin C ∈ Kset C :=
  K_closed.csInf_mem ⟨1, one_mem_K hC⟩ ⟨0, fun _ h => h.1.1⟩

lemma hk_convex_ge_one (hC : Priors C) (κ : ℝ) (hκ : 1 ≤ κ) :
    ConvexOn ℝ Set.univ (hk C κ) := by
  have c1 := supp_convexOn hC.cpt hC.ne
  have c2 : ConvexOn ℝ Set.univ (fun φ => supp C (-φ)) :=
    c1.comp_linearMap (-LinearMap.id : (S → ℝ) →ₗ[ℝ] (S → ℝ))
  have e : hk C κ = ((1 + κ) / 2) • supp C + ((κ - 1) / 2) • (fun φ => supp C (-φ)) := by
    funext φ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk, Op, Wp]; ring
  rw [e]
  exact (c1.smul (by linarith)).add (c2.smul (by linarith))

lemma hk_convex_iff (hC : Priors C) (κ : ℝ) (hκ : 0 ≤ κ) :
    ConvexOn ℝ Set.univ (hk C κ) ↔ kmin C ≤ κ := by
  have bdd : BddBelow (Kset C) := ⟨0, fun _ h => h.1.1⟩
  have m := kmin_mem hC
  rcases le_or_gt 1 κ with k | k
  · exact ⟨fun _ => m.1.2.trans k, fun _ => hk_convex_ge_one hC κ k⟩
  constructor
  · intro h; exact csInf_le bdd ⟨⟨hκ, k.le⟩, h⟩
  · intro h
    rcases h.eq_or_lt with e | lt
    · rw [← e]; exact m.2
    have m1 : kmin C < 1 := lt.trans k
    set t := (1 - κ) / (1 - kmin C) with ht
    have t0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have t1 : 0 ≤ 1 - t := by
      rw [sub_nonneg, ht, div_le_one (by linarith)]; linarith
    have e : hk C κ = t • hk C (kmin C) + (1 - t) • hk C 1 := by
      funext φ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk]
      have : t * (1 - kmin C) = 1 - κ := by
        rw [ht]; exact div_mul_cancel₀ _ (by linarith)
      linear_combination (Wp C φ) * this
    rw [e]
    exact (m.2.smul t0).add ((one_mem_K hC).2.smul t1)

/-! ### the upper threshold -/

noncomputable def plo (C : Set (S → ℝ)) (s : S) : ℝ := -supp C (-Pi.single s 1)
noncomputable def phi (C : Set (S → ℝ)) (s : S) : ℝ := supp C (Pi.single s 1)

lemma plo_nonneg (hC : Priors C) (s : S) : 0 ≤ plo C s := by
  unfold plo
  have : supp C (-Pi.single s 1) ≤ 0 := supp_le hC.ne (fun p hp => by
    rw [dotProduct_neg, dotProduct_single, mul_one]
    linarith [(hC.sub hp).1 s])
  linarith

lemma plo_le_phi (hC : Priors C) (s : S) : plo C s ≤ phi C s := by
  obtain ⟨p, hp⟩ := hC.ne
  have a := le_supp hC.cpt hp (Pi.single s 1)
  have b := le_supp hC.cpt hp (-Pi.single s 1)
  rw [dotProduct_single, mul_one] at a
  rw [dotProduct_neg, dotProduct_single, mul_one] at b
  unfold plo phi; linarith

lemma spread_ne (hC : Priors C) (nt : C.Nontrivial) :
    (univ.filter (fun s => plo C s < phi C s)).Nonempty := by
  obtain ⟨x, hx, y, hy, ne⟩ := nt
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp ne
  refine ⟨i, mem_filter.mpr ⟨mem_univ i, ?_⟩⟩
  have a := le_supp hC.cpt hx (Pi.single i 1)
  have b := le_supp hC.cpt hy (Pi.single i 1)
  have c := le_supp hC.cpt hx (-Pi.single i 1)
  have d := le_supp hC.cpt hy (-Pi.single i 1)
  rw [dotProduct_single, mul_one] at a b
  rw [dotProduct_neg, dotProduct_single, mul_one] at c d
  unfold plo phi
  rcases lt_or_gt_of_ne hi with h | h <;> linarith

noncomputable def kplus (C : Set (S → ℝ))
    (h : (univ.filter (fun s => plo C s < phi C s)).Nonempty) : ℝ :=
  (univ.filter (fun s => plo C s < phi C s)).inf' h
    (fun s => (plo C s + phi C s) / (phi C s - plo C s))

lemma le_kplus_iff (hC : Priors C) (h : (univ.filter (fun s => plo C s < phi C s)).Nonempty)
    (κ : ℝ) : κ ≤ kplus C h ↔ ∀ s, κ * (phi C s - plo C s) ≤ plo C s + phi C s := by
  unfold kplus
  rw [le_inf'_iff]
  constructor
  · intro k s
    rcases (plo_le_phi hC s).lt_or_eq with lt | e
    · have := k s (mem_filter.mpr ⟨mem_univ s, lt⟩)
      rwa [le_div_iff₀ (by linarith)] at this
    · rw [e, sub_self, mul_zero]
      have := plo_nonneg hC s
      linarith
  · intro k s hs
    have lt := (mem_filter.mp hs).2
    rw [le_div_iff₀ (by linarith)]
    exact k s

lemma one_le_kplus (hC : Priors C) (h : (univ.filter (fun s => plo C s < phi C s)).Nonempty) :
    1 ≤ kplus C h := by
  rw [le_kplus_iff hC]
  intro s
  have := plo_nonneg hC s
  linarith

/-- when `hk κ` is convex, `E_κ ⊆ Δ` iff the single-state inequalities hold -/
lemma Ek_priors (hC : Priors C) (nt : C.Nontrivial) (κ : ℝ) (cv : ConvexOn ℝ Set.univ (hk C κ)) :
    IsCompact (Ek C κ) ∧ Convex ℝ (Ek C κ) ∧ (Ek C κ).Nonempty ∧ supp (Ek C κ) = hk C κ ∧
    (Ek C κ ⊆ stdSimplex ℝ S ↔ ∀ s, κ * (phi C s - plo C s) ≤ plo C s + phi C s) := by
  have nz : ∃ φ : S → ℝ, φ ≠ 0 := by
    obtain ⟨φ, h⟩ := Wp_pos hC nt
    refine ⟨φ, fun e => ?_⟩
    have s0 : supp C (0 : S → ℝ) = 0 := (supp_IB hC.cpt hC.ne hC.sub).zero
    rw [e, Wp, neg_zero, s0] at h; simp at h
  obtain ⟨E, e, cpt, cvx, ne, se⟩ := sublinear_support (hk C κ) cv (hk_hom hC κ) nz
  have e' : E = Ek C κ := e
  rw [e'] at cpt cvx ne se
  refine ⟨cpt, cvx, ne, se, ?_⟩
  have v : ∀ s, hk C κ (-Pi.single s 1) = (κ * (phi C s - plo C s) - (plo C s + phi C s)) / 2 := by
    intro s
    unfold hk Op Wp plo phi
    rw [neg_neg]; ring
  have one1 : supp C (fun _ => (1:ℝ)) = 1 := (supp_IB hC.cpt hC.ne hC.sub).const 1
  have onem : supp C (-fun _ : S => (1:ℝ)) = -1 := (supp_IB hC.cpt hC.ne hC.sub).const (-1)
  have tot : ∀ p ∈ Ek C κ, ∑ i, p i = 1 := by
    intro p hp
    have a := hp (fun _ => 1)
    have b := hp (-fun _ => 1)
    have d : p ⬝ᵥ (fun _ => (1:ℝ)) = ∑ i, p i := by simp [dotProduct]
    rw [dotProduct_neg, d] at b
    rw [d] at a
    unfold hk Op Wp at a b
    rw [neg_neg, one1, onem] at b
    rw [one1, onem] at a
    linarith
  constructor
  · intro sub s
    have : supp (Ek C κ) (-Pi.single s 1) ≤ 0 := supp_le ne (fun p hp => by
      rw [dotProduct_neg, dotProduct_single, mul_one]
      linarith [(sub hp).1 s])
    rw [se, v] at this; linarith
  · intro h p hp
    refine ⟨fun s => ?_, tot p hp⟩
    have a := hp (-Pi.single s 1)
    rw [dotProduct_neg, dotProduct_single, mul_one, v] at a
    linarith [h s]

/-- `κ > 0` is admissible: some `(b, E)` represents the same functional -/
def Adm (a : ℝ) (C : Set (S → ℝ)) (κ b : ℝ) (E : Set (S → ℝ)) : Prop :=
  b ∈ Set.Icc (0:ℝ) 1 ∧ Priors E ∧ b ≠ 1/2 ∧ κ = (1 - 2 * a) / (1 - 2 * b) ∧ Imm a C = Imm b E

/-- **(2), uniqueness**: for admissible `κ` the pair is `b = 1/2 - (1-2a)/(2κ)`, `E = E_κ` -/
theorem adm_unique (hC : Priors C) (nt : C.Nontrivial) (a : ℝ) (ha : a ≠ 1/2) (κ b : ℝ)
    (h : Adm a C κ b E) : b = 1/2 - (1 - 2 * a) / (2 * κ) ∧ E = Ek C κ := by
  obtain ⟨_, hE, bne, ke, eq⟩ := h
  have a2 : (1 - 2 * a) ≠ 0 := fun k => ha (by linarith)
  have b2 : (1 - 2 * b) ≠ 0 := fun k => bne (by linarith)
  obtain ⟨_, _, se⟩ := (equiv_iff hC nt hE a b ha).mp eq
  rw [← ke] at se
  constructor
  · rw [ke]; field_simp; ring
  · rw [self_eq_of_supp hE, se]; rfl

/-- **(2), the interval** -/
theorem admissible_interval (hC : Priors C) (nt : C.Nontrivial) (a : ℝ)
    (a01 : a ∈ Set.Icc (0:ℝ) 1) (ha : a ≠ 1/2) :
    {κ : ℝ | 0 < κ ∧ ∃ b E, Adm a C κ b E}
      = Set.Icc (max |1 - 2 * a| (kmin C)) (kplus C (spread_ne hC nt)) := by
  have a2 : (1 - 2 * a) ≠ 0 := fun k => ha (by linarith)
  have ap : 0 < |1 - 2 * a| := abs_pos.mpr a2
  ext κ
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff]
  constructor
  · rintro ⟨k0, b, E, h⟩
    obtain ⟨bu, Eu⟩ := adm_unique hC nt a ha κ b h
    obtain ⟨b01, hE, bne, ke, eq⟩ := h
    obtain ⟨_, _, se⟩ := (equiv_iff hC nt hE a b ha).mp eq
    rw [← ke] at se
    have cv : ConvexOn ℝ Set.univ (hk C κ) := se ▸ supp_convexOn hE.cpt hE.ne
    refine ⟨⟨?_, (hk_convex_iff hC κ k0.le).mp cv⟩, ?_⟩
    · have : 1 - 2 * a = κ * (1 - 2 * b) := by
        rw [ke]; exact (div_mul_cancel₀ _ (fun k => bne (by linarith))).symm
      rw [this, abs_mul, abs_of_pos k0]
      have : |1 - 2 * b| ≤ 1 := abs_le.mpr ⟨by linarith [b01.2], by linarith [b01.1]⟩
      nlinarith
    · rw [le_kplus_iff hC]
      exact (Ek_priors hC nt κ cv).2.2.2.2.mp (Eu ▸ hE.sub)
  · rintro ⟨⟨k1, k2⟩, k3⟩
    have k0 : 0 < κ := lt_of_lt_of_le ap k1
    have cv := (hk_convex_iff hC κ k0.le).mpr k2
    obtain ⟨cpt, cvx, ne, se, sub⟩ := Ek_priors hC nt κ cv
    have hE : Priors (Ek C κ) := ⟨cpt, cvx, ne, sub.mpr ((le_kplus_iff hC _ κ).mp k3)⟩
    set b := 1/2 - (1 - 2 * a) / (2 * κ) with hb
    have b2 : 1 - 2 * b = (1 - 2 * a) / κ := by rw [hb]; field_simp; ring
    have bne : b ≠ 1/2 := by
      intro k
      rw [k] at b2
      have : (1 - 2 * a) / κ = 0 := by rw [← b2]; norm_num
      exact div_ne_zero a2 k0.ne' this
    have ke : κ = (1 - 2 * a) / (1 - 2 * b) := by
      rw [b2]; field_simp
    have q : |(1 - 2 * a) / κ| ≤ 1 := by
      rw [abs_div, abs_of_pos k0, div_le_one k0]; exact k1
    have b01 : b ∈ Set.Icc (0:ℝ) 1 := by
      obtain ⟨q1, q2⟩ := abs_le.mp q
      constructor <;> linarith
    refine ⟨k0, b, Ek C κ, b01, hE, bne, ke, ?_⟩
    refine (equiv_iff hC nt hE a b ha).mpr ⟨bne, ?_, ?_⟩
    · rw [← ke]; exact k0
    · rw [← ke]; exact se

theorem bounds (hC : Priors C) (nt : C.Nontrivial) (a : ℝ) (a01 : a ∈ Set.Icc (0:ℝ) 1) :
    max |1 - 2 * a| (kmin C) ≤ 1 ∧ 1 ≤ kplus C (spread_ne hC nt) :=
  ⟨max_le (abs_le.mpr ⟨by linarith [a01.2], by linarith [a01.1]⟩) (kmin_mem hC).1.2,
    one_le_kplus hC _⟩

/-! ### (3) and (4) -/

lemma Ek_mono (hC : Priors C) {κ κ' : ℝ} (h : κ ≤ κ') : Ek C κ ⊆ Ek C κ' :=
  fun p hp φ => (hp φ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (Wp_nonneg hC φ)))

lemma Ek_sub_C (hC : Priors C) {κ : ℝ} (h : κ ≤ 1) : Ek C κ ⊆ C := by
  intro p hp
  have := Ek_mono hC h hp
  refine mem_of_le_supp hC.cvx hC.cpt hC.ne (fun φ => ?_)
  rw [← hk_one C]; exact this φ

lemma supp_add (A B : Set (S → ℝ)) (hA : IsCompact A) (hB : IsCompact B) (nA : A.Nonempty)
    (nB : B.Nonempty) (φ : S → ℝ) : supp (A + B) φ = supp A φ + supp B φ := by
  refine le_antisymm (supp_le (nA.add nB) ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [add_dotProduct]
    exact add_le_add (le_supp hA hx φ) (le_supp hB hy φ)
  · obtain ⟨x, hx, ex⟩ := exists_max hA nA φ
    obtain ⟨y, hy, ey⟩ := exists_max hB nB φ
    rw [← ex, ← ey, ← add_dotProduct]
    exact le_supp (hA.add hB) (Set.add_mem_add hx hy) φ

lemma supp_neg (A : Set (S → ℝ)) (φ : S → ℝ) : supp (-A) φ = supp A (-φ) := by
  unfold supp
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, hx, by simp [neg_dotProduct, dotProduct_neg]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, Set.neg_mem_neg.mpr hx, by simp [neg_dotProduct, dotProduct_neg]⟩

lemma supp_smul_set (A : Set (S → ℝ)) (hA : IsCompact A) (nA : A.Nonempty) (t : ℝ) (ht : 0 ≤ t)
    (φ : S → ℝ) : supp (t • A) φ = t * supp A φ := by
  refine le_antisymm (supp_le (nA.smul_set) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_supp hA hx φ) ht
  · obtain ⟨x, hx, ex⟩ := exists_max hA nA φ
    rw [← ex, ← smul_eq_mul, ← smul_dotProduct]
    exact le_supp (hA.smul t) (Set.smul_mem_smul_set hx) φ

/-- **(3)**: for `κ ≥ 1`, `E_κ = C + ((κ-1)/2)(C - C)` -/
theorem Ek_eq (hC : Priors C) (nt : C.Nontrivial) (κ : ℝ) (hκ : 1 ≤ κ) :
    Ek C κ = C + ((κ - 1) / 2) • (C - C) := by
  obtain ⟨cpt, cvx, ne, se, _⟩ := Ek_priors hC nt κ (hk_convex_ge_one hC κ hκ)
  have t0 : 0 ≤ (κ - 1) / 2 := by linarith
  have Dc : IsCompact (C - C) := by rw [sub_eq_add_neg]; exact hC.cpt.add hC.cpt.neg
  have Dne : (C - C).Nonempty := hC.ne.sub hC.ne
  have Dcv : Convex ℝ (C - C) := hC.cvx.sub hC.cvx
  have Rc : IsCompact (C + ((κ - 1) / 2) • (C - C)) := hC.cpt.add (Dc.smul _)
  refine eq_of_supp_eq cvx cpt ne (hC.cvx.add (Dcv.smul _)) Rc (hC.ne.add Dne.smul_set)
    (fun φ => ?_)
  have d : supp (C - C) φ = supp C φ + supp C (-φ) := by
    rw [sub_eq_add_neg, supp_add C (-C) hC.cpt hC.cpt.neg hC.ne hC.ne.neg, supp_neg]
  rw [se, supp_add C _ hC.cpt (Dc.smul _) hC.ne Dne.smul_set, supp_smul_set _ Dc Dne _ t0, d]
  unfold hk Op Wp; ring

/-- **(4)** -/
theorem kplus_gt_one_iff (hC : Priors C) (nt : C.Nontrivial) :
    1 < kplus C (spread_ne hC nt) ↔ ∀ s, 0 < plo C s ∨ phi C s = plo C s := by
  unfold kplus
  rw [lt_inf'_iff]
  constructor
  · intro h s
    rcases (plo_le_phi hC s).lt_or_eq with lt | e
    · have := h s (mem_filter.mpr ⟨mem_univ s, lt⟩)
      rw [lt_div_iff₀ (by linarith)] at this
      exact Or.inl (by linarith)
    · exact Or.inr e.symm
  · intro h s hs
    have lt := (mem_filter.mp hs).2
    rw [lt_div_iff₀ (by linarith)]
    rcases h s with k | k
    · linarith
    · linarith

end Amb


namespace Amb
open LPF

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

noncomputable def mx (φ : S → ℝ) : ℝ := univ.sup' univ_nonempty φ
noncomputable def mn (φ : S → ℝ) : ℝ := univ.inf' univ_nonempty φ

/-- neo-additive capacity: `(1-d) P(A) + d η` on interior events -/
noncomputable def neo (P : S → ℝ) (d η : ℝ) (A : Finset S) : ℝ :=
  if A = ∅ then 0 else if A = univ then 1 else (1 - d) * ∑ s ∈ A, P s + d * η

noncomputable def Jn (η : ℝ) (φ : S → ℝ) : ℝ := η * mx φ + (1 - η) * mn φ

lemma neo_split (P : S → ℝ) (hP : P ∈ stdSimplex ℝ S) (d η : ℝ) (A : Finset S) :
    neo P d η A = (1 - d) * ∑ s ∈ A, P s + d * η * (if A.Nonempty then 1 else 0)
      + d * (1 - η) * (if A = univ then 1 else 0) := by
  unfold neo
  by_cases h0 : A = ∅
  · subst h0
    have : (∅ : Finset S) ≠ univ := univ_nonempty.ne_empty.symm
    simp [this]
  · have ne : A.Nonempty := nonempty_iff_ne_empty.mpr h0
    rw [if_neg h0, if_pos ne]
    by_cases hu : A = univ
    · rw [if_pos hu, if_pos hu, hu, hP.2]; ring
    · rw [if_neg hu, if_neg hu]; ring

lemma upper_ne (φ : S → ℝ) (t : ℝ) : (LPF.upper φ t).Nonempty ↔ t < mx φ := by
  unfold mx LPF.upper
  rw [Finset.lt_sup'_iff]
  exact ⟨fun ⟨s, h⟩ => ⟨s, mem_univ s, (mem_filter.mp h).2⟩,
    fun ⟨s, _, h⟩ => ⟨s, mem_filter.mpr ⟨mem_univ s, h⟩⟩⟩

lemma upper_univ (φ : S → ℝ) (t : ℝ) : LPF.upper φ t = univ ↔ t < mn φ := by
  unfold mn LPF.upper
  rw [Finset.lt_inf'_iff, filter_eq_self]

/-- **formula for the Choquet integral** of a neo-additive capacity -/
theorem neo_formula (P : S → ℝ) (hP : P ∈ stdSimplex ℝ S) (d η : ℝ) (φ : S → ℝ) :
    choquet (neo P d η) φ = (1 - d) * (P ⬝ᵥ φ) + d * Jn η φ := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  set a := mn φ - 1 with ha
  set b := mx φ with hb
  have lo : ∀ s, a < φ s := fun s => by
    have : mn φ ≤ φ s := inf'_le _ (mem_univ s)
    rw [ha]; linarith
  have hi : ∀ s, φ s ≤ b := fun s => le_sup' φ (mem_univ s)
  have mnb : mn φ ≤ b := (inf'_le _ (mem_univ s0)).trans (hi s0)
  have W0 : neo P d η ∅ = 0 := if_pos rfl
  have Wu : neo P d η univ = 1 := by
    unfold neo; rw [if_neg univ_nonempty.ne_empty, if_pos rfl]
  rw [choquet_eq_interval _ W0 φ a b lo hi, Wu]
  have e : (fun t => neo P d η (LPF.upper φ t)) = fun t =>
      (1 - d) * (∑ s, (if t < φ s then P s else 0))
      + d * η * (if t < mx φ then 1 else 0) + d * (1 - η) * (if t < mn φ then 1 else 0) := by
    funext t
    rw [neo_split P hP]
    simp only [upper_ne, upper_univ]
    rw [show ∑ s ∈ LPF.upper φ t, P s = ∑ s, (if t < φ s then P s else 0) from sum_filter _ _]
  have i1 : IntervalIntegrable (fun t => ∑ s, (if t < φ s then P s else 0)) volume a b := by
    have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (univ : Finset S)
      (f := fun s t => if t < φ s then P s else 0) (fun s _ => ii_Iio _ _ _ _)
    convert this using 1; funext t; simp [Finset.sum_apply]
  rw [e, intervalIntegral.integral_add ((i1.const_mul _).add ((ii_Iio _ _ _ _).const_mul _))
      ((ii_Iio _ _ _ _).const_mul _),
    intervalIntegral.integral_add (i1.const_mul _) ((ii_Iio _ _ _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun s _ => ii_Iio _ _ _ _),
    int_Iio _ _ _ _ (by rw [ha]; linarith : a ≤ mx φ) (le_of_eq hb.symm),
    int_Iio _ _ _ _ (by rw [ha]; linarith : a ≤ mn φ) mnb]
  rw [sum_congr rfl (g := fun s => (φ s - a) * P s)
    (fun s _ => int_Iio _ _ _ _ (lo s).le (hi s))]
  have s1 : ∑ s, (φ s - a) * P s = P ⬝ᵥ φ - a := by
    unfold dotProduct
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hP.2, mul_one]
    congr 1; exact sum_congr rfl (fun s _ => mul_comm _ _)
  rw [s1]; unfold Jn; rw [← hb]; ring

/-- generators of `D_η` -/
def gen (η : ℝ) : Set (S → ℝ) :=
  (fun xy : S × S => η • (Pi.single xy.1 1 : S → ℝ) + (1 - η) • Pi.single xy.2 1) ''
    {xy : S × S | xy.1 ≠ xy.2}

def Dset (η : ℝ) : Set (S → ℝ) := convexHull ℝ (gen η)

lemma gen_dot (η : ℝ) (x y : S) (φ : S → ℝ) :
    (η • (Pi.single x 1 : S → ℝ) + (1 - η) • Pi.single y 1) ⬝ᵥ φ = η * φ x + (1 - η) * φ y := by
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
    one_mul, one_mul, smul_eq_mul, smul_eq_mul]

lemma gen_finite (η : ℝ) : (gen η : Set (S → ℝ)).Finite := (Set.toFinite _).image _

variable (P : S → ℝ) (d η : ℝ)

lemma mx_mono : Monotone (mx : (S → ℝ) → ℝ) := fun φ ψ h =>
  sup'_le _ _ (fun s _ => (h s).trans (le_sup' ψ (mem_univ s)))
lemma mn_mono : Monotone (mn : (S → ℝ) → ℝ) := fun φ ψ h =>
  le_inf' _ _ (fun s _ => (inf'_le φ (mem_univ s)).trans (h s))

lemma neo_IB (hP : P ∈ stdSimplex ℝ S) (d0 : 0 ≤ d) (d1 : d ≤ 1) (e0 : 0 ≤ η) (e1 : η ≤ 1) :
    IB (choquet (neo P d η)) := by
  have f : choquet (neo P d η) = fun φ => (1 - d) * (P ⬝ᵥ φ) + d * Jn η φ :=
    funext (neo_formula P hP d η)
  rw [f]
  have mxa : ∀ (φ : S → ℝ) t, mx (φ + fun _ => t) = mx φ + t := by
    intro φ t
    obtain ⟨s, _, hs⟩ := exists_mem_eq_sup' univ_nonempty φ
    apply le_antisymm
    · exact sup'_le _ _ (fun x _ => add_le_add (le_sup' φ (mem_univ x)) le_rfl)
    · unfold mx; rw [hs]; exact le_sup' (φ + fun _ => t) (mem_univ s)
  have mna : ∀ (φ : S → ℝ) t, mn (φ + fun _ => t) = mn φ + t := by
    intro φ t
    obtain ⟨s, _, hs⟩ := exists_mem_eq_inf' univ_nonempty φ
    apply le_antisymm
    · unfold mn; rw [hs]; exact inf'_le (φ + fun _ => t) (mem_univ s)
    · exact le_inf' _ _ (fun x _ => add_le_add (inf'_le φ (mem_univ x)) le_rfl)
  have mxh : ∀ t : ℝ, 0 ≤ t → ∀ φ : S → ℝ, mx (t • φ) = t * mx φ := by
    intro t ht φ
    obtain ⟨s, _, hs⟩ := exists_mem_eq_sup' univ_nonempty φ
    apply le_antisymm
    · exact sup'_le _ _ (fun x _ => mul_le_mul_of_nonneg_left (le_sup' φ (mem_univ x)) ht)
    · unfold mx; rw [hs]; exact le_sup' (t • φ) (mem_univ s)
  have mnh : ∀ t : ℝ, 0 ≤ t → ∀ φ : S → ℝ, mn (t • φ) = t * mn φ := by
    intro t ht φ
    obtain ⟨s, _, hs⟩ := exists_mem_eq_inf' univ_nonempty φ
    apply le_antisymm
    · unfold mn; rw [hs]; exact inf'_le (t • φ) (mem_univ s)
    · exact le_inf' _ _ (fun x _ => mul_le_mul_of_nonneg_left (inf'_le φ (mem_univ x)) ht)
  refine ⟨fun φ ψ h => ?_, fun φ t => ?_, fun t ht φ => ?_⟩
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hP.1 i))) (by linarith))
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (mx_mono h) e0)
        (mul_le_mul_of_nonneg_left (mn_mono h) (by linarith))) d0)
  · simp only [Jn, mxa, mna, dotProduct_add, dot_const P hP]; ring
  · simp only [Jn, mxh t ht, mnh t ht, dotProduct_smul, smul_eq_mul]; ring

/-- **the revealed set** `C = (1-d) P + d D_η` -/
theorem neo_C (hP : P ∈ stdSimplex ℝ S) (d0 : 0 ≤ d) (d1 : d ≤ 1) (e0 : 0 ≤ η) (e1 : η ≤ 1)
    (n2 : 2 ≤ Fintype.card S) :
    Cset (choquet (neo P d η)) = {(1 - d) • P} + d • Dset η := by
  have h := neo_IB P d η hP d0 d1 e0 e1
  set A : Set (S → ℝ) := {(1 - d) • P} + d • gen η with hA
  have memA : ∀ x y : S, x ≠ y →
      (1 - d) • P + d • (η • (Pi.single x 1 : S → ℝ) + (1 - η) • Pi.single y 1) ∈ A :=
    fun x y hxy => Set.add_mem_add rfl (Set.smul_mem_smul_set ⟨(x, y), hxy, rfl⟩)
  have loc : ∀ (ψ : S → ℝ) (x y : S), (∀ z, z ≠ x → ψ z < ψ x) → (∀ z, z ≠ y → ψ y < ψ z) →
      DifferentiableAt ℝ (choquet (neo P d η)) ψ ∧ grad (choquet (neo P d η)) ψ
        = (1 - d) • P + d • (η • (Pi.single x 1 : S → ℝ) + (1 - η) • Pi.single y 1) := by
    intro ψ x y hx hy
    refine grad_of_eventually_dot _ ψ 0 ?_
    have ox : ∀ᶠ χ in 𝓝 ψ, ∀ z, z ≠ x → χ z < χ x := by
      refine eventually_all.mpr (fun z => ?_)
      by_cases hz : z = x
      · exact Eventually.of_forall (fun _ k => absurd hz k)
      · filter_upwards [(isOpen_lt (f := fun χ : S → ℝ => χ z) (g := fun χ : S → ℝ => χ x)
          (continuous_apply z) (continuous_apply x)).mem_nhds (hx z hz)]
          with χ hχ _ using hχ
    have oy : ∀ᶠ χ in 𝓝 ψ, ∀ z, z ≠ y → χ y < χ z := by
      refine eventually_all.mpr (fun z => ?_)
      by_cases hz : z = y
      · exact Eventually.of_forall (fun _ k => absurd hz k)
      · filter_upwards [(isOpen_lt (f := fun χ : S → ℝ => χ y) (g := fun χ : S → ℝ => χ z)
          (continuous_apply y) (continuous_apply z)).mem_nhds (hy z hz)]
          with χ hχ _ using hχ
    filter_upwards [ox, oy] with χ cx cy
    have M : mx χ = χ x := le_antisymm (sup'_le _ _ (fun z _ => by
      by_cases hz : z = x
      · rw [hz]
      · exact (cx z hz).le)) (le_sup' χ (mem_univ x))
    have m : mn χ = χ y := le_antisymm (inf'_le χ (mem_univ y)) (le_inf' _ _ (fun z _ => by
      by_cases hz : z = y
      · rw [hz]
      · exact (cy z hz).le))
    rw [neo_formula P hP, add_zero, add_dotProduct, smul_dotProduct, smul_dotProduct, gen_dot]
    simp only [Jn, M, m, smul_eq_mul]
  have AG : A ⊆ Gset (choquet (neo P d η)) := by
    rintro _ ⟨u, hu, w, ⟨g, ⟨⟨x, y⟩, hxy, rfl⟩, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    have hxy' : x ≠ y := hxy
    set ψ : S → ℝ := Pi.single x 1 - Pi.single y 1 with hψ
    have vx : ψ x = 1 := by simp [hψ, hxy']
    have vy : ψ y = -1 := by simp [hψ, hxy'.symm]
    have vz : ∀ z, z ≠ x → z ≠ y → ψ z = 0 := by
      intro z h1 h2; simp [hψ, h1, h2]
    have L := loc ψ x y (fun z hz => by
      rw [vx]
      by_cases k : z = y
      · rw [k, vy]; norm_num
      · rw [vz z hz k]; norm_num) (fun z hz => by
      rw [vy]
      by_cases k : z = x
      · rw [k, vx]; norm_num
      · rw [vz z k hz]; norm_num)
    exact ⟨ψ, L.1, L.2.symm⟩
  have Ane : A.Nonempty := by
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card S by omega)
    exact ⟨_, memA x y hxy⟩
  have ae : ∀ᵐ ψ : S → ℝ, DifferentiableAt ℝ (choquet (neo P d η)) ψ →
      grad (choquet (neo P d η)) ψ ∈ A := by
    filter_upwards [ae_injective (S := S)] with ψ inj _
    obtain ⟨x, _, hx⟩ := exists_mem_eq_sup' univ_nonempty ψ
    obtain ⟨y, _, hy⟩ := exists_mem_eq_inf' univ_nonempty ψ
    have bx : ∀ z, z ≠ x → ψ z < ψ x := fun z hz =>
      lt_of_le_of_ne (hx ▸ le_sup' ψ (mem_univ z)) (fun k => hz (inj k))
    have by' : ∀ z, z ≠ y → ψ y < ψ z := fun z hz =>
      lt_of_le_of_ne (hy ▸ inf'_le ψ (mem_univ z)) (fun k => hz (inj k).symm)
    have xy : x ≠ y := by
      intro k
      obtain ⟨z, w, hzw⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card S by omega)
      obtain ⟨u, hu⟩ : ∃ u, u ≠ x := by
        by_cases c : z = x
        · exact ⟨w, fun e => hzw (c.trans e.symm)⟩
        · exact ⟨z, c⟩
      have a := bx u hu
      have b := by' u (k ▸ hu)
      rw [← k] at b
      exact lt_irrefl _ (a.trans b)
    rw [(loc ψ x y bx by').2]
    exact memA x y xy
  rw [C_eq_of_ae h AG Ane ae, hA, convexHull_add, convexHull_smul, convexHull_singleton]
  refine IsClosed.closure_eq ?_
  refine (IsCompact.add isCompact_singleton (IsCompact.smul d ?_)).isClosed
  exact (gen_finite η).isCompact_convexHull ℝ

/-- the attitude index of `I` with respect to `C` -/
noncomputable def att (C : Set (S → ℝ)) (I : (S → ℝ) → ℝ) (φ : S → ℝ) : ℝ :=
  (supp C φ - I φ) / (supp C φ + supp C (-φ))

lemma Dset_cpt (n2 : 2 ≤ Fintype.card S) :
    IsCompact (Dset η : Set (S → ℝ)) ∧ (Dset η : Set (S → ℝ)).Nonempty := by
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card S by omega)
  exact ⟨(gen_finite η).isCompact_convexHull ℝ, _, subset_convexHull ℝ _ ⟨(x, y), hxy, rfl⟩⟩

/-- **the attitude depends neither on `P` nor on `d`** -/
theorem neo_att (hP : P ∈ stdSimplex ℝ S) (d0 : 0 < d) (d1 : d ≤ 1) (e0 : 0 ≤ η) (e1 : η ≤ 1)
    (n2 : 2 ≤ Fintype.card S) (φ : S → ℝ) :
    att (Cset (choquet (neo P d η))) (choquet (neo P d η)) φ
      = (supp (Dset η) φ - Jn η φ) / (supp (Dset η) φ + supp (Dset η) (-φ)) := by
  obtain ⟨cpt, ne⟩ := Dset_cpt (S := S) η n2
  have sC : ∀ ψ : S → ℝ, supp (Cset (choquet (neo P d η))) ψ
      = (1 - d) * (P ⬝ᵥ ψ) + d * supp (Dset η) ψ := by
    intro ψ
    rw [neo_C P d η hP d0.le d1 e0 e1 n2, supp_add _ _ isCompact_singleton (cpt.smul d)
      (Set.singleton_nonempty _) ne.smul_set, supp_smul_set _ cpt ne d d0.le]
    congr 1
    unfold supp
    rw [Set.image_singleton, csSup_singleton, smul_dotProduct, smul_eq_mul]
  unfold att
  rw [sC, sC, neo_formula P hP, dotProduct_neg]
  rw [show (1 - d) * (P ⬝ᵥ φ) + d * supp (Dset η) φ - ((1 - d) * (P ⬝ᵥ φ) + d * Jn η φ)
      = d * (supp (Dset η) φ - Jn η φ) by ring,
    show (1 - d) * (P ⬝ᵥ φ) + d * supp (Dset η) φ + ((1 - d) * -(P ⬝ᵥ φ) + d * supp (Dset η) (-φ))
      = d * (supp (Dset η) φ + supp (Dset η) (-φ)) by ring]
  exact mul_div_mul_left _ _ d0.ne'

/-- the denominator is positive for non-constant acts (`n ≥ 3`) -/
theorem neo_den (n3 : 3 ≤ Fintype.card S) (φ : S → ℝ) (nc : ∃ x y, φ x ≠ φ y) :
    0 < supp (Dset η) φ + supp (Dset η) (-φ) := by
  obtain ⟨x, y, hv⟩ := nc
  have xy : x ≠ y := fun k => hv (k ▸ rfl)
  obtain ⟨cpt, ne⟩ := Dset_cpt (S := S) η (by omega)
  obtain ⟨z, zx, zy⟩ : ∃ z, z ≠ x ∧ z ≠ y := by
    have : ({x, y} : Finset S).card < (univ : Finset S).card := by
      rw [card_univ, card_pair xy]; omega
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card this
    rw [mem_insert, mem_singleton, not_or] at hz
    exact ⟨z, hz⟩
  have two : ∀ g ∈ gen (S := S) η, ∀ g' ∈ gen (S := S) η, g ⬝ᵥ φ ≠ g' ⬝ᵥ φ →
      0 < supp (Dset η) φ + supp (Dset η) (-φ) := by
    intro g hg g' hg' h
    have m : ∀ k ∈ gen (S := S) η, k ∈ Dset (S := S) η := fun k hk => subset_convexHull ℝ _ hk
    have a := le_supp cpt (m g hg) φ
    have b := le_supp cpt (m g' hg') φ
    have c := le_supp cpt (m g hg) (-φ)
    have e := le_supp cpt (m g' hg') (-φ)
    rw [dotProduct_neg] at c e
    rcases lt_or_gt_of_ne h with k | k <;> linarith
  have mem : ∀ u w : S, u ≠ w → (η • (Pi.single u 1 : S → ℝ) + (1 - η) • Pi.single w 1) ∈ gen η :=
    fun u w h => ⟨(u, w), h, rfl⟩
  by_cases h0 : η = 0
  · refine two _ (mem z x zx) _ (mem z y zy) ?_
    rw [gen_dot, gen_dot, h0]; simpa using hv
  · refine two _ (mem x z zx.symm) _ (mem y z zy.symm) ?_
    rw [gen_dot, gen_dot]
    intro k
    exact hv (mul_left_cancel₀ h0 (by linarith))

/-! ### the values on bets -/

lemma supp_D (n2 : 2 ≤ Fintype.card S) (φ : S → ℝ) (M : ℝ)
    (ub : ∀ x y : S, x ≠ y → η * φ x + (1 - η) * φ y ≤ M)
    (att' : ∃ x y : S, x ≠ y ∧ η * φ x + (1 - η) * φ y = M) : supp (Dset η) φ = M := by
  obtain ⟨cpt, ne⟩ := Dset_cpt (S := S) η n2
  apply le_antisymm
  · refine supp_le ne (fun p hp => ?_)
    have cv : Convex ℝ {p : S → ℝ | p ⬝ᵥ φ ≤ M} :=
      convex_halfSpace_le (f := fun p : S → ℝ => p ⬝ᵥ φ)
        ⟨fun a b => add_dotProduct _ _ _, fun c a => smul_dotProduct _ _ _⟩ M
    refine convexHull_min ?_ cv hp
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    show _ ⬝ᵥ φ ≤ M
    rw [gen_dot]; exact ub x y hxy
  · obtain ⟨x, y, hxy, e⟩ := att'
    have := le_supp cpt (subset_convexHull ℝ _ ⟨(x, y), hxy, rfl⟩ :
      (η • (Pi.single x 1 : S → ℝ) + (1 - η) • Pi.single y 1) ∈ Dset η) φ
    rwa [gen_dot, e] at this

/-- **the case formula**: `B j` = `a_C(1_A)` for `|A| = j` -/
theorem neo_bets (hP : P ∈ stdSimplex ℝ S) (d0 : 0 < d) (d1 : d ≤ 1) (e0 : 0 ≤ η) (e1 : η ≤ 1)
    (n3 : 3 ≤ Fintype.card S) (A : Finset S) :
    let a := att (Cset (choquet (neo P d η))) (choquet (neo P d η)) (Amb.one A)
    (A.card = 1 → 1/2 ≤ η → a = 0) ∧
    (A.card = 1 → η < 1/2 → a = (1 - 2 * η) / (1 - η)) ∧
    (2 ≤ A.card → A.card ≤ Fintype.card S - 2 → a = 1 - η) ∧
    (A.card = Fintype.card S - 1 → η ≠ 0 → a = min 1 ((1 - η) / η)) ∧
    (A.card = Fintype.card S - 1 → η = 0 → a = 1) := by
  intro a
  have n2 : 2 ≤ Fintype.card S := by omega
  have av : a = (supp (Dset η) (Amb.one A) - Jn η (Amb.one A))
      / (supp (Dset η) (Amb.one A) + supp (Dset η) (-Amb.one A)) :=
    neo_att P d η hP d0 d1 e0 e1 n2 _
  have vin : ∀ x ∈ A, Amb.one A x = 1 := fun x h => if_pos h
  have vout : ∀ x ∉ A, Amb.one A x = 0 := fun x h => if_neg h
  have v01 : ∀ x, 0 ≤ Amb.one A x ∧ Amb.one A x ≤ 1 := fun x => by
    unfold Amb.one; split_ifs <;> norm_num
  have Jv : A.Nonempty → A ≠ univ → Jn η (Amb.one A) = η := by
    intro ne nu
    obtain ⟨x, hx⟩ := ne
    obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
      by_contra c; push Not at c; exact nu (eq_univ_of_forall c)
    have M : mx (Amb.one A) = 1 := le_antisymm (sup'_le _ _ (fun z _ => (v01 z).2))
      (vin x hx ▸ le_sup' _ (mem_univ x))
    have m : mn (Amb.one A) = 0 := le_antisymm (vout y hy ▸ inf'_le _ (mem_univ y))
      (le_inf' _ _ (fun z _ => (v01 z).1))
    unfold Jn; rw [M, m]; ring
  have cc : (univ \ A).card = Fintype.card S - A.card := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ]
  have two_in : 2 ≤ A.card → ∃ x ∈ A, ∃ y ∈ A, x ≠ y := fun h => one_lt_card.mp h
  have two_out : A.card ≤ Fintype.card S - 2 → ∃ x, x ∉ A ∧ ∃ y, y ∉ A ∧ x ≠ y := by
    intro h
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < (univ \ A).card by omega)
    exact ⟨x, (mem_sdiff.mp hx).2, y, (mem_sdiff.mp hy).2, ne⟩
  have mixed : A.Nonempty → A ≠ univ → ∃ x ∈ A, ∃ y, y ∉ A ∧ x ≠ y := by
    intro ne nu
    obtain ⟨x, hx⟩ := ne
    obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
      by_contra c; push Not at c; exact nu (eq_univ_of_forall c)
    exact ⟨x, hx, y, hy, fun k => hy (k ▸ hx)⟩
  have inter : ∀ k, A.card = k → 1 ≤ k → k < Fintype.card S → A.Nonempty ∧ A ≠ univ := by
    intro k hk h1 h2
    refine ⟨card_pos.mp (by omega), fun e => ?_⟩
    rw [e, card_univ] at hk; omega
  have neg : ∀ x, (-Amb.one A) x = -Amb.one A x := fun _ => rfl
  -- the four support values
  have maxbig : 2 ≤ A.card → supp (Dset η) (Amb.one A) = 1 := by
    intro h
    obtain ⟨x, hx, y, hy, ne⟩ := two_in h
    refine supp_D η n2 _ 1 (fun u w _ => ?_) ⟨x, y, ne, by rw [vin x hx, vin y hy]; ring⟩
    nlinarith [mul_le_mul_of_nonneg_left (v01 u).2 e0,
      mul_le_mul_of_nonneg_left (v01 w).2 (show 0 ≤ 1 - η by linarith)]
  have maxone : A.card = 1 → supp (Dset η) (Amb.one A) = max η (1 - η) := by
    intro h
    obtain ⟨ne, nu⟩ := inter 1 h le_rfl (by omega)
    obtain ⟨x, hx, y, hy, xy⟩ := mixed ne nu
    obtain ⟨z, hz⟩ := card_eq_one.mp h
    refine supp_D η n2 _ _ (fun u w uw => ?_) ?_
    · have : ¬ (u ∈ A ∧ w ∈ A) := by
        rintro ⟨a1, a2⟩
        rw [hz, mem_singleton] at a1 a2
        exact uw (a1.trans a2.symm)
      by_cases hu : u ∈ A
      · have hw : w ∉ A := fun k => this ⟨hu, k⟩
        rw [vin u hu, vout w hw]; simp
      · by_cases hw : w ∈ A
        · rw [vout u hu, vin w hw]; simp
        · rw [vout u hu, vout w hw, mul_zero, mul_zero, add_zero]
          exact le_trans e0 (le_max_left _ _)
    · rcases le_total (1 - η) η with k | k
      · exact ⟨x, y, xy, by rw [vin x hx, vout y hy, max_eq_left k]; ring⟩
      · exact ⟨y, x, xy.symm, by rw [vin x hx, vout y hy, max_eq_right k]; ring⟩
  have minsmall : A.card ≤ Fintype.card S - 2 → supp (Dset η) (-Amb.one A) = 0 := by
    intro h
    obtain ⟨x, hx, y, hy, ne⟩ := two_out h
    refine supp_D η n2 _ 0 (fun u w _ => ?_)
      ⟨x, y, ne, by rw [neg, neg, vout x hx, vout y hy]; ring⟩
    rw [neg, neg]
    nlinarith [mul_nonneg e0 (v01 u).1, mul_nonneg (show 0 ≤ 1 - η by linarith) (v01 w).1]
  have minbig : A.card = Fintype.card S - 1 →
      supp (Dset η) (-Amb.one A) = -min η (1 - η) := by
    intro h
    obtain ⟨ne, nu⟩ := inter _ h (by omega) (by omega)
    obtain ⟨x, hx, y, hy, xy⟩ := mixed ne nu
    obtain ⟨z, hz⟩ := card_eq_one.mp (show (univ \ A).card = 1 by omega)
    have out1 : ∀ u, u ∉ A → u = z := by
      intro u hu
      have : u ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ u, hu⟩
      rwa [hz, mem_singleton] at this
    refine supp_D η n2 _ _ (fun u w uw => ?_) ?_
    · rw [neg, neg]
      by_cases hu : u ∈ A
      · by_cases hw : w ∈ A
        · rw [vin u hu, vin w hw]
          linarith [min_le_left η (1 - η)]
        · rw [vin u hu, vout w hw]
          linarith [min_le_left η (1 - η)]
      · have hw : w ∈ A := by
          by_contra hw
          exact uw ((out1 u hu).trans (out1 w hw).symm)
        rw [vout u hu, vin w hw]
        linarith [min_le_right η (1 - η)]
    · rcases le_total η (1 - η) with k | k
      · exact ⟨x, y, xy, by rw [neg, neg, vin x hx, vout y hy, min_eq_left k]; ring⟩
      · exact ⟨y, x, xy.symm, by rw [neg, neg, vin x hx, vout y hy, min_eq_right k]; ring⟩
  refine ⟨fun h k => ?_, fun h k => ?_, fun h h' => ?_, fun h k => ?_, fun h k => ?_⟩
  · obtain ⟨ne, nu⟩ := inter 1 h le_rfl (by omega)
    rw [av, maxone h, Jv ne nu, max_eq_left (by linarith : 1 - η ≤ η), sub_self, zero_div]
  · obtain ⟨ne, nu⟩ := inter 1 h le_rfl (by omega)
    rw [av, maxone h, Jv ne nu, minsmall (by omega), add_zero,
      max_eq_right (by linarith : η ≤ 1 - η)]
    congr 1; ring
  · obtain ⟨ne, nu⟩ := inter _ rfl (by omega : 1 ≤ A.card) (by omega)
    rw [av, maxbig h, Jv ne nu, minsmall h', add_zero, div_one]
  · obtain ⟨ne, nu⟩ := inter _ h (by omega) (by omega)
    rw [av, maxbig (by omega), Jv ne nu, minbig h]
    have e0' : 0 < η := lt_of_le_of_ne e0 (Ne.symm k)
    rcases le_total η (1 - η) with c | c
    · rw [min_eq_left c, min_eq_left (by rw [le_div_iff₀ e0']; linarith : 1 ≤ (1 - η) / η),
        ← sub_eq_add_neg, div_self (by linarith : (1:ℝ) - η ≠ 0)]
    · rw [min_eq_right c, min_eq_right (by rw [div_le_one e0']; exact c)]
      congr 1; ring
  · obtain ⟨ne, nu⟩ := inter _ h (by omega) (by omega)
    rw [av, maxbig (by omega), Jv ne nu, minbig h, k]
    norm_num

end Amb

#print axioms Amb.neo_formula
#print axioms Amb.neo_C
#print axioms Amb.neo_att
#print axioms Amb.neo_den
#print axioms Amb.neo_bets

