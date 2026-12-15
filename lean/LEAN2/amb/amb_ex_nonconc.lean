import Mathlib

/-!
Claim `amb:ex:nonconc`: `n = 3`, `v+ = 1/7` on singletons, `4/7` on pairs; `v- = 1/2`, `3/4`;
`λ = 8/7`.  (i)-(iii) hold, `Λ* = 8/7`, `λ conj v- - v+` is not monotone, `V` is not concave on a
comonotonic cone, `V(X+Y) ≥ V(X)+V(Y)` on all 37681 anticomonotonic pairs of the grid
`{-3..3}^3 × {-3..3}^3`, and with `λ = 8/7 - 1/100` exactly 816 pairs violate it.

`vp`, `vm` are the symmetric capacities `wp |A|`, `wm |A|`.  The definitions `PT`, `CondA`,
`LamStar`, `ACSuperadditive` and the sufficiency theorem `suff` are those of `amb_thm_suff.lean`
(repeated below).  A grid act is coded by `x : Fin 7 ^ 3`, `act x = code - 3` (a bijection onto
the grid).  Superadditivity on the grid is a consequence of the theorem; the two counts are
checked by the kernel in 49 chunks of natural-number arithmetic proved equivalent to the real
definitions (`ac_iff`, `viol_iff`).  No difference from the document.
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


namespace LPF

section Comono
variable {n : ℕ}

/-- finite formula for a nondecreasing act -/
lemma choquet_mono_formula (W : Finset (Fin (n+1)) → ℝ) (hW0 : W ∅ = 0) (X : Fin (n+1) → ℝ)
    (hX : Monotone X) :
    choquet W X = X 0 * W univ
      + ∑ g : Fin n, (X g.succ - X g.castSucc) * W (Finset.Ici g.succ) := by
  set a := X 0 - 1 with ha
  set b := X (Fin.last n) with hb
  have lo : ∀ i, a < X i := fun i => by have := hX (Fin.zero_le i); rw [ha]; linarith
  have hi : ∀ i, X i ≤ b := fun i => hX (Fin.le_last i)
  rw [choquet_eq_interval W hW0 X a b lo hi]
  have decomp : (fun t => W (upper X t)) = fun t =>
      (if t < X 0 then W univ else 0)
      + ∑ g : Fin n, (if X g.castSucc ≤ t ∧ t < X g.succ then W (Finset.Ici g.succ) else 0) := by
    funext t
    -- generalise: for the first `k` gaps
    have key : ∀ (k : ℕ) (Z : Fin (k+1) → ℝ), Monotone Z → ∀ V : Finset (Fin (k+1)) → ℝ, V ∅ = 0 →
        V (upper Z t) = (if t < Z 0 then V univ else 0)
          + ∑ g : Fin k, (if Z g.castSucc ≤ t ∧ t < Z g.succ then V (Finset.Ici g.succ) else 0) := by
      intro k Z hZ V hV
      by_cases h0 : t < Z 0
      · have e : upper Z t = univ := by
          ext s; simp only [upper, mem_filter, mem_univ, true_and, iff_true]
          exact lt_of_lt_of_le h0 (hZ (Fin.zero_le s))
        have z : ∀ g : Fin k, ¬ (Z g.castSucc ≤ t ∧ t < Z g.succ) := by
          intro g h
          have := hZ (Fin.zero_le g.castSucc); linarith [h.1]
        rw [e, if_pos h0, sum_eq_zero (fun g _ => if_neg (z g)), add_zero]
      · rw [if_neg h0, zero_add]
        by_cases hl : t < Z (Fin.last k)
        · have hne : (upper Z t).Nonempty := ⟨Fin.last k, by simp [upper, hl]⟩
          set s0 := (upper Z t).min' hne with hs0
          have hs0m : t < Z s0 := by
            have := (upper Z t).min'_mem hne
            rw [← hs0] at this; simpa [upper] using this
          have s0ne : s0 ≠ 0 := fun h => h0 (h ▸ hs0m)
          obtain ⟨g0, hg0⟩ := Fin.exists_succ_eq.mpr s0ne
          have below : ∀ s, s < s0 → Z s ≤ t := by
            intro s hs
            by_contra c; push Not at c
            have : s0 ≤ s := (upper Z t).min'_le s (by simp [upper, c])
            exact absurd hs (not_lt.mpr this)
          have e : upper Z t = Finset.Ici s0 := by
            ext s; rw [Finset.mem_Ici]
            constructor
            · intro h; exact (upper Z t).min'_le s h
            · intro h; simp only [upper, mem_filter, mem_univ, true_and]
              exact lt_of_lt_of_le hs0m (hZ h)
          rw [e, sum_eq_single g0, hg0, if_pos]
          · refine ⟨below _ ?_, hs0m⟩
            rw [← hg0]; exact Fin.castSucc_lt_succ
          · intro g _ hg
            rw [if_neg]
            rintro ⟨h1, h2⟩
            have c1 : s0 ≤ g.succ := (upper Z t).min'_le _ (by simp [upper, h2])
            have c2 : g.castSucc < s0 := by
              by_contra c; push Not at c
              exact absurd (lt_of_lt_of_le hs0m (hZ c)) (not_lt.mpr h1)
            apply hg
            rw [← hg0] at c1 c2
            have a1 := Fin.le_def.mp c1
            have a2 := Fin.lt_def.mp c2
            simp only [Fin.val_succ, Fin.val_castSucc] at a1 a2
            exact Fin.ext (by omega)
          · simp
        · have e : upper Z t = ∅ := by
            ext s; simp only [upper, mem_filter, mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_lt]
            exact le_trans (hZ (Fin.le_last s)) (not_lt.mp hl)
          rw [e, hV, sum_eq_zero]
          intro g _
          rw [if_neg]
          rintro ⟨_, h2⟩
          exact hl (lt_of_lt_of_le h2 (hZ (Fin.le_last _)))
    exact key n X hX W hW0
  rw [decomp]
  have ab : a ≤ b := (lo (Fin.last n)).le
  have i0 : IntervalIntegrable (fun t => ∑ g : Fin n,
      (if X g.castSucc ≤ t ∧ t < X g.succ then W (Finset.Ici g.succ) else 0)) volume a b := by
    have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (univ : Finset (Fin n))
      (f := fun g t => if X g.castSucc ≤ t ∧ t < X g.succ then W (Finset.Ici g.succ) else 0)
      (fun g _ => ii_Ico _ _ _ _ _)
    convert this using 1; funext t; simp [Finset.sum_apply]
  rw [intervalIntegral.integral_add (ii_Iio _ _ _ _) i0,
    intervalIntegral.integral_finsetSum (fun g _ => ii_Ico _ _ _ _ _),
    int_Iio _ _ _ _ (lo 0).le (hi 0)]
  rw [sum_congr rfl (g := fun g : Fin n => (X g.succ - X g.castSucc) * W (Finset.Ici g.succ))
    (fun g _ => by
      rw [int_Ico _ _ _ _ _ (lo _).le (hi _) (lo _).le (hi _), max_eq_left]
      exact sub_nonneg.mpr (hX (Fin.castSucc_le_succ g)))]
  rw [ha]; ring

lemma comono_add_ordered (W : Finset (Fin (n+1)) → ℝ) (hW0 : W ∅ = 0) (X Y : Fin (n+1) → ℝ)
    (hX : Monotone X) (hY : Monotone Y) : choquet W (X + Y) = choquet W X + choquet W Y := by
  rw [choquet_mono_formula W hW0 X hX, choquet_mono_formula W hW0 Y hY,
    choquet_mono_formula W hW0 (X + Y) (hX.add hY)]
  have : ∑ g : Fin n, ((X + Y) g.succ - (X + Y) g.castSucc) * W (Finset.Ici g.succ)
      = ∑ g : Fin n, (X g.succ - X g.castSucc) * W (Finset.Ici g.succ)
        + ∑ g : Fin n, (Y g.succ - Y g.castSucc) * W (Finset.Ici g.succ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun g _ => by simp only [Pi.add_apply]; ring)
  rw [this, Pi.add_apply]; ring
end Comono

section General
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem choquet_comono_add (W : Finset S → ℝ) (hW0 : W ∅ = 0) (X Y : S → ℝ) (h : Comonotonic X Y) :
    choquet W (X + Y) = choquet W X + choquet W Y := by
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
  let f : Fin (n+1) → Lex (ℝ × ℝ) := fun i => toLex (X (e0.symm i), Y (e0.symm i))
  let σ := Tuple.sort f
  let e : Fin (n+1) ≃ S := σ.trans e0.symm
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have he : ∀ i, e i = e0.symm (σ i) := fun i => rfl
  have hXm : Monotone (X ∘ e) := by
    intro i j hij
    have := Prod.Lex.monotone_fst _ _ (hmono hij)
    simpa [f, he] using this
  have hYm : Monotone (Y ∘ e) := by
    intro i j hij
    have h' := Prod.Lex.le_iff.mp (hmono hij)
    simp only [Function.comp_apply, f, ofLex_toLex] at h'
    simp only [Function.comp_apply, he]
    rcases h' with h' | ⟨_, h'⟩
    · have hc := h (e0.symm (σ i)) (e0.symm (σ j))
      by_contra c; push Not at c
      nlinarith [mul_pos (sub_pos.mpr h') (sub_pos.mpr c)]
    · exact h'
  have key := comono_add_ordered (fun A : Finset (Fin (n+1)) => W (A.map e.toEmbedding))
    (by simp [hW0]) (X ∘ e) (Y ∘ e) hXm hYm
  have hsum : (X ∘ e) + (Y ∘ e) = (X + Y) ∘ e := by funext i; simp
  rw [hsum, choquet_relabel, choquet_relabel, choquet_relabel] at key
  exact key

end General

/-! ### the combinatorial core: a second direction when `X + Y` has both signs -/
section Core
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- the linear forms `W_k s` and `W_k s - W_k t` for `W = X, Y, X+Y` -/
def Phi (X Y : S → ℝ) : Fin 3 × (S ⊕ S × S) → ℝ := fun p =>
  match p.2 with
  | .inl s => ![X, Y, X + Y] p.1 s
  | .inr st => ![X, Y, X + Y] p.1 st.1 - ![X, Y, X + Y] p.1 st.2

lemma Phi_add (X Y X' Y' : S → ℝ) (f) : Phi (X + X') (Y + Y') f = Phi X Y f + Phi X' Y' f := by
  obtain ⟨k, s | ⟨s, t⟩⟩ := f <;> fin_cases k <;> simp [Phi] <;> ring

lemma Phi_smul (X Y : S → ℝ) (c : ℝ) (f) : Phi (c • X) (c • Y) f = c * Phi X Y f := by
  obtain ⟨k, s | ⟨s, t⟩⟩ := f <;> fin_cases k <;> simp [Phi] <;> ring

/-- `D` keeps all the equalities which hold at `(X, Y)` -/
def Keeps (X Y dX dY : S → ℝ) : Prop := ∀ f, Phi X Y f = 0 → Phi dX dY f = 0

lemma keeps_mk (X Y : S → ℝ) (f g h : ℝ → ℝ) (f0 : f 0 = 0) (g0 : g 0 = 0) (h0 : h 0 = 0)
    (e : ∀ s, f (X s) + g (Y s) = h (X s + Y s)) :
    Keeps X Y (fun s => f (X s)) (fun s => g (Y s)) := by
  rintro ⟨k, s | ⟨s, t⟩⟩ hz <;> fin_cases k <;> simp [Phi] at hz ⊢
  · rw [hz, f0]
  · rw [hz, g0]
  · rw [e, hz, h0]
  · rw [sub_eq_zero] at hz ⊢; rw [hz]
  · rw [sub_eq_zero] at hz ⊢; rw [hz]
  · rw [sub_eq_zero, e, e, sub_eq_zero.mp hz]

noncomputable def ext0 (A : Finset ℝ) : (A → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f x := if h : x ∈ A then f ⟨x, h⟩ else 0
  map_add' f g := by funext x; by_cases h : x ∈ A <;> simp [h]
  map_smul' c f := by funext x; by_cases h : x ∈ A <;> simp [h]

lemma ext0_mem (A : Finset ℝ) (f : A → ℝ) (x : ℝ) (h : x ∈ A) : ext0 A f x = f ⟨x, h⟩ := dif_pos h
lemma ext0_not (A : Finset ℝ) (f : A → ℝ) (x : ℝ) (h : x ∉ A) : ext0 A f x = 0 := dif_neg h

theorem second_direction (X Y : S → ℝ) (hAC : AntiComonotonic X Y)
    (hpos : ∃ s, 0 < X s + Y s) (hneg : ∃ s, X s + Y s < 0) :
    ∃ dX dY : S → ℝ, Keeps X Y dX dY ∧ ¬ ∃ c : ℝ, dX = c • X ∧ dY = c • Y := by
  set VX := univ.image X with hVX
  set VY := univ.image Y with hVY
  set VZ := univ.image (fun s => X s + Y s) with hVZ
  set P := univ.image (fun s => (X s, Y s)) with hP
  have memP : ∀ p ∈ P, p.1 ∈ VX ∧ p.2 ∈ VY ∧ p.1 + p.2 ∈ VZ := by
    intro p hp
    obtain ⟨s, _, rfl⟩ := mem_image.mp hp
    exact ⟨mem_image_of_mem _ (mem_univ s), mem_image_of_mem _ (mem_univ s),
      mem_image.mpr ⟨s, mem_univ s, rfl⟩⟩
  have chain : ∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 → q.2 ≤ p.2 := by
    intro p hp q hq h
    obtain ⟨s, _, rfl⟩ := mem_image.mp hp
    obtain ⟨t, _, rfl⟩ := mem_image.mp hq
    have := hAC s t
    simp only at h ⊢
    by_contra c; push Not at c
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr c)]
  have chain' : ∀ p ∈ P, ∀ q ∈ P, p.2 < q.2 → q.1 ≤ p.1 := by
    intro p hp q hq h
    by_contra c; push Not at c
    exact absurd (chain p hp q hq c) (not_le.mpr h)
  -- the rank of a pair
  set ρ : ℝ × ℝ → ℕ := fun p => (VX.filter (· < p.1)).card + (VY.filter (p.2 < ·)).card with hρ
  have fm : ∀ a b : ℝ, a ≤ b → VX.filter (· < a) ⊆ VX.filter (· < b) := by
    intro a b h x hx
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩
  have gm : ∀ a b : ℝ, a ≤ b → VY.filter (b < ·) ⊆ VY.filter (a < ·) := by
    intro a b h x hx
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_le_of_lt h hx.2⟩
  have fs : ∀ a ∈ VX, ∀ b : ℝ, a < b → (VX.filter (· < a)).card < (VX.filter (· < b)).card := by
    intro a ha b h
    refine card_lt_card ⟨fm a b h.le, fun c => ?_⟩
    have := c (mem_filter.mpr ⟨ha, h⟩)
    exact lt_irrefl _ (mem_filter.mp this).2
  have gs : ∀ b ∈ VY, ∀ a : ℝ, a < b → (VY.filter (b < ·)).card < (VY.filter (a < ·)).card := by
    intro b hb a h
    refine card_lt_card ⟨gm a b h.le, fun c => ?_⟩
    have := c (mem_filter.mpr ⟨hb, h⟩)
    exact lt_irrefl _ (mem_filter.mp this).2
  have mono : ∀ p ∈ P, ∀ q ∈ P, p.1 ≤ q.1 → q.2 ≤ p.2 → p ≠ q → ρ p < ρ q := by
    intro p hp q hq h1 h2 hne
    simp only [hρ]
    rcases lt_or_eq_of_le h1 with h | h
    · have := fs p.1 (memP p hp).1 q.1 h
      have := card_le_card (gm q.2 p.2 h2)
      omega
    · have h' : q.2 < p.2 := lt_of_le_of_ne h2 (fun c => hne (Prod.ext h c.symm))
      have := gs p.2 (memP p hp).2.1 q.2 h'
      have := card_le_card (fm p.1 q.1 h1)
      omega
  have cmp : ∀ p ∈ P, ∀ q ∈ P, ρ p ≤ ρ q → p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
    intro p hp q hq h
    by_contra c
    have : q.1 ≤ p.1 ∧ p.2 ≤ q.2 := by
      rcases not_and_or.mp c with c | c
      · push Not at c; exact ⟨c.le, chain q hq p hp c⟩
      · push Not at c; exact ⟨chain' p hp q hq c, c.le⟩
    have hne : q ≠ p := fun e => c (by rw [e]; exact ⟨le_rfl, le_rfl⟩)
    exact absurd (mono q hq p hp this.1 this.2 hne) (not_lt.mpr h)
  have inj : Set.InjOn ρ P := by
    intro p hp q hq h
    have a := cmp p hp q hq h.le
    have b := cmp q hq p hp h.ge
    exact Prod.ext (le_antisymm a.1 b.1) (le_antisymm b.2 a.2)
  have SX : Nonempty S := by obtain ⟨s, _⟩ := hpos; exact ⟨s⟩
  have VXne : VX.Nonempty := univ_nonempty.image _
  have VYne : VY.Nonempty := univ_nonempty.image _
  have bound : ∀ p ∈ P, ρ p < VX.card + VY.card - 1 := by
    intro p hp
    have a : (VX.filter (· < p.1)).card < VX.card := by
      refine card_lt_card ⟨filter_subset _ _, fun c => ?_⟩
      exact lt_irrefl _ (mem_filter.mp (c (memP p hp).1)).2
    have b : (VY.filter (p.2 < ·)).card < VY.card := by
      refine card_lt_card ⟨filter_subset _ _, fun c => ?_⟩
      exact lt_irrefl _ (mem_filter.mp (c (memP p hp).2.1)).2
    simp only [hρ]; omega
  have img : P.image ρ ⊆ Finset.range (VX.card + VY.card - 1) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (bound p hp)
  have Nle : P.card ≤ VX.card + VY.card - 1 := by
    rw [← card_image_of_injOn inj, ← card_range (VX.card + VY.card - 1)]
    exact card_le_card img
  -- dimension count
  set A := VX.erase 0 with hA
  set B := VY.erase 0 with hB
  set C := VZ.erase 0 with hC
  have rC : 2 ≤ C.card := by
    obtain ⟨s, hs⟩ := hpos
    obtain ⟨t, ht⟩ := hneg
    refine one_lt_card.mpr ⟨X s + Y s, ?_, X t + Y t, ?_, by linarith⟩
    · exact mem_erase.mpr ⟨hs.ne', mem_image.mpr ⟨s, mem_univ s, rfl⟩⟩
    · exact mem_erase.mpr ⟨ht.ne, mem_image.mpr ⟨t, mem_univ t, rfl⟩⟩
  have cardE : ∀ (V : Finset ℝ), (V.erase 0).card = V.card - (if (0:ℝ) ∈ V then 1 else 0) := by
    intro V
    split_ifs with h
    · exact card_erase_of_mem h
    · rw [erase_eq_of_notMem h]; omega
  by_cases count : P.card + 2 ≤ A.card + B.card + C.card
  · -- rank-nullity
    set L : ((A → ℝ) × (B → ℝ) × (C → ℝ)) →ₗ[ℝ] (P → ℝ) :=
      { toFun := fun u p => ext0 A u.1 p.1.1 + ext0 B u.2.1 p.1.2 - ext0 C u.2.2 (p.1.1 + p.1.2)
        map_add' := fun u v => by funext p; simp; ring
        map_smul' := fun c u => by funext p; simp; ring } with hL
    set M : ((A → ℝ) × (B → ℝ) × (C → ℝ)) →ₗ[ℝ] ((S → ℝ) × (S → ℝ)) :=
      { toFun := fun u => (fun s => ext0 A u.1 (X s), fun s => ext0 B u.2.1 (Y s))
        map_add' := fun u v => by ext s <;> simp
        map_smul' := fun c u => by ext s <;> simp } with hM
    have kerdim : 2 ≤ Module.finrank ℝ (LinearMap.ker L) := by
      have h1 := L.finrank_range_add_finrank_ker
      have h2 : Module.finrank ℝ (LinearMap.range L) ≤ P.card := by
        refine (Submodule.finrank_le _).trans ?_
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      have h3 : Module.finrank ℝ ((A → ℝ) × (B → ℝ) × (C → ℝ)) = A.card + (B.card + C.card) := by
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
          Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
          Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
      omega
    have kerE : ∀ u ∈ LinearMap.ker L, ∀ s,
        ext0 A u.1 (X s) + ext0 B u.2.1 (Y s) = ext0 C u.2.2 (X s + Y s) := by
      intro u hu s
      have := congrFun (LinearMap.mem_ker.mp hu) ⟨(X s, Y s), mem_image_of_mem _ (mem_univ s)⟩
      exact sub_eq_zero.mp this
    have Minj : Function.Injective (M.domRestrict (LinearMap.ker L)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨u, hu⟩ h0
      have e1 : ∀ s, ext0 A u.1 (X s) = 0 := fun s => congrFun (congrArg Prod.fst h0) s
      have e2 : ∀ s, ext0 B u.2.1 (Y s) = 0 := fun s => congrFun (congrArg Prod.snd h0) s
      have z1 : u.1 = 0 := by
        funext ⟨x, hx⟩
        obtain ⟨s, _, hs⟩ := mem_image.mp (mem_of_mem_erase hx)
        have := e1 s; rw [hs, ext0_mem A _ x hx] at this; exact this
      have z2 : u.2.1 = 0 := by
        funext ⟨x, hx⟩
        obtain ⟨s, _, hs⟩ := mem_image.mp (mem_of_mem_erase hx)
        have := e2 s; rw [hs, ext0_mem B _ x hx] at this; exact this
      have z3 : u.2.2 = 0 := by
        funext ⟨x, hx⟩
        obtain ⟨s, _, hs⟩ := mem_image.mp (mem_of_mem_erase hx)
        have := kerE u hu s
        rw [e1, e2, hs, ext0_mem C _ x hx, add_zero] at this; exact this.symm
      exact Subtype.ext (Prod.ext z1 (Prod.ext z2 z3))
    by_contra con
    push Not at con
    have sub : LinearMap.range (M.domRestrict (LinearMap.ker L)) ≤ Submodule.span ℝ {(X, Y)} := by
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      have K := keeps_mk X Y (ext0 A u.1) (ext0 B u.2.1) (ext0 C u.2.2)
        (ext0_not _ _ _ (notMem_erase _ _)) (ext0_not _ _ _ (notMem_erase _ _))
        (ext0_not _ _ _ (notMem_erase _ _)) (kerE u hu)
      obtain ⟨c, c1, c2⟩ := con _ _ K
      refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
      exact Prod.ext c1.symm c2.symm
    have h1 := Submodule.finrank_mono sub
    rw [LinearMap.finrank_range_of_inj Minj] at h1
    have h2 : Module.finrank ℝ (Submodule.span ℝ {(X, Y)}) ≤ 1 := by
      refine (finrank_span_le_card _).trans ?_
      simp
    omega
  · -- the exceptional case: no common jump, two nonzero values of `X + Y`, and `X`, `Y` have zeros
    push Not at count
    have eA := cardE VX
    have eB := cardE VY
    rw [← hA] at eA
    rw [← hB] at eB
    have x1 : 1 ≤ VX.card := VXne.card_pos
    have y1 : 1 ≤ VY.card := VYne.card_pos
    have zX : (0:ℝ) ∈ VX := by
      by_contra c; rw [if_neg c] at eA; split_ifs at eB <;> omega
    have zY : (0:ℝ) ∈ VY := by
      by_contra c; rw [if_neg c] at eB; split_ifs at eA <;> omega
    rw [if_pos zX] at eA
    rw [if_pos zY] at eB
    have r2 : C.card = 2 := by omega
    have Neq : P.card = VX.card + VY.card - 1 := by omega
    have full : P.image ρ = Finset.range (VX.card + VY.card - 1) := by
      apply eq_of_subset_of_card_le img
      rw [card_range, card_image_of_injOn inj, Neq]
    have succ : ∀ p ∈ P, ∀ q ∈ P, ρ p < ρ q → ∃ p' ∈ P, ρ p' = ρ p + 1 ∧
        ((p'.1 = p.1 ∧ p'.2 < p.2) ∨ (p.1 < p'.1 ∧ p'.2 = p.2)) := by
      intro p hp q hq h
      have : ρ p + 1 ∈ P.image ρ := by
        rw [full, mem_range]; have := bound q hq; omega
      obtain ⟨p', hp', e⟩ := mem_image.mp this
      refine ⟨p', hp', e, ?_⟩
      have c := cmp p hp p' hp' (by omega)
      rcases lt_or_eq_of_le c.1 with h1 | h1
      · refine Or.inr ⟨h1, ?_⟩
        rcases lt_or_eq_of_le c.2 with h2 | h2
        · have a := fs p.1 (memP p hp).1 p'.1 h1
          have b := gs p.2 (memP p hp).2.1 p'.2 h2
          simp only [hρ] at e; omega
        · exact h2
      · refine Or.inl ⟨h1.symm, lt_of_le_of_ne c.2 (fun h2 => ?_)⟩
        have : p' = p := Prod.ext h1.symm h2
        rw [this] at e; omega
    -- `(0,0)` is a pair
    obtain ⟨h1, h2, h12, h20, Ceq⟩ : ∃ h1 h2 : ℝ, 0 < h1 ∧ h2 < 0 ∧ C = {h1, h2} := by
      obtain ⟨s, hs⟩ := hpos
      obtain ⟨t, ht⟩ := hneg
      refine ⟨X s + Y s, X t + Y t, hs, ht, ?_⟩
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_erase.mpr ⟨hs.ne', mem_image.mpr ⟨s, mem_univ s, rfl⟩⟩
        · exact mem_erase.mpr ⟨ht.ne, mem_image.mpr ⟨t, mem_univ t, rfl⟩⟩
      · rw [r2, card_pair (by linarith)]
    have vals : ∀ p ∈ P, p.1 + p.2 = 0 ∨ p.1 + p.2 = h1 ∨ p.1 + p.2 = h2 := by
      intro p hp
      by_cases h : p.1 + p.2 = 0
      · exact Or.inl h
      · have : p.1 + p.2 ∈ C := mem_erase.mpr ⟨h, (memP p hp).2.2⟩
        rw [Ceq] at this
        simp only [mem_insert, mem_singleton] at this
        exact Or.inr this
    have z00 : ((0:ℝ), (0:ℝ)) ∈ P := by
      obtain ⟨s, _, hs⟩ := mem_image.mp zX
      obtain ⟨t, _, ht⟩ := mem_image.mp zY
      have pa : ((0:ℝ), Y s) ∈ P := mem_image.mpr ⟨s, mem_univ s, by rw [hs]⟩
      have pb : (X t, (0:ℝ)) ∈ P := mem_image.mpr ⟨t, mem_univ t, by rw [ht]⟩
      by_cases ya : Y s = 0
      · rwa [ya] at pa
      by_cases xb : X t = 0
      · rwa [xb] at pb
      have va := vals _ pa
      have vb := vals _ pb
      simp only [zero_add, add_zero] at va vb
      rcases lt_or_gt_of_ne ya with ys | ys
      · -- both negative
        have xs : X t < 0 := by
          rcases lt_or_gt_of_ne xb with h | h
          · exact h
          · exact absurd (chain _ pa _ pb h) (not_le.mpr ys)
        have e1 : Y s = h2 := by
          rcases va with v | v | v
          · exact absurd v ya
          · linarith
          · exact v
        have e2 : X t = h2 := by
          rcases vb with v | v | v
          · exact absurd v xb
          · linarith
          · exact v
        have lt : ρ (X t, 0) < ρ (0, Y s) :=
          mono _ pb _ pa xs.le ys.le (fun c => xb (congrArg Prod.fst c))
        obtain ⟨p', hp', e, st⟩ := succ _ pb _ pa lt
        have le := cmp p' hp' _ pa (by omega)
        simp only at st le
        rcases st with ⟨a, b⟩ | ⟨a, b⟩
        · have := vals p' hp'
          rw [a] at this
          rcases this with v | v | v <;> linarith
        · have := vals p' hp'
          rw [b, add_zero] at this
          have p'0 : p'.1 = 0 := by
            rcases this with v | v | v
            · exact v
            · linarith [le.1]
            · linarith
          have : p' = (0, 0) := Prod.ext p'0 b
          rwa [this] at hp'
      · -- both positive
        have xs : 0 < X t := by
          rcases lt_or_gt_of_ne xb with h | h
          · exact absurd (chain _ pb _ pa h) (not_le.mpr ys)
          · exact h
        have e1 : Y s = h1 := by
          rcases va with v | v | v
          · exact absurd v ya
          · exact v
          · linarith
        have e2 : X t = h1 := by
          rcases vb with v | v | v
          · exact absurd v xb
          · exact v
          · linarith
        have lt : ρ (0, Y s) < ρ (X t, 0) :=
          mono _ pa _ pb xs.le ys.le (fun c => xb (congrArg Prod.fst c).symm)
        obtain ⟨p', hp', e, st⟩ := succ _ pa _ pb lt
        have le := cmp p' hp' _ pb (by omega)
        simp only at st le
        rcases st with ⟨a, b⟩ | ⟨a, b⟩
        · have := vals p' hp'
          rw [a, zero_add] at this
          have p'0 : p'.2 = 0 := by
            rcases this with v | v | v
            · exact v
            · linarith
            · linarith [le.2]
          have : p' = (0, 0) := Prod.ext a p'0
          rwa [this] at hp'
        · have := vals p' hp'
          rw [b] at this
          rcases this with v | v | v <;> linarith
    -- solvability of `f x + g y = H (x,y)`
    set T : ((VX → ℝ) × (VY → ℝ)) →ₗ[ℝ] (P → ℝ) :=
      { toFun := fun u p => ext0 VX u.1 p.1.1 + ext0 VY u.2 p.1.2
        map_add' := fun u v => by funext p; simp; ring
        map_smul' := fun c u => by funext p; simp; ring } with hT
    have kerconst : ∀ u ∈ LinearMap.ker T, ∀ p ∈ P, ext0 VX u.1 p.1 = ext0 VX u.1 0 := by
      intro u hu
      have z : ∀ p ∈ P, ext0 VX u.1 p.1 + ext0 VY u.2 p.2 = 0 :=
        fun p hp => congrFun (LinearMap.mem_ker.mp hu) ⟨p, hp⟩
      have P0 : P.Nonempty := univ_nonempty.image _
      obtain ⟨p0, hp0, hmin⟩ := exists_min_image P ρ P0
      have allc : ∀ k, ∀ p ∈ P, ρ p = k → ext0 VX u.1 p.1 = ext0 VX u.1 p0.1 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro p hp hk
          rcases (hmin p hp).eq_or_lt with h | h
          · rw [inj hp hp0 h.symm]
          · have : ρ p - 1 ∈ P.image ρ := by
              rw [full, mem_range]; have := bound p hp; omega
            obtain ⟨q, hq, e⟩ := mem_image.mp this
            obtain ⟨p', hp', e', st⟩ := succ q hq p hp (by omega)
            have pp : p' = p := inj hp' hp (by omega)
            rw [pp] at st
            rw [← ih (ρ q) (by omega) q hq rfl]
            rcases st with ⟨a, _⟩ | ⟨_, b⟩
            · rw [a]
            · have h1 := z p hp
              have h2 := z q hq
              rw [b] at h1; linarith
      intro p hp
      rw [allc _ p hp rfl, show ext0 VX u.1 (0:ℝ) = ext0 VX u.1 p0.1 from allc _ _ z00 rfl]
    have surj : Function.Surjective T := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      have h1 := T.finrank_range_add_finrank_ker
      have h3 : Module.finrank ℝ ((VX → ℝ) × (VY → ℝ)) = VX.card + VY.card := by
        rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
          Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe]
      have h4 : Module.finrank ℝ (LinearMap.ker T) ≤ 1 := by
        have : LinearMap.ker T ≤ Submodule.span ℝ {(fun _ => (1:ℝ), fun _ => (-1:ℝ))} := by
          intro u hu
          refine Submodule.mem_span_singleton.mpr ⟨ext0 VX u.1 0, ?_⟩
          have k := kerconst u hu
          have e1 : ∀ x : VX, u.1 x = ext0 VX u.1 0 := by
            rintro ⟨x, hx⟩
            obtain ⟨s, _, hs⟩ := mem_image.mp hx
            have := k (X s, Y s) (mem_image_of_mem _ (mem_univ s))
            simp only at this
            rwa [hs, ext0_mem VX _ x hx] at this
          refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
          · simp [e1 x]
          · obtain ⟨y, hy⟩ := y
            obtain ⟨s, _, hs⟩ := mem_image.mp hy
            have h1 : ext0 VX u.1 (X s) + ext0 VY u.2 (Y s) = 0 := congrFun (LinearMap.mem_ker.mp hu)
              ⟨(X s, Y s), mem_image_of_mem _ (mem_univ s)⟩
            have h2 : ext0 VX u.1 (X s) = ext0 VX u.1 0 :=
              k (X s, Y s) (mem_image_of_mem _ (mem_univ s))
            rw [h2, hs, ext0_mem VY _ y hy] at h1
            simp; linarith
        refine (Submodule.finrank_mono this).trans ((finrank_span_le_card _).trans ?_)
        simp
      have h5 : Module.finrank ℝ (LinearMap.range T) ≤ P.card := by
        refine (Submodule.finrank_le _).trans ?_
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      omega
    -- the solution for `H = max (x+y) 0`
    obtain ⟨u, hu⟩ := surj (fun p => max (p.1.1 + p.1.2) 0)
    set c := ext0 VX u.1 0 with hc
    set f : ℝ → ℝ := fun x => if x = 0 then 0 else ext0 VX u.1 x - c with hf
    set g : ℝ → ℝ := fun y => if y = 0 then 0 else ext0 VY u.2 y + c with hg
    have sol : ∀ p ∈ P, ext0 VX u.1 p.1 + ext0 VY u.2 p.2 = max (p.1 + p.2) 0 :=
      fun p hp => congrFun hu ⟨p, hp⟩
    have g00 : ext0 VY u.2 0 = -c := by
      have := sol _ z00
      simp only [add_zero, max_self] at this
      rw [← hc] at this; linarith
    have fe : ∀ x, f x = ext0 VX u.1 x - c := by
      intro x; simp only [hf]; split_ifs with h
      · rw [h, ← hc]; ring
      · rfl
    have ge : ∀ y, g y = ext0 VY u.2 y + c := by
      intro y; simp only [hg]; split_ifs with h
      · rw [h, g00]; ring
      · rfl
    have E : ∀ s, f (X s) + g (Y s) = max (X s + Y s) 0 := by
      intro s
      have := sol (X s, Y s) (mem_image_of_mem _ (mem_univ s))
      rw [fe, ge]; linarith
    have K := keeps_mk X Y f g (fun z => max z 0) (if_pos rfl) (if_pos rfl) (max_self 0) E
    refine ⟨_, _, K, ?_⟩
    rintro ⟨k, k1, k2⟩
    have all : ∀ s, max (X s + Y s) 0 = k * (X s + Y s) := by
      intro s
      have a := congrFun k1 s
      have b := congrFun k2 s
      simp only [Pi.smul_apply, smul_eq_mul] at a b
      rw [← E, a, b]; ring
    obtain ⟨s, hs⟩ := hpos
    obtain ⟨t, ht⟩ := hneg
    have a := all s
    have b := all t
    rw [max_eq_left hs.le] at a
    rw [max_eq_right ht.le] at b
    have k0 : k = 0 := by
      rcases mul_eq_zero.mp b.symm with h | h
      · exact h
      · linarith
    rw [k0, zero_mul] at a; linarith

end Core

/-! ### sufficiency -/
section Suff
variable {S : Type*} [Fintype S] [DecidableEq S] {vp vm : Finset S → ℝ} {lam : ℝ}

/-- condition (iii) -/
def CondIII (vp vm : Finset S → ℝ) (lam : ℝ) : Prop :=
  (∀ B, 1 - vp (univ \ B) ≤ lam * vm B) ∧ (∀ A, vp A ≤ lam * (1 - vm (univ \ A)))

/-- conditions (i), (ii), (iii) -/
def CondA (vp vm : Finset S → ℝ) (lam : ℝ) : Prop :=
  PseudoConvex vp ∧ PseudoConvex (conj vm) ∧ CondIII vp vm lam

lemma PT_add (hvp : vp ∅ = 0) (hvm : vm ∅ = 0) (P Q : S → ℝ) (hc : Comonotonic P Q)
    (hs : ∀ s, 0 ≤ P s * Q s) : PT vp vm lam (P + Q) = PT vp vm lam P + PT vp vm lam Q := by
  have pos : ∀ s, max ((P + Q) s) 0 = max (P s) 0 + max (Q s) 0 ∧
      max (-(P + Q) s) 0 = max (-P s) 0 + max (-Q s) 0 := by
    intro s
    simp only [Pi.add_apply]
    rcases le_total 0 (P s) with a | a <;> rcases le_total 0 (Q s) with b | b
    · rw [max_eq_left a, max_eq_left b, max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      exact ⟨rfl, by ring⟩
    · have : P s = 0 ∨ Q s = 0 := mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonneg_of_nonpos a b) (hs s))
      rcases this with h | h <;> rw [h] <;> simp
    · have : P s = 0 ∨ Q s = 0 := mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonpos_of_nonneg a b) (hs s))
      rcases this with h | h <;> rw [h] <;> simp
    · rw [max_eq_right a, max_eq_right b, max_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      exact ⟨by ring, by ring⟩
  have mc : ∀ (f : ℝ → ℝ), Monotone f → Comonotonic (fun s => f (P s)) (fun s => f (Q s)) := by
    intro f hf s t
    rcases lt_trichotomy (P s) (P t) with h | h | h
    · have : Q s ≤ Q t := by
        by_contra c; push Not at c
        nlinarith [hc s t, mul_pos (sub_pos.mpr h) (sub_pos.mpr c)]
      have := hf h.le; have := hf ‹Q s ≤ Q t›
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · simp only [h]; simp
    · have hq : Q t ≤ Q s := by
        by_contra c; push Not at c
        nlinarith [hc s t, mul_pos (sub_pos.mpr h) (sub_pos.mpr c)]
      have := hf h.le; have := hf hq
      exact mul_nonneg (by linarith) (by linarith)
  have mcn : Comonotonic (fun s => max (-P s) 0) (fun s => max (-Q s) 0) := by
    intro s t
    have := mc (fun x => -max (-x) 0) (fun a b h => neg_le_neg (max_le_max (neg_le_neg h) le_rfl)) s t
    nlinarith
  unfold PT
  have e1 : (fun s => max ((P + Q) s) 0) = (fun s => max (P s) 0) + fun s => max (Q s) 0 :=
    funext fun s => (pos s).1
  have e2 : (fun s => max (-(P + Q) s) 0) = (fun s => max (-P s) 0) + fun s => max (-Q s) 0 :=
    funext fun s => (pos s).2
  rw [e1, e2, choquet_comono_add vp hvp _ _ (mc (fun x => max x 0) (fun a b h => max_le_max h le_rfl)),
    choquet_comono_add vm hvm _ _ mcn]
  ring

/-- reduction: if AC superadditivity holds whenever `X + Y` has one sign, it holds always -/
lemma reduce_one_sign (V : (S → ℝ) → ℝ)
    (Vadd : ∀ P Q : S → ℝ, Comonotonic P Q → (∀ s, 0 ≤ P s * Q s) → V (P + Q) = V P + V Q)
    (Vhom : ∀ (c : ℝ), 0 ≤ c → ∀ P : S → ℝ, V (c • P) = c * V P)
    (one : ∀ X Y : S → ℝ, AntiComonotonic X Y →
      (∀ s, 0 ≤ X s + Y s) ∨ (∀ s, X s + Y s ≤ 0) → V X + V Y ≤ V (X + Y)) :
    ACSuperadditive V := by
  suffices H : ∀ k (X Y : S → ℝ), (univ.filter (fun f => Phi X Y f ≠ 0)).card = k →
      AntiComonotonic X Y → V X + V Y ≤ V (X + Y) by
    exact fun X Y h => H _ X Y rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X Y hk hAC
    by_cases hs : (∀ s, 0 ≤ X s + Y s) ∨ (∀ s, X s + Y s ≤ 0)
    · exact one X Y hAC hs
    push Not at hs
    obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := hs
    obtain ⟨dX, dY, K, hD⟩ := second_direction X Y hAC ⟨s, hs⟩ ⟨t, ht⟩
    set N := univ.filter (fun f => Phi X Y f ≠ 0) with hN
    have Nne : N.Nonempty := by
      refine ⟨(2, .inl s), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have e : Phi X Y (2, .inl s) = X s + Y s := by simp [Phi]
      rw [e]; exact hs.ne'
    set r : Fin 3 × (S ⊕ S × S) → ℝ := fun f => Phi dX dY f / Phi X Y f with hr
    obtain ⟨fl, hfl, hmin⟩ := exists_min_image N r Nne
    obtain ⟨fh, hfh, hmax⟩ := exists_max_image N r Nne
    have Dform : ∀ f ∈ N, Phi dX dY f = r f * Phi X Y f := by
      intro f hf
      have : Phi X Y f ≠ 0 := (mem_filter.mp hf).2
      simp only [hr]; field_simp
    have lt : r fl < r fh := by
      refine lt_of_le_of_ne (hmin _ hfh) (fun e => hD ⟨r fl, ?_, ?_⟩)
      all_goals
        have all : ∀ f, Phi dX dY f = r fl * Phi X Y f := by
          intro f
          by_cases h : Phi X Y f = 0
          · rw [K f h, h, mul_zero]
          · have hf : f ∈ N := mem_filter.mpr ⟨mem_univ _, h⟩
            have : r f = r fl := le_antisymm (e ▸ hmax f hf) (hmin f hf)
            rw [Dform f hf, this]
        funext u
      · have := all (0, .inl u); simpa [Phi] using this
      · have := all (1, .inl u); simpa [Phi] using this
    set m := (r fl + r fh) / 2 with hm
    set t1 := 1 / (m - r fl) with ht1
    set t2 := 1 / (r fh - m) with ht2
    have p1 : 0 < m - r fl := by rw [hm]; linarith
    have p2 : 0 < r fh - m := by rw [hm]; linarith
    have t1p : 0 < t1 := by rw [ht1]; positivity
    have t2p : 0 < t2 := by rw [ht2]; positivity
    -- the points at the two ends of the segment
    set Xt : ℝ → S → ℝ := fun τ => X + τ • (dX - m • X) with hXt
    set Yt : ℝ → S → ℝ := fun τ => Y + τ • (dY - m • Y) with hYt
    have form : ∀ τ f, Phi (Xt τ) (Yt τ) f
        = Phi X Y f + τ * (Phi dX dY f - m * Phi X Y f) := by
      intro τ f
      have e1 : dX - m • X = dX + (-m) • X := by module
      have e2 : dY - m • Y = dY + (-m) • Y := by module
      simp only [hXt, hYt]
      rw [Phi_add, Phi_smul, e1, e2, Phi_add, Phi_smul]; ring
    have fac : ∀ τ, -t2 ≤ τ → τ ≤ t1 → ∀ f, ∃ c : ℝ, 0 ≤ c ∧ Phi (Xt τ) (Yt τ) f = c * Phi X Y f ∧
        (f ∈ N → c = 1 + τ * (r f - m)) := by
      intro τ h1 h2 f
      by_cases h : Phi X Y f = 0
      · refine ⟨0, le_rfl, ?_, fun hf => absurd h (mem_filter.mp hf).2⟩
        rw [form, h, K f h]; ring
      have hf : f ∈ N := mem_filter.mpr ⟨mem_univ _, h⟩
      refine ⟨1 + τ * (r f - m), ?_, by rw [form, Dform f hf]; ring, fun _ => rfl⟩
      have a := hmin f hf
      have b := hmax f hf
      have e1 : t1 * (m - r fl) = 1 := by rw [ht1]; field_simp
      have e2 : t2 * (r fh - m) = 1 := by rw [ht2]; field_simp
      rcases le_total 0 τ with c | c
      · nlinarith [mul_le_mul_of_nonneg_left (show r fl - m ≤ r f - m by linarith) c,
          mul_le_mul_of_nonneg_right h2 p1.le]
      · nlinarith [mul_le_mul_of_nonpos_left (show r f - m ≤ r fh - m by linarith) c,
          mul_le_mul_of_nonneg_right h1 p2.le]
    -- induction at an end point
    have endp : ∀ τ, -t2 ≤ τ → τ ≤ t1 → (∃ g ∈ N, 1 + τ * (r g - m) = 0) →
        V (Xt τ) + V (Yt τ) ≤ V (Xt τ + Yt τ) := by
      intro τ h1 h2 ⟨g, hg, g0⟩
      have sub : univ.filter (fun f => Phi (Xt τ) (Yt τ) f ≠ 0) ⊆ N.erase g := by
        intro f hf
        have hne := (mem_filter.mp hf).2
        obtain ⟨c, _, e, e'⟩ := fac τ h1 h2 f
        have fN : f ∈ N := mem_filter.mpr ⟨mem_univ _, fun h => hne (by rw [e, h, mul_zero])⟩
        refine mem_erase.mpr ⟨fun fg => hne ?_, fN⟩
        rw [e, e' fN, fg, g0, zero_mul]
      refine ih _ ?_ (Xt τ) (Yt τ) rfl ?_
      · rw [← hk]
        exact lt_of_le_of_lt (card_le_card sub) (card_erase_lt_of_mem hg)
      · intro u v
        obtain ⟨c, c0, e, _⟩ := fac τ h1 h2 (0, .inr (u, v))
        obtain ⟨d, d0, e', _⟩ := fac τ h1 h2 (1, .inr (u, v))
        simp [Phi] at e e'
        have h0 : 0 ≤ (X u - X v) * (-Y u - -Y v) := hAC u v
        show 0 ≤ (Xt τ u - Xt τ v) * (-Yt τ u - -Yt τ v)
        rw [show -Yt τ u - -Yt τ v = -(Yt τ u - Yt τ v) by ring, e, e']
        nlinarith [mul_nonneg (mul_nonneg c0 d0) h0]
    have b1 : -t2 ≤ t1 := by linarith
    have E1 := endp t1 b1 le_rfl ⟨fl, hfl, by rw [ht1]; field_simp; ring⟩
    have E2 := endp (-t2) le_rfl b1 ⟨fh, hfh, by rw [ht2]; field_simp; ring⟩
    set a := t2 / (t1 + t2) with ha
    set b := t1 / (t1 + t2) with hb
    have a0 : 0 ≤ a := by rw [ha]; positivity
    have b0 : 0 ≤ b := by rw [hb]; positivity
    have ab : a + b = 1 := by rw [ha, hb]; field_simp; ring
    have abt : a * t1 + b * (-t2) = 0 := by rw [ha, hb]; field_simp; ring
    have mid : ∀ (k : Fin 3), (∀ τ u, ![Xt τ, Yt τ, Xt τ + Yt τ] k u
          = ![X, Y, X + Y] k u + τ * (![dX - m • X, dY - m • Y,
              (dX - m • X) + (dY - m • Y)] k u)) →
        V (![X, Y, X + Y] k) = a * V (![Xt t1, Yt t1, Xt t1 + Yt t1] k)
          + b * V (![Xt (-t2), Yt (-t2), Xt (-t2) + Yt (-t2)] k) := by
      intro k lin
      set P := ![Xt t1, Yt t1, Xt t1 + Yt t1] k with hP
      set Q := ![Xt (-t2), Yt (-t2), Xt (-t2) + Yt (-t2)] k with hQ
      have e : ![X, Y, X + Y] k = a • P + b • Q := by
        funext u
        rw [hP, hQ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, lin, lin]
        simp only [smul_eq_mul]
        linear_combination (-(![X, Y, X + Y] k u)) * ab
          - (![dX - m • X, dY - m • Y, (dX - m • X) + (dY - m • Y)] k u) * abt
      have sg : ∀ u, 0 ≤ P u * Q u := by
        intro u
        obtain ⟨c, c0, e1, _⟩ := fac t1 b1 le_rfl (k, .inl u)
        obtain ⟨d, d0, e2, _⟩ := fac (-t2) le_rfl b1 (k, .inl u)
        have h1 : P u = c * ![X, Y, X + Y] k u := e1
        have h2 : Q u = d * ![X, Y, X + Y] k u := e2
        rw [h1, h2]
        nlinarith [mul_nonneg (mul_nonneg c0 d0) (mul_self_nonneg (![X, Y, X + Y] k u))]
      have cm : Comonotonic P Q := by
        intro u v
        obtain ⟨c, c0, e1, _⟩ := fac t1 b1 le_rfl (k, .inr (u, v))
        obtain ⟨d, d0, e2, _⟩ := fac (-t2) le_rfl b1 (k, .inr (u, v))
        have h1 : P u - P v = c * (![X, Y, X + Y] k u - ![X, Y, X + Y] k v) := e1
        have h2 : Q u - Q v = d * (![X, Y, X + Y] k u - ![X, Y, X + Y] k v) := e2
        rw [h1, h2]
        nlinarith [mul_nonneg (mul_nonneg c0 d0)
          (mul_self_nonneg (![X, Y, X + Y] k u - ![X, Y, X + Y] k v))]
      rw [e, Vadd, Vhom a a0, Vhom b b0]
      · intro u v
        simp only [Pi.smul_apply, smul_eq_mul]
        nlinarith [mul_nonneg (mul_nonneg a0 b0) (cm u v)]
      · intro u
        simp only [Pi.smul_apply, smul_eq_mul]
        nlinarith [mul_nonneg (mul_nonneg a0 b0) (sg u)]
    have m0 := mid 0 (fun τ u => by simp [hXt])
    have m1 := mid 1 (fun τ u => by simp [hYt])
    have m2 := mid 2 (fun τ u => by simp [hXt, hYt]; ring)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at m0 m1 m2
    rw [m0, m1, m2]
    nlinarith [mul_le_mul_of_nonneg_left E1 a0, mul_le_mul_of_nonneg_left E2 b0]

lemma PT_hom (hvp : vp ∅ = 0) (hvm : vm ∅ = 0) (c : ℝ) (hc : 0 ≤ c) (P : S → ℝ) :
    PT vp vm lam (c • P) = c * PT vp vm lam P := by
  rcases hc.lt_or_eq with h | h
  · unfold PT
    have e1 : (fun s => max ((c • P) s) 0) = fun s => c * max (P s) 0 := by
      funext s; rw [mul_max_of_nonneg _ _ hc, mul_zero]; rfl
    have e2 : (fun s => max (-(c • P) s) 0) = fun s => c * max (-P s) 0 := by
      funext s; rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_neg]; rfl
    rw [e1, e2, choquet_smul vp hvp _ c h, choquet_smul vm hvm _ c h]; ring
  · subst h
    have e : (0:ℝ) • P = (0:ℝ) • P + (0:ℝ) • P := by simp
    have := PT_add (lam := lam) hvp hvm ((0:ℝ) • P) ((0:ℝ) • P) (fun s t => by simp) (fun s => by simp)
    rw [← e] at this; rw [zero_mul]; linarith

lemma choquet_smul_game (W : Finset S → ℝ) (X : S → ℝ) (c : ℝ) :
    choquet (fun A => c * W A) X = c * choquet W X := by
  unfold choquet
  simp only [← mul_sub, integral_const_mul]; ring

lemma conj_conj' (v : Finset S → ℝ) : conj (conj v) = v := by
  funext A; unfold conj; rw [compl_compl']; ring

lemma choquet_le_nonpos (W U : Finset S → ℝ) (hW : W ∅ = 0) (hU : U ∅ = 0) (Y : S → ℝ)
    (hY : ∀ s, Y s ≤ 0) (h : ∀ A, W A - W univ ≤ U A - U univ) : choquet W Y ≤ choquet U Y := by
  obtain ⟨a, b, a0, _, ha, _, _, _⟩ := choquet_bounds Y
  rw [choquet_eq_interval W hW Y a 0 ha hY, choquet_eq_interval U hU Y a 0 ha hY]
  have := intervalIntegral.integral_mono_on a0.le
    (ii_upper W Y a 0) ((ii_upper U Y a 0).add (intervalIntegrable_const (c := W univ - U univ)))
    (fun t _ => show W (upper Y t) ≤ U (upper Y t) + (W univ - U univ) by
      have := h (upper Y t); linarith)
  rw [intervalIntegral.integral_add (ii_upper U Y a 0) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at this
  nlinarith

lemma choquet_le_nonneg (W U : Finset S → ℝ) (hW : W ∅ = 0) (hU : U ∅ = 0) (Y : S → ℝ)
    (hY : ∀ s, 0 ≤ Y s) (h : ∀ A, W A ≤ U A) : choquet W Y ≤ choquet U Y := by
  obtain ⟨_, b, _, b0, _, hb, _, _⟩ := choquet_bounds Y
  have ha : ∀ s, (-1:ℝ) < Y s := fun s => by linarith [hY s]
  have split : ∀ W : Finset S → ℝ, W ∅ = 0 → choquet W Y = ∫ t in (0:ℝ)..b, W (upper Y t) := by
    intro W hW
    rw [choquet_eq_interval W hW Y (-1) b ha hb,
      ← intervalIntegral.integral_add_adjacent_intervals (ii_upper W Y (-1) 0) (ii_upper W Y 0 b),
      integral_const_of_Ioo (w := W univ) (by norm_num : (-1:ℝ) ≤ 0) (fun t ht => by
        have : upper Y t = univ := by
          ext s; simp only [upper, mem_filter, mem_univ, true_and, iff_true]
          linarith [ht.2, hY s]
        rw [this])]
    ring
  rw [split W hW, split U hU]
  exact intervalIntegral.integral_mono_on b0.le (ii_upper W Y 0 b) (ii_upper U Y 0 b)
    (fun t _ => h _)

/-- **(A) ⇒ (B)** -/
theorem suff (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
    (hA : CondA vp vm lam) : ACSuperadditive (PT vp vm lam) := by
  obtain ⟨pc1, pc2, ha, hb⟩ := hA
  set γ : Finset S → ℝ := fun A => lam * conj vm A with hγ
  have cj := conj_isCapacity hvm
  have γ0 : γ ∅ = 0 := by simp only [hγ, cj.empty, mul_zero]
  have γpc : PseudoConvex γ := by
    intro A B hAB
    obtain ⟨h1, h2⟩ := pc2 A B hAB
    simp only [hγ, ← mul_sub]
    exact ⟨mul_le_mul_of_nonneg_left h1 hlam.le, mul_le_mul_of_nonneg_left h2 hlam.le⟩
  have neg : ∀ Y : S → ℝ, (∀ s, Y s ≤ 0) → PT vp vm lam Y = choquet γ Y := by
    intro Y hY
    have h1 := PT_eq_choquet cj Y
    rw [conj_conj', PT_nonpos cj.empty Y (fun s => -Y s) (fun s => by linarith [hY s])
      (fun s => by ring)] at h1
    rw [PT_nonpos hvp.empty Y (fun s => -Y s) (fun s => by linarith [hY s]) (fun s => by ring),
      hγ, choquet_smul_game, ← h1]
    ring
  have pos : ∀ Y : S → ℝ, (∀ s, 0 ≤ Y s) → PT vp vm lam Y = choquet vp Y :=
    fun Y hY => PT_nonneg hvm.empty Y hY
  have parts : ∀ X : S → ℝ, ∃ P N : S → ℝ, (∀ s, 0 ≤ P s) ∧ (∀ s, N s ≤ 0) ∧ X = P + N ∧
      Comonotonic P N ∧ (∀ s, 0 ≤ P s * N s) := by
    intro X
    refine ⟨fun s => max (X s) 0, fun s => min (X s) 0, fun s => le_max_right _ _,
      fun s => min_le_right _ _, funext fun s => ?_, fun s t => ?_, fun s => ?_⟩
    · simp [max_add_min]
    · rcases le_total (X s) (X t) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (max_le_max h le_rfl))
          (sub_nonpos.mpr (min_le_min h le_rfl))
      · exact mul_nonneg (sub_nonneg.mpr (max_le_max h le_rfl))
          (sub_nonneg.mpr (min_le_min h le_rfl))
    · rcases le_total (X s) 0 with h | h
      · simp [max_eq_right h]
      · simp [min_eq_right h]
  have le_vp : ∀ X, PT vp vm lam X ≤ choquet vp X := by
    intro X
    obtain ⟨P, N, hP, hN, rfl, hc, hs⟩ := parts X
    rw [PT_add hvp.empty hvm.empty P N hc hs, choquet_comono_add vp hvp.empty P N hc,
      pos P hP, neg N hN]
    refine add_le_add le_rfl (choquet_le_nonpos γ vp γ0 hvp.empty N hN (fun A => ?_))
    have h := ha (univ \ A)
    rw [compl_compl'] at h
    have e : γ univ = lam := by
      simp only [hγ, cj.univ, mul_one]
    rw [e, hvp.univ]
    simp only [hγ, conj]; nlinarith
  have le_γ : ∀ X, PT vp vm lam X ≤ choquet γ X := by
    intro X
    obtain ⟨P, N, hP, hN, rfl, hc, hs⟩ := parts X
    rw [PT_add hvp.empty hvm.empty P N hc hs, choquet_comono_add γ γ0 P N hc, pos P hP, neg N hN]
    exact add_le_add (choquet_le_nonneg vp γ hvp.empty γ0 P hP (fun A => hb A)) le_rfl
  refine reduce_one_sign _ (PT_add hvp.empty hvm.empty) (PT_hom hvp.empty hvm.empty) ?_
  rintro X Y hAC (h | h)
  · rw [pos (X + Y) h]
    exact (add_le_add (le_vp X) (le_vp Y)).trans
      (pseudoConvex_AC_superadditive vp hvp.empty pc1 X Y hAC)
  · rw [neg (X + Y) h]
    exact (add_le_add (le_γ X) (le_γ Y)).trans
      (pseudoConvex_AC_superadditive γ γ0 γpc X Y hAC)

/-- AC superadditivity implies AC convexity -/
lemma acs_convex (hvp : vp ∅ = 0) (hvm : vm ∅ = 0) (h : ACSuperadditive (PT vp vm lam)) :
    ACConvex (PT vp vm lam) := by
  intro X Y hAC heq α h0 h1
  have h2 := h (α • X) ((1 - α) • Y) (ac_smul X Y hAC α (1 - α) h0.le (by linarith))
  rw [PT_hom hvp hvm α h0.le, PT_hom hvp hvm (1 - α) (by linarith), ← heq] at h2
  have e : α • X + (1 - α) • Y = fun s => α * X s + (1 - α) * Y s := rfl
  rw [e] at h2; linarith

/-- **(A) ⇔ (B)** -/
theorem A_iff_B (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam) :
    CondA vp vm lam ↔ ACSuperadditive (PT vp vm lam) := by
  refine ⟨suff hvp hvm hlam, fun h => ?_⟩
  have hc := acs_convex hvp.empty hvm.empty h
  exact ⟨nec_i hvp hvm hc, nec_ii hvp hvm hlam hc, acs_iii hvp hvm h⟩

/-- (A) implies (C) -/
theorem A_imp_C (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
    (h : CondA vp vm lam) : ACConvex (PT vp vm lam) :=
  acs_convex hvp.empty hvm.empty (suff hvp hvm hlam h)

/-- condition (iii) contains `λ ≥ 1` -/
lemma condIII_one_le (hvp : IsCapacity vp) (hvm : IsCapacity vm) (h : CondIII vp vm lam) :
    1 ≤ lam := by
  have := h.1 univ
  rw [sdiff_self, Finset.bot_eq_empty, hvp.empty, hvm.univ] at this; linarith

/-- necessity theorem (4): full (i)-(iii) under positivity and `n ≥ 2` -/
theorem nec_four (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
    (hV : ACConvex (PT vp vm lam)) (hn : 2 ≤ Fintype.card S)
    (pp : ∀ s, 0 < vp {s}) (pm : ∀ s, 0 < vm {s}) : CondA vp vm lam ∧ 1 ≤ lam := by
  have posm : ∀ (v : Finset S → ℝ), IsCapacity v → (∀ s, 0 < v {s}) → ∀ B, B ≠ univ →
      0 < v (univ \ B) := by
    intro v hv p B hB
    obtain ⟨s, hs⟩ : ∃ s, s ∉ B := by
      by_contra c; push Not at c; exact hB (eq_univ_of_forall c)
    exact lt_of_lt_of_le (p s) (hv.mono _ _ (by simpa using hs))
  have l1 : 1 ≤ lam := by
    obtain ⟨s, t, hst⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card S by omega)
    refine cor634_1 hvp hvm hlam hV {s} (pp s) (posm vm hvm pm {s} (fun h => hst ?_))
    have : t ∈ ({s} : Finset S) := h ▸ mem_univ t
    exact (mem_singleton.mp this).symm
  refine ⟨⟨nec_i hvp hvm hV, nec_ii hvp hvm hlam hV, fun B => ?_, fun A => ?_⟩, l1⟩
  · by_cases hB : B = univ
    · rw [hB, sdiff_self, Finset.bot_eq_empty, hvp.empty, hvm.univ]; linarith
    · exact nec_iii_a hvp hvm hlam hV B (posm vp hvp pp B hB)
  · by_cases hA : A = univ
    · rw [hA, sdiff_self, Finset.bot_eq_empty, hvm.empty, hvp.univ]; linarith
    · exact nec_iii_b hvp hvm hlam hV A (posm vm hvm pm A hA)

/-- the three conditions are equivalent under positivity and `n ≥ 2` -/
theorem three_equiv (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
    (hn : 2 ≤ Fintype.card S) (pp : ∀ s, 0 < vp {s}) (pm : ∀ s, 0 < vm {s}) :
    (CondA vp vm lam ↔ ACSuperadditive (PT vp vm lam)) ∧
    (CondA vp vm lam ↔ ACConvex (PT vp vm lam)) :=
  ⟨A_iff_B hvp hvm hlam,
    A_imp_C hvp hvm hlam, fun h => (nec_four hvp hvm hlam h hn pp pm).1⟩

/-- **sharp loss-aversion threshold** -/
theorem lambda_threshold (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
    (pc1 : PseudoConvex vp) (pc2 : PseudoConvex (conj vm)) :
    ACSuperadditive (PT vp vm lam) ↔ LamStar vp vm ≤ (lam : EReal) := by
  rw [lamStar_le_iff hvp hvm hlam, ← A_iff_B hvp hvm hlam]
  exact ⟨fun h => h.2.2, fun h => ⟨pc1, pc2, h⟩⟩

end Suff
end LPF

namespace LPF.NonConc

noncomputable def wp : ℕ → ℝ
  | 0 => 0 | 1 => 1/7 | 2 => 4/7 | _ => 1
noncomputable def wm : ℕ → ℝ
  | 0 => 0 | 1 => 1/2 | 2 => 3/4 | _ => 1
noncomputable def vp (A : Finset (Fin 3)) : ℝ := wp A.card
noncomputable def vm (A : Finset (Fin 3)) : ℝ := wm A.card
noncomputable def lam : ℝ := 8/7

lemma card_le3 (A : Finset (Fin 3)) : A.card ≤ 3 := by
  simpa using card_le_univ A

lemma cap_of (w : ℕ → ℝ) (h0 : w 0 = 0) (h3 : w 3 = 1) (h01 : w 0 ≤ w 1) (h12 : w 1 ≤ w 2)
    (h23 : w 2 ≤ w 3) : IsCapacity (fun A : Finset (Fin 3) => w A.card) where
  empty := by simpa using h0
  univ := by simpa using h3
  mono A B h := by
    have a := card_le_card h
    have b := card_le3 B
    have : ∀ i j : ℕ, i ≤ j → j ≤ 3 → w i ≤ w j := by
      intro i j h1 h2
      interval_cases j <;> interval_cases i <;> linarith
    exact this _ _ a b

lemma vp_cap : IsCapacity vp :=
  cap_of wp rfl rfl (by norm_num [wp]) (by norm_num [wp]) (by norm_num [wp])
lemma vm_cap : IsCapacity vm :=
  cap_of wm rfl rfl (by norm_num [wm]) (by norm_num [wm]) (by norm_num [wm])

/-- pseudo-convexity of a symmetric game, in terms of cardinalities -/
lemma pc_of (w : ℕ → ℝ) (h : ∀ i j : ℕ, i + j ≤ 3 →
    w i ≤ w (i + j) - w j ∧ w (i + j) - w j ≤ w 3 - w (3 - i)) :
    PseudoConvex (fun A : Finset (Fin 3) => w A.card) := by
  intro A B hAB
  have u := card_union_of_disjoint hAB
  have c : (univ \ A).card = 3 - A.card := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
  have := h A.card B.card (u ▸ card_le3 _)
  simp only [u, c, card_univ, Fintype.card_fin]
  exact this

lemma vp_pc : PseudoConvex vp := pc_of wp (fun i j h => by
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 - i := by omega
  interval_cases i <;> interval_cases j <;> norm_num [wp])

lemma conj_vm : conj vm = fun A => (fun k => 1 - wm (3 - k)) A.card := by
  funext A
  have c : (univ \ A).card = 3 - A.card := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
  simp only [conj, vm, c]

lemma vm_pc : PseudoConvex (conj vm) := by
  rw [conj_vm]
  exact pc_of (fun k => 1 - wm (3 - k)) (fun i j h => by
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 - i := by omega
    interval_cases i <;> interval_cases j <;> norm_num [wm])

lemma cIII : CondIII vp vm lam := by
  have c : ∀ A : Finset (Fin 3), (univ \ A).card = 3 - A.card := fun A => by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
  constructor <;> intro A <;> have h := card_le3 A <;> simp only [vp, vm, c, lam] <;>
    generalize A.card = k at h ⊢ <;> interval_cases k <;> norm_num [wp, wm]

lemma condA : CondA vp vm lam := ⟨vp_pc, vm_pc, cIII⟩

/-- `Λ* = 8/7` -/
theorem lamStar_eq : LamStar vp vm = ((8/7 : ℝ) : EReal) := by
  refine le_antisymm ((lamStar_le_iff vp_cap vm_cap (by norm_num : (0:ℝ) < 8/7)).mpr cIII) ?_
  have l1 := one_le_lamStar vp_cap vm_cap
  by_contra h
  rw [not_le] at h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, LamStar vp vm = (r : EReal) := by
    refine ⟨(LamStar vp vm).toReal, (EReal.coe_toReal (ne_top_of_lt h) ?_).symm⟩
    intro c; rw [c] at l1
    exact absurd l1 (not_le.mpr (EReal.bot_lt_coe 1))
  rw [hr] at h l1
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast l1
  have r2 : r < 8/7 := by exact_mod_cast h
  have := ((lamStar_le_iff vp_cap vm_cap (by linarith : 0 < r)).mp hr.le).2 {0, 1}
  have e : (univ \ {0, 1} : Finset (Fin 3)) = {2} := by decide
  have a : vp {0, 1} = 4/7 := by simp [vp, wp]
  have b : vm {2} = 1/2 := by simp [vm, wm]
  rw [e, a, b] at this; linarith

/-- (i)-(iii), `Λ* = λ`, hence superadditivity on all anticomonotonic pairs -/
theorem main : IsCapacity vp ∧ IsCapacity vm ∧ CondA vp vm lam ∧
    LamStar vp vm = (lam : EReal) ∧ ACSuperadditive (PT vp vm lam) :=
  ⟨vp_cap, vm_cap, condA, lamStar_eq, suff vp_cap vm_cap (by norm_num [lam]) condA⟩

/-- `λ conj v- - v+` is not monotone -/
theorem not_monotone : ¬ ∀ A B : Finset (Fin 3), A ⊆ B →
    lam * conj vm A - vp A ≤ lam * conj vm B - vp B := by
  intro h
  have := h {0} {0, 1} (by decide)
  have e1 : (univ \ {0} : Finset (Fin 3)) = {1, 2} := by decide
  have e2 : (univ \ {0, 1} : Finset (Fin 3)) = {2} := by decide
  simp only [conj, e1, e2] at this
  norm_num [vp, vm, wp, wm, lam] at this

/-! ### the Choquet integral of a symmetric game -/

noncomputable def lo (f : Fin 3 → ℝ) := min (f 0) (min (f 1) (f 2))
noncomputable def hi (f : Fin 3 → ℝ) := max (f 0) (max (f 1) (f 2))
noncomputable def formula (w : ℕ → ℝ) (f : Fin 3 → ℝ) : ℝ :=
  lo f * w 3 + ((f 0 + f 1 + f 2 - lo f - hi f) - lo f) * w 2
    + (hi f - (f 0 + f 1 + f 2 - lo f - hi f)) * w 1

lemma sym_choquet (w : ℕ → ℝ) (h0 : w 0 = 0) (f : Fin 3 → ℝ) :
    choquet (fun A : Finset (Fin 3) => w A.card) f = formula w f := by
  set σ := Tuple.sort f with hσ
  have hm : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have r := choquet_relabel (σ : Fin 3 ≃ Fin 3) (fun A : Finset (Fin 3) => w A.card) f
  simp only [card_map] at r
  rw [← r, choquet_mono_formula (n := 2) _ (by simpa using h0) _ hm]
  have c1 : (Finset.Ici (1 : Fin 3)).card = 2 := by decide
  have c2 : (Finset.Ici (2 : Fin 3)).card = 1 := by decide
  rw [Fin.sum_univ_two]
  have s1 : (0 : Fin 2).succ = 1 := rfl
  have s2 : (1 : Fin 2).succ = 2 := rfl
  have k1 : (0 : Fin 2).castSucc = 0 := rfl
  have k2 : (1 : Fin 2).castSucc = 1 := rfl
  rw [s1, s2, k1, k2, c1, c2, card_univ, Fintype.card_fin]
  have sum : (f ∘ σ) 0 + (f ∘ σ) 1 + (f ∘ σ) 2 = f 0 + f 1 + f 2 := by
    have := Equiv.sum_comp σ f
    simpa [Fin.sum_univ_three] using this
  have a : lo f = (f ∘ σ) 0 := by
    apply le_antisymm
    · have : ∀ i, lo f ≤ f i := by
        intro i; fin_cases i <;> simp [lo]
      exact this _
    · have : ∀ i, (f ∘ σ) 0 ≤ f i := by
        intro i
        have := hm (Fin.zero_le (σ.symm i))
        simpa using this
      exact le_min (this 0) (le_min (this 1) (this 2))
  have b : hi f = (f ∘ σ) 2 := by
    apply le_antisymm
    · have : ∀ i, f i ≤ (f ∘ σ) 2 := by
        intro i
        have := hm (Fin.le_last (σ.symm i))
        simpa using this
      exact max_le (this 0) (max_le (this 1) (this 2))
    · have : ∀ i, f i ≤ hi f := by
        intro i; fin_cases i <;> simp [hi]
      exact this _
  unfold formula
  rw [a, b, ← sum]; ring

lemma PT_formula (l : ℝ) (f : Fin 3 → ℝ) : PT vp vm l f
    = formula wp (fun s => max (f s) 0) - l * formula wm (fun s => max (-f s) 0) := by
  unfold PT vp vm
  rw [sym_choquet wp rfl, sym_choquet wm rfl]

/-- `V(-1,t,1) = -4/7, -3/7, -3/14` at `t = -1/2, 0, 1/2`; not concave on the comonotonic cone -/
theorem not_concave :
    PT vp vm lam ![-1, -1/2, 1] = -(4/7) ∧ PT vp vm lam ![-1, 0, 1] = -(3/7) ∧
    PT vp vm lam ![-1, 1/2, 1] = -(3/14) ∧
    Comonotonic (![-1, -1/2, 1] : Fin 3 → ℝ) ![-1, 1/2, 1] ∧
    PT vp vm lam (fun s => 1/2 * (![-1, -1/2, 1] : Fin 3 → ℝ) s + 1/2 * (![-1, 1/2, 1] : Fin 3 → ℝ) s)
      < 1/2 * PT vp vm lam ![-1, -1/2, 1] + 1/2 * PT vp vm lam ![-1, 1/2, 1] := by
  have a : PT vp vm lam ![-1, -1/2, 1] = -(4/7) := by
    rw [PT_formula]; norm_num [formula, lo, hi, wp, wm, lam, Matrix.cons_val_two]
  have b : PT vp vm lam ![-1, 0, 1] = -(3/7) := by
    rw [PT_formula]; norm_num [formula, lo, hi, wp, wm, lam, Matrix.cons_val_two]
  have c : PT vp vm lam ![-1, 1/2, 1] = -(3/14) := by
    rw [PT_formula]; norm_num [formula, lo, hi, wp, wm, lam, Matrix.cons_val_two]
  refine ⟨a, b, c, fun s t => ?_, ?_⟩
  · fin_cases s <;> fin_cases t <;> norm_num
  · have e : (fun s => 1/2 * (![-1, -1/2, 1] : Fin 3 → ℝ) s + 1/2 * (![-1, 1/2, 1] : Fin 3 → ℝ) s)
        = ![-1, 0, 1] := by
      funext s; fin_cases s <;> norm_num
    rw [e, a, b, c]; norm_num

/-! ### the grid counts

An act with values in `{-3,…,3}` is coded by `x : Fin 7 × Fin 7 × Fin 7` (value = code - 3).
Everything below is natural-number arithmetic, checked by the kernel. -/

abbrev G := Fin 7 × Fin 7 × Fin 7

def act (x : G) : Fin 3 → ℝ := ![(x.1.val : ℝ) - 3, (x.2.1.val : ℝ) - 3, (x.2.2.val : ℝ) - 3]

def srt (W1 W2 W3 a b c : ℕ) : ℕ :=
  let l := min a (min b c)
  let h := max a (max b c)
  let m := a + b + c - l - h
  l * W3 + (m - l) * W2 + (h - m) * W1

def nac (a b c d : ℕ) : Bool := !((Nat.blt a b && Nat.blt c d) || (Nat.blt b a && Nat.blt d c))

def isAC (x0 x1 x2 y0 y1 y2 : ℕ) : Bool :=
  nac x0 x1 y0 y1 && nac x0 x2 y0 y2 && nac x1 x2 y1 y2

/-- violation of superadditivity at `λ = 793/700 = 8/7 - 1/100` (both sides times 2800) -/
def viol (x0 x1 x2 y0 y1 y2 : ℕ) : Bool :=
  let p := srt 1 4 7 (x0 + y0 - 6) (x1 + y1 - 6) (x2 + y2 - 6)
  let n := srt 2 3 4 (6 - (x0 + y0)) (6 - (x1 + y1)) (6 - (x2 + y2))
  let px := srt 1 4 7 (x0 - 3) (x1 - 3) (x2 - 3)
  let py := srt 1 4 7 (y0 - 3) (y1 - 3) (y2 - 3)
  let nx := srt 2 3 4 (3 - x0) (3 - x1) (3 - x2)
  let ny := srt 2 3 4 (3 - y0) (3 - y1) (3 - y2)
  Nat.blt (400 * p + 793 * (nx + ny)) (793 * n + 400 * (px + py))

def l7 : List ℕ := [0, 1, 2, 3, 4, 5, 6]

def tally (f : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  l7.foldr (fun a s => l7.foldr (fun b t => l7.foldr (fun c u => f a b c + u) t) s) 0

def cA (x0 x1 : ℕ) : ℕ :=
  l7.foldr (fun x2 s => tally (fun y0 y1 y2 => cond (isAC x0 x1 x2 y0 y1 y2) 1 0) + s) 0
def cV (x0 x1 : ℕ) : ℕ :=
  l7.foldr (fun x2 s => tally (fun y0 y1 y2 =>
    cond (isAC x0 x1 x2 y0 y1 y2 && viol x0 x1 x2 y0 y1 y2) 1 0) + s) 0
theorem ch_0_0 : cA 0 0 = 1183 ∧ cV 0 0 = 48 := by decide +kernel
theorem ch_0_1 : cA 0 1 = 700 ∧ cV 0 1 = 8 := by decide +kernel
theorem ch_0_2 : cA 0 2 = 700 ∧ cV 0 2 = 4 := by decide +kernel
theorem ch_0_3 : cA 0 3 = 700 ∧ cV 0 3 = 6 := by decide +kernel
theorem ch_0_4 : cA 0 4 = 700 ∧ cV 0 4 = 11 := by decide +kernel
theorem ch_0_5 : cA 0 5 = 700 ∧ cV 0 5 = 12 := by decide +kernel
theorem ch_0_6 : cA 0 6 = 700 ∧ cV 0 6 = 12 := by decide +kernel
theorem ch_1_0 : cA 1 0 = 700 ∧ cV 1 0 = 8 := by decide +kernel
theorem ch_1_1 : cA 1 1 = 1183 ∧ cV 1 1 = 72 := by decide +kernel
theorem ch_1_2 : cA 1 2 = 700 ∧ cV 1 2 = 4 := by decide +kernel
theorem ch_1_3 : cA 1 3 = 700 ∧ cV 1 3 = 6 := by decide +kernel
theorem ch_1_4 : cA 1 4 = 700 ∧ cV 1 4 = 11 := by decide +kernel
theorem ch_1_5 : cA 1 5 = 700 ∧ cV 1 5 = 12 := by decide +kernel
theorem ch_1_6 : cA 1 6 = 700 ∧ cV 1 6 = 12 := by decide +kernel
theorem ch_2_0 : cA 2 0 = 700 ∧ cV 2 0 = 4 := by decide +kernel
theorem ch_2_1 : cA 2 1 = 700 ∧ cV 2 1 = 4 := by decide +kernel
theorem ch_2_2 : cA 2 2 = 1183 ∧ cV 2 2 = 120 := by decide +kernel
theorem ch_2_3 : cA 2 3 = 700 ∧ cV 2 3 = 5 := by decide +kernel
theorem ch_2_4 : cA 2 4 = 700 ∧ cV 2 4 = 10 := by decide +kernel
theorem ch_2_5 : cA 2 5 = 700 ∧ cV 2 5 = 11 := by decide +kernel
theorem ch_2_6 : cA 2 6 = 700 ∧ cV 2 6 = 11 := by decide +kernel
theorem ch_3_0 : cA 3 0 = 700 ∧ cV 3 0 = 6 := by decide +kernel
theorem ch_3_1 : cA 3 1 = 700 ∧ cV 3 1 = 6 := by decide +kernel
theorem ch_3_2 : cA 3 2 = 700 ∧ cV 3 2 = 5 := by decide +kernel
theorem ch_3_3 : cA 3 3 = 1183 ∧ cV 3 3 = 0 := by decide +kernel
theorem ch_3_4 : cA 3 4 = 700 ∧ cV 3 4 = 5 := by decide +kernel
theorem ch_3_5 : cA 3 5 = 700 ∧ cV 3 5 = 6 := by decide +kernel
theorem ch_3_6 : cA 3 6 = 700 ∧ cV 3 6 = 6 := by decide +kernel
theorem ch_4_0 : cA 4 0 = 700 ∧ cV 4 0 = 11 := by decide +kernel
theorem ch_4_1 : cA 4 1 = 700 ∧ cV 4 1 = 11 := by decide +kernel
theorem ch_4_2 : cA 4 2 = 700 ∧ cV 4 2 = 10 := by decide +kernel
theorem ch_4_3 : cA 4 3 = 700 ∧ cV 4 3 = 5 := by decide +kernel
theorem ch_4_4 : cA 4 4 = 1183 ∧ cV 4 4 = 120 := by decide +kernel
theorem ch_4_5 : cA 4 5 = 700 ∧ cV 4 5 = 4 := by decide +kernel
theorem ch_4_6 : cA 4 6 = 700 ∧ cV 4 6 = 4 := by decide +kernel
theorem ch_5_0 : cA 5 0 = 700 ∧ cV 5 0 = 12 := by decide +kernel
theorem ch_5_1 : cA 5 1 = 700 ∧ cV 5 1 = 12 := by decide +kernel
theorem ch_5_2 : cA 5 2 = 700 ∧ cV 5 2 = 11 := by decide +kernel
theorem ch_5_3 : cA 5 3 = 700 ∧ cV 5 3 = 6 := by decide +kernel
theorem ch_5_4 : cA 5 4 = 700 ∧ cV 5 4 = 4 := by decide +kernel
theorem ch_5_5 : cA 5 5 = 1183 ∧ cV 5 5 = 72 := by decide +kernel
theorem ch_5_6 : cA 5 6 = 700 ∧ cV 5 6 = 8 := by decide +kernel
theorem ch_6_0 : cA 6 0 = 700 ∧ cV 6 0 = 12 := by decide +kernel
theorem ch_6_1 : cA 6 1 = 700 ∧ cV 6 1 = 12 := by decide +kernel
theorem ch_6_2 : cA 6 2 = 700 ∧ cV 6 2 = 11 := by decide +kernel
theorem ch_6_3 : cA 6 3 = 700 ∧ cV 6 3 = 6 := by decide +kernel
theorem ch_6_4 : cA 6 4 = 700 ∧ cV 6 4 = 4 := by decide +kernel
theorem ch_6_5 : cA 6 5 = 700 ∧ cV 6 5 = 8 := by decide +kernel
theorem ch_6_6 : cA 6 6 = 1183 ∧ cV 6 6 = 48 := by decide +kernel

lemma sum7 (f : ℕ → ℕ) : ∑ i : Fin 7, f i.val = l7.foldr (fun a s => f a + s) 0 := by
  simp only [Fin.sum_univ_seven, l7, List.foldr_cons, List.foldr_nil]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_assoc, add_zero]
  rfl

lemma sumG (f : ℕ → ℕ → ℕ → ℕ) : ∑ y : G, f y.1.val y.2.1.val y.2.2.val = tally f := by
  have fl : ∀ (g : ℕ → ℕ) (t : ℕ), l7.foldr (fun c u => g c + u) t
      = (∑ i : Fin 7, g i.val) + t := by
    intro g t
    rw [sum7]; simp only [l7, List.foldr_cons, List.foldr_nil, add_zero, add_assoc]
  unfold tally
  simp only [fl, add_zero]
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl (fun a _ => Fintype.sum_prod_type _)

lemma count_eq (P : G → G → Prop) [∀ x y, Decidable (P x y)] (b : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (h : ∀ x y : G, P x y ↔ b x.1.val x.2.1.val x.2.2.val y.1.val y.2.1.val y.2.2.val = true) :
    (univ.filter (fun p : G × G => P p.1 p.2)).card
      = ∑ i : Fin 7, ∑ j : Fin 7, l7.foldr (fun x2 s => tally (fun y0 y1 y2 =>
          cond (b i.val j.val x2 y0 y1 y2) 1 0) + s) 0 := by
  rw [card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← sum7 (fun x2 => tally (fun y0 y1 y2 => cond (b i.val j.val x2 y0 y1 y2) 1 0))]
  refine sum_congr rfl (fun k _ => ?_)
  rw [← sumG]
  refine sum_congr rfl (fun y _ => ?_)
  by_cases c : P (i, j, k) y
  · rw [if_pos c, (h _ _).mp c]; rfl
  · rw [if_neg c]
    have := mt (h (i, j, k) y).mpr c
    rw [Bool.not_eq_true] at this
    rw [this]; rfl

def TA : List (List ℕ) := [[1183, 700, 700, 700, 700, 700, 700], [700, 1183, 700, 700, 700, 700, 700], [700, 700, 1183, 700, 700, 700, 700], [700, 700, 700, 1183, 700, 700, 700], [700, 700, 700, 700, 1183, 700, 700], [700, 700, 700, 700, 700, 1183, 700], [700, 700, 700, 700, 700, 700, 1183]]
def TV : List (List ℕ) := [[48, 8, 4, 6, 11, 12, 12], [8, 72, 4, 6, 11, 12, 12], [4, 4, 120, 5, 10, 11, 11], [6, 6, 5, 0, 5, 6, 6], [11, 11, 10, 5, 120, 4, 4], [12, 12, 11, 6, 4, 72, 8], [12, 12, 11, 6, 4, 8, 48]]

lemma chA (i j : Fin 7) : cA i.val j.val = (TA.getD i.val []).getD j.val 0 := by
  fin_cases i <;> fin_cases j
  · exact ch_0_0.1
  · exact ch_0_1.1
  · exact ch_0_2.1
  · exact ch_0_3.1
  · exact ch_0_4.1
  · exact ch_0_5.1
  · exact ch_0_6.1
  · exact ch_1_0.1
  · exact ch_1_1.1
  · exact ch_1_2.1
  · exact ch_1_3.1
  · exact ch_1_4.1
  · exact ch_1_5.1
  · exact ch_1_6.1
  · exact ch_2_0.1
  · exact ch_2_1.1
  · exact ch_2_2.1
  · exact ch_2_3.1
  · exact ch_2_4.1
  · exact ch_2_5.1
  · exact ch_2_6.1
  · exact ch_3_0.1
  · exact ch_3_1.1
  · exact ch_3_2.1
  · exact ch_3_3.1
  · exact ch_3_4.1
  · exact ch_3_5.1
  · exact ch_3_6.1
  · exact ch_4_0.1
  · exact ch_4_1.1
  · exact ch_4_2.1
  · exact ch_4_3.1
  · exact ch_4_4.1
  · exact ch_4_5.1
  · exact ch_4_6.1
  · exact ch_5_0.1
  · exact ch_5_1.1
  · exact ch_5_2.1
  · exact ch_5_3.1
  · exact ch_5_4.1
  · exact ch_5_5.1
  · exact ch_5_6.1
  · exact ch_6_0.1
  · exact ch_6_1.1
  · exact ch_6_2.1
  · exact ch_6_3.1
  · exact ch_6_4.1
  · exact ch_6_5.1
  · exact ch_6_6.1
lemma chV (i j : Fin 7) : cV i.val j.val = (TV.getD i.val []).getD j.val 0 := by
  fin_cases i <;> fin_cases j
  · exact ch_0_0.2
  · exact ch_0_1.2
  · exact ch_0_2.2
  · exact ch_0_3.2
  · exact ch_0_4.2
  · exact ch_0_5.2
  · exact ch_0_6.2
  · exact ch_1_0.2
  · exact ch_1_1.2
  · exact ch_1_2.2
  · exact ch_1_3.2
  · exact ch_1_4.2
  · exact ch_1_5.2
  · exact ch_1_6.2
  · exact ch_2_0.2
  · exact ch_2_1.2
  · exact ch_2_2.2
  · exact ch_2_3.2
  · exact ch_2_4.2
  · exact ch_2_5.2
  · exact ch_2_6.2
  · exact ch_3_0.2
  · exact ch_3_1.2
  · exact ch_3_2.2
  · exact ch_3_3.2
  · exact ch_3_4.2
  · exact ch_3_5.2
  · exact ch_3_6.2
  · exact ch_4_0.2
  · exact ch_4_1.2
  · exact ch_4_2.2
  · exact ch_4_3.2
  · exact ch_4_4.2
  · exact ch_4_5.2
  · exact ch_4_6.2
  · exact ch_5_0.2
  · exact ch_5_1.2
  · exact ch_5_2.2
  · exact ch_5_3.2
  · exact ch_5_4.2
  · exact ch_5_5.2
  · exact ch_5_6.2
  · exact ch_6_0.2
  · exact ch_6_1.2
  · exact ch_6_2.2
  · exact ch_6_3.2
  · exact ch_6_4.2
  · exact ch_6_5.2
  · exact ch_6_6.2

lemma nac_iff (a b c d : Fin 7) : nac a.val b.val c.val d.val = true ↔
    0 ≤ (((a.val : ℝ) - 3) - ((b.val : ℝ) - 3)) * (-((c.val : ℝ) - 3) - -((d.val : ℝ) - 3)) := by
  have e : (((a.val : ℝ) - 3) - ((b.val : ℝ) - 3)) * (-((c.val : ℝ) - 3) - -((d.val : ℝ) - 3))
      = ((((a.val : ℤ) - b.val) * ((d.val : ℤ) - c.val) : ℤ) : ℝ) := by push_cast; ring
  rw [e, Int.cast_nonneg_iff]
  clear e
  revert a b c d
  decide +kernel

lemma ac_iff (x y : G) : AntiComonotonic (act x) (act y)
    ↔ isAC x.1.val x.2.1.val x.2.2.val y.1.val y.2.1.val y.2.2.val = true := by
  unfold isAC
  rw [Bool.and_eq_true, Bool.and_eq_true, nac_iff, nac_iff, nac_iff]
  constructor
  · intro h
    exact ⟨⟨h 0 1, h 0 2⟩, h 1 2⟩
  · rintro ⟨⟨a, b⟩, c⟩ s t
    show 0 ≤ (act x s - act x t) * (-act y s - -act y t)
    fin_cases s <;> fin_cases t <;> simp [act] <;> nlinarith

lemma cast_srt (a b c : ℕ) (w : ℕ → ℝ) (W1 W2 W3 : ℕ) (K : ℝ) (h1 : w 1 * K = W1)
    (h2 : w 2 * K = W2) (h3 : w 3 * K = W3) (f : Fin 3 → ℝ) (f0 : f 0 = a) (f1 : f 1 = b)
    (f2 : f 2 = c) : formula w f * K = (srt W1 W2 W3 a b c : ℝ) := by
  have l : min a (min b c) ≤ a + b + c - min a (min b c) - max a (max b c) := by omega
  have h : max a (max b c) ≤ a + b + c - min a (min b c) := by omega
  have h' : min a (min b c) + max a (max b c) ≤ a + b + c := by omega
  have m : max a (max b c) ≤ a + b + c - min a (min b c) - max a (max b c) + 0
      ∨ a + b + c - min a (min b c) - max a (max b c) ≤ max a (max b c) := by omega
  have m' : a + b + c - min a (min b c) - max a (max b c) ≤ max a (max b c) := by omega
  unfold formula srt lo hi
  rw [f0, f1, f2]
  simp only []
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub l,
    Nat.cast_sub m', Nat.cast_sub (show max a (max b c) ≤ a + b + c - min a (min b c) from h),
    Nat.cast_sub (show min a (min b c) ≤ a + b + c by omega)]
  push_cast
  rw [← h1, ← h2, ← h3]; ring

lemma cpos (n k : ℕ) : max ((n : ℝ) - k) 0 = ((n - k : ℕ) : ℝ) := by
  rcases le_total k n with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

lemma viol_iff (x y : G) : (PT vp vm (8/7 - 1/100) (act x + act y)
      < PT vp vm (8/7 - 1/100) (act x) + PT vp vm (8/7 - 1/100) (act y))
    ↔ viol x.1.val x.2.1.val x.2.2.val y.1.val y.2.1.val y.2.2.val = true := by
  have P : ∀ (f : Fin 3 → ℝ) (a b c d e g : ℕ),
      (∀ s, max (f s) 0 = ![(a:ℝ), b, c] s) → (∀ s, max (-f s) 0 = ![(d:ℝ), e, g] s) →
      PT vp vm (8/7 - 1/100) f * 2800
        = 400 * (srt 1 4 7 a b c : ℝ) - 793 * (srt 2 3 4 d e g : ℝ) := by
    intro f a b c d e g h1 h2
    rw [PT_formula, funext h1, funext h2]
    have p := cast_srt a b c wp 1 4 7 7 (by norm_num [wp]) (by norm_num [wp]) (by norm_num [wp])
      ![(a:ℝ), b, c] rfl rfl rfl
    have q := cast_srt d e g wm 2 3 4 4 (by norm_num [wm]) (by norm_num [wm]) (by norm_num [wm])
      ![(d:ℝ), e, g] rfl rfl rfl
    rw [← p, ← q]; ring
  have one : ∀ z : G, PT vp vm (8/7 - 1/100) (act z) * 2800
      = 400 * (srt 1 4 7 (z.1.val - 3) (z.2.1.val - 3) (z.2.2.val - 3) : ℝ)
        - 793 * (srt 2 3 4 (3 - z.1.val) (3 - z.2.1.val) (3 - z.2.2.val) : ℝ) := by
    intro z
    refine P _ _ _ _ _ _ _ (fun s => ?_) (fun s => ?_)
    · fin_cases s <;> exact cpos _ 3
    · have : ∀ n : ℕ, max (-((n : ℝ) - 3)) 0 = ((3 - n : ℕ) : ℝ) := by
        intro n; rw [neg_sub]; exact_mod_cast cpos 3 n
      fin_cases s <;> exact this _
  have two : PT vp vm (8/7 - 1/100) (act x + act y) * 2800
      = 400 * (srt 1 4 7 (x.1.val + y.1.val - 6) (x.2.1.val + y.2.1.val - 6)
          (x.2.2.val + y.2.2.val - 6) : ℝ)
        - 793 * (srt 2 3 4 (6 - (x.1.val + y.1.val)) (6 - (x.2.1.val + y.2.1.val))
          (6 - (x.2.2.val + y.2.2.val)) : ℝ) := by
    refine P _ _ _ _ _ _ _ (fun s => ?_) (fun s => ?_)
    · have : ∀ n m : ℕ, max (((n:ℝ) - 3) + ((m:ℝ) - 3)) 0 = ((n + m - 6 : ℕ) : ℝ) := by
        intro n m; rw [← cpos]; push_cast; ring_nf
      fin_cases s <;> exact this _ _
    · have : ∀ n m : ℕ, max (-(((n:ℝ) - 3) + ((m:ℝ) - 3))) 0 = ((6 - (n + m) : ℕ) : ℝ) := by
        intro n m
        have := cpos 6 (n + m)
        push_cast at this ⊢; rw [← this]; ring_nf
      fin_cases s <;> exact this _ _
  unfold viol
  rw [Nat.blt_eq, ← Nat.cast_lt (α := ℝ)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have a := one x
  have b := one y
  constructor <;> intro h <;> linarith

open scoped Classical in
/-- **the two counts** -/
theorem counts :
    (univ.filter (fun p : G × G => AntiComonotonic (act p.1) (act p.2))).card = 37681 ∧
    (univ.filter (fun p : G × G => AntiComonotonic (act p.1) (act p.2) ∧
      PT vp vm (8/7 - 1/100) (act p.1 + act p.2)
        < PT vp vm (8/7 - 1/100) (act p.1) + PT vp vm (8/7 - 1/100) (act p.2))).card = 816 := by
  constructor
  · rw [count_eq (fun x y => AntiComonotonic (act x) (act y)) isAC ac_iff]
    have : ∀ i j : Fin 7, l7.foldr (fun x2 s => tally (fun y0 y1 y2 =>
        cond (isAC i.val j.val x2 y0 y1 y2) 1 0) + s) 0 = (TA.getD i.val []).getD j.val 0 :=
      fun i j => chA i j
    simp only [this]
    decide +kernel
  · rw [count_eq (fun x y => AntiComonotonic (act x) (act y) ∧
        PT vp vm (8/7 - 1/100) (act x + act y)
          < PT vp vm (8/7 - 1/100) (act x) + PT vp vm (8/7 - 1/100) (act y))
      (fun a b c d e f => isAC a b c d e f && viol a b c d e f)
      (fun x y => by rw [Bool.and_eq_true, ac_iff, viol_iff])]
    have : ∀ i j : Fin 7, l7.foldr (fun x2 s => tally (fun y0 y1 y2 =>
        cond (isAC i.val j.val x2 y0 y1 y2 && viol i.val j.val x2 y0 y1 y2) 1 0) + s) 0
          = (TV.getD i.val []).getD j.val 0 := fun i j => chV i j
    simp only [this]
    decide +kernel

/-- on the grid there is no violation at `λ = 8/7` -/
theorem grid_ok (x y : G) (h : AntiComonotonic (act x) (act y)) :
    PT vp vm lam (act x) + PT vp vm lam (act y) ≤ PT vp vm lam (act x + act y) :=
  main.2.2.2.2 _ _ h

end LPF.NonConc

#print axioms LPF.NonConc.main
#print axioms LPF.NonConc.not_monotone
#print axioms LPF.NonConc.not_concave
#print axioms LPF.NonConc.counts
#print axioms LPF.NonConc.grid_ok

