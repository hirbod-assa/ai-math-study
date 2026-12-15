import Mathlib

/-!
CREDIT result: Part F, Lemma 6.32 (pF:lem:acv), pseudo-convex games are AC superadditive.

Statement in words: For a game W (W(∅) = 0, monotonicity not assumed) on a finite set S that is
pseudo-convex (W(A) ≤ W(A ∪ B) - W(B) ≤ W(S) - W(S \ A) for disjoint A, B), the Choquet integral satisfies
C_W(X + Y) ≥ C_W(X) + C_W(Y) for all anticomonotonic X, Y ∈ ℝ^S.

Lean statement: `LPF.pseudoConvex_AC_superadditive` (general finite type `S`);
  auxiliary: `LPF.acs_ordered` (states `Fin (n+1)`, X nondecreasing, Y nonincreasing),
  `LPF.choquet_eq_interval` (the integral formula equals a W(S) + ∫_a^b W(X>t) dt),
  `LPF.Rb_le` (run lemma), `LPF.PseudoConvex.cover` (the equivalent form (eq:pc) of the note).

Definitions and fidelity:
* `choquet W X` is CREDIT's integral formula verbatim (partF.tex l.12; note l.321-324):
  ∫_{(0,∞)} W(X>t) dt + ∫_{(-∞,0]} (W(X>t) - W(S)) dt, as Lebesgue integrals over `Set.Ioi 0` and
  `Set.Iic 0`; `upper X t` is the event {X > t}. (The integrands vanish outside a bounded interval,
  see `choquet_eq_interval`, so these are the usual improper integrals.)
* A game is `W : Finset S → ℝ` with hypothesis `W ∅ = 0` (CREDIT l.12).
* `PseudoConvex W` is CREDIT's definition (partF.tex l.249) verbatim.
* `Comonotonic X Y`: (X_s - X_t)(Y_s - Y_t) ≥ 0 for all s, t; `AntiComonotonic X Y`: X and -Y comonotonic
  (CREDIT l.12).
* S is any `Fintype` (with decidable equality); the empty S is allowed.

Proof route: NOT the note's proof (H11-note.tex l.1532-1553, extreme rays of cells cut out by z_i = z_j).
We use a direct layer-cake argument, written for this file (no extreme rays):
  order the states so that X is nondecreasing and Y nonincreasing (`Tuple.sort` on the lexicographic key
  (X_s, -Y_s); anticomonotonicity makes Y nonincreasing); for every threshold t the set A = {X+Y > t} is a
  disjoint union of runs (maximal intervals); superadditivity over the runs and the second pseudo-convexity
  inequality W(U_l) + W(L_r) ≤ W(S) + W([l,r]) on each interior run give W(A) ≥ R(A), where R(A) is the sum
  over the gaps g of [g ∉ A, g+1 ∈ A](W(U_{g+1}) - W(S)) + [g ∈ A, g+1 ∉ A] W(L_g), plus [last ∈ A] W(S)
  (`Rb_le`); with equality for up-closed and down-closed A (`Rb_upclosed`, `Rb_downclosed`), i.e. for the
  level sets of X and of Y. Integrating in t (`int_Rb`) reduces the claim to one inequality per gap,
  min(α_g, β_g)(W(S) - W(U_{g+1}) - W(L_g)) ≥ 0 with α_g, β_g the jumps of X and Y (`key_gap`), which is the
  first pseudo-convexity inequality for the disjoint pair U_{g+1}, L_g.
  The result is the same as the note's; only the route differs.

Not covered: nothing; the statement is proved for every finite S and every pseudo-convex game.
-/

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

end LPF

#print axioms LPF.pseudoConvex_AC_superadditive
#print axioms LPF.acs_ordered
#print axioms LPF.choquet_eq_interval
