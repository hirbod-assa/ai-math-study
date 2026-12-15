import Mathlib

/-!
CREDIT result: Part F, Proposition 6.5 (pF:prop:T1f), admissible parameters of capacities affine in a
probability.

Statement in words: n ≥ 3, c, s real, P a probability, p_min = min_x P({x}), m(A) = c + sP(A) on interior
events (m(∅) = 0, m(S) = 1). Then m is a capacity iff s ≥ 0 and -s p_min ≤ c ≤ 1 - s(1 - p_min). For given
(s,P) some c is admissible iff 0 ≤ s ≤ 1/(1 - 2p_min). (a) For (s,P) admitting some c, an admissible c < 0
exists iff s p_min > 0; (b) the largest s is n/(n-2), attained only for uniform P and c = -1/(n-2), where
m(A) = (|A|-1)/(n-2); (c) a_ins = 1 - s ranges over [-(n-2)/2, 1] (CREDIT's printed interval);
(d) if p_min = 0 the region is s ≥ 0, 0 ≤ c ≤ 1 - s. Example: n = 4, P uniform, c = -1/2, s = 2 gives
m = 0, 1/2, 1 on sizes 1, 2, 3 and a_ins = -1, b_av = 0.

Lean statement: `LPF.Adm.capacity_iff`, `exists_c_iff`, `item_a`, `item_b_bound`, `item_b_attained_iff`,
  `item_b_formula`, `item_c_range`, `item_c_credit_interval_wrong`, `item_c_n3_counterexample`, `item_d`,
  `example_n4`.

Definitions and fidelity (CREDIT partF.tex l.12, l.23, l.50; note H11-note.tex l.506-528):
* `S` a finite type with n = card S ≥ 3; `IsProb P`: P ≥ 0, Σ P = 1; `pr P A` = P(A); `pmin P` = min_x P(x).
* `IsCapacity m`: m(∅) = 0, m(S) = 1, values in [0,1], monotone (CREDIT l.12).
* `maff c s P`: m(∅) = 0, m(S) = 1, m(A) = c + sP(A) otherwise (CREDIT l.50).
* Index: a_ins = 1 - s (CREDIT writes "a_ins = 1-s"; that this is the index of every partition with at least
  three cells is the (ii)⇒(i) part of Thm 6.1, file F601_Indices.lean); b_av = 1 - 2c - s.

DISAGREEMENT (item (c)): CREDIT prints the range of a_ins as [-(n-2)/2, 1]. The correct range, proved here
(`item_c_range`), is [1 - n/(n-2), 1] = [-2/(n-2), 1], which is what the source note states
(H11-note.tex l.522). The two intervals coincide only for n = 4 (`item_c_credit_interval_wrong`); for n = 3
the value a_ins = -2 is attained although -2 ∉ [-1/2, 1] (`item_c_n3_counterexample`). A typo in CREDIT.

Proof route: H11-note.tex l.523-528.

Not covered: nothing else.
-/

open Finset

namespace LPF.Adm

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

def IsProb (P : S → ℝ) : Prop := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

def pr (P : S → ℝ) (A : Finset S) : ℝ := ∑ x ∈ A, P x

noncomputable def pmin (P : S → ℝ) : ℝ := univ.inf' univ_nonempty P

structure IsCapacity (m : Finset S → ℝ) : Prop where
  empty : m ∅ = 0
  univ : m univ = 1
  range : ∀ A, 0 ≤ m A ∧ m A ≤ 1
  mono : ∀ A B, A ⊆ B → m A ≤ m B

noncomputable def maff (c s : ℝ) (P : S → ℝ) (A : Finset S) : ℝ :=
  if A = ∅ then 0 else if A = univ then 1 else c + s * pr P A

lemma pmin_le (P : S → ℝ) (x : S) : pmin P ≤ P x := Finset.inf'_le _ (mem_univ x)

lemma exists_pmin (P : S → ℝ) : ∃ x, P x = pmin P := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := S)) P
  exact ⟨x, hx.symm⟩

lemma pmin_le_inv (P : S → ℝ) (hP : IsProb P) : (Fintype.card S : ℝ) * pmin P ≤ 1 := by
  have : ∑ _x : S, pmin P ≤ ∑ x, P x := Finset.sum_le_sum (fun x _ => pmin_le P x)
  simp only [sum_const, card_univ, nsmul_eq_mul] at this
  linarith [hP.2]

lemma pmin_nonneg (P : S → ℝ) (hP : IsProb P) : 0 ≤ pmin P := by
  obtain ⟨x, hx⟩ := exists_pmin P; rw [← hx]; exact hP.1 x

lemma pr_mono (P : S → ℝ) (hP : IsProb P) {A B : Finset S} (h : A ⊆ B) : pr P A ≤ pr P B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hP.1 x)

lemma pr_compl (P : S → ℝ) (hP : IsProb P) (A : Finset S) : pr P (univ \ A) = 1 - pr P A := by
  have := Finset.sum_sdiff (f := P) (subset_univ A); unfold pr; linarith [hP.2]

/-- interior events: `p_min ≤ P(A) ≤ 1 - p_min` -/
lemma pr_interior (P : S → ℝ) (hP : IsProb P) (A : Finset S) (h1 : A.Nonempty) (h2 : A ≠ univ) :
    pmin P ≤ pr P A ∧ pr P A ≤ 1 - pmin P := by
  constructor
  · obtain ⟨x, hx⟩ := h1
    calc pmin P ≤ P x := pmin_le P x
      _ = pr P {x} := by simp [pr]
      _ ≤ pr P A := pr_mono P hP (singleton_subset_iff.mpr hx)
  · obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
      by_contra h; push Not at h; exact h2 (eq_univ_of_forall h)
    have : pr P A ≤ pr P (univ \ {y}) := pr_mono P hP (by intro z hz; simp; rintro rfl; exact hy hz)
    rw [pr_compl P hP] at this
    have e : pr P {y} = P y := by simp [pr]
    linarith [pmin_le P y]

variable (hn : 3 ≤ Fintype.card S)
include hn

lemma two_states : ∀ x : S, ∃ y, y ≠ x := by
  intro x
  by_contra h; push Not at h
  have : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
  omega

lemma pair_ne_univ (x y : S) : ({x, y} : Finset S) ≠ univ := by
  intro h
  have := Finset.card_le_two (a := x) (b := y)
  rw [h, card_univ] at this; omega

lemma singleton_ne_univ (x : S) : ({x} : Finset S) ≠ univ := by
  intro h; have := congrArg Finset.card h; rw [card_singleton, card_univ] at this; omega

lemma compl_singleton_interior (x : S) :
    (univ \ {x} : Finset S).Nonempty ∧ (univ \ {x} : Finset S) ≠ univ := by
  obtain ⟨y, hy⟩ := two_states hn x
  refine ⟨⟨y, by simp [hy]⟩, fun h => ?_⟩
  have : x ∈ univ \ {x} := by rw [h]; exact mem_univ x
  simp at this

/-- **Main equivalence**: `m` is a capacity iff `s ≥ 0` and `-s p_min ≤ c ≤ 1 - s(1 - p_min)`. -/
theorem capacity_iff (c s : ℝ) (P : S → ℝ) (hP : IsProb P) :
    IsCapacity (maff c s P) ↔ 0 ≤ s ∧ -s * pmin P ≤ c ∧ c ≤ 1 - s * (1 - pmin P) := by
  obtain ⟨x0, hx0⟩ := exists_pmin P
  constructor
  · intro hm
    have hs : 0 ≤ s := by
      by_contra hs; push Not at hs
      obtain ⟨x, hx⟩ : ∃ x, 0 < P x := by
        by_contra h; push Not at h
        have : ∑ x, P x ≤ 0 := Finset.sum_nonpos (fun x _ => h x)
        linarith [hP.2]
      obtain ⟨y, hy⟩ := two_states hn x
      have hsub : ({y} : Finset S) ⊆ {x, y} := by simp
      have h1 := hm.mono _ _ hsub
      have hne1 : ({x, y} : Finset S) ≠ ∅ := by simp
      have hne2 : ({y} : Finset S) ≠ ∅ := by simp
      simp only [maff, if_neg hne1, if_neg hne2, if_neg (pair_ne_univ hn x y),
        if_neg (singleton_ne_univ hn y)] at h1
      have : pr P {x, y} = P x + P y := by simp [pr, Finset.sum_pair hy.symm]
      rw [this] at h1; simp [pr] at h1; nlinarith
    refine ⟨hs, ?_, ?_⟩
    · have := (hm.range {x0}).1
      have hne2 : ({x0} : Finset S) ≠ ∅ := by simp
      simp only [maff, if_neg hne2, if_neg (singleton_ne_univ hn x0)] at this
      simp [pr, hx0] at this; linarith
    · have := (hm.range (univ \ {x0})).2
      obtain ⟨hi1, hi2⟩ := compl_singleton_interior hn x0
      simp only [maff, if_neg hi1.ne_empty, if_neg hi2] at this
      rw [pr_compl P hP] at this; simp [pr, hx0] at this; linarith
  · rintro ⟨hs, hc1, hc2⟩
    have hint : ∀ A : Finset S, A.Nonempty → A ≠ univ → 0 ≤ c + s * pr P A ∧ c + s * pr P A ≤ 1 := by
      intro A h1 h2
      have := pr_interior P hP A h1 h2
      constructor <;> nlinarith
    have hrange : ∀ A, 0 ≤ maff c s P A ∧ maff c s P A ≤ 1 := by
      intro A; unfold maff
      split_ifs with h1 h2
      · norm_num
      · norm_num
      · exact hint A (nonempty_iff_ne_empty.mpr h1) h2
    refine ⟨by simp [maff], by simp [maff, (univ_nonempty (α := S)).ne_empty], hrange, ?_⟩
    intro A B hAB
    by_cases hA : A = ∅
    · rw [show maff c s P A = 0 by simp [maff, hA]]; exact (hrange B).1
    by_cases hB : B = univ
    · rw [show maff c s P B = 1 by simp [maff, hB, (univ_nonempty (α := S)).ne_empty]]
      exact (hrange A).2
    have hB0 : B ≠ ∅ := fun h => hA (subset_empty.mp (h ▸ hAB))
    have hAu : A ≠ univ := fun h => hB (eq_univ_of_forall (fun x => hAB (h ▸ mem_univ x)))
    simp only [maff, if_neg hA, if_neg hB, if_neg hB0, if_neg hAu]
    have := pr_mono P hP hAB
    nlinarith

lemma one_sub_two_pmin_pos (P : S → ℝ) (hP : IsProb P) : 0 < 1 - 2 * pmin P := by
  have h1 := pmin_le_inv P hP
  have h2 := pmin_nonneg P hP
  have hn' : (3:ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  nlinarith

/-- **Some `c` is admissible iff `0 ≤ s ≤ 1/(1 - 2 p_min)`**. -/
theorem exists_c_iff (s : ℝ) (P : S → ℝ) (hP : IsProb P) :
    (∃ c, IsCapacity (maff c s P)) ↔ 0 ≤ s ∧ s ≤ 1 / (1 - 2 * pmin P) := by
  have hpos := one_sub_two_pmin_pos hn P hP
  rw [le_div_iff₀ hpos]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hs, h1, h2⟩ := (capacity_iff hn c s P hP).mp hc
    exact ⟨hs, by nlinarith⟩
  · rintro ⟨hs, h⟩
    exact ⟨-s * pmin P, (capacity_iff hn _ s P hP).mpr ⟨hs, le_rfl, by nlinarith⟩⟩

/-- **(a)** For `(s,P)` admitting some `c`, an admissible `c < 0` exists iff `s p_min > 0`. -/
theorem item_a (s : ℝ) (P : S → ℝ) (hP : IsProb P) (hadm : ∃ c, IsCapacity (maff c s P)) :
    (∃ c < 0, IsCapacity (maff c s P)) ↔ 0 < s * pmin P := by
  obtain ⟨c0, hc0⟩ := hadm
  obtain ⟨hs, h1, h2⟩ := (capacity_iff hn c0 s P hP).mp hc0
  constructor
  · rintro ⟨c, hc, hcap⟩
    obtain ⟨_, h3, _⟩ := (capacity_iff hn c s P hP).mp hcap
    linarith
  · intro h
    refine ⟨-s * pmin P, by linarith, (capacity_iff hn _ s P hP).mpr ⟨hs, le_rfl, by linarith⟩⟩

/-- **(b)** every admissible `s` satisfies `s ≤ n/(n-2)`. -/
theorem item_b_bound (c s : ℝ) (P : S → ℝ) (hP : IsProb P) (hcap : IsCapacity (maff c s P)) :
    s ≤ (Fintype.card S : ℝ) / (Fintype.card S - 2) := by
  obtain ⟨hs, h1, h2⟩ := (capacity_iff hn c s P hP).mp hcap
  have hn' : (3:ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  rw [le_div_iff₀ (by linarith)]
  have := pmin_le_inv P hP
  nlinarith

/-- **(b)** `s = n/(n-2)` is admissible exactly for uniform `P` and `c = -1/(n-2)`. -/
theorem item_b_attained_iff (c : ℝ) (P : S → ℝ) (hP : IsProb P) :
    IsCapacity (maff c ((Fintype.card S : ℝ) / (Fintype.card S - 2)) P) ↔
      (∀ x, P x = 1 / Fintype.card S) ∧ c = -1 / (Fintype.card S - 2) := by
  set N : ℝ := (Fintype.card S : ℝ) with hN
  have hn' : (3:ℝ) ≤ N := by rw [hN]; exact_mod_cast hn
  have hN2 : 0 < N - 2 := by linarith
  rw [capacity_iff hn c _ P hP]
  constructor
  · rintro ⟨_, h1, h2⟩
    have hle := pmin_le_inv P hP
    rw [← hN] at hle
    have e1 : N / (N - 2) * (N - 2) = N := by field_simp
    -- from h1, h2: N/(N-2) * (1 - 2 pmin) ≤ 1, hence pmin ≥ 1/N
    have hp : 1 / N ≤ pmin P := by
      have : N / (N - 2) * (1 - 2 * pmin P) ≤ 1 := by linarith
      rw [div_mul_eq_mul_div, div_le_one hN2] at this
      rw [div_le_iff₀ (by linarith)]; linarith
    have hpeq : pmin P = 1 / N := by
      apply le_antisymm _ hp
      rw [le_div_iff₀ (by linarith)]; linarith
    have hunif : ∀ x, P x = 1 / N := by
      have hsum0 : ∑ y, (P y - 1 / N) = 0 := by
        rw [Finset.sum_sub_distrib, hP.2]; simp [← hN]
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by
        have := hpeq ▸ pmin_le P y; linarith)).mp hsum0
      intro x; have := this x (mem_univ x); linarith
    refine ⟨hunif, ?_⟩
    rw [hpeq] at h1 h2
    have e2 : -(N / (N - 2)) * (1 / N) = -1 / (N - 2) := by field_simp
    have e3 : 1 - N / (N - 2) * (1 - 1 / N) = -1 / (N - 2) := by field_simp; ring
    linarith
  · rintro ⟨hunif, hc⟩
    have hpeq : pmin P = 1 / N := by
      obtain ⟨x, hx⟩ := exists_pmin P; rw [← hx, hunif x]
    rw [hpeq, hc]
    refine ⟨by positivity, le_of_eq (by field_simp), le_of_eq (by field_simp; ring)⟩

/-- **(b)** then `m(A) = (|A| - 1)/(n - 2)` on interior events. -/
theorem item_b_formula (P : S → ℝ) (hunif : ∀ x, P x = 1 / Fintype.card S) (A : Finset S)
    (h1 : A.Nonempty) (h2 : A ≠ univ) :
    maff (-1 / (Fintype.card S - 2)) ((Fintype.card S : ℝ) / (Fintype.card S - 2)) P A
      = (A.card - 1) / (Fintype.card S - 2) := by
  have hn' : (3:ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have hN2 : (Fintype.card S : ℝ) - 2 ≠ 0 := by linarith
  have hN0 : (Fintype.card S : ℝ) ≠ 0 := by linarith
  simp only [maff, if_neg h1.ne_empty, if_neg h2, pr, hunif, sum_const, nsmul_eq_mul]
  field_simp; ring

/-- **(c)** `a_ins = 1 - s` ranges exactly over `[1 - n/(n-2), 1] = [-2/(n-2), 1]`. -/
theorem item_c_range (v : ℝ) :
    (∃ (c s : ℝ) (P : S → ℝ), IsProb P ∧ IsCapacity (maff c s P) ∧ v = 1 - s) ↔
      (-2 / ((Fintype.card S : ℝ) - 2) ≤ v ∧ v ≤ 1) := by
  set N : ℝ := (Fintype.card S : ℝ) with hN
  have hn' : (3:ℝ) ≤ N := by rw [hN]; exact_mod_cast hn
  have hN2 : 0 < N - 2 := by linarith
  have e : -2 / (N - 2) = 1 - N / (N - 2) := by field_simp; ring
  constructor
  · rintro ⟨c, s, P, hP, hcap, rfl⟩
    have hb := item_b_bound hn c s P hP hcap
    have hs := ((capacity_iff hn c s P hP).mp hcap).1
    rw [e]; constructor <;> linarith
  · rintro ⟨hv1, hv2⟩
    set s := 1 - v with hs
    let P : S → ℝ := fun _ => 1 / N
    have hP : IsProb P := ⟨fun _ => by positivity, by simp [P, ← hN]⟩
    have hpm : pmin P = 1 / N := by obtain ⟨x, hx⟩ := exists_pmin P; rw [← hx]
    refine ⟨-s * pmin P, s, P, hP, (capacity_iff hn _ s P hP).mpr ⟨by linarith, le_rfl, ?_⟩, by ring⟩
    rw [hpm]
    have hsle : s ≤ N / (N - 2) := by linarith
    rw [le_div_iff₀ hN2] at hsle
    have : -s * (1 / N) ≤ 1 - s * (1 - 1 / N) ↔ s * (N - 2) ≤ N := by
      constructor <;> intro h
      · have h' := mul_le_mul_of_nonneg_right h (by linarith : (0:ℝ) ≤ N)
        field_simp at h'; nlinarith
      · rw [show -s * (1 / N) = -s / N by ring, show 1 - s * (1 - 1 / N) = (N - s * (N - 1)) / N by
          field_simp]
        apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
    exact this.mpr hsle

/-- CREDIT prints the range in (c) as `[-(n-2)/2, 1]`; this equals the true range only for `n = 4`. -/
theorem item_c_credit_interval_wrong :
    (-2 / ((Fintype.card S : ℝ) - 2) = -((Fintype.card S : ℝ) - 2) / 2) ↔ Fintype.card S = 4 := by
  have hn' : (3:ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have hN2 : (Fintype.card S : ℝ) - 2 ≠ 0 := by linarith
  rw [div_eq_div_iff hN2 (by norm_num)]
  constructor
  · intro h
    have : ((Fintype.card S : ℝ) - 4) * (Fintype.card S : ℝ) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact_mod_cast (by linarith : (Fintype.card S : ℝ) = 4)
    · linarith
  · intro h; rw [h]; norm_num

omit hn in
/-- For `n = 3` the value `a_ins = -2` is attained (`P` uniform, `c = -1`, `s = 3`), outside CREDIT's
printed interval `[-1/2, 1]`. -/
theorem item_c_n3_counterexample :
    IsCapacity (maff (-1) 3 (fun _ : Fin 3 => 1/3)) ∧ (1 - 3 : ℝ) = -2 ∧ ¬ (-(3 - 2 : ℝ) / 2 ≤ -2) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hP : IsProb (fun _ : Fin 3 => (1:ℝ)/3) := ⟨fun _ => by norm_num, by norm_num⟩
  have hpm : pmin (fun _ : Fin 3 => (1:ℝ)/3) = 1/3 := by
    obtain ⟨x, hx⟩ := exists_pmin (fun _ : Fin 3 => (1:ℝ)/3); rw [← hx]
  rw [capacity_iff (by simp) _ _ _ hP, hpm]
  norm_num

/-- **(d)** if `p_min = 0` the region is `s ≥ 0, 0 ≤ c ≤ 1 - s`. -/
theorem item_d (c s : ℝ) (P : S → ℝ) (hP : IsProb P) (h0 : pmin P = 0) :
    IsCapacity (maff c s P) ↔ 0 ≤ s ∧ 0 ≤ c ∧ c ≤ 1 - s := by
  rw [capacity_iff hn c s P hP, h0]; simp

omit hn in
/-- **Example**: `n = 4`, `P` uniform, `c = -1/2`, `s = 2`: a capacity with values `0, 1/2, 1` on events
of size `1, 2, 3`; `a_ins = 1 - s = -1` and `b_av = 1 - 2c - s = 0`. -/
theorem example_n4 :
    IsCapacity (maff (-1/2) 2 (fun _ : Fin 4 => 1/4)) ∧
    (∀ A : Finset (Fin 4), A.Nonempty → A ≠ univ →
      maff (-1/2) 2 (fun _ : Fin 4 => 1/4) A = (A.card - 1) / 2) ∧
    (1 - 2 : ℝ) = -1 ∧ (1 - 2 * (-1/2) - 2 : ℝ) = 0 := by
  have hP : IsProb (fun _ : Fin 4 => (1:ℝ)/4) := ⟨fun _ => by norm_num, by norm_num⟩
  have hpm : pmin (fun _ : Fin 4 => (1:ℝ)/4) = 1/4 := by
    obtain ⟨x, hx⟩ := exists_pmin (fun _ : Fin 4 => (1:ℝ)/4); rw [← hx]
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [capacity_iff (by simp) _ _ _ hP, hpm]; norm_num
  · intro A h1 h2
    simp only [maff, if_neg h1.ne_empty, if_neg h2, pr, sum_const, nsmul_eq_mul]
    ring

end LPF.Adm

#print axioms LPF.Adm.capacity_iff
#print axioms LPF.Adm.exists_c_iff
#print axioms LPF.Adm.item_a
#print axioms LPF.Adm.item_b_bound
#print axioms LPF.Adm.item_b_attained_iff
#print axioms LPF.Adm.item_b_formula
#print axioms LPF.Adm.item_c_range
#print axioms LPF.Adm.item_c_credit_interval_wrong
#print axioms LPF.Adm.item_c_n3_counterexample
#print axioms LPF.Adm.item_d
#print axioms LPF.Adm.example_n4
