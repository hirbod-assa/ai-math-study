import Mathlib

/-!
Claim amb:prop:empty (APPROACH/claims/amb.tex): the atomless characterisation is empty on a finite state
space.

Statement in words: S finite with a nonnull state. (i) No capacity and no probability on S is fine
(m is fine if every nonnull A has B ⊂ A with m(A) > m(B) > 0); so both sides of the atomless theorem are
false on a finite S. (ii) For a capacity without null states and n ≥ 4, perfect fit over all
(nondegenerate) belief hedges is equivalent to invariance of the indices over the basic designs of
partitions (at least three cells), hence to affinity in a probability.

Lean statement: `Empty.exists_nonnull_state`, `Empty.not_fine` (every capacity, no extra hypothesis),
`Empty.not_fine_prob`; `Empty.basic_hedge` (basic designs are nondegenerate belief hedges),
`Empty.basic_a_b` (their indices are 1 - s(π) and 1 - 2c(π) - s(π)), `Empty.fit_iff_inv`,
`Empty.fit_iff_affine`, `Empty.affine_fit_values`.

Definitions (document paragraph before the proposition):
* `NullEvent m E` : adding E to any event does not change m. `Fine m` as stated.
* a design is `H : Finset (Finset S)`; `atoms H` = classes of states not separated by H; `nu H E` = share of
  atoms contained in E; `Hedge H` = every state in exactly half of the events and Σ_{E∈H, E∋x} ν(E) the same
  for every x; `NonDeg m H` = ∅, S ∉ H, no atom null, ν not constant on H.
* `mean`, `cov` with equal weights over H; `bidx = 1 - 2 mean m`, `aidx = 1 - cov(m,ν)/cov(ν,ν)`; `Fit`.
* basic design `basic π` = cells ∪ complements of cells.
`IsCapacity`, `Part`, `icpt`, `slope`, `Inv3plus`, `AffineInProb` from LP-F F601_Indices.lean.
Difference: the closing sentence "none of Theorems ... follows from it" is a remark about logic, not
formalised; the atomless theorem itself is not stated.
-/

set_option linter.all false

open Finset

namespace LPF.Idx

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- capacity (CREDIT l.12) -/
structure IsCapacity (m : Finset S → ℝ) : Prop where
  empty : m ∅ = 0
  univ : m univ = 1
  range : ∀ A, 0 ≤ m A ∧ m A ≤ 1
  mono : ∀ A B, A ⊆ B → m A ≤ m B

/-- partitions of `S` into nonempty cells -/
abbrev Part (S : Type*) [Fintype S] [DecidableEq S] := Finpartition (univ : Finset S)

/-- number of cells -/
def kk (π : Part S) : ℕ := π.parts.card
/-- Σ_s(π) -/
def Ss (m : Finset S → ℝ) (π : Part S) : ℝ := ∑ E ∈ π.parts, m E
/-- Σ_c(π) -/
def Sc (m : Finset S → ℝ) (π : Part S) : ℝ := ∑ E ∈ π.parts, m (univ \ E)
noncomputable def msb (m : Finset S → ℝ) (π : Part S) : ℝ := Ss m π / kk π
noncomputable def mcb (m : Finset S → ℝ) (π : Part S) : ℝ := Sc m π / kk π
/-- slope index `s(π) = k(m_c - m_s)/(k-2)` -/
noncomputable def slope (m : Finset S → ℝ) (π : Part S) : ℝ :=
  (kk π : ℝ) * (mcb m π - msb m π) / ((kk π : ℝ) - 2)
/-- intercept index `c(π) = m_s - s(π)/k` -/
noncomputable def icpt (m : Finset S → ℝ) (π : Part S) : ℝ := msb m π - slope m π / kk π

/-- (eq:inv) of CREDIT l.23 -/
theorem inv_iff (m : Finset S → ℝ) (π : Part S) (hk : 3 ≤ kk π) (c s : ℝ) :
    (icpt m π = c ∧ slope m π = s) ↔
      (Ss m π = kk π * c + s ∧ Sc m π = kk π * c + (kk π - 1) * s) := by
  have hk' : (3:ℝ) ≤ kk π := by exact_mod_cast hk
  have h0 : (kk π : ℝ) ≠ 0 := by linarith
  have h2 : (kk π : ℝ) - 2 ≠ 0 := by linarith
  unfold icpt slope msb mcb
  constructor
  · rintro ⟨h1, h3⟩
    have e3 : Sc m π - Ss m π = (kk π - 2) * s := by
      rw [← h3]; field_simp
    have e1 : Ss m π = kk π * c + s := by
      rw [← h1, ← h3]; field_simp; ring
    exact ⟨e1, by linarith⟩
  · rintro ⟨h1, h3⟩
    have e : (kk π : ℝ) * (Sc m π / kk π - Ss m π / kk π) / (kk π - 2) = s := by
      rw [h1, h3]; field_simp; ring
    refine ⟨?_, e⟩
    rw [e, h1]; field_simp; ring

/-- build a partition from an explicit family of cells -/
def mkPart (P : Finset (Finset S)) (hd : ∀ E ∈ P, ∀ F ∈ P, E ≠ F → Disjoint E F)
    (hc : ∀ x, ∃ E ∈ P, x ∈ E) (hne : ∀ E ∈ P, E.Nonempty) : Part S where
  parts := P
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr (fun E hE F hF h => hd E hE F hF h)
  sup_parts := by
    ext x; simp only [mem_sup, id, mem_univ, iff_true]; exact hc x
  bot_notMem := fun h => (hne ⊥ h).ne_empty rfl

lemma ne_of_disj {E F : Finset S} (hE : E.Nonempty) (h : Disjoint E F) : E ≠ F := by
  rintro rfl; exact hE.ne_empty (disjoint_self.mp h)

/-- explicit three-cell partition `{A, B, C}` -/
def part3 (A B C : Finset S) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hcov : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C) :
    Part S :=
  mkPart {A, B, C}
    (by
      intro E hE F hF hEF
      simp only [mem_insert, mem_singleton] at hE hF
      rcases hE with rfl | rfl | rfl <;> rcases hF with rfl | rfl | rfl <;>
        first | exact absurd rfl hEF | assumption | exact Disjoint.symm (by assumption))
    (by
      intro x; rcases hcov x with h | h | h
      · exact ⟨A, by simp, h⟩
      · exact ⟨B, by simp, h⟩
      · exact ⟨C, by simp, h⟩)
    (by intro E hE; simp only [mem_insert, mem_singleton] at hE; rcases hE with rfl | rfl | rfl <;>
          assumption)

lemma part3_parts (A B C : Finset S) (hA hB hC hAB hAC hBC hcov) :
    (part3 A B C hA hB hC hAB hAC hBC hcov).parts = {A, B, C} := rfl

lemma sum3 (f : Finset S → ℝ) (A B C : Finset S) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∑ E ∈ ({A, B, C} : Finset (Finset S)), f E = f A + f B + f C := by
  have h1 : A ∉ ({B, C} : Finset (Finset S)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne_of_disj hA hAB, ne_of_disj hA hAC⟩
  have h2 : B ∉ ({C} : Finset (Finset S)) := by
    simp only [mem_singleton]; exact ne_of_disj hB hBC
  rw [sum_insert h1, sum_insert h2, sum_singleton]; ring

lemma card3 (A B C : Finset S) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ({A, B, C} : Finset (Finset S)).card = 3 := by
  have h1 : A ∉ ({B, C} : Finset (Finset S)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne_of_disj hA hAB, ne_of_disj hA hAC⟩
  have h2 : B ∉ ({C} : Finset (Finset S)) := by
    simp only [mem_singleton]; exact ne_of_disj hB hBC
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_singleton]

/-- explicit four-cell partition `{A, B, C, D}` -/
def part4 (A B C D : Finset S) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hD : D.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hcov : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) : Part S :=
  mkPart {A, B, C, D}
    (by
      intro E hE F hF hEF
      simp only [mem_insert, mem_singleton] at hE hF
      rcases hE with rfl | rfl | rfl | rfl <;> rcases hF with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hEF | assumption | exact Disjoint.symm (by assumption))
    (by
      intro x; rcases hcov x with h | h | h | h
      · exact ⟨A, by simp, h⟩
      · exact ⟨B, by simp, h⟩
      · exact ⟨C, by simp, h⟩
      · exact ⟨D, by simp, h⟩)
    (by intro E hE; simp only [mem_insert, mem_singleton] at hE
        rcases hE with rfl | rfl | rfl | rfl <;> assumption)

lemma sum4 (f : Finset S → ℝ) (A B C D : Finset S) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    ∑ E ∈ ({A, B, C, D} : Finset (Finset S)), f E = f A + f B + f C + f D := by
  have h1 : A ∉ ({B, C, D} : Finset (Finset S)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne_of_disj hA hAB, ne_of_disj hA hAC, ne_of_disj hA hAD⟩
  rw [sum_insert h1, sum3 f B C D hB hC hBC hBD hCD]; ring

lemma card4 (A B C D : Finset S) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    ({A, B, C, D} : Finset (Finset S)).card = 4 := by
  have h1 : A ∉ ({B, C, D} : Finset (Finset S)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne_of_disj hA hAB, ne_of_disj hA hAC, ne_of_disj hA hAD⟩
  rw [card_insert_of_notMem h1, card3 B C D hB hC hBC hBD hCD]

/-- the partition into singletons -/
lemma bot_Ss (m : Finset S → ℝ) : Ss m (⊥ : Part S) = ∑ x, m {x} := by
  simp [Ss, Finpartition.parts_bot]

lemma bot_Sc (m : Finset S → ℝ) : Sc m (⊥ : Part S) = ∑ x, m (univ \ {x}) := by
  simp [Sc, Finpartition.parts_bot]

lemma bot_kk : kk (⊥ : Part S) = Fintype.card S := by
  simp [kk, Finpartition.card_bot]

def IsProb (P : S → ℝ) : Prop := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

def pr (P : S → ℝ) (A : Finset S) : ℝ := ∑ x ∈ A, P x

/-- `m` is affine in a probability (CREDIT l.23): `m(A) = c + sP(A)` on interior events, `s ≥ 0`. -/
def AffineInProb (m : Finset S → ℝ) : Prop :=
  ∃ c s : ℝ, ∃ P : S → ℝ, 0 ≤ s ∧ IsProb P ∧ ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c + s * pr P A

/-- (i) of Thm 6.1: the pair `(c(π), s(π))` is the same for all partitions with at least three cells -/
def Inv3plus (m : Finset S → ℝ) : Prop :=
  ∀ π π' : Part S, 3 ≤ kk π → 3 ≤ kk π' → icpt m π = icpt m π' ∧ slope m π = slope m π'

lemma part_interior (π : Part S) (hk : 2 ≤ kk π) {E : Finset S} (hE : E ∈ π.parts) :
    E.Nonempty ∧ E ≠ univ ∧ (univ \ E).Nonempty ∧ (univ \ E) ≠ univ := by
  have hEne := π.nonempty_of_mem_parts hE
  obtain ⟨F, hF, hFE⟩ : ∃ F ∈ π.parts, F ≠ E := by
    by_contra h; push Not at h
    have : π.parts ⊆ {E} := fun F hF => mem_singleton.mpr (h F hF)
    have := card_le_card this; unfold kk at hk; simp at this; omega
  have hd : Disjoint F E := π.disjoint hF hE hFE
  obtain ⟨y, hy⟩ := π.nonempty_of_mem_parts hF
  have hyE : y ∉ E := fun h => Finset.disjoint_left.mp hd hy h
  refine ⟨hEne, fun h => hyE (h ▸ mem_univ y), ⟨y, by simp [hyE]⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := hEne
  have : x ∈ univ \ E := by rw [h]; exact mem_univ x
  simp [hx] at this

lemma sum_parts_pr (π : Part S) (P : S → ℝ) : ∑ E ∈ π.parts, pr P E = ∑ x, P x := by
  unfold pr
  have := Finset.sum_biUnion (f := P) π.disjoint
  rw [π.biUnion_parts] at this
  simpa using this.symm

/-- (ii) ⇒ sums: an affine capacity has `Σ_s = kc + s`, `Σ_c = kc + (k-1)s` on every partition with
at least two cells -/
lemma affine_sums (m : Finset S → ℝ) (c s : ℝ) (P : S → ℝ) (hP : IsProb P)
    (hm : ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c + s * pr P A) (π : Part S) (hk : 2 ≤ kk π) :
    Ss m π = kk π * c + s ∧ Sc m π = kk π * c + (kk π - 1) * s := by
  have hcompl : ∀ E, pr P (univ \ E) = 1 - pr P E := by
    intro E; have := Finset.sum_sdiff (f := P) (subset_univ E); unfold pr; linarith [hP.2]
  constructor
  · unfold Ss
    rw [Finset.sum_congr rfl (fun E hE => hm E (part_interior π hk hE).1 (part_interior π hk hE).2.1)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_parts_pr, hP.2]
    simp [kk]
  · unfold Sc
    rw [Finset.sum_congr rfl (fun E hE => hm _ (part_interior π hk hE).2.2.1
      (part_interior π hk hE).2.2.2)]
    simp only [hcompl]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_parts_pr, hP.2]
    simp [kk]; ring

lemma exists_other (hn : 3 ≤ Fintype.card S) (x : S) : ∃ y, y ≠ x := by
  by_contra h; push Not at h
  have : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
  omega

lemma exists_third (hn : 3 ≤ Fintype.card S) (x y : S) : ∃ z, z ≠ x ∧ z ≠ y := by
  by_contra h; push Not at h
  have : (univ : Finset S) ⊆ {x, y} := by
    intro z _; by_cases hz : z = x
    · simp [hz]
    · simp [h z hz]
  have := card_le_card this; rw [card_univ] at this
  have := Finset.card_le_two (a := x) (b := y); omega

section T1a

variable (m : Finset S → ℝ) (hm : IsCapacity m) (hn : 4 ≤ Fintype.card S)
include hm hn

/-- **Theorem 6.1, (i) ⇒ (ii)**. -/
theorem inv_to_affine (hinv : Inv3plus m) : AffineInProb m := by
  have hn3 : 3 ≤ Fintype.card S := by omega
  set c := icpt m (⊥ : Part S) with hc
  set s := slope m (⊥ : Part S) with hs
  have hbot3 : 3 ≤ kk (⊥ : Part S) := by rw [bot_kk]; omega
  have sums : ∀ π : Part S, 3 ≤ kk π → Ss m π = kk π * c + s ∧ Sc m π = kk π * c + (kk π - 1) * s := by
    intro π hk
    have h := hinv π ⊥ hk hbot3
    exact (inv_iff m π hk c s).mp ⟨h.1, h.2⟩
  -- Step 1
  have step1 : ∀ A B : Finset S, A.Nonempty → B.Nonempty → Disjoint A B →
      (A ∪ B).card + 2 ≤ Fintype.card S → m A + m B - m (A ∪ B) = c := by
    intro A B hA hB hAB hcard
    set R := univ \ (A ∪ B) with hR
    have hRc : 2 ≤ R.card := by
      rw [hR, card_sdiff_of_subset (subset_univ _), card_univ]; omega
    obtain ⟨r, hr⟩ : R.Nonempty := card_pos.mp (by omega)
    have hR2 : (R.erase r).Nonempty := by
      rw [← card_pos, card_erase_of_mem hr]; omega
    have hrA : r ∉ A := by intro h; simp [hR, h] at hr
    have hrB : r ∉ B := by intro h; simp [hR, h] at hr
    have d1 : Disjoint A {r} := by simpa using hrA
    have d2 : Disjoint B {r} := by simpa using hrB
    have d3 : Disjoint A (R.erase r) := by
      rw [Finset.disjoint_left]; intro x hx hx2; simp [hR, hx] at hx2
    have d4 : Disjoint B (R.erase r) := by
      rw [Finset.disjoint_left]; intro x hx hx2; simp [hR, hx] at hx2
    have d5 : Disjoint ({r} : Finset S) (R.erase r) := by simp
    have d6 : Disjoint (A ∪ B) {r} := Finset.disjoint_union_left.mpr ⟨d1, d2⟩
    have d7 : Disjoint (A ∪ B) (R.erase r) := Finset.disjoint_union_left.mpr ⟨d3, d4⟩
    have cov4 : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ ({r} : Finset S) ∨ x ∈ R.erase r := by
      intro x; by_cases hx : x = r
      · simp [hx]
      · by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · by_cases hxB : x ∈ B
          · exact Or.inr (Or.inl hxB)
          · right; right; right; simp [hR, hx, hxA, hxB]
    have cov3 : ∀ x, x ∈ A ∪ B ∨ x ∈ ({r} : Finset S) ∨ x ∈ R.erase r := by
      intro x; rcases cov4 x with h | h | h | h
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inl (mem_union_right _ h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    let π4 := part4 A B {r} (R.erase r) hA hB (singleton_nonempty r) hR2 hAB d1 d3 d2 d4 d5 cov4
    let π3 := part3 (A ∪ B) {r} (R.erase r) (hA.mono subset_union_left) (singleton_nonempty r)
      hR2 d6 d7 d5 cov3
    have k4 : kk π4 = 4 := card4 A B {r} (R.erase r) hA hB (singleton_nonempty r) hAB d1 d3 d2 d4 d5
    have k3 : kk π3 = 3 := card3 (A ∪ B) {r} (R.erase r) (hA.mono subset_union_left)
      (singleton_nonempty r) d6 d7 d5
    have e4 := (sums π4 (by omega)).1
    have e3 := (sums π3 (by omega)).1
    unfold Ss at e4 e3
    rw [k4] at e4; rw [k3] at e3
    change ∑ E ∈ ({A, B, {r}, R.erase r} : Finset (Finset S)), m E = _ at e4
    change ∑ E ∈ ({A ∪ B, {r}, R.erase r} : Finset (Finset S)), m E = _ at e3
    rw [sum4 m A B {r} (R.erase r) hA hB (singleton_nonempty r) hAB d1 d3 d2 d4 d5] at e4
    rw [sum3 m (A ∪ B) {r} (R.erase r) (hA.mono subset_union_left) (singleton_nonempty r) d6 d7 d5]
      at e3
    push_cast at e4 e3
    linarith
  set μ : S → ℝ := fun x => m {x} - c with hμ
  -- Step 2
  have step2 : ∀ A : Finset S, A.Nonempty → A.card + 2 ≤ Fintype.card S →
      m A = c + ∑ x ∈ A, μ x := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro h; exact absurd h (by simp)
    | insert x A hx ih =>
      intro _ hcard
      rcases A.eq_empty_or_nonempty with hA | hA
      · subst hA; simp [hμ]
      · have hc' : (insert x A).card = A.card + 1 := card_insert_of_notMem hx
        have e := step1 {x} A (singleton_nonempty x) hA (by simpa using hx)
          (by rw [← insert_eq]; omega)
        rw [← insert_eq] at e
        rw [sum_insert hx, ih hA (by omega)] at *
        simp only [hμ] at e ⊢
        linarith [ih hA (by omega)]
  -- Step 3
  have step3 : ∑ x, μ x = s := by
    have := (sums ⊥ hbot3).1
    rw [bot_Ss, bot_kk] at this
    simp only [hμ, Finset.sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith
  -- Step 4
  have pair : ∀ x y : S, x ≠ y → m {x, y} = c + μ x + μ y := by
    intro x y hxy
    rw [step2 {x, y} (by simp) (by rw [card_pair hxy]; omega), sum_pair hxy]; ring
  have tsum : ∀ x y : S, x ≠ y →
      (m (univ \ {x}) - c - (s - μ x)) + (m (univ \ {y}) - c - (s - μ y)) = 0 := by
    intro x y hxy
    set D := univ \ ({x, y} : Finset S) with hD
    obtain ⟨z, hzx, hzy⟩ := exists_third hn3 x y
    have hDne : D.Nonempty := ⟨z, by simp [hD, hzx, hzy]⟩
    have d1 : Disjoint ({x} : Finset S) {y} := by simpa using hxy
    have d2 : Disjoint ({x} : Finset S) D := by simp [hD]
    have d3 : Disjoint ({y} : Finset S) D := by simp [hD]
    have cov : ∀ w, w ∈ ({x} : Finset S) ∨ w ∈ ({y} : Finset S) ∨ w ∈ D := by
      intro w; by_cases h1 : w = x
      · simp [h1]
      · by_cases h2 : w = y
        · simp [h2]
        · simp [hD, h1, h2]
    let π := part3 {x} {y} D (singleton_nonempty x) (singleton_nonempty y) hDne d1 d2 d3 cov
    have k3 : kk π = 3 := card3 {x} {y} D (singleton_nonempty x) (singleton_nonempty y) d1 d2 d3
    have e := (sums π (by omega)).2
    unfold Sc at e; rw [k3] at e
    change ∑ E ∈ ({{x}, {y}, D} : Finset (Finset S)), m (univ \ E) = _ at e
    rw [sum3 (fun E => m (univ \ E)) {x} {y} D (singleton_nonempty x) (singleton_nonempty y)
      d1 d2 d3] at e
    have hcD : univ \ D = {x, y} := by
      ext w; simp [hD]
    simp only [hcD, pair x y hxy] at e
    push_cast at e
    linarith
  have tzero : ∀ x, m (univ \ {x}) = c + (s - μ x) := by
    intro x
    obtain ⟨y, hyx⟩ := exists_other hn3 x
    obtain ⟨z, hzx, hzy⟩ := exists_third hn3 x y
    have h1 := tsum x y hyx.symm
    have h2 := tsum y z (Ne.symm hzy)
    have h3 := tsum x z (Ne.symm hzx)
    linarith
  have hall : ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c + ∑ x ∈ A, μ x := by
    intro A hA hAu
    by_cases hc2 : A.card + 2 ≤ Fintype.card S
    · exact step2 A hA hc2
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
        by_contra h; push Not at h; exact hAu (eq_univ_of_forall h)
      have hsub : A ⊆ univ \ {x} := by intro y hy; simp; rintro rfl; exact hx hy
      have hcardx : (univ \ {x}).card = Fintype.card S - 1 := by
        rw [card_sdiff_of_subset (by simp), card_univ, card_singleton]
      have hAeq : A = univ \ {x} := by
        apply eq_of_subset_of_card_le hsub
        have := card_le_card hsub
        omega
      rw [hAeq, tzero x, Finset.sum_sdiff_eq_sub (by simp), sum_singleton, step3]
  -- Step 5
  have μnn : ∀ x, 0 ≤ μ x := by
    intro x
    obtain ⟨y, hyx⟩ := exists_other hn3 x
    have h := hm.mono {y} {x, y} (by simp)
    rw [pair x y hyx.symm] at h
    have : m {y} = c + μ y := by simp [hμ]
    linarith
  have hs0 : 0 ≤ s := step3 ▸ Finset.sum_nonneg (fun x _ => μnn x)
  rcases hs0.lt_or_eq with hspos | hszero
  · refine ⟨c, s, fun x => μ x / s, hs0, ⟨fun x => div_nonneg (μnn x) hspos.le, ?_⟩, ?_⟩
    · rw [← Finset.sum_div, step3, div_self hspos.ne']
    · intro A hA hAu
      rw [hall A hA hAu]; unfold pr
      rw [← Finset.sum_div, mul_div_cancel₀ _ hspos.ne']
  · have hμ0 : ∀ x, μ x = 0 := by
      intro x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => μnn x)).mp (step3.trans hszero.symm)
      exact this x (mem_univ x)
    have hcard : (0:ℝ) < Fintype.card S := by exact_mod_cast (show 0 < Fintype.card S by omega)
    refine ⟨c, s, fun _ => 1 / (Fintype.card S : ℝ), hs0,
      ⟨fun _ => by positivity, by simp; field_simp⟩, ?_⟩
    intro A hA hAu
    rw [hall A hA hAu, ← hszero]; simp [hμ0]

/-- **Theorem 6.1, (ii) ⇒ (i)**, with the common value `(c, s)`. -/
theorem affine_to_inv (c s : ℝ) (P : S → ℝ) (hP : IsProb P)
    (hmA : ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c + s * pr P A) :
    ∀ π : Part S, 3 ≤ kk π → icpt m π = c ∧ slope m π = s := by
  intro π hk
  exact (inv_iff m π hk c s).mpr (affine_sums m c s P hP hmA π (by omega))

/-- **Theorem 6.1**: for `n ≥ 4`, (i) ⇔ (ii). -/
theorem T1a : Inv3plus m ↔ AffineInProb m := by
  constructor
  · exact inv_to_affine m hm hn
  · rintro ⟨c, s, P, _, hP, hmA⟩ π π' hk hk'
    have h1 := affine_to_inv m hm hn c s P hP hmA π hk
    have h2 := affine_to_inv m hm hn c s P hP hmA π' hk'
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

omit hm in
/-- **Theorem 6.1, uniqueness**: `(c, s)` is unique, and `P` is unique when `s > 0`. -/
theorem T1a_unique (c s c' s' : ℝ) (P P' : S → ℝ) (hP : IsProb P) (hP' : IsProb P')
    (h1 : ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c + s * pr P A)
    (h2 : ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c' + s' * pr P' A) :
    c = c' ∧ s = s' ∧ (0 < s → P = P') := by
  have hn3 : 3 ≤ Fintype.card S := by omega
  have hb : 3 ≤ kk (⊥ : Part S) := by rw [bot_kk]; omega
  have e1 := affine_sums m c s P hP h1 ⊥ (by omega)
  have e2 := affine_sums m c' s' P' hP' h2 ⊥ (by omega)
  rw [bot_kk] at e1 e2
  have hn' : (4:ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have hss : s = s' := by
    have : ((Fintype.card S : ℝ) - 2) * (s - s') = 0 := by nlinarith [e1.1, e1.2, e2.1, e2.2]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hcc : c = c' := by
    subst hss
    have : (Fintype.card S : ℝ) * (c - c') = 0 := by linarith [e1.1, e2.1]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  refine ⟨hcc, hss, fun hs => ?_⟩
  funext x
  have hx1 : ({x} : Finset S).Nonempty := singleton_nonempty x
  have hx2 : ({x} : Finset S) ≠ univ := by
    intro h; have := congrArg Finset.card h; rw [card_singleton, card_univ] at this; omega
  have := (h1 {x} hx1 hx2).symm.trans (h2 {x} hx1 hx2)
  simp only [pr, sum_singleton] at this
  rw [← hcc, ← hss] at this
  have : s * (P x - P' x) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

end T1a

/-- **Theorem 6.1, n = 3**: every partition with at least three cells is the partition into singletons,
so (i) holds for every set function. -/
theorem T1a_n3_inv (hn : Fintype.card S = 3) (m : Finset S → ℝ) : Inv3plus m := by
  have key : ∀ π : Part S, 3 ≤ kk π → π.parts = (⊥ : Part S).parts := by
    intro π hk
    have hle : kk π ≤ 3 := by
      have := π.card_parts_le_card; unfold kk; rw [card_univ] at this; omega
    have hk3 : π.parts.card = 3 := by unfold kk at hk hle; omega
    have h1 : ∀ E ∈ π.parts, E.card = 1 := by
      intro E hE
      by_contra hne
      have hpos := (π.nonempty_of_mem_parts hE).card_pos
      have h2 : 2 ≤ E.card := by omega
      have hsum := π.sum_card_parts
      rw [card_univ, hn, ← Finset.add_sum_erase _ _ hE] at hsum
      have : (π.parts.erase E).card ≤ ∑ F ∈ π.parts.erase E, F.card := by
        rw [card_eq_sum_ones]; apply Finset.sum_le_sum; intro F hF
        exact (π.nonempty_of_mem_parts (mem_of_mem_erase hF)).card_pos
      rw [card_erase_of_mem hE, hk3] at this
      omega
    apply eq_of_subset_of_card_le
    · intro E hE
      obtain ⟨x, rfl⟩ := card_eq_one.mp (h1 E hE)
      rw [Finpartition.parts_bot]; simp
    · rw [Finpartition.card_bot, card_univ, hn, hk3]
  intro π π' hk hk'
  have e1 := key π hk; have e2 := key π' hk'
  simp [icpt, slope, msb, mcb, Ss, Sc, kk, e1, e2]

/-- the capacity on three states used to show that affinity can fail for `n = 3` -/
noncomputable def m3 (A : Finset (Fin 3)) : ℝ := if A = univ ∨ A = {0, 1} then 1 else 0

/-- **Theorem 6.1, n = 3**: a capacity that is not affine in a probability. -/
theorem T1a_n3_not_affine : IsCapacity m3 ∧ ¬ AffineInProb m3 := by
  refine ⟨⟨by simp [m3]; decide, by simp [m3], fun A => ?_, fun A B hAB => ?_⟩, ?_⟩
  · unfold m3; split_ifs <;> norm_num
  · unfold m3
    split_ifs with h1 h2 h2
    · exact le_refl _
    · exfalso; apply h2
      rcases h1 with rfl | rfl
      · left; exact Finset.univ_subset_iff.mp hAB
      · revert hAB; revert B; decide
    · norm_num
    · exact le_refl _
  · rintro ⟨c, s, P, _, _, h⟩
    have e0 := h {0} (by simp) (by decide)
    have e1 := h {1} (by simp) (by decide)
    have e2 := h {2} (by simp) (by decide)
    have e01 := h {0, 1} (by simp) (by decide)
    have e02 := h {0, 2} (by simp) (by decide)
    have v0 : m3 {0} = 0 := by unfold m3; rw [if_neg (by decide)]
    have v1 : m3 {1} = 0 := by unfold m3; rw [if_neg (by decide)]
    have v2 : m3 {2} = 0 := by unfold m3; rw [if_neg (by decide)]
    have v01 : m3 {0, 1} = 1 := by unfold m3; rw [if_pos (by decide)]
    have v02 : m3 {0, 2} = 0 := by unfold m3; rw [if_neg (by decide)]
    rw [v0] at e0; rw [v1] at e1; rw [v2] at e2; rw [v01] at e01; rw [v02] at e02
    simp only [pr, sum_singleton] at e0 e1 e2
    simp only [pr] at e01 e02
    rw [sum_pair (by decide)] at e01 e02
    nlinarith

/-! ### Theorem 6.2: single-cell sums over three-cell partitions -/

/-- (i) of Thm 6.2 -/
def InvSs3 (m : Finset S → ℝ) : Prop := ∀ π π' : Part S, kk π = 3 → kk π' = 3 → Ss m π = Ss m π'

/-- (ii) of Thm 6.2: `m(A) = c + μ(A)` for `1 ≤ |A| ≤ n - 2`, with `μ` additive -/
def FormT1c (m : Finset S → ℝ) (c : ℝ) (μ : S → ℝ) : Prop :=
  ∀ A : Finset S, A.Nonempty → A.card + 2 ≤ Fintype.card S → m A = c + ∑ x ∈ A, μ x

/-- a cell of a three-cell partition has at most `n - 2` states -/
lemma cell_card_le (π : Part S) (hk : kk π = 3) {E : Finset S} (hE : E ∈ π.parts) :
    E.card + 2 ≤ Fintype.card S := by
  have hsum := π.sum_card_parts
  rw [card_univ, ← Finset.add_sum_erase _ _ hE] at hsum
  have : (π.parts.erase E).card ≤ ∑ F ∈ π.parts.erase E, F.card := by
    rw [card_eq_sum_ones]; apply Finset.sum_le_sum; intro F hF
    exact (π.nonempty_of_mem_parts (mem_of_mem_erase hF)).card_pos
  rw [card_erase_of_mem hE] at this; unfold kk at hk; rw [hk] at this
  omega

lemma sum_parts_mu (π : Part S) (μ : S → ℝ) : ∑ E ∈ π.parts, ∑ x ∈ E, μ x = ∑ x, μ x :=
  sum_parts_pr π μ

/-- a three-cell partition `{{x}, {y}, S \ {x, y}}` -/
lemma exists_part_xy (hn : 3 ≤ Fintype.card S) (x y : S) (hxy : x ≠ y) :
    ∃ π : Part S, π.parts = {{x}, {y}, univ \ {x, y}} ∧ kk π = 3 := by
  obtain ⟨z, hzx, hzy⟩ := exists_third hn x y
  have hDne : (univ \ ({x, y} : Finset S)).Nonempty := ⟨z, by simp [hzx, hzy]⟩
  have d1 : Disjoint ({x} : Finset S) {y} := by simpa using hxy
  have d2 : Disjoint ({x} : Finset S) (univ \ {x, y}) := by simp
  have d3 : Disjoint ({y} : Finset S) (univ \ {x, y}) := by simp
  have cov : ∀ w, w ∈ ({x} : Finset S) ∨ w ∈ ({y} : Finset S) ∨ w ∈ univ \ ({x, y} : Finset S) := by
    intro w; by_cases h1 : w = x
    · simp [h1]
    · by_cases h2 : w = y
      · simp [h2]
      · simp [h1, h2]
  exact ⟨part3 {x} {y} _ (singleton_nonempty x) (singleton_nonempty y) hDne d1 d2 d3 cov, rfl,
    card3 {x} {y} _ (singleton_nonempty x) (singleton_nonempty y) d1 d2 d3⟩

/-- **Theorem 6.2, (ii) ⇒ (i)**, with `Σ_s(π) = 3c + μ(S)`. -/
theorem formT1c_to_inv (m : Finset S → ℝ) (c : ℝ) (μ : S → ℝ) (h : FormT1c m c μ) :
    ∀ π : Part S, kk π = 3 → Ss m π = 3 * c + ∑ x, μ x := by
  intro π hk
  unfold Ss
  rw [Finset.sum_congr rfl (fun E hE => h E (π.nonempty_of_mem_parts hE) (cell_card_le π hk hE))]
  rw [Finset.sum_add_distrib, sum_parts_mu]
  simp only [sum_const, nsmul_eq_mul]; unfold kk at hk; rw [hk]; norm_num

/-- the induction step shared by Theorems 6.1 and 6.2: additivity up to `c` gives the form -/
lemma form_of_additive (m : Finset S → ℝ) (c : ℝ)
    (hadd : ∀ A B : Finset S, A.Nonempty → B.Nonempty → Disjoint A B →
      (A ∪ B).card + 2 ≤ Fintype.card S → m A + m B - m (A ∪ B) = c) :
    FormT1c m c (fun x => m {x} - c) := by
  intro A
  induction A using Finset.induction_on with
  | empty => intro h; exact absurd h (by simp)
  | insert x A hx ih =>
    intro _ hcard
    rcases A.eq_empty_or_nonempty with hA | hA
    · subst hA; simp
    · have hc' : (insert x A).card = A.card + 1 := card_insert_of_notMem hx
      have e := hadd {x} A (singleton_nonempty x) hA (by simpa using hx)
        (by rw [← insert_eq]; omega)
      rw [← insert_eq] at e
      rw [sum_insert hx]
      linarith [ih hA (by omega)]

section T1c

variable (m : Finset S → ℝ) (hm : IsCapacity m)
include hm

/-- **Theorem 6.2, (i) ⇒ (ii)**, case `n ≥ 5` (associativity argument (J1), (J2)). -/
theorem inv_to_formT1c_ge5 (hn : 5 ≤ Fintype.card S) (hinv : InvSs3 m) :
    ∃ c : ℝ, FormT1c m c (fun x => m {x} - c) := by
  have hn3 : 3 ≤ Fintype.card S := by omega
  -- δ
  let δ : Finset S → Finset S → ℝ := fun A B => m (A ∪ B) - m A - m B
  -- (J1)
  have J1 : ∀ A B D E : Finset S, A.Nonempty → B.Nonempty → D.Nonempty → E.Nonempty →
      Disjoint A B → Disjoint A D → Disjoint A E → Disjoint B D → Disjoint B E → Disjoint D E →
      (∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ D ∨ x ∈ E) → δ A B = δ D E := by
    intro A B D E hA hB hD hE hAB hAD hAE hBD hBE hDE hcov
    have dAB_D : Disjoint (A ∪ B) D := Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩
    have dAB_E : Disjoint (A ∪ B) E := Finset.disjoint_union_left.mpr ⟨hAE, hBE⟩
    have dA_DE : Disjoint A (D ∪ E) := Finset.disjoint_union_right.mpr ⟨hAD, hAE⟩
    have dB_DE : Disjoint B (D ∪ E) := Finset.disjoint_union_right.mpr ⟨hBD, hBE⟩
    have cov1 : ∀ x, x ∈ A ∪ B ∨ x ∈ D ∨ x ∈ E := by
      intro x; rcases hcov x with h | h | h | h <;> simp [h]
    have cov2 : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ D ∪ E := by
      intro x; rcases hcov x with h | h | h | h <;> simp [h]
    let π1 := part3 (A ∪ B) D E (hA.mono subset_union_left) hD hE dAB_D dAB_E hDE cov1
    let π2 := part3 A B (D ∪ E) hA hB (hD.mono subset_union_left) hAB dA_DE dB_DE cov2
    have k1 : kk π1 = 3 := card3 _ _ _ (hA.mono subset_union_left) hD dAB_D dAB_E hDE
    have k2 : kk π2 = 3 := card3 _ _ _ hA hB hAB dA_DE dB_DE
    have e := hinv π1 π2 k1 k2
    unfold Ss at e
    change ∑ F ∈ ({A ∪ B, D, E} : Finset (Finset S)), m F
      = ∑ F ∈ ({A, B, D ∪ E} : Finset (Finset S)), m F at e
    rw [sum3 m _ _ _ (hA.mono subset_union_left) hD dAB_D dAB_E hDE,
      sum3 m _ _ _ hA hB hAB dA_DE dB_DE] at e
    simp only [δ]; linarith
  -- (L2) independence of the splitting when at least two states are outside
  have L2 : ∀ A B A' B' : Finset S, A.Nonempty → B.Nonempty → A'.Nonempty → B'.Nonempty →
      Disjoint A B → Disjoint A' B' → A ∪ B = A' ∪ B' → (A ∪ B).card + 2 ≤ Fintype.card S →
      δ A B = δ A' B' := by
    intro A B A' B' hA hB hA' hB' hAB hA'B' heq hcard
    set R := univ \ (A ∪ B) with hR
    have hRc : 2 ≤ R.card := by
      rw [hR, card_sdiff_of_subset (subset_univ _), card_univ]; omega
    obtain ⟨u, hu⟩ : R.Nonempty := card_pos.mp (by omega)
    have hR2 : (R.erase u).Nonempty := by rw [← card_pos, card_erase_of_mem hu]; omega
    have huAB : u ∉ A ∪ B := by
      have := hu; simp only [hR, mem_sdiff, mem_univ, true_and] at this; exact this
    have hxR : ∀ x ∈ R.erase u, x ∉ A ∪ B := fun x hx => by
      have := mem_of_mem_erase hx; simp only [hR, mem_sdiff, mem_univ, true_and] at this; exact this
    have key : ∀ C D : Finset S, C.Nonempty → D.Nonempty → Disjoint C D → C ∪ D = A ∪ B →
        δ C D = δ {u} (R.erase u) := by
      intro C D hC hD hCD hCDe
      have hCsub : C ⊆ A ∪ B := hCDe ▸ subset_union_left
      have hDsub : D ⊆ A ∪ B := hCDe ▸ subset_union_right
      apply J1 C D {u} (R.erase u) hC hD (singleton_nonempty u) hR2 hCD
      · rw [Finset.disjoint_singleton_right]; intro h; exact huAB (hCsub h)
      · rw [Finset.disjoint_left]; intro x hx hx2; exact hxR x hx2 (hCsub hx)
      · rw [Finset.disjoint_singleton_right]; intro h; exact huAB (hDsub h)
      · rw [Finset.disjoint_left]; intro x hx hx2; exact hxR x hx2 (hDsub hx)
      · simp
      · intro x
        by_cases hx : x ∈ A ∪ B
        · rw [← hCDe] at hx; rcases mem_union.mp hx with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · by_cases hxu : x = u
          · exact Or.inr (Or.inr (Or.inl (by simp [hxu])))
          · exact Or.inr (Or.inr (Or.inr (by simp [hR, hx, hxu])))
    rw [key A B hA hB hAB rfl, key A' B' hA' hB' hA'B' heq.symm]
  -- (J2')
  have J2 : ∀ A B D : Finset S, A.Nonempty → B.Nonempty → D.Nonempty →
      Disjoint A B → Disjoint A D → Disjoint B D → (A ∪ B ∪ D).card + 2 ≤ Fintype.card S →
      δ A B = δ B D := by
    intro A B D hA hB hD hAB hAD hBD hcard
    have h := L2 (A ∪ B) D A (B ∪ D) (hA.mono subset_union_left) hD hA (hB.mono subset_union_left)
      (Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩) (Finset.disjoint_union_right.mpr ⟨hAB, hAD⟩)
      (by rw [union_assoc]) hcard
    simp only [δ] at h ⊢
    rw [show A ∪ (B ∪ D) = A ∪ B ∪ D by rw [union_assoc]] at h
    linarith
  -- singletons
  let f : S → S → ℝ := fun x y => δ {x} {y}
  have fsym : ∀ x y, f x y = f y x := by
    intro x y; simp only [f, δ, union_comm]; ring
  have f3 : ∀ x y z : S, x ≠ y → x ≠ z → y ≠ z → f y x = f x z := by
    intro x y z hxy hxz hyz
    apply J2 {y} {x} {z} (singleton_nonempty y) (singleton_nonempty x) (singleton_nonempty z)
      (by simpa using hxy.symm) (by simpa using hyz) (by simpa using hxz)
    have : ({y} ∪ {x} ∪ {z} : Finset S).card ≤ 3 := by
      calc ({y} ∪ {x} ∪ {z} : Finset S).card ≤ ({y} ∪ {x} : Finset S).card + 1 := by
            have := card_union_le ({y} ∪ {x} : Finset S) {z}; simpa using this
        _ ≤ 1 + 1 + 1 := by have := card_union_le ({y} : Finset S) {x}; simp at this ⊢; omega
    omega
  have fxz : ∀ x y z : S, x ≠ y → x ≠ z → y ≠ z → f x y = f x z := by
    intro x y z hxy hxz hyz; rw [fsym]; exact f3 x y z hxy hxz hyz
  obtain ⟨x0⟩ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y0, hy0⟩ := exists_other hn3 x0
  set d2 := f x0 y0 with hd2
  have fall : ∀ u v : S, u ≠ v → f u v = d2 := by
    intro u v huv
    have hx0y0 : x0 ≠ y0 := hy0.symm
    by_cases hu1 : u = x0
    · rw [hu1] at huv ⊢
      by_cases hv : v = y0
      · rw [hv]
      · exact fxz x0 v y0 huv hx0y0 hv
    by_cases hu2 : u = y0
    · rw [hu2] at huv ⊢
      by_cases hv : v = x0
      · rw [hv, fsym]
      · rw [fxz y0 v x0 huv hy0 hv, fsym]
    by_cases hv1 : v = x0
    · rw [hv1, fsym]; exact fxz x0 u y0 (Ne.symm (hv1 ▸ huv)) hx0y0 hu2
    by_cases hv2 : v = y0
    · rw [hv2, fsym, fxz y0 u x0 (Ne.symm (hv2 ▸ huv)) hy0 hu1, fsym]
    · rw [fxz u v x0 huv hu1 hv1, fsym]; exact fxz x0 u y0 (Ne.symm hu1) hx0y0 hu2
  -- all δ equal d2
  have δall : ∀ A B : Finset S, A.Nonempty → B.Nonempty → Disjoint A B →
      (A ∪ B).card + 2 ≤ Fintype.card S → δ A B = d2 := by
    intro A B hA hB hAB hcard
    rcases Nat.lt_or_ge ((A ∪ B).card + 2) (Fintype.card S) with hlt | hge
    · -- at least three states outside
      obtain ⟨y, hy⟩ := hB
      obtain ⟨z, hz⟩ : ∃ z, z ∉ A ∪ B := by
        by_contra h; push Not at h
        have : (A ∪ B) = univ := eq_univ_of_forall h
        rw [this, card_univ] at hlt; omega
      set A' := (A ∪ B).erase y with hA'
      have hyA : y ∉ A := fun h => Finset.disjoint_left.mp hAB h hy
      have hA'ne : A'.Nonempty := by
        obtain ⟨a, ha⟩ := hA
        exact ⟨a, mem_erase.mpr ⟨fun h => hyA (h ▸ ha), mem_union_left _ ha⟩⟩
      have hyU : y ∈ A ∪ B := mem_union_right _ hy
      have e1 : δ A B = δ A' {y} := by
        apply L2 A B A' {y} hA ⟨y, hy⟩ hA'ne (singleton_nonempty y) hAB (by simp [hA'])
          (by rw [hA', union_comm ((A ∪ B).erase y) {y}, ← insert_eq, insert_erase hyU]) hcard
      have hzy : z ≠ y := fun h => hz (h ▸ hyU)
      have e2 : δ A' {y} = δ {y} {z} := by
        apply J2 A' {y} {z} hA'ne (singleton_nonempty y) (singleton_nonempty z) (by simp [hA'])
          (by rw [Finset.disjoint_singleton_right]; simp [hA', hz])
          (by simpa using hzy.symm)
        have : A' ∪ {y} ∪ {z} = insert z (A ∪ B) := by
          rw [hA', union_comm ((A ∪ B).erase y) {y}, ← insert_eq, insert_erase hyU, union_comm, ← insert_eq]
        rw [this, card_insert_of_notMem hz]; omega
      rw [e1, e2]; exact fall y z hzy.symm
    · -- exactly two states outside
      have h2 : (univ \ (A ∪ B)).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega
      obtain ⟨u, v, huv, huvE⟩ := card_eq_two.mp h2
      have hu : u ∉ A ∪ B := by
        have : u ∈ univ \ (A ∪ B) := by rw [huvE]; simp
        simpa using this
      have hv : v ∉ A ∪ B := by
        have : v ∈ univ \ (A ∪ B) := by rw [huvE]; simp
        simpa using this
      have e := J1 A B {u} {v} hA hB (singleton_nonempty u) (singleton_nonempty v) hAB
        (by rw [Finset.disjoint_singleton_right]; intro h; exact hu (mem_union_left _ h))
        (by rw [Finset.disjoint_singleton_right]; intro h; exact hv (mem_union_left _ h))
        (by rw [Finset.disjoint_singleton_right]; intro h; exact hu (mem_union_right _ h))
        (by rw [Finset.disjoint_singleton_right]; intro h; exact hv (mem_union_right _ h))
        (by simpa using huv)
        (by
          intro x
          by_cases hx : x ∈ A ∪ B
          · rcases mem_union.mp hx with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · have : x ∈ univ \ (A ∪ B) := by simp [hx]
            rw [huvE] at this
            rcases mem_insert.mp this with h | h
            · exact Or.inr (Or.inr (Or.inl (by simp [h])))
            · exact Or.inr (Or.inr (Or.inr (by simpa using h))))
      rw [e]; exact fall u v huv
  refine ⟨-d2, form_of_additive m (-d2) ?_⟩
  intro A B hA hB hAB hcard
  have := δall A B hA hB hAB hcard
  simp only [δ] at this; linarith

/-- **Theorem 6.2, (i) ⇒ (ii)**, case `n = 4`. -/
theorem inv_to_formT1c_eq4 (hn : Fintype.card S = 4) (hinv : InvSs3 m) :
    ∃ c : ℝ, FormT1c m c (fun x => m {x} - c) := by
  have hn3 : 3 ≤ Fintype.card S := by omega
  obtain ⟨x0⟩ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y0, hy0⟩ := exists_other hn3 x0
  obtain ⟨π0, hπ0, hk0⟩ := exists_part_xy hn3 x0 y0 hy0.symm
  set σ := Ss m π0
  set c := (∑ u, m {u}) - σ with hc
  refine ⟨c, ?_⟩
  intro A hA hcard
  rw [hn] at hcard
  have hc1 : A.card = 1 ∨ A.card = 2 := by have := hA.card_pos; omega
  rcases hc1 with h1 | h2
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h1; simp
  · obtain ⟨z, w, hzw, rfl⟩ := card_eq_two.mp h2
    have hc2 : (univ \ ({z, w} : Finset S)).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hzw, hn]
    obtain ⟨x, y, hxy, hxyE⟩ := card_eq_two.mp hc2
    obtain ⟨π, hπ, hk⟩ := exists_part_xy hn3 x y hxy
    have e := hinv π π0 hk hk0
    unfold Ss at e; rw [hπ] at e
    have hcompl : univ \ ({x, y} : Finset S) = {z, w} := by
      rw [← hxyE]; ext a; simp
    rw [hcompl] at e
    have hxz : x ∉ ({z, w} : Finset S) := by
      have : x ∈ univ \ ({z, w} : Finset S) := by rw [hxyE]; simp
      simpa using this
    have hyz : y ∉ ({z, w} : Finset S) := by
      have : y ∈ univ \ ({z, w} : Finset S) := by rw [hxyE]; simp
      simpa using this
    rw [sum3 m {x} {y} {z, w} (singleton_nonempty x) (singleton_nonempty y)
      (by simpa using hxy) (by simpa using hxz) (by simpa using hyz)] at e
    have huniv : (univ : Finset S) = {x, y} ∪ {z, w} := by
      rw [← hxyE]; ext a; simp; tauto
    have hdisj : Disjoint ({x, y} : Finset S) {z, w} := by
      rw [← hxyE]; exact sdiff_disjoint
    have hsum : ∑ u, m {u} = m {x} + m {y} + (m {z} + m {w}) := by
      rw [huniv, sum_union hdisj, sum_pair hxy, sum_pair hzw]
    rw [sum_pair hzw]
    have : σ = m {x} + m {y} + m {z, w} := e.symm
    linarith

/-- **Theorem 6.2**: for `n ≥ 4`, (i) ⇔ (ii). -/
theorem T1c (hn : 4 ≤ Fintype.card S) :
    InvSs3 m ↔ ∃ c : ℝ, ∃ μ : S → ℝ, FormT1c m c μ := by
  constructor
  · intro hinv
    rcases Nat.lt_or_ge (Fintype.card S) 5 with h | h
    · obtain ⟨c, hc⟩ := inv_to_formT1c_eq4 m hm (by omega) hinv; exact ⟨c, _, hc⟩
    · obtain ⟨c, hc⟩ := inv_to_formT1c_ge5 m hm h hinv; exact ⟨c, _, hc⟩
  · rintro ⟨c, μ, h⟩ π π' hk hk'
    rw [formT1c_to_inv m c μ h π hk, formT1c_to_inv m c μ h π' hk']

/-- **Theorem 6.2, uniqueness and sign**: `(c, μ)` is unique and `μ ≥ 0`. -/
theorem T1c_unique (hn : 4 ≤ Fintype.card S) (c c' : ℝ) (μ μ' : S → ℝ)
    (h : FormT1c m c μ) (h' : FormT1c m c' μ') : c = c' ∧ μ = μ' ∧ ∀ x, 0 ≤ μ x := by
  have hn3 : 3 ≤ Fintype.card S := by omega
  have pair : ∀ (c : ℝ) (μ : S → ℝ), FormT1c m c μ → ∀ x y : S, x ≠ y →
      m {x} + m {y} - m {x, y} = c ∧ μ x = m {x} - c := by
    intro c μ h x y hxy
    have h1 := h {x} (singleton_nonempty x) (by simp; omega)
    have h2 := h {y} (singleton_nonempty y) (by simp; omega)
    have h3 := h {x, y} (by simp) (by rw [card_pair hxy]; omega)
    rw [sum_singleton] at h1 h2; rw [sum_pair hxy] at h3
    constructor <;> linarith
  obtain ⟨x0⟩ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y0, hy0⟩ := exists_other hn3 x0
  have hcc : c = c' := ((pair c μ h x0 y0 hy0.symm).1).symm.trans (pair c' μ' h' x0 y0 hy0.symm).1
  refine ⟨hcc, ?_, ?_⟩
  · funext x
    obtain ⟨y, hyx⟩ := exists_other hn3 x
    rw [(pair c μ h x y hyx.symm).2, (pair c' μ' h' x y hyx.symm).2, hcc]
  · intro x
    obtain ⟨y, hyx⟩ := exists_other hn3 x
    have hmono := hm.mono {y} {x, y} (by simp)
    have := pair c μ h x y hyx.symm
    linarith [this.1, this.2]

end T1c

/-! ### Theorem 6.3: three-cell partitions only -/

/-- (I3): `(c(π), s(π))` is the same for all partitions into exactly three cells -/
def Inv3 (m : Finset S → ℝ) : Prop :=
  ∀ π π' : Part S, kk π = 3 → kk π' = 3 → icpt m π = icpt m π' ∧ slope m π = slope m π'

lemma idx3 (m : Finset S → ℝ) (π : Part S) (hk : kk π = 3) :
    slope m π = Sc m π - Ss m π ∧ icpt m π = (2 * Ss m π - Sc m π) / 3 := by
  unfold icpt slope msb mcb; rw [hk]; push_cast
  constructor <;> ring

lemma inv3_iff (m : Finset S → ℝ) :
    Inv3 m ↔ ∀ π π' : Part S, kk π = 3 → kk π' = 3 → Ss m π = Ss m π' ∧ Sc m π = Sc m π' := by
  constructor
  · intro h π π' hk hk'
    obtain ⟨h1, h2⟩ := h π π' hk hk'
    rw [(idx3 m π hk).1, (idx3 m π' hk').1] at h2
    rw [(idx3 m π hk).2, (idx3 m π' hk').2] at h1
    constructor <;> linarith
  · intro h π π' hk hk'
    obtain ⟨h1, h2⟩ := h π π' hk hk'
    rw [(idx3 m π hk).1, (idx3 m π' hk').1, (idx3 m π hk).2, (idx3 m π' hk').2, h1, h2]
    exact ⟨rfl, rfl⟩

/-- from `m = c + μ` on interior events with `μ ≥ 0` to affinity in a probability -/
lemma affine_of_mu (hne : Nonempty S) (m : Finset S → ℝ) (c : ℝ) (μ : S → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hall : ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c + ∑ x ∈ A, μ x) : AffineInProb m := by
  set s := ∑ x, μ x with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun x _ => hμ x)
  rcases hs0.lt_or_eq with hspos | hszero
  · refine ⟨c, s, fun x => μ x / s, hs0, ⟨fun x => div_nonneg (hμ x) hspos.le, ?_⟩, ?_⟩
    · rw [← Finset.sum_div, ← hs, div_self hspos.ne']
    · intro A hA hAu
      rw [hall A hA hAu]; unfold pr
      rw [← Finset.sum_div, mul_div_cancel₀ _ hspos.ne']
  · have hμ0 : ∀ x, μ x = 0 := by
      intro x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hμ x)).mp (hs.symm.trans hszero.symm)
      exact this x (mem_univ x)
    have hcard : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.mpr hne
    refine ⟨c, s, fun _ => 1 / (Fintype.card S : ℝ), hs0,
      ⟨fun _ => by positivity, by rw [Finset.sum_const, card_univ, nsmul_eq_mul]; field_simp⟩, ?_⟩
    intro A hA hAu
    rw [hall A hA hAu, ← hszero]; simp [hμ0]

section T1b

variable (m : Finset S → ℝ) (hm : IsCapacity m)
include hm

/-- **Theorem 6.3 (1)**: for `n ≥ 5`, (I3) holds iff `m` is affine in a probability. -/
theorem T1b_ge5 (hn : 5 ≤ Fintype.card S) : Inv3 m ↔ AffineInProb m := by
  have hn3 : 3 ≤ Fintype.card S := by omega
  constructor
  · intro hinv
    have hsums := (inv3_iff m).mp hinv
    have hSs : InvSs3 m := fun π π' hk hk' => (hsums π π' hk hk').1
    obtain ⟨c, μ, hform⟩ := (T1c m hm (by omega)).mp hSs
    have hμ := (T1c_unique m hm (by omega) c c μ μ hform hform).2.2
    obtain ⟨x0⟩ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y0, hy0⟩ := exists_other hn3 x0
    obtain ⟨π0, _, hk0⟩ := exists_part_xy hn3 x0 y0 hy0.symm
    set τ := Sc m π0
    set s := ∑ x, μ x with hs
    have hsc : ∀ π : Part S, kk π = 3 → Sc m π = τ := fun π hk => (hsums π π0 hk hk0).2
    -- events with n - 1 states
    have hco : ∀ x, m (univ \ {x}) = τ - 2 * c - s - μ x := by
      intro x
      obtain ⟨y, hyx⟩ := exists_other hn3 x
      obtain ⟨z, hzx, hzy⟩ := exists_third hn3 x y
      set B : Finset S := {y, z} with hB
      set D : Finset S := univ \ {x, y, z} with hD
      have hxyz : ({x, y, z} : Finset S).card = 3 := by
        rw [card_insert_of_notMem (by simp [hyx.symm, hzx.symm]), card_pair hzy.symm]
      have hDc : D.card = Fintype.card S - 3 := by
        rw [hD, card_sdiff_of_subset (subset_univ _), card_univ, hxyz]
      have hDne : D.Nonempty := card_pos.mp (by omega)
      have d1 : Disjoint ({x} : Finset S) B := by simp [hB, hyx.symm, hzx.symm]
      have d2 : Disjoint ({x} : Finset S) D := by simp [hD]
      have d3 : Disjoint B D := by
        rw [Finset.disjoint_left]; intro a ha haD; simp [hB] at ha; simp [hD] at haD; tauto
      have cov : ∀ a, a ∈ ({x} : Finset S) ∨ a ∈ B ∨ a ∈ D := by
        intro a; by_cases h1 : a = x
        · simp [h1]
        · by_cases h2 : a = y
          · simp [hB, h2]
          · by_cases h3 : a = z
            · simp [hB, h3]
            · simp [hD, h1, h2, h3]
      let π := part3 {x} B D (singleton_nonempty x) (by simp [hB]) hDne d1 d2 d3 cov
      have hk : kk π = 3 := card3 {x} B D (singleton_nonempty x) (by simp [hB]) d1 d2 d3
      have e := hsc π hk
      unfold Sc at e
      change ∑ E ∈ ({{x}, B, D} : Finset (Finset S)), m (univ \ E) = τ at e
      rw [sum3 (fun E => m (univ \ E)) {x} B D (singleton_nonempty x) (by simp [hB]) d1 d2 d3] at e
      have hcD : univ \ D = {x, y, z} := by ext a; simp [hD]
      have hBc : (univ \ B).card = Fintype.card S - 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hB, card_pair hzy.symm]
      have e1 := hform (univ \ B) (card_pos.mp (by omega)) (by omega)
      have e2 := hform {x, y, z} (by simp) (by omega)
      rw [hcD, e1, e2] at e
      rw [Finset.sum_sdiff_eq_sub (subset_univ _), ← hs, hB, sum_pair hzy.symm] at e
      rw [sum_insert (by simp [hyx.symm, hzx.symm]), sum_pair hzy.symm] at e
      linarith
    have hpair : ∀ x y : S, x ≠ y → m {x, y} = c + μ x + μ y := by
      intro x y hxy
      rw [hform {x, y} (by simp) (by rw [card_pair hxy]; omega), sum_pair hxy]; ring
    have hτ : τ = 3 * c + 2 * s := by
      obtain ⟨π, hπ, hk⟩ := exists_part_xy hn3 x0 y0 hy0.symm
      have e := hsc π hk
      unfold Sc at e; rw [hπ] at e
      have hd : Disjoint ({x0} : Finset S) {y0} := by simpa using hy0.symm
      rw [sum3 (fun E => m (univ \ E)) {x0} {y0} _ (singleton_nonempty x0) (singleton_nonempty y0)
        hd (by simp) (by simp)] at e
      have hcc : univ \ (univ \ ({x0, y0} : Finset S)) = {x0, y0} := by simp
      simp only [hcc, hco, hpair x0 y0 hy0.symm] at e
      linarith
    apply affine_of_mu ⟨x0⟩ m c μ hμ
    intro A hA hAu
    by_cases hc2 : A.card + 2 ≤ Fintype.card S
    · exact hform A hA hc2
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
        by_contra h; push Not at h; exact hAu (eq_univ_of_forall h)
      have hsub : A ⊆ univ \ {x} := by intro y hy; simp; rintro rfl; exact hx hy
      have hAeq : A = univ \ {x} := by
        apply eq_of_subset_of_card_le hsub
        rw [card_sdiff_of_subset (by simp), card_univ, card_singleton]
        have := card_le_card hsub
        omega
      rw [hAeq, hco x, Finset.sum_sdiff_eq_sub (by simp), sum_singleton, ← hs, hτ]; ring
  · rintro ⟨c, s, P, _, hP, hmA⟩
    apply (inv3_iff m).mpr
    intro π π' hk hk'
    have h1 := affine_sums m c s P hP hmA π (by omega)
    have h2 := affine_sums m c s P hP hmA π' (by omega)
    rw [hk] at h1; rw [hk'] at h2
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- the form (eq:n4) of Theorem 6.3 (2) -/
def FormN4 (m : Finset S → ℝ) (c t : ℝ) (μ : S → ℝ) : Prop :=
  ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c + ∑ x ∈ A, μ x + t * (if A.card = 3 then 1 else 0)

variable (hn : Fintype.card S = 4)
include hn

omit hm in
lemma formN4_sums (c t : ℝ) (μ : S → ℝ) (h : FormN4 m c t μ) (π : Part S) (hk : kk π = 3) :
    Ss m π = 3 * c + ∑ x, μ x ∧ Sc m π = 3 * c + 2 * ∑ x, μ x + 2 * t := by
  have hcell : ∀ E ∈ π.parts, E.card = 1 ∨ E.card = 2 := by
    intro E hE
    have h1 := cell_card_le π hk hE
    have h2 := (π.nonempty_of_mem_parts hE).card_pos
    omega
  have hint := fun E (hE : E ∈ π.parts) => part_interior π (by omega) hE
  constructor
  · unfold Ss
    rw [Finset.sum_congr rfl (fun E hE => h E (hint E hE).1 (hint E hE).2.1)]
    have : ∀ E ∈ π.parts, (if E.card = 3 then (1:ℝ) else 0) = 0 := by
      intro E hE; rcases hcell E hE with h1 | h1 <;> simp [h1]
    rw [Finset.sum_congr rfl (fun E hE => by rw [this E hE])]
    simp only [mul_zero, add_zero]
    rw [Finset.sum_add_distrib, sum_parts_mu]
    simp only [sum_const, nsmul_eq_mul]; unfold kk at hk; rw [hk]; norm_num
  · unfold Sc
    rw [Finset.sum_congr rfl (fun E hE => h _ (hint E hE).2.2.1 (hint E hE).2.2.2)]
    have hc : ∀ E ∈ π.parts, (if (univ \ E).card = 3 then (1:ℝ) else 0) = 2 - E.card := by
      intro E hE
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hn]
      rcases hcell E hE with h1 | h1 <;> simp [h1] <;> norm_num
    rw [Finset.sum_congr rfl (fun E hE => by rw [hc E hE])]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_sdiff_eq_sub (subset_univ _)]
    rw [Finset.sum_sub_distrib, sum_parts_mu, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hcs : ∑ E ∈ π.parts, (E.card : ℝ) = 4 := by
      have := π.sum_card_parts; rw [card_univ, hn] at this; exact_mod_cast this
    rw [hcs]
    simp only [sum_const, nsmul_eq_mul]; unfold kk at hk; rw [hk]; push_cast; ring

/-- **Theorem 6.3 (2)**: for `n = 4`, (I3) holds iff `m = c + μ + t 1{|A| = 3}` on interior events. -/
theorem T1b_eq4 : Inv3 m ↔ ∃ c t : ℝ, ∃ μ : S → ℝ, FormN4 m c t μ := by
  have hn3 : 3 ≤ Fintype.card S := by omega
  constructor
  · intro hinv
    have hsums := (inv3_iff m).mp hinv
    have hSs : InvSs3 m := fun π π' hk hk' => (hsums π π' hk hk').1
    obtain ⟨c, μ, hform⟩ := (T1c m hm (by omega)).mp hSs
    obtain ⟨x0⟩ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y0, hy0⟩ := exists_other hn3 x0
    obtain ⟨π0, _, hk0⟩ := exists_part_xy hn3 x0 y0 hy0.symm
    set τ := Sc m π0
    set s := ∑ x, μ x with hs
    have hpair : ∀ x y : S, x ≠ y → m {x, y} = c + μ x + μ y := by
      intro x y hxy
      rw [hform {x, y} (by simp) (by rw [card_pair hxy]; omega), sum_pair hxy]; ring
    let tt : S → ℝ := fun x => m (univ \ {x}) - c - (s - μ x)
    have tsum : ∀ x y : S, x ≠ y → tt x + tt y = τ - 3 * c - 2 * s := by
      intro x y hxy
      obtain ⟨π, hπ, hk⟩ := exists_part_xy hn3 x y hxy
      have e := (hsums π π0 hk hk0).2
      unfold Sc at e; rw [hπ] at e
      have hd : Disjoint ({x} : Finset S) {y} := by simpa using hxy
      rw [sum3 (fun E => m (univ \ E)) {x} {y} _ (singleton_nonempty x) (singleton_nonempty y)
        hd (by simp) (by simp)] at e
      have hcc : univ \ (univ \ ({x, y} : Finset S)) = {x, y} := by simp
      simp only [hcc, hpair x y hxy] at e
      have hτ' : ∑ E ∈ π0.parts, m (univ \ E) = τ := rfl
      simp only [tt]; linarith
    have tconst : ∀ x, tt x = tt x0 := by
      intro x
      by_cases hx : x = x0
      · rw [hx]
      · obtain ⟨z, hzx, hz0⟩ := exists_third hn3 x x0
        have := tsum x z (Ne.symm hzx); have := tsum x0 z (Ne.symm hz0); linarith
    refine ⟨c, tt x0, μ, ?_⟩
    intro A hA hAu
    have hc4 : A.card ≤ 3 := by
      have := card_le_card (subset_univ A)
      rw [card_univ, hn] at this
      rcases this.lt_or_eq with h | h
      · omega
      · exact absurd (eq_univ_of_card A (by rw [h, hn])) hAu
    rcases Nat.lt_or_ge A.card 3 with h | h
    · rw [if_neg (by omega), hform A hA (by omega)]; ring
    · have h3 : A.card = 3 := by omega
      rw [if_pos h3]
      obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
        by_contra h; push Not at h; exact hAu (eq_univ_of_forall h)
      have hsub : A ⊆ univ \ {x} := by intro y hy; simp; rintro rfl; exact hx hy
      have hAeq : A = univ \ {x} := by
        apply eq_of_subset_of_card_le hsub
        rw [card_sdiff_of_subset (by simp), card_univ, card_singleton, hn, h3]
      have := tconst x
      simp only [tt] at this
      rw [hAeq, Finset.sum_sdiff_eq_sub (by simp), sum_singleton, ← hs]
      linarith
  · rintro ⟨c, t, μ, h⟩
    apply (inv3_iff m).mpr
    intro π π' hk hk'
    have h1 := formN4_sums m hn c t μ h π hk
    have h2 := formN4_sums m hn c t μ h π' hk'
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

omit hm in
/-- **Theorem 6.3 (2), index values**: three-cell partitions give `(c - 2t/3, μ(S) + 2t)`, the
four-cell partition gives `(c - t/2, μ(S) + 2t)`. -/
theorem T1b_eq4_values (c t : ℝ) (μ : S → ℝ) (h : FormN4 m c t μ) :
    (∀ π : Part S, kk π = 3 → icpt m π = c - 2 * t / 3 ∧ slope m π = ∑ x, μ x + 2 * t) ∧
    (icpt m ⊥ = c - t / 2 ∧ slope m ⊥ = ∑ x, μ x + 2 * t) := by
  constructor
  · intro π hk
    have hs := formN4_sums m hn c t μ h π hk
    apply (inv_iff m π (by omega) _ _).mpr
    rw [hk]; push_cast
    constructor <;> linarith [hs.1, hs.2]
  · have hb : kk (⊥ : Part S) = 4 := by rw [bot_kk, hn]
    apply (inv_iff m ⊥ (by omega) _ _).mpr
    rw [hb, bot_Ss, bot_Sc]; push_cast
    have hint1 : ∀ x : S, ({x} : Finset S) ≠ univ := by
      intro x hx; have := congrArg Finset.card hx; rw [card_singleton, card_univ, hn] at this
      omega
    have hint2 : ∀ x : S, (univ \ {x} : Finset S).Nonempty := by
      intro x; apply card_pos.mp; rw [card_sdiff_of_subset (by simp), card_univ, hn]; simp
    have hint3 : ∀ x : S, (univ \ {x} : Finset S) ≠ univ := by
      intro x hx; have : x ∈ univ \ {x} := by rw [hx]; exact mem_univ x
      simp at this
    have hc3 : ∀ x : S, (univ \ {x} : Finset S).card = 3 := by
      intro x; rw [card_sdiff_of_subset (by simp), card_univ, hn]; simp
    constructor
    · rw [Finset.sum_congr rfl (fun x _ => h {x} (singleton_nonempty x) (hint1 x))]
      simp only [sum_singleton, card_singleton]
      simp only [show (1 = 3) = False from by decide, if_false, mul_zero, add_zero]
      rw [Finset.sum_add_distrib]; simp [card_univ, hn]; ring
    · rw [Finset.sum_congr rfl (fun x _ => h _ (hint2 x) (hint3 x))]
      simp only [hc3, if_true, mul_one]
      simp only [Finset.sum_sdiff_eq_sub (show ({_} : Finset S) ⊆ univ by simp), sum_singleton]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [card_univ, hn]; ring

/-- **Theorem 6.3 (2), uniqueness**: `(c, μ, t)` is unique and `μ ≥ 0`. -/
theorem T1b_eq4_unique (c t c' t' : ℝ) (μ μ' : S → ℝ) (h : FormN4 m c t μ) (h' : FormN4 m c' t' μ') :
    c = c' ∧ μ = μ' ∧ t = t' ∧ ∀ x, 0 ≤ μ x := by
  have toT1c : ∀ c t μ, FormN4 m c t μ → FormT1c m c μ := by
    intro c t μ h A hA hc
    rw [h A hA (by intro hu; rw [hu, card_univ] at hc; omega), if_neg (by rw [hn] at hc; omega)]
    ring
  obtain ⟨hcc, hμμ, hμ⟩ := T1c_unique m hm (by omega) c c' μ μ' (toT1c c t μ h) (toT1c c' t' μ' h')
  refine ⟨hcc, hμμ, ?_, hμ⟩
  obtain ⟨x0⟩ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hne : (univ \ {x0} : Finset S).Nonempty := by
    apply card_pos.mp; rw [card_sdiff_of_subset (by simp), card_univ, hn]; simp
  have hnu : (univ \ {x0} : Finset S) ≠ univ := by
    intro hx; have : x0 ∈ univ \ {x0} := by rw [hx]; exact mem_univ x0
    simp at this
  have hc3 : (univ \ {x0} : Finset S).card = 3 := by
    rw [card_sdiff_of_subset (by simp), card_univ, hn]; simp
  have e := (h _ hne hnu).symm.trans (h' _ hne hnu)
  rw [if_pos hc3, hcc, hμμ] at e
  linarith

end T1b

/-! ### Remark 6.8: null states -/

/-- a null state: `m(A ∪ {x}) = m(A)` for all `A` (CREDIT l.68) -/
def NullState (m : Finset S → ℝ) (x : S) : Prop := ∀ A : Finset S, m (A ∪ {x}) = m A

/-- **Remark 6.8, second claim (n ≥ 4)**: if null cells are allowed (invariance over all partitions
with at least three nonempty cells) and a null state exists, the common indices are `c = 0`, `s = 1`. -/
theorem null_forces (m : Finset S → ℝ) (hm : IsCapacity m) (hn : 4 ≤ Fintype.card S)
    (x : S) (hx : NullState m x) (hinv : Inv3plus m) :
    ∀ π : Part S, 3 ≤ kk π → icpt m π = 0 ∧ slope m π = 1 := by
  have hn3 : 3 ≤ Fintype.card S := by omega
  obtain ⟨c, s, P, _, hP, hmA⟩ := (T1a m hm hn).mp hinv
  have hsx : ∀ y, y ≠ x → s * P x = 0 := by
    intro y hyx
    have h1 := hmA {y} (singleton_nonempty y) (by
      intro h; have := congrArg Finset.card h; rw [card_singleton, card_univ] at this; omega)
    have hne : ({y, x} : Finset S) ≠ univ := by
      intro h; have := Finset.card_le_two (a := y) (b := x); rw [h, card_univ] at this; omega
    have h2 := hmA {y, x} (by simp) hne
    have h3 := hx {y}
    rw [show ({y} ∪ {x} : Finset S) = {y, x} by rfl] at h3
    simp only [pr, sum_singleton] at h1
    simp only [pr, sum_pair hyx] at h2
    linarith
  obtain ⟨y, hyx⟩ := exists_other hn3 x
  have hs0 := hsx y hyx
  have hc : c = 0 := by
    have h1 := hmA {x} (singleton_nonempty x) (by
      intro h; have := congrArg Finset.card h; rw [card_singleton, card_univ] at this; omega)
    have h0 := hx ∅
    simp only [empty_union, hm.empty] at h0
    simp only [pr, sum_singleton] at h1
    linarith
  have hs1 : s = 1 := by
    have hne : (univ \ {x} : Finset S).Nonempty := ⟨y, by simp [hyx]⟩
    have hnu : (univ \ {x} : Finset S) ≠ univ := by
      intro h; have : x ∈ univ \ {x} := by rw [h]; exact mem_univ x
      simp at this
    have h1 := hmA _ hne hnu
    have h2 := hx (univ \ {x})
    rw [show univ \ {x} ∪ {x} = (univ : Finset S) by simp, hm.univ] at h2
    have hpc : pr P (univ \ {x}) = 1 - P x := by
      unfold pr; rw [Finset.sum_sdiff_eq_sub (by simp), sum_singleton, hP.2]
    rw [hpc] at h1
    nlinarith
  intro π hk
  have := affine_to_inv m hm hn c s P hP hmA π hk
  rw [hc, hs1] at this; exact this

/-- the capacity on `Fin 3` with null state `0` used for the `n = 3` counterexample -/
noncomputable def mnull (A : Finset (Fin 3)) : ℝ := if ({1, 2} : Finset (Fin 3)) ⊆ A then 1 else 0

/-- **Remark 6.8, second claim, needs `n ≥ 4`**: for `n = 3` a capacity with a null state satisfies the
invariance (trivially) with `(c, s) = (-1/3, 1)`, so `c = 0` is not forced. -/
theorem null_n3_counterexample :
    IsCapacity mnull ∧ NullState mnull 0 ∧ Inv3plus mnull ∧
      icpt mnull ⊥ = -1/3 ∧ slope mnull ⊥ = 1 := by
  have hsub : ∀ A : Finset (Fin 3), ({1, 2} : Finset (Fin 3)) ⊆ A ∪ {0} ↔ ({1, 2} : Finset (Fin 3)) ⊆ A := by
    decide
  refine ⟨⟨by simp [mnull], by simp [mnull], fun A => ?_, fun A B hAB => ?_⟩, ?_, ?_, ?_⟩
  · unfold mnull; split_ifs <;> norm_num
  · unfold mnull
    split_ifs with h1 h2 h2
    · exact le_refl _
    · exact absurd (h1.trans hAB) h2
    · norm_num
    · exact le_refl _
  · intro A; unfold mnull; rw [if_congr (hsub A) rfl rfl]
  · exact T1a_n3_inv (by simp) mnull
  all_goals
    have v0 : mnull {0} = 0 := by unfold mnull; rw [if_neg (by decide)]
    have v1 : mnull {1} = 0 := by unfold mnull; rw [if_neg (by decide)]
    have v2 : mnull {2} = 0 := by unfold mnull; rw [if_neg (by decide)]
    have w0 : mnull (univ \ {0}) = 1 := by unfold mnull; rw [if_pos (by decide)]
    have w1 : mnull (univ \ {1}) = 0 := by unfold mnull; rw [if_neg (by decide)]
    have w2 : mnull (univ \ {2}) = 0 := by unfold mnull; rw [if_neg (by decide)]
    have hk : kk (⊥ : Part (Fin 3)) = 3 := by rw [bot_kk]; simp
    unfold icpt slope msb mcb
    rw [hk, bot_Ss, bot_Sc, Fin.sum_univ_three, Fin.sum_univ_three, v0, v1, v2, w0, w1, w2]
    norm_num

end LPF.Idx


namespace LPF.Idx.Empty

variable {S : Type*} [Fintype S] [DecidableEq S]

def NullEvent (m : Finset S → ℝ) (E : Finset S) : Prop := ∀ A : Finset S, m (A ∪ E) = m A

def Fine (m : Finset S → ℝ) : Prop := ∀ A, ¬ NullEvent m A → ∃ B, B ⊂ A ∧ 0 < m B ∧ m B < m A

theorem exists_nonnull_state (m : Finset S → ℝ) (hm : IsCapacity m) : ∃ x, ¬ NullEvent m {x} := by
  by_contra h
  push Not at h
  have : ∀ T : Finset S, m T = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact hm.empty
    | insert a T ha ih =>
      rw [insert_eq, union_comm, h a T, ih]
  have := this univ
  rw [hm.univ] at this; norm_num at this

theorem not_fine (m : Finset S → ℝ) (hm : IsCapacity m) : ¬ Fine m := by
  intro hf
  obtain ⟨x, hx⟩ := exists_nonnull_state m hm
  obtain ⟨B, hB, h0, _⟩ := hf {x} hx
  rw [ssubset_singleton_iff] at hB
  rw [hB, hm.empty] at h0; exact lt_irrefl _ h0

theorem not_fine_prob (P : S → ℝ) (hP : IsProb P) : ¬ Fine (pr P) := by
  apply not_fine
  refine ⟨by simp [pr], hP.2, fun A => ?_, fun A B h => sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hP.1 x)⟩
  refine ⟨sum_nonneg (fun x _ => hP.1 x), ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ => hP.1 x)).trans_eq hP.2

def atomOf (H : Finset (Finset S)) (x : S) : Finset S := univ.filter (fun y => ∀ E ∈ H, (x ∈ E ↔ y ∈ E))
def atoms (H : Finset (Finset S)) : Finset (Finset S) := univ.image (atomOf H)
noncomputable def nu (H : Finset (Finset S)) (E : Finset S) : ℝ :=
  ((atoms H).filter (fun A => A ⊆ E)).card / (atoms H).card
noncomputable def Hedge (H : Finset (Finset S)) : Prop :=
  (∀ x, 2 * (H.filter (fun E => x ∈ E)).card = H.card) ∧
  ∃ θ : ℝ, ∀ x, ∑ E ∈ H.filter (fun E => x ∈ E), nu H E = θ
noncomputable def NonDeg (m : Finset S → ℝ) (H : Finset (Finset S)) : Prop :=
  ∅ ∉ H ∧ univ ∉ H ∧ (∀ A ∈ atoms H, ¬ NullEvent m A) ∧ ¬ (∀ E ∈ H, ∀ F ∈ H, nu H E = nu H F)
noncomputable def mean (H : Finset (Finset S)) (f : Finset S → ℝ) : ℝ := (∑ E ∈ H, f E) / H.card
noncomputable def cov (H : Finset (Finset S)) (f g : Finset S → ℝ) : ℝ :=
  mean H (fun E => f E * g E) - mean H f * mean H g
noncomputable def bidx (m : Finset S → ℝ) (H : Finset (Finset S)) : ℝ := 1 - 2 * mean H m
noncomputable def aidx (m : Finset S → ℝ) (H : Finset (Finset S)) : ℝ :=
  1 - cov H m (nu H) / cov H (nu H) (nu H)
def Fit (m : Finset S → ℝ) : Prop :=
  ∀ H H' : Finset (Finset S), Hedge H → NonDeg m H → Hedge H' → NonDeg m H' →
    aidx m H = aidx m H' ∧ bidx m H = bidx m H'

def basic (π : Part S) : Finset (Finset S) := π.parts ∪ π.parts.image (fun E => univ \ E)

section Basic
variable (π : Part S) (hk : 3 ≤ kk π)

lemma compl_inj : Set.InjOn (fun E : Finset S => univ \ E) π.parts := by
  intro E _ F _ h
  have := congrArg (fun X : Finset S => univ \ X) h
  simpa using this

include hk in
lemma basic_disj : Disjoint π.parts (π.parts.image (fun E => univ \ E)) := by
  rw [Finset.disjoint_left]
  intro E hE h
  obtain ⟨F, hF, e⟩ := mem_image.mp h
  have h2 : 1 < (π.parts.erase F).card := by
    rw [card_erase_of_mem hF]; unfold kk at hk; omega
  obtain ⟨G, hG, K, hK, hGK⟩ := one_lt_card.mp h2
  have hsub : ∀ G ∈ π.parts.erase F, G = E := by
    intro G hG
    by_contra hne
    obtain ⟨y, hy⟩ := π.nonempty_of_mem_parts (mem_of_mem_erase hG)
    have hyF : y ∉ F := Finset.disjoint_left.mp
      (π.disjoint (mem_of_mem_erase hG) hF (ne_of_mem_erase hG)) hy
    have hyE : y ∈ E := by rw [← e]; simp [hyF]
    exact Finset.disjoint_left.mp (π.disjoint (mem_of_mem_erase hG) hE hne) hy hyE
  exact hGK ((hsub G hG).trans (hsub K hK).symm)

include hk in
lemma basic_sum (f : Finset S → ℝ) :
    ∑ E ∈ basic π, f E = ∑ E ∈ π.parts, f E + ∑ E ∈ π.parts, f (univ \ E) := by
  unfold basic
  rw [sum_union (basic_disj π hk), sum_image (compl_inj π)]

include hk in
lemma basic_card : (basic π).card = 2 * kk π := by
  unfold basic
  rw [card_union_of_disjoint (basic_disj π hk), card_image_of_injOn (compl_inj π)]; unfold kk; omega

lemma atom_basic (x : S) : atomOf (basic π) x = π.part x := by
  ext y
  simp only [atomOf, mem_filter, mem_univ, true_and]
  have hx : π.part x ∈ π.parts := π.part_mem.mpr (mem_univ x)
  constructor
  · intro h
    exact (h _ (mem_union_left _ hx)).mp (π.mem_part (mem_univ x))
  · intro hy E hE
    have key : ∀ F ∈ π.parts, (x ∈ F ↔ y ∈ F) := by
      intro F hF
      have hxp := π.mem_part (mem_univ x)
      constructor
      · intro h
        have : π.part x = F := π.part_eq_of_mem hF h
        rwa [this] at hy
      · intro h
        have e : π.part x = F := by
          by_contra hne
          exact Finset.disjoint_left.mp (π.disjoint hx hF hne) hy h
        rwa [e] at hxp
    rcases mem_union.mp hE with h | h
    · exact key E h
    · obtain ⟨F, hF, rfl⟩ := mem_image.mp h
      simp [key F hF]

lemma atoms_basic : atoms (basic π) = π.parts := by
  ext E
  simp only [atoms, mem_image, mem_univ, true_and, atom_basic]
  constructor
  · rintro ⟨x, rfl⟩; exact π.part_mem.mpr (mem_univ x)
  · intro hE
    obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hE
    exact ⟨x, π.part_eq_of_mem hE hx⟩

lemma nu_cell (E : Finset S) (hE : E ∈ π.parts) : nu (basic π) E = 1 / kk π := by
  unfold nu
  rw [atoms_basic]
  have : π.parts.filter (fun A => A ⊆ E) = {E} := by
    ext A
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hA, hsub⟩
      by_contra hne
      obtain ⟨y, hy⟩ := π.nonempty_of_mem_parts hA
      exact Finset.disjoint_left.mp (π.disjoint hA hE hne) hy (hsub hy)
    · rintro rfl; exact ⟨hE, Subset.refl _⟩
  rw [this]; simp [kk]

include hk in
lemma nu_compl (E : Finset S) (hE : E ∈ π.parts) :
    nu (basic π) (univ \ E) = ((kk π : ℝ) - 1) / kk π := by
  unfold nu
  rw [atoms_basic]
  have : π.parts.filter (fun A => A ⊆ univ \ E) = π.parts.erase E := by
    ext A
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hA, hsub⟩
      refine ⟨fun h => ?_, hA⟩
      subst h
      obtain ⟨y, hy⟩ := π.nonempty_of_mem_parts hA
      exact (mem_sdiff.mp (hsub hy)).2 hy
    · rintro ⟨hne, hA⟩
      exact ⟨hA, fun y hy => mem_sdiff.mpr ⟨mem_univ _,
        Finset.disjoint_left.mp (π.disjoint hA hE hne) hy⟩⟩
  rw [this, card_erase_of_mem hE, Nat.cast_sub (by unfold kk at hk; omega)]; simp [kk]

include hk in
theorem basic_hedge (m : Finset S → ℝ) (hm : IsCapacity m) (hnn : ∀ x, ¬ NullEvent m {x}) :
    Hedge (basic π) ∧ NonDeg m (basic π) := by
  have hk3 : (3:ℝ) ≤ kk π := by exact_mod_cast hk
  have hsum : ∀ (x : S) (f : Finset S → ℝ), ∑ E ∈ (basic π).filter (fun E => x ∈ E), f E
      = f (π.part x) + ∑ E ∈ π.parts.erase (π.part x), f (univ \ E) := by
    intro x f
    have hx : π.part x ∈ π.parts := π.part_mem.mpr (mem_univ x)
    rw [sum_filter, basic_sum π hk, ← sum_filter, ← sum_filter]
    have a : π.parts.filter (fun E => x ∈ E) = {π.part x} := by
      ext E; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hE, hxE⟩; exact (π.part_eq_of_mem hE hxE).symm
      · rintro rfl; exact ⟨hx, π.mem_part (mem_univ x)⟩
    have b : π.parts.filter (fun E => x ∈ univ \ E) = π.parts.erase (π.part x) := by
      ext E; simp only [mem_filter, mem_erase, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨hE, hxE⟩
        exact ⟨fun h => hxE (h ▸ π.mem_part (mem_univ x)), hE⟩
      · rintro ⟨hne, hE⟩
        exact ⟨hE, fun h => hne (π.part_eq_of_mem hE h).symm⟩
    rw [a, b, sum_singleton]
  have herase : ∀ x, (π.parts.erase (π.part x)).card = kk π - 1 := fun x =>
    card_erase_of_mem (π.part_mem.mpr (mem_univ x))
  refine ⟨⟨fun x => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h := hsum x (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one, herase] at h
    have : ((basic π).filter (fun E => x ∈ E)).card = 1 + (kk π - 1) := by exact_mod_cast h
    rw [this, basic_card π hk]; omega
  · refine ⟨1 / kk π + ((kk π : ℝ) - 1) * (((kk π : ℝ) - 1) / kk π), fun x => ?_⟩
    rw [hsum x, nu_cell π _ (π.part_mem.mpr (mem_univ x)),
      sum_congr rfl (fun E hE => nu_compl π hk E (mem_of_mem_erase hE)), sum_const, herase,
      nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  · intro h
    rcases mem_union.mp h with h | h
    · exact (π.nonempty_of_mem_parts h).ne_empty rfl
    · obtain ⟨E, hE, e⟩ := mem_image.mp h
      have := (part_interior π (by omega) hE).2.2.1
      rw [e] at this; exact this.ne_empty rfl
  · intro h
    rcases mem_union.mp h with h | h
    · exact (part_interior π (by omega) h).2.1 rfl
    · obtain ⟨E, hE, e⟩ := mem_image.mp h
      exact (part_interior π (by omega) hE).2.2.2 e
  · rw [atoms_basic]
    intro E hE h
    obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hE
    apply hnn x
    intro A
    apply le_antisymm
    · have := hm.mono (A ∪ {x}) (A ∪ E) (union_subset_union_right (by simpa using hx))
      rwa [h A] at this
    · exact hm.mono _ _ subset_union_left
  · intro h
    obtain ⟨E, hE⟩ : π.parts.Nonempty := card_pos.mp (by unfold kk at hk; omega)
    have := h E (mem_union_left _ hE) (univ \ E) (mem_union_right _ (mem_image_of_mem _ hE))
    rw [nu_cell π E hE, nu_compl π hk E hE, div_left_inj' (by linarith)] at this
    linarith

include hk in
theorem basic_a_b (m : Finset S → ℝ) :
    aidx m (basic π) = 1 - slope m π ∧ bidx m (basic π) = 1 - 2 * icpt m π - slope m π := by
  have hk3 : (3:ℝ) ≤ kk π := by exact_mod_cast hk
  have h0 : (kk π : ℝ) ≠ 0 := by linarith
  have h2 : (kk π : ℝ) - 2 ≠ 0 := by linarith
  obtain ⟨e1, e2⟩ := (inv_iff m π hk (icpt m π) (slope m π)).mp ⟨rfl, rfl⟩
  have hcard : ((basic π).card : ℝ) = 2 * kk π := by rw [basic_card π hk]; push_cast; ring
  have mm : ∑ E ∈ basic π, m E = Ss m π + Sc m π := basic_sum π hk m
  have mn : ∑ E ∈ basic π, nu (basic π) E = kk π := by
    rw [basic_sum π hk, sum_congr rfl (fun E hE => nu_cell π E hE),
      sum_congr rfl (fun E hE => nu_compl π hk E hE), sum_const, sum_const]
    have : π.parts.card = kk π := rfl
    rw [this, nsmul_eq_mul, nsmul_eq_mul]; field_simp; ring
  have mmn : ∑ E ∈ basic π, m E * nu (basic π) E
      = Ss m π * (1 / kk π) + Sc m π * (((kk π : ℝ) - 1) / kk π) := by
    rw [basic_sum π hk]; unfold Ss Sc; rw [sum_mul, sum_mul]
    congr 1
    · exact sum_congr rfl (fun E hE => by rw [nu_cell π E hE])
    · exact sum_congr rfl (fun E hE => by rw [nu_compl π hk E hE])
  have mnn : ∑ E ∈ basic π, nu (basic π) E * nu (basic π) E
      = kk π * ((1 / (kk π:ℝ))^2 + (((kk π : ℝ) - 1) / kk π)^2) := by
    have x : ∀ E ∈ π.parts, nu (basic π) E * nu (basic π) E = (1 / (kk π:ℝ))^2 :=
      fun E hE => by rw [nu_cell π E hE, sq]
    have y : ∀ E ∈ π.parts, nu (basic π) (univ \ E) * nu (basic π) (univ \ E)
        = (((kk π : ℝ) - 1) / kk π)^2 := fun E hE => by rw [nu_compl π hk E hE, sq]
    rw [basic_sum π hk, sum_congr rfl x, sum_congr rfl y, sum_const, sum_const]
    have : π.parts.card = kk π := rfl
    rw [this, nsmul_eq_mul, nsmul_eq_mul]; ring
  constructor
  · unfold aidx cov mean
    rw [mm, mn, mmn, mnn, hcard, e1, e2]
    have V : (kk π : ℝ) * ((1 / (kk π:ℝ))^2 + (((kk π : ℝ) - 1) / kk π)^2) / (2 * kk π)
        - kk π / (2 * kk π) * (kk π / (2 * kk π)) = ((kk π : ℝ) - 2)^2 / (4 * (kk π:ℝ)^2) := by
      field_simp; ring
    have C : ((kk π * icpt m π + slope m π) * (1 / kk π)
          + (kk π * icpt m π + (kk π - 1) * slope m π) * (((kk π : ℝ) - 1) / kk π)) / (2 * kk π)
        - (kk π * icpt m π + slope m π + (kk π * icpt m π + (kk π - 1) * slope m π)) / (2 * kk π)
          * (kk π / (2 * kk π)) = slope m π * (((kk π : ℝ) - 2)^2 / (4 * (kk π:ℝ)^2)) := by
      field_simp; ring
    rw [V, C, mul_div_assoc, div_self (by positivity), mul_one]
  · unfold bidx mean
    rw [mm, hcard, e1, e2]; field_simp; ring

end Basic

/-- affinity implies perfect fit, with the values `a = 1 - s`, `b = 1 - 2c - s` -/
theorem affine_fit_values (m : Finset S → ℝ) (c s : ℝ) (P : S → ℝ) (hP : IsProb P)
    (hmA : ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c + s * pr P A)
    (H : Finset (Finset S)) (hH : Hedge H) (hN : NonDeg m H) :
    aidx m H = 1 - s ∧ bidx m H = 1 - 2 * c - s := by
  obtain ⟨hhalf, θ, hθ⟩ := hH
  obtain ⟨he, hu, _, hnc⟩ := hN
  have hHne : H.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hnc (by simp [h])
  have hH0 : (H.card : ℝ) ≠ 0 := by exact_mod_cast hHne.card_pos.ne'
  have swap : ∀ (Q : S → ℝ) (f : Finset S → ℝ),
      ∑ E ∈ H, pr Q E * f E = ∑ x, Q x * ∑ E ∈ H.filter (fun E => x ∈ E), f E := by
    intro Q f
    have : ∀ E, pr Q E * f E = ∑ x, if x ∈ E then Q x * f E else 0 := by
      intro E
      rw [sum_ite_mem, univ_inter]; unfold pr; rw [sum_mul]
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl (fun x _ => ?_)
    rw [← sum_filter, mul_sum]
  have meanQ : ∀ Q : S → ℝ, IsProb Q → ∑ E ∈ H, pr Q E = H.card / 2 := by
    intro Q hQ
    have h := swap Q (fun _ => 1)
    simp only [mul_one, sum_const, nsmul_eq_mul] at h
    rw [h]
    have : ∀ x : S, ((H.filter (fun E => x ∈ E)).card : ℝ) = H.card / 2 := by
      intro x
      have := hhalf x
      have : (2:ℝ) * (H.filter (fun E => x ∈ E)).card = H.card := by exact_mod_cast this
      linarith
    simp only [this]; rw [← sum_mul, hQ.2, one_mul]
  have mixQ : ∀ Q : S → ℝ, IsProb Q → ∑ E ∈ H, pr Q E * nu H E = θ := by
    intro Q hQ
    rw [swap Q (nu H)]
    simp only [hθ]; rw [← sum_mul, hQ.2, one_mul]
  -- the probability uniform over atoms
  have hSne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [IsProb] at hP
  have hat : (atoms H).Nonempty := univ_nonempty.image _
  set N : ℝ := ((atoms H).card : ℝ) with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast hat.card_pos.ne'
  set Q : S → ℝ := fun x => 1 / (N * (atomOf H x).card) with hQ
  have self : ∀ x, x ∈ atomOf H x := fun x => by simp [atomOf]
  have same : ∀ x y, y ∈ atomOf H x → atomOf H y = atomOf H x := by
    intro x y hy
    simp only [atomOf, mem_filter, mem_univ, true_and] at hy ⊢
    ext z; simp only [mem_filter, mem_univ, true_and]
    exact forall₂_congr (fun E hE => by rw [hy E hE])
  have Qatom : ∀ A ∈ atoms H, ∑ x ∈ A, Q x = 1 / N := by
    intro A hA
    obtain ⟨x, _, rfl⟩ := mem_image.mp hA
    have hc : ((atomOf H x).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨x, self x⟩).ne'
    rw [sum_congr rfl (g := fun _ => 1 / (N * (atomOf H x).card))
      (fun y hy => by simp only [hQ]; rw [same x y hy]), sum_const, nsmul_eq_mul]
    field_simp
  have Qsum : ∀ T : Finset S, (∀ x ∈ T, atomOf H x ⊆ T) →
      ∑ x ∈ T, Q x = ((atoms H).filter (fun A => A ⊆ T)).card / N := by
    intro T hT
    have hb : T = ((atoms H).filter (fun A => A ⊆ T)).biUnion id := by
      ext x
      simp only [mem_biUnion, mem_filter, id]
      constructor
      · intro hx
        exact ⟨atomOf H x, ⟨mem_image_of_mem _ (mem_univ x), hT x hx⟩, self x⟩
      · rintro ⟨A, ⟨_, hA⟩, hx⟩; exact hA hx
    have hd : Set.PairwiseDisjoint (↑((atoms H).filter (fun A => A ⊆ T))) (id : Finset S → Finset S) := by
      intro A hA B hB hne
      obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_filter.mp hA).1
      obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_filter.mp hB).1
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz hz'
      exact hne ((same x z hz).symm.trans (same y z hz'))
    conv_lhs => rw [hb]
    rw [sum_biUnion hd]
    simp only [id]
    rw [sum_congr rfl (fun A hA => Qatom A (mem_filter.mp hA).1), sum_const, nsmul_eq_mul]
    ring
  have hQp : IsProb Q := by
    refine ⟨fun x => by simp only [hQ, hN]; positivity, ?_⟩
    rw [Qsum univ (fun x _ => subset_univ _), filter_true_of_mem (fun _ _ => subset_univ _), ← hN]
    exact div_self hN0
  have Qnu : ∀ E ∈ H, pr Q E = nu H E := by
    intro E hE
    unfold pr nu
    rw [Qsum E]
    intro x hx y hy
    simp only [atomOf, mem_filter, mem_univ, true_and] at hy
    exact (hy E hE).mp hx
  have mnu : ∑ E ∈ H, nu H E = H.card / 2 := by
    rw [← meanQ Q hQp]; exact sum_congr rfl (fun E hE => (Qnu E hE).symm)
  have mnunu : ∑ E ∈ H, nu H E * nu H E = θ := by
    rw [← mixQ Q hQp]; exact sum_congr rfl (fun E hE => by rw [Qnu E hE])
  have hint : ∀ E ∈ H, m E = c + s * pr P E := by
    intro E hE
    exact hmA E (nonempty_iff_ne_empty.mpr (fun h => he (h ▸ hE))) (fun h => hu (h ▸ hE))
  have mm : ∑ E ∈ H, m E = H.card * c + s * (H.card / 2) := by
    rw [sum_congr rfl hint, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, meanQ P hP]
  have mmn : ∑ E ∈ H, m E * nu H E = c * (H.card / 2) + s * θ := by
    rw [sum_congr rfl (g := fun E => c * nu H E + s * (pr P E * nu H E))
      (fun E hE => by rw [hint E hE]; ring), sum_add_distrib, ← mul_sum, ← mul_sum, mnu, mixQ P hP]
  have V : cov H (nu H) (nu H) = θ / H.card - 1/4 := by
    unfold cov mean; rw [mnunu, mnu]; field_simp; ring
  have C : cov H m (nu H) = s * cov H (nu H) (nu H) := by
    rw [V]; unfold cov mean; rw [mmn, mm, mnu]; field_simp; ring
  have V0 : cov H (nu H) (nu H) ≠ 0 := by
    intro h0
    apply hnc
    have hm : mean H (nu H) = 1/2 := by unfold mean; rw [mnu]; field_simp
    have : ∑ E ∈ H, (nu H E - 1/2)^2 = 0 := by
      have e : ∑ E ∈ H, (nu H E - 1/2)^2 = H.card * cov H (nu H) (nu H) := by
        rw [sum_congr rfl (g := fun E => nu H E * nu H E - nu H E + 1/4) (fun E _ => by ring),
          sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mnunu, mnu, V]
        field_simp; ring
      rw [e, h0, mul_zero]
    rw [sum_eq_zero_iff_of_nonneg (fun E _ => sq_nonneg _)] at this
    intro E hE F hF
    have a := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (this E hE)
    have b := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (this F hF)
    linarith
  constructor
  · unfold aidx; rw [C, mul_div_assoc, div_self V0, mul_one]
  · unfold bidx mean; rw [mm]; field_simp; ring

section Main
variable (m : Finset S → ℝ) (hm : IsCapacity m) (hnn : ∀ x, ¬ NullEvent m {x})
  (hn : 4 ≤ Fintype.card S)
include hm hnn hn

omit hn in
theorem fit_to_inv (h : Fit m) : Inv3plus m := by
  intro π ρ h1 h2
  have a := basic_hedge π h1 m hm hnn
  have b := basic_hedge ρ h2 m hm hnn
  have e := h _ _ a.1 a.2 b.1 b.2
  rw [(basic_a_b π h1 m).1, (basic_a_b π h1 m).2, (basic_a_b ρ h2 m).1, (basic_a_b ρ h2 m).2] at e
  obtain ⟨e1, e2⟩ := e
  constructor <;> linarith

theorem fit_iff_inv : Fit m ↔ Inv3plus m := by
  refine ⟨fit_to_inv m hm hnn, fun h => ?_⟩
  obtain ⟨c, s, P, _, hP, hmA⟩ := (T1a m hm hn).mp h
  intro H H' a b a' b'
  have e := affine_fit_values m c s P hP hmA H a b
  have e' := affine_fit_values m c s P hP hmA H' a' b'
  exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩

theorem fit_iff_affine : Fit m ↔ AffineInProb m :=
  (fit_iff_inv m hm hnn hn).trans (T1a m hm hn)

end Main
end LPF.Idx.Empty

#print axioms LPF.Idx.Empty.not_fine
#print axioms LPF.Idx.Empty.not_fine_prob
#print axioms LPF.Idx.Empty.exists_nonnull_state
#print axioms LPF.Idx.Empty.basic_hedge
#print axioms LPF.Idx.Empty.basic_a_b
#print axioms LPF.Idx.Empty.affine_fit_values
#print axioms LPF.Idx.Empty.fit_iff_inv
#print axioms LPF.Idx.Empty.fit_iff_affine

