/-
CREDIT result: Part D, Proposition 4.47 (pD:prop:classes, "class comparison")
Statement in words: (i) T_max ∪ T_min ⊆ AC on every state space. (ii) With at most two states,
  T_max = T_min = AC. (iii) With at least three states the inclusion is strict and neither of
  T_max, T_min contains the other: X=(1,2,3), Y=(3,2,1) is AC but in neither class, and
  ((1,0,0),(0,1,0)) ∈ T_min \ T_max. (iv) Every pair containing a constant act, and every AC pair of
  acts measurable with respect to one partition {A, A^c}, lies in T_max ∩ T_min.
Lean statement: `LPDEA.D447.part_i_Tmin`, `part_i_Tmax`, `part_i` (i);
  `part_ii_Tmin`, `part_ii_Tmax`, `part_ii` (ii); `part_iii_general`, `part_iii_fin3` (iii);
  `part_iv_const_left`, `part_iv_const_right`, `part_iv_partition` (iv).
Definitions and fidelity:
  * `IsArgmin`, `IsArgmax`, `Tmin`, `Tmax`: as in partD.tex l.360-361 (copied from
    D448_CauchyTmin.lean): "w in argmin X" :<=> X w <= X w' for all w'.
  * `AC X Y` :<=> there are no w, w' with X w > X w' and Y w > Y w' (partD.tex l.360).
  * Acts: CREDIT acts are bounded measurable maps.  (i), (ii), (iv) are proved for ALL functions
    Omega -> R on an arbitrary type, which implies them for bounded measurable acts (they are
    statements about each pair).  (ii) "at most two states" = `Fintype.card Omega <= 2`
    (we also allow any type with card <= 2).  (iv) "measurable w.r.t. {A, A^c}" = constant on A and
    constant on A^c (`hX : forall w w', (w ∈ A <-> w' ∈ A) -> X w = X w'`), which is what
    measurability w.r.t. the sigma-algebra {∅, A, A^c, Omega} means for real acts.
  * (iii) "at least three states": we prove it in the form that is meaningful with a sigma-algebra:
    for any measurable space Omega and disjoint nonempty measurable A, B whose union is not Omega,
    the acts X = 1 on A, 2 on B, 3 elsewhere, Y = 4 - X, and X' = 1_A, Y' = 1_B are bounded,
    measurable, and witness all claims; we also add T_max \ T_min (the pair (-1_A, -1_B)), which
    CREDIT's "neither contains the other" requires but does not display.  The literal three-state
    vectors are `part_iii_fin3` on Fin 3.
    Caveat (not a flaw in the proof, a reading of the statement): with a coarse sigma-algebra
    (e.g. trivial, so all acts constant) (iii) is false; "at least three states" must be read as
    three states separated by measurable sets (as in the finite power-set setting of the examples).
Proof route: H12-note.tex l.1463-1468 (statement; the note gives no written proof beyond the examples,
  the refereed argument is the elementary one formalised here).  (ii) is derived from (iv) with
  A = {a}.
Not covered: nothing.
-/
import Mathlib

namespace LPDEA.D447

variable {Ω : Type*}

def IsArgmin (X : Ω → ℝ) (ω : Ω) : Prop := ∀ ω', X ω ≤ X ω'
def IsArgmax (X : Ω → ℝ) (ω : Ω) : Prop := ∀ ω', X ω' ≤ X ω
def Tmin (X Y : Ω → ℝ) : Prop := ∀ ω, IsArgmin X ω ∨ IsArgmin Y ω
def Tmax (X Y : Ω → ℝ) : Prop := ∀ ω, IsArgmax X ω ∨ IsArgmax Y ω
/-- anticomonotonic: no `ω, ω'` with `X ω > X ω'` and `Y ω > Y ω'`. -/
def AC (X Y : Ω → ℝ) : Prop := ¬ ∃ ω ω', X ω' < X ω ∧ Y ω' < Y ω

/-! ### (i) -/
theorem part_i_Tmin (X Y : Ω → ℝ) (h : Tmin X Y) : AC X Y := by
  rintro ⟨ω, ω', hx, hy⟩
  rcases h ω with h1 | h1
  · exact absurd (h1 ω') (not_le.mpr hx)
  · exact absurd (h1 ω') (not_le.mpr hy)

theorem part_i_Tmax (X Y : Ω → ℝ) (h : Tmax X Y) : AC X Y := by
  rintro ⟨ω, ω', hx, hy⟩
  rcases h ω' with h1 | h1
  · exact absurd (h1 ω) (not_le.mpr hx)
  · exact absurd (h1 ω) (not_le.mpr hy)

theorem part_i (X Y : Ω → ℝ) (h : Tmax X Y ∨ Tmin X Y) : AC X Y :=
  h.elim (part_i_Tmax X Y) (part_i_Tmin X Y)

/-! ### (iv) -/
theorem part_iv_const_left (c : ℝ) (Y : Ω → ℝ) :
    Tmax (fun _ => c) Y ∧ Tmin (fun _ => c) Y :=
  ⟨fun _ => Or.inl (fun _ => le_rfl), fun _ => Or.inl (fun _ => le_rfl)⟩

theorem part_iv_const_right (X : Ω → ℝ) (c : ℝ) :
    Tmax X (fun _ => c) ∧ Tmin X (fun _ => c) :=
  ⟨fun _ => Or.inr (fun _ => le_rfl), fun _ => Or.inr (fun _ => le_rfl)⟩

/-- AC pairs measurable w.r.t. one partition `{A, Aᶜ}` lie in `T_max ∩ T_min`. -/
theorem part_iv_partition (A : Set Ω) (X Y : Ω → ℝ)
    (hX : ∀ ω ω', (ω ∈ A ↔ ω' ∈ A) → X ω = X ω')
    (hY : ∀ ω ω', (ω ∈ A ↔ ω' ∈ A) → Y ω = Y ω')
    (hac : AC X Y) : Tmax X Y ∧ Tmin X Y := by
  -- two states in different cells than ω are in the same cell
  have cell : ∀ ω a b, ¬ (a ∈ A ↔ ω ∈ A) → ¬ (b ∈ A ↔ ω ∈ A) → (a ∈ A ↔ b ∈ A) := by
    intro ω a b ha hb; tauto
  constructor
  · intro ω
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [IsArgmax, not_forall, not_le] at h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    have ha' : ¬ (a ∈ A ↔ ω ∈ A) := fun e => by rw [hX a ω e] at ha; exact lt_irrefl _ ha
    have hb' : ¬ (b ∈ A ↔ ω ∈ A) := fun e => by rw [hY b ω e] at hb; exact lt_irrefl _ hb
    have e := cell ω a b ha' hb'
    apply hac
    refine ⟨b, ω, ?_, hb⟩
    rw [← hX a b e]; exact ha
  · intro ω
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [IsArgmin, not_forall, not_le] at h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    have ha' : ¬ (a ∈ A ↔ ω ∈ A) := fun e => by rw [hX a ω e] at ha; exact lt_irrefl _ ha
    have hb' : ¬ (b ∈ A ↔ ω ∈ A) := fun e => by rw [hY b ω e] at hb; exact lt_irrefl _ hb
    have e := cell ω a b ha' hb'
    apply hac
    refine ⟨ω, b, ?_, hb⟩
    rw [← hX a b e]; exact ha

/-! ### (ii) -/
/-- With at most two states every act is constant on `{a}` and on `{a}ᶜ`. -/
lemma two_states_cells [Fintype Ω] (hcard : Fintype.card Ω ≤ 2) (a : Ω) (X : Ω → ℝ) :
    ∀ ω ω', (ω ∈ ({a} : Set Ω) ↔ ω' ∈ ({a} : Set Ω)) → X ω = X ω' := by
  classical
  intro ω ω' h
  simp only [Set.mem_singleton_iff] at h
  by_cases hω : ω = a
  · rw [h.mp hω, hω]
  · have hω' : ω' ≠ a := fun e => hω (h.mpr e)
    by_contra hne
    have hne' : ω ≠ ω' := fun e => hne (by rw [e])
    have : ({a, ω, ω'} : Finset Ω).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne']
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hω, Ne.symm hω'⟩
    have := Finset.card_le_univ ({a, ω, ω'} : Finset Ω)
    omega

theorem part_ii_Tmin [Fintype Ω] (hcard : Fintype.card Ω ≤ 2) (X Y : Ω → ℝ) :
    Tmin X Y ↔ AC X Y := by
  refine ⟨part_i_Tmin X Y, fun hac => ?_⟩
  intro ω
  exact (part_iv_partition {ω} X Y (two_states_cells hcard ω X)
    (two_states_cells hcard ω Y) hac).2 ω

theorem part_ii_Tmax [Fintype Ω] (hcard : Fintype.card Ω ≤ 2) (X Y : Ω → ℝ) :
    Tmax X Y ↔ AC X Y := by
  refine ⟨part_i_Tmax X Y, fun hac => ?_⟩
  intro ω
  exact (part_iv_partition {ω} X Y (two_states_cells hcard ω X)
    (two_states_cells hcard ω Y) hac).1 ω

/-- (ii): `T_max = T_min = AC` with at most two states. -/
theorem part_ii [Fintype Ω] (hcard : Fintype.card Ω ≤ 2) :
    (∀ X Y : Ω → ℝ, Tmax X Y ↔ AC X Y) ∧ (∀ X Y : Ω → ℝ, Tmin X Y ↔ AC X Y) :=
  ⟨part_ii_Tmax hcard, part_ii_Tmin hcard⟩

/-! ### (iii) -/
open Classical in
/-- (iii), general form: three states separated by measurable sets `A`, `B`, `(A ∪ B)ᶜ`. -/
theorem part_iii_general [MeasurableSpace Ω] (A B : Set Ω) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) (a b c : Ω) (ha : a ∈ A) (hb : b ∈ B)
    (hc : c ∉ A ∪ B) :
    let X : Ω → ℝ := fun ω => if ω ∈ A then 1 else if ω ∈ B then 2 else 3
    let Y : Ω → ℝ := fun ω => if ω ∈ A then 3 else if ω ∈ B then 2 else 1
    let X' : Ω → ℝ := fun ω => if ω ∈ A then 1 else 0
    let Y' : Ω → ℝ := fun ω => if ω ∈ B then 1 else 0
    -- the acts are measurable and bounded
    (Measurable X ∧ Measurable Y ∧ Measurable X' ∧ Measurable Y') ∧
    (∀ ω, |X ω| ≤ 3 ∧ |Y ω| ≤ 3 ∧ |X' ω| ≤ 1 ∧ |Y' ω| ≤ 1) ∧
    -- (X,Y) is AC but in neither class: the inclusion of (i) is strict
    (AC X Y ∧ ¬ Tmin X Y ∧ ¬ Tmax X Y) ∧
    -- (X',Y') ∈ T_min \ T_max
    (Tmin X' Y' ∧ ¬ Tmax X' Y') ∧
    -- (-X',-Y') ∈ T_max \ T_min
    (Tmax (-X') (-Y') ∧ ¬ Tmin (-X') (-Y')) := by
  intro X Y X' Y'
  have hbA : b ∉ A := fun h => Set.disjoint_left.mp hAB h hb
  have hcA : c ∉ A := fun h => hc (Or.inl h)
  have hcB : c ∉ B := fun h => hc (Or.inr h)
  have hXa : X a = 1 := by simp [X, ha]
  have hXb : X b = 2 := by simp [X, hbA, hb]
  have hXc : X c = 3 := by simp [X, hcA, hcB]
  have hYa : Y a = 3 := by simp [Y, ha]
  have hYb : Y b = 2 := by simp [Y, hbA, hb]
  have hYc : Y c = 1 := by simp [Y, hcA, hcB]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Measurable.ite hA measurable_const (Measurable.ite hB measurable_const measurable_const)
  · exact Measurable.ite hA measurable_const (Measurable.ite hB measurable_const measurable_const)
  · exact Measurable.ite hA measurable_const measurable_const
  · exact Measurable.ite hB measurable_const measurable_const
  · intro ω
    simp only [X, Y, X', Y']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num
  · -- AC: Y = 4 - X
    have hsum : ∀ ω, Y ω = 4 - X ω := by
      intro ω; simp only [X, Y]; split_ifs <;> norm_num
    rintro ⟨ω, ω', hx, hy⟩
    rw [hsum, hsum] at hy; linarith
  · intro h
    rcases h b with h1 | h1
    · have := h1 a; rw [hXb, hXa] at this; norm_num at this
    · have := h1 c; rw [hYb, hYc] at this; norm_num at this
  · intro h
    rcases h b with h1 | h1
    · have := h1 c; rw [hXb, hXc] at this; norm_num at this
    · have := h1 a; rw [hYb, hYa] at this; norm_num at this
  · intro ω
    by_cases hω : ω ∈ A
    · right; intro ω'
      have : ω ∉ B := fun h => Set.disjoint_left.mp hAB hω h
      simp only [Y', this, ite_false]; split_ifs <;> norm_num
    · left; intro ω'
      simp only [X', hω, ite_false]; split_ifs <;> norm_num
  · intro h
    rcases h c with h1 | h1
    · have := h1 a; simp [X', ha, hcA] at this; linarith
    · have := h1 b; simp [Y', hb, hcB] at this; linarith
  · intro ω
    by_cases hω : ω ∈ A
    · right; intro ω'
      have : ω ∉ B := fun h => Set.disjoint_left.mp hAB hω h
      simp only [Pi.neg_apply, Y', this, ite_false]; split_ifs <;> norm_num
    · left; intro ω'
      simp only [Pi.neg_apply, X', hω, ite_false]; split_ifs <;> norm_num
  · intro h
    rcases h c with h1 | h1
    · have := h1 a; simp [X', ha, hcA] at this; linarith
    · have := h1 b; simp [Y', hb, hcB] at this; linarith

/-- (iii), the literal three-state vectors of CREDIT. -/
theorem part_iii_fin3 :
    (AC (![1, 2, 3] : Fin 3 → ℝ) ![3, 2, 1] ∧ ¬ Tmin (![1, 2, 3] : Fin 3 → ℝ) ![3, 2, 1] ∧
      ¬ Tmax (![1, 2, 3] : Fin 3 → ℝ) ![3, 2, 1]) ∧
    (Tmin (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] ∧ ¬ Tmax (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨ω, ω', hx, hy⟩
    fin_cases ω <;> fin_cases ω' <;> revert hx hy <;> norm_num
  · intro h; rcases h 1 with h1 | h1
    · have := h1 0; norm_num at this
    · have := h1 2; norm_num at this
  · intro h; rcases h 1 with h1 | h1
    · have := h1 2; norm_num at this
    · have := h1 0; norm_num at this
  · intro ω; fin_cases ω
    · right; intro ω'; fin_cases ω' <;> simp
    · left; intro ω'; fin_cases ω' <;> simp
    · left; intro ω'; fin_cases ω' <;> simp
  · intro h; rcases h 2 with h1 | h1
    · have := h1 0; norm_num at this
    · have := h1 1; norm_num at this

end LPDEA.D447

#print axioms LPDEA.D447.part_i
#print axioms LPDEA.D447.part_ii
#print axioms LPDEA.D447.part_iii_general
#print axioms LPDEA.D447.part_iii_fin3
#print axioms LPDEA.D447.part_iv_const_left
#print axioms LPDEA.D447.part_iv_const_right
#print axioms LPDEA.D447.part_iv_partition
