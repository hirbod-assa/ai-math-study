import FanCertBase

/-!
# The six families of rows, and rational instances (for the "drop one family" statements)

`FamI1 W`, `FamI2 W` : the two inequalities in the definition of `LPF.PseudoConvex W`;
(i) = both for `v⁺`, (ii) = both for `conj v⁻`; `FamIIIa`, `FamIIIb` : the two parts of (iii).
`condA_iff` : `LPF.CondA` is exactly the conjunction of the six families.
Rational set functions are given by tables `tabQ n T` (value of `A` = entry number `Σ_{i∈A} 2^i`);
their families are checked by `decide` over `ℚ` and transferred to `ℝ` by `castQ`.
-/

set_option linter.all false

open Finset

namespace FanO

variable {n : ℕ}

def FamI1 (W : Finset (Fin n) → ℝ) : Prop := ∀ A B : Finset (Fin n), Disjoint A B → W A ≤ W (A ∪ B) - W B
def FamI2 (W : Finset (Fin n) → ℝ) : Prop :=
  ∀ A B : Finset (Fin n), Disjoint A B → W (A ∪ B) - W B ≤ W univ - W (univ \ A)
def FamIIIa (vp vm : Finset (Fin n) → ℝ) (lam : ℝ) : Prop := ∀ B : Finset (Fin n), 1 - vp (univ \ B) ≤ lam * vm B
def FamIIIb (vp vm : Finset (Fin n) → ℝ) (lam : ℝ) : Prop := ∀ A : Finset (Fin n), vp A ≤ lam * (1 - vm (univ \ A))

/-- (i)-(iii) are exactly the six families -/
theorem condA_iff (vp vm : Finset (Fin n) → ℝ) (lam : ℝ) :
    LPF.CondA vp vm lam ↔ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧
      FamIIIa vp vm lam ∧ FamIIIb vp vm lam := by
  unfold LPF.CondA LPF.PseudoConvex LPF.CondIII FamI1 FamI2 FamIIIa FamIIIb
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun A B h => (h1 A B h).1, fun A B h => (h1 A B h).2, fun A B h => (h2 A B h).1,
      fun A B h => (h2 A B h).2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨fun A B h => ⟨h1 A B h, h2 A B h⟩, fun A B h => ⟨h3 A B h, h4 A B h⟩, h5, h6⟩

/-- code of an event -/
def code (A : Finset (Fin n)) : ℕ := ∑ i ∈ A, 2 ^ i.val

def tabQ (n : ℕ) (T : List ℚ) : Finset (Fin n) → ℚ := fun A => T.getD (code A) 0
def conjQ (Q : Finset (Fin n) → ℚ) : Finset (Fin n) → ℚ := fun A => 1 - Q (univ \ A)
def castQ (Q : Finset (Fin n) → ℚ) : Finset (Fin n) → ℝ := fun A => (Q A : ℝ)

def CapQ (Q : Finset (Fin n) → ℚ) : Prop := Q ∅ = 0 ∧ Q univ = 1 ∧ ∀ A B : Finset (Fin n), A ⊆ B → Q A ≤ Q B
def FamI1Q (Q : Finset (Fin n) → ℚ) : Prop := ∀ A B : Finset (Fin n), Disjoint A B → Q A ≤ Q (A ∪ B) - Q B
def FamI2Q (Q : Finset (Fin n) → ℚ) : Prop :=
  ∀ A B : Finset (Fin n), Disjoint A B → Q (A ∪ B) - Q B ≤ Q univ - Q (univ \ A)
def FamIIIaQ (P M : Finset (Fin n) → ℚ) (l : ℚ) : Prop := ∀ B : Finset (Fin n), 1 - P (univ \ B) ≤ l * M B
def FamIIIbQ (P M : Finset (Fin n) → ℚ) (l : ℚ) : Prop := ∀ A : Finset (Fin n), P A ≤ l * (1 - M (univ \ A))

instance (Q : Finset (Fin n) → ℚ) : Decidable (CapQ Q) := by unfold CapQ; infer_instance
instance (Q : Finset (Fin n) → ℚ) : Decidable (FamI1Q Q) := by unfold FamI1Q; infer_instance
instance (Q : Finset (Fin n) → ℚ) : Decidable (FamI2Q Q) := by unfold FamI2Q; infer_instance
instance (P M : Finset (Fin n) → ℚ) (l : ℚ) : Decidable (FamIIIaQ P M l) := by unfold FamIIIaQ; infer_instance
instance (P M : Finset (Fin n) → ℚ) (l : ℚ) : Decidable (FamIIIbQ P M l) := by unfold FamIIIbQ; infer_instance

lemma castQ_empty (Q : Finset (Fin n) → ℚ) (h : Q ∅ = 0) : castQ Q ∅ = 0 := by simp [castQ, h]

lemma capQ_cast (Q : Finset (Fin n) → ℚ) (h : CapQ Q) : LPF.IsCapacity (castQ Q) where
  empty := by simp [castQ, h.1]
  univ := by simp [castQ, h.2.1]
  mono := fun A B hAB => by simp only [castQ]; exact_mod_cast h.2.2 A B hAB

lemma famI1_cast (Q : Finset (Fin n) → ℚ) (h : FamI1Q Q) : FamI1 (castQ Q) := by
  intro A B hAB; simp only [castQ]; exact_mod_cast h A B hAB

lemma famI2_cast (Q : Finset (Fin n) → ℚ) (h : FamI2Q Q) : FamI2 (castQ Q) := by
  intro A B hAB; simp only [castQ]; exact_mod_cast h A B hAB

lemma conj_castQ (Q : Finset (Fin n) → ℚ) : LPF.conj (castQ Q) = castQ (conjQ Q) := by
  funext A; simp [LPF.conj, castQ, conjQ]

lemma famIIIa_cast (P M : Finset (Fin n) → ℚ) (l : ℚ) (h : FamIIIaQ P M l) :
    FamIIIa (castQ P) (castQ M) (l : ℝ) := by
  intro B; simp only [castQ]; exact_mod_cast h B

lemma famIIIb_cast (P M : Finset (Fin n) → ℚ) (l : ℚ) (h : FamIIIbQ P M l) :
    FamIIIb (castQ P) (castQ M) (l : ℝ) := by
  intro A; simp only [castQ]; exact_mod_cast h A

lemma castQ_sb (Q : Finset (Fin n) → ℚ) (m : ℕ) (v : ℚ) (h : Q (sb n m) = v) : castQ Q (sb n m) = (v : ℝ) := by
  simp [castQ, h]

end FanO
