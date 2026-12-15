/-
eq:ups:red. Jackpot optimality for more agents implies jackpot optimality
for fewer agents, and thus a three-agent counterexample propagates to all
larger admissible populations. Here Feasible is the set of nonnegative
allocations with sum X, Jackpot requires each share to be zero or the whole
total in each state, and J states weighted jackpot attainment. In the
document's continuous atomless setting its equality of suprema also gives
attainment. The model uses pointwise allocation functions, and only needs
monotonicity of the common utility. The frontier conclusion
in the first part of the corollary is outside this file.
-/
import Mathlib
open BigOperators
namespace EqUpsRed

variable {Ω : Type*}

def Feasible {n : ℕ} (X : Ω → ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  (∀ i ω, 0 ≤ Y i ω) ∧ (∀ ω, ∑ i, Y i ω = X ω)

def Jackpot {n : ℕ} (X : Ω → ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  ∀ i ω, Y i ω = 0 ∨ Y i ω = X ω

def J (n : ℕ) (X : Ω → ℝ) (U : (Ω → ℝ) → ℝ) : Prop :=
  ∀ l : Fin n → ℝ, (∀ i, 0 ≤ l i) →
    ∃ Z : Fin n → Ω → ℝ, Feasible X Z ∧ Jackpot X Z ∧
      ∀ Y : Fin n → Ω → ℝ, Feasible X Y →
        ∑ i, l i * U (Y i) ≤ ∑ i, l i * U (Z i)

theorem descend_one {n : ℕ} {X : Ω → ℝ} {U : (Ω → ℝ) → ℝ}
    (hU : Monotone U) (h : J (n+2) X U) : J (n+1) X U := by
  intro l hl
  obtain ⟨Z,hZ,hJ,hopt⟩ := h (Fin.cons 0 l) (by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using hl j)
  let W : Fin (n+1) → Ω → ℝ := Fin.cons (Z 0 + Z (Fin.succ 0))
    (fun i => Z (Fin.succ (Fin.succ i)))
  have hW : Feasible X W := by
    refine ⟨?_,?_⟩
    · intro i ω
      refine Fin.cases ?_ (fun j => ?_) i
      · exact add_nonneg (hZ.1 0 ω) (hZ.1 (Fin.succ 0) ω)
      · exact hZ.1 (Fin.succ (Fin.succ j)) ω
    · intro ω
      have hh := hZ.2 ω
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hh
      rw [Fin.sum_univ_succ]
      change Z 0 ω + Z (Fin.succ 0) ω + (∑ i : Fin n, Z (Fin.succ (Fin.succ i)) ω) = X ω
      linarith
  have hWJ : Jackpot X W := by
    intro i ω
    refine Fin.cases ?_ (fun j => hJ (Fin.succ (Fin.succ j)) ω) i
    change Z 0 ω + Z (Fin.succ 0) ω = 0 ∨ Z 0 ω + Z (Fin.succ 0) ω = X ω
    rcases hJ 0 ω with h0 | h0 <;> rcases hJ (Fin.succ 0) ω with h1 | h1
    · left; rw [h0,h1,add_zero]
    · right; rw [h0,h1]; ring
    · right; rw [h0,h1]; ring
    · have hsum : 0 ≤ ∑ i : Fin n, Z (Fin.succ (Fin.succ i)) ω :=
        Finset.sum_nonneg fun i _ => hZ.1 _ _
      have hh := hZ.2 ω
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h0, h1] at hh
      right
      linarith [hZ.1 0 ω]
  refine ⟨W,hW,hWJ,?_⟩
  intro Y hY
  have hY' : Feasible X (Fin.cons 0 Y) := by
    refine ⟨?_,?_⟩
    · intro i ω
      exact Fin.cases (by simp) (fun j => by simpa using hY.1 j ω) i
    · intro ω
      rw [Fin.sum_univ_succ]
      simpa using hY.2 ω
  have hh := hopt (Fin.cons 0 Y) hY'
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add] at hh
  calc
    _ ≤ ∑ i : Fin (n+1), l i * U (Z (Fin.succ i)) := by
      simpa only [Fin.sum_univ_succ] using hh
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left (hU ?_) (hl i)
      intro ω
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_add_of_nonneg_left (hZ.1 0 ω)
      · exact le_rfl

theorem descend {m k : ℕ} {X : Ω → ℝ} {U : (Ω → ℝ) → ℝ}
    (hU : Monotone U) (hmk : m ≤ k) (h : J (k+1) X U) : J (m+1) X U := by
  induction hmk with
  | refl => exact h
  | step _ ih => exact ih (descend_one hU h)

theorem counterexample_propagates {k : ℕ} {X : Ω → ℝ} {U : (Ω → ℝ) → ℝ}
    (hU : Monotone U) (hk : 2 ≤ k) (h : ¬ J 3 X U) : ¬ J (k+1) X U :=
  fun hj => h (descend hU hk hj)

#print axioms descend_one
#print axioms descend
#print axioms counterexample_propagates
end EqUpsRed
