/-
MixSCount (opus/mixS, 12 Dec 2026): listing `k_1` copies of `α_1`, ..., `k_J` copies of `α_J` after
`N` other points (document: the configuration step of the core lemma depP:mix:sharp-lem-T3,
"(Z_1,...,Z_m) list the N_D points P_i followed by k_j copies of α_j for each j").

`slot kn h J x` is the value in position `x` of the list `h_0 (kn_0 times), h_1 (kn_1 times), ...`,
and `sum_slots`: `Σ_{x < Σ kn} F(slot x) = Σ_j kn_j • F(h_j)` for every `F` into an additive
commutative monoid.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

open Finset

namespace MixSO

/-- cumulative counts `K_j = kn_0 + ... + kn_{j-1}` -/
def Kc (kn : ℕ → ℕ) (j : ℕ) : ℕ := ∑ j' ∈ range j, kn j'

/-- the value in position `x` -/
noncomputable def slot (kn : ℕ → ℕ) (h : ℕ → ℝ) (J x : ℕ) : ℝ :=
  ∑ j ∈ range J, if Kc kn j ≤ x ∧ x < Kc kn (j + 1) then h j else 0

theorem Kc_mono (kn : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) : Kc kn a ≤ Kc kn b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hab)

theorem Kc_succ (kn : ℕ → ℕ) (j : ℕ) : Kc kn (j + 1) = Kc kn j + kn j := by
  simp [Kc, Finset.sum_range_succ]

theorem slot_succ (kn : ℕ → ℕ) (h : ℕ → ℝ) (J x : ℕ) :
    slot kn h (J + 1) x = slot kn h J x +
      if Kc kn J ≤ x ∧ x < Kc kn (J + 1) then h J else 0 := by
  simp [slot, Finset.sum_range_succ]

theorem slot_of_ge (kn : ℕ → ℕ) (h : ℕ → ℝ) (J x : ℕ) (hx : Kc kn J ≤ x) : slot kn h J x = 0 := by
  unfold slot
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j + 1 ≤ J := Finset.mem_range.1 hj
  have : Kc kn (j + 1) ≤ x := (Kc_mono kn hj').trans hx
  simp [show ¬ x < Kc kn (j + 1) from not_lt.2 this]

/-- **the counting identity** -/
theorem sum_slots {M : Type*} [AddCommMonoid M] (kn : ℕ → ℕ) (h : ℕ → ℝ) (F : ℝ → M) (J : ℕ) :
    ∑ x ∈ range (Kc kn J), F (slot kn h J x) = ∑ j ∈ range J, kn j • F (h j) := by
  induction J with
  | zero => simp [Kc]
  | succ J ih =>
    rw [Kc_succ, Finset.sum_range_add, Finset.sum_range_succ, ← ih]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x < Kc kn J := Finset.mem_range.1 hx
      rw [slot_succ]
      simp [show ¬ Kc kn J ≤ x from not_le.2 hx']
    · have : ∀ x ∈ range (kn J), F (slot kn h (J + 1) (Kc kn J + x)) = F (h J) := by
        intro x hx
        have hx' : x < kn J := Finset.mem_range.1 hx
        rw [slot_succ, slot_of_ge kn h J _ (Nat.le_add_right _ _), Kc_succ]
        simp [hx']
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range]

end MixSO
