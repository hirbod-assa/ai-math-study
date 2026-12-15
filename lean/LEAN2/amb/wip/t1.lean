import amb_thm_band_pentA
set_option linter.all false
open Finset Matrix
namespace AmbThree
open Amb

noncomputable section

def qx : Fin 6 → ℝ := ![1/6, 1/6, 2/6, 3/6, 3/6, 2/6]
def qy : Fin 6 → ℝ := ![2/6, 3/6, 3/6, 2/6, 1/6, 1/6]
def qz : Fin 6 → ℝ := ![3/6, 2/6, 1/6, 1/6, 2/6, 3/6]
/-- the six marginal vectors = permutations of (1/6,1/3,1/2), in cyclic (hexagon) order -/
def Q (k : Fin 6) : Fin 3 → ℝ := ![qx k, qy k, qz k]
def Q6 : Finset (Fin 3 → ℝ) := Finset.univ.image Q
def C3 : Set (Fin 3 → ℝ) := convexHull ℝ (Q6 : Set (Fin 3 → ℝ))

lemma mem_Q6 {w : Fin 3 → ℝ} : w ∈ Q6 ↔ ∃ k, Q k = w := by simp [Q6]
lemma Q_mem (k : Fin 6) : Q k ∈ Q6 := mem_Q6.2 ⟨k, rfl⟩

lemma Q_std (k : Fin 6) : Q k ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun t => ?_, ?_⟩
  · fin_cases t <;> fin_cases k <;> simp [Q, qx, qy, qz] <;> norm_num
  · fin_cases k <;> simp [Q, qx, qy, qz, Fin.sum_univ_succ] <;> norm_num

lemma C3_sub : C3 ⊆ stdSimplex ℝ (Fin 3) :=
  convexHull_min (fun w hw => by obtain ⟨k, rfl⟩ := mem_Q6.1 hw; exact Q_std k)
    (convex_stdSimplex ℝ _)
lemma C3_cpt : IsCompact C3 := Q6.finite_toSet.isCompact_convexHull ℝ
lemma C3_conv : Convex ℝ C3 := convex_convexHull ℝ _
lemma C3_ne : C3.Nonempty := AmbPent.hull_ne ⟨Q 0, Q_mem 0⟩

/-- the Choquet integral of the capacity `v(i) = 1/6`, `v(ij) = 1/2`, written as `min_{C3}`;
`ceu_layer` below shows it is the layer-cake formula of the document -/
def ceu : (Fin 3 → ℝ) → ℝ := Imm 1 C3

lemma ceu_IB : IB ceu := Imm_IB C3_cpt C3_ne C3_sub 1 (by norm_num) (by norm_num)

lemma ceu_eq (φ : Fin 3 → ℝ) (k : Fin 6) (h : ∀ j, Q k ⬝ᵥ φ ≤ Q j ⬝ᵥ φ) : ceu φ = Q k ⬝ᵥ φ := by
  have s : supp C3 (-φ) = -(Q k ⬝ᵥ φ) :=
    AmbPent.supp_hull_eq (Q_mem k) (by rw [dotProduct_neg]) (fun w hw => by
      obtain ⟨j, rfl⟩ := mem_Q6.1 hw; rw [dotProduct_neg]; linarith [h j])
  unfold ceu Imm; rw [s]; ring

lemma ceu_le (φ : Fin 3 → ℝ) (k : Fin 6) : ceu φ ≤ Q k ⬝ᵥ φ := by
  have := le_supp C3_cpt (subset_convexHull ℝ _ (Q_mem k) : Q k ∈ C3) (-φ)
  rw [dotProduct_neg] at this
  unfold ceu Imm; linarith

/-- vertex values -/
def y (φ : Fin 3 → ℝ) (k : Fin 6) : ℝ := Q k ⬝ᵥ φ

lemma y_eq (φ : Fin 3 → ℝ) (k : Fin 6) :
    y φ k = qx k * φ 0 + qy k * φ 1 + qz k * φ 2 := by
  rw [y, AmbPent.dot3]; rfl

set_option maxHeartbeats 1000000 in
/-- layer-cake form of the Choquet integral: for `φ_a ≥ φ_b ≥ φ_c` (distinct labels)
`ceu φ = φ_c + (φ_b-φ_c) v(ab) + (φ_a-φ_b) v(a)` with `v(ab) = 1/2`, `v(a) = 1/6`. -/
theorem ceu_layer (φ : Fin 3 → ℝ) (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : φ b ≤ φ a) (h2 : φ c ≤ φ b) :
    ceu φ = φ c + (φ b - φ c) * (1/2) + (φ a - φ b) * (1/6) := by
  have key : ∀ k : Fin 6, (∀ j, y φ k ≤ y φ j) → ceu φ = y φ k := fun k h => ceu_eq φ k h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hbc hac <;> simp at h1 h2 ⊢
  · rw [key 0 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith
  · rw [key 1 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith
  · rw [key 5 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith
  · rw [key 4 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith
  · rw [key 2 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith
  · rw [key 3 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith

end
end AmbThree
