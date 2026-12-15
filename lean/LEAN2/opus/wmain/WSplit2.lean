/-
rdu:wmain, splitting criterion part 2: deleting a point (ties, equal levels, a zero top level),
padding with a zero top level, and inserting a split atom.
-/
import WSplit1

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain
open LPB1

/-- delete index `i` -/
def delAt (i : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := fun j => if j < i then f j else f (j+1)

lemma Lam_del (φ ψ : ℝ → ℝ) {n i : ℕ} {x S : ℕ → ℝ} (hi1 : 1 ≤ i) (hin : i < n)
    (hC : x (i-1) = x i ∨ (i + 1 < n ∧ S i = S (i+1)) ∨ (i + 1 = n ∧ φ (S i) = 0)) :
    Lam φ ψ (n-1) (delAt i x) (delAt i S) = Lam φ ψ n x S := by
  unfold Lam
  set T : ℕ → ℝ := fun j => φ (S j) * (ψ (x j) - ψ (x (j-1))) with hT
  have hlow : ∀ j ∈ Finset.Ico 1 i,
      φ (delAt i S j) * (ψ (delAt i x j) - ψ (delAt i x (j-1))) = T j := by
    intro j hj; have := Finset.mem_Ico.1 hj
    simp only [delAt, hT, if_pos this.2, if_pos (by omega : j - 1 < i)]
  have hhigh : ∀ j ∈ Finset.Ico (i+1) (n-1),
      φ (delAt i S j) * (ψ (delAt i x j) - ψ (delAt i x (j-1))) = T (j+1) := by
    intro j hj; have := Finset.mem_Ico.1 hj
    simp only [delAt, hT, if_neg (by omega : ¬ j < i), if_neg (by omega : ¬ j - 1 < i)]
    have e : j - 1 + 1 = j := by omega
    rw [e]; simp
  have hti : φ (delAt i S i) * (ψ (delAt i x i) - ψ (delAt i x (i-1))) =
      φ (S (i+1)) * (ψ (x (i+1)) - ψ (x (i-1))) := by
    simp only [delAt, lt_irrefl, if_false, if_pos (by omega : i - 1 < i)]
  rw [← Finset.sum_Ico_consecutive _ hi1 (by omega : i ≤ n - 1),
    ← Finset.sum_Ico_consecutive _ hi1 (by omega : i ≤ n),
    Finset.sum_congr rfl hlow]
  congr 1
  rcases Nat.lt_or_ge (i+1) n with h2 | h2
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < n - 1), hti,
      Finset.sum_congr rfl hhigh, Finset.sum_Ico_add' (fun j => T j) (i+1) (n-1) 1,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : i < n),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : i + 1 < n)]
    have e : n - 1 + 1 = n := by omega
    rw [e]
    simp only [hT]
    have e2 : i + 1 - 1 = i := by omega
    rw [e2]
    rcases hC with hC | ⟨_, hC⟩ | ⟨hC, _⟩
    · rw [hC]; ring
    · rw [hC]; ring
    · omega
  · have e : n = i + 1 := by omega
    subst e
    simp only [Nat.add_sub_cancel, Finset.Ico_self, Finset.sum_empty]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < i + 1)]
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, hT]
    rcases hC with hC | ⟨h, _⟩ | ⟨_, hC⟩
    · rw [hC]; ring
    · omega
    · rw [hC]; ring

lemma IsLR_del {B : ℝ} {T : Set ℝ} {n i : ℕ} {x S : ℕ → ℝ} (h : IsLR B T n x S)
    (hi1 : 1 ≤ i) (hin : i < n) : IsLR B T (n-1) (delAt i x) (delAt i S) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; unfold delAt; split_ifs
    · exact h.xmem j (by omega)
    · exact h.xmem (j+1) (by omega)
  · intro a b hab hb; unfold delAt; split_ifs with h1 h2 h2
    · exact h.xmono a b hab (by omega)
    · exact h.xmono a (b+1) (by omega) (by omega)
    · omega
    · exact h.xmono (a+1) (b+1) (by omega) (by omega)
  · unfold delAt; rw [if_pos (by omega)]; exact h.S0
  · intro j hj1 hj; unfold delAt; split_ifs
    · exact h.Smem j hj1 (by omega)
    · exact h.Smem (j+1) (by omega) (by omega)
  · intro j hj1 hj
    unfold delAt
    by_cases h1 : j + 1 < i
    · rw [if_pos h1, if_pos (by omega)]; exact h.Santi j hj1 (by omega)
    · rw [if_neg h1]
      by_cases h2 : j < i
      · rw [if_pos h2]
        have e : j + 1 = i := by omega
        exact (h.Santi (j+1) (by omega) (by omega)).trans (h.Santi j hj1 (by omega))
      · rw [if_neg h2]; exact h.Santi (j+1) (by omega) (by omega)

lemma Ff_del (g e : ℝ → ℝ) (he : e 0 = 0) {n i : ℕ} {x S : ℕ → ℝ} (hi1 : 1 ≤ i) (hin : i < n)
    (hC : x (i-1) = x i ∨ (i + 1 < n ∧ S i = S (i+1)) ∨ (i + 1 = n ∧ S i = 0)) :
    Ff g e (n-1) (delAt i x) (delAt i S) = Ff g e n x S ∧
      Wf (n-1) (delAt i x) (delAt i S) = Wf n x S := by
  have hc : ∀ φ : ℝ → ℝ, φ 0 = 0 →
      (x (i-1) = x i ∨ (i + 1 < n ∧ S i = S (i+1)) ∨ (i + 1 = n ∧ φ (S i) = 0)) := by
    intro φ hφ
    rcases hC with h | h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, by rw [h2, hφ]⟩)
  have hx0 : delAt i x 0 = x 0 := by unfold delAt; rw [if_pos (by omega)]
  have hW : Wf (n-1) (delAt i x) (delAt i S) = Wf n x S := by
    unfold Wf; exact Lam_del id id hi1 hin (hc id rfl)
  refine ⟨?_, hW⟩
  unfold Ff
  rw [hW, hx0, Lam_del id g hi1 hin (hc id rfl), Lam_del e id hi1 hin (hc e he)]

/-- pad with a top point `c` of level `0` -/
def padX (n : ℕ) (x : ℕ → ℝ) (c : ℝ) : ℕ → ℝ := fun j => if j < n then x j else c
def padS (n : ℕ) (S : ℕ → ℝ) : ℕ → ℝ := fun j => if j < n then S j else 0

lemma Lam_pad (φ ψ : ℝ → ℝ) (hφ : φ 0 = 0) {n : ℕ} (hn : 1 ≤ n) (x S : ℕ → ℝ) (c : ℝ) :
    Lam φ ψ (n+1) (padX n x c) (padS n S) = Lam φ ψ n x S := by
  unfold Lam
  rw [Finset.sum_Ico_succ_top hn]
  simp only [padS, lt_irrefl, if_false, hφ, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j hj; have := Finset.mem_Ico.1 hj
  simp only [padX, if_pos this.2, if_pos (by omega : j - 1 < n)]

lemma pad_props (g e : ℝ → ℝ) (he : e 0 = 0) {B : ℝ} {T : Set ℝ} (hT0 : (0:ℝ) ∈ T)
    (hTnn : ∀ s ∈ T, 0 ≤ s) {n : ℕ}
    {x S : ℕ → ℝ} (h : IsLR B T n x S) (c : ℝ) (hc1 : x (n-1) ≤ c) (hc2 : c ≤ B) :
    IsLR B T (n+1) (padX n x c) (padS n S) ∧
      Ff g e (n+1) (padX n x c) (padS n S) = Ff g e n x S ∧
      Wf (n+1) (padX n x c) (padS n S) = Wf n x S := by
  have hn := h.pos
  have hx0 : padX n x c 0 = x 0 := by unfold padX; rw [if_pos (by omega)]
  have hW : Wf (n+1) (padX n x c) (padS n S) = Wf n x S := by
    unfold Wf; exact Lam_pad id id rfl hn x S c
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_, hW⟩
  · intro j hj; unfold padX
    by_cases h1 : j < n
    · rw [if_pos h1]; exact h.xmem j h1
    · rw [if_neg h1]; exact ⟨le_trans (h.xmem (n-1) (by omega)).1 hc1, hc2⟩
  · intro a b hab hb; unfold padX
    by_cases h2 : b < n
    · rw [if_pos h2, if_pos (by omega)]; exact h.xmono a b hab h2
    · rw [if_neg h2]
      by_cases h1 : a < n
      · rw [if_pos h1]; exact le_trans (h.xmono a (n-1) (by omega) (by omega)) hc1
      · rw [if_neg h1]
  · unfold padS; rw [if_pos (by omega)]; exact h.S0
  · intro j hj1 hj; unfold padS
    by_cases h1 : j < n
    · rw [if_pos h1]; exact h.Smem j hj1 h1
    · rw [if_neg h1]; exact hT0
  · intro j hj1 hj; unfold padS
    by_cases h2 : j + 1 < n
    · rw [if_pos h2, if_pos (by omega)]; exact h.Santi j hj1 h2
    · rw [if_neg h2]
      by_cases h1 : j < n
      · rw [if_pos h1]; exact hTnn _ (h.Smem j hj1 h1)
      · rw [if_neg h1]
  · unfold Ff; rw [hW, hx0, Lam_pad id g rfl hn, Lam_pad e id he hn]

end WMain
