/-
rdu:ev (opus/ev), assertion (2), four states: the finite convexity test (acts {0,1,2}^4) agrees with the
characterisation for every capacity (in particular for the 7246 grid capacities), both with the weight 1/2
used by g5_partC4_fast.py and with the weights 1/3, 1/2, 2/3.
-/
import EvCap4Tmin0
import EvCap4Tmin1
import EvCap4Tmin2
import EvCap4Tmax0
import EvCap4Tmax1
import EvCap4Tmax2
import EvCap4c

namespace RduEv

theorem decA_surj4 : ∀ X ∈ actGrid 4, ∃ x < 3 ^ 4, decA 4 x = X := by
  intro X hX
  simp only [actGrid, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at hX
  have h0 := hX 0
  have h1 := hX 1
  have h2 := hX 2
  have h3 := hX 3
  refine ⟨(X 0).toNat + 3 * (X 1).toNat + 9 * (X 2).toNat + 27 * (X 3).toNat, by omega, ?_⟩
  funext i
  fin_cases i <;> simp [decA] <;> omega

theorem kAllTminN4 : ∀ ch ∈ chTminN4, allOK 4 true false tabTminN4 (testsOf 4 tminF [2, 3, 4] ch.1) ch.2 = true := by
  intro ch hch
  simp only [chTminN4, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [kTminN4_0, kTminN4_1, kTminN4_2, kTminN4_3, kTminN4_4, kTminN4_5, kTminN4_6, kTminN4_7, kTminN4_8]
theorem covTminN4 : ∀ x < 3 ^ 4, ∃ ch ∈ chTminN4, x ∈ ch.1 := by decide +kernel

theorem kAllTmaxN4 : ∀ ch ∈ chTmaxN4, allOK 4 false true tabTmaxN4 (testsOf 4 tmaxF [2, 3, 4] ch.1) ch.2 = true := by
  intro ch hch
  simp only [chTmaxN4, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [kTmaxN4_0, kTmaxN4_1, kTmaxN4_2, kTmaxN4_3, kTmaxN4_4, kTmaxN4_5, kTmaxN4_6, kTmaxN4_7, kTmaxN4_8]
theorem covTmaxN4 : ∀ x < 3 ^ 4, ∃ ch ∈ chTmaxN4, x ∈ ch.1 := by decide +kernel

theorem kAllACxN4 : ∀ ch ∈ chACxN4, allOK 4 true true tabACxN4 (testsOf 4 (fun X Y => acF X Y && !(tminF X Y || tmaxF X Y)) [2, 3, 4] ch.1) ch.2 = true := by
  intro ch hch
  simp only [chACxN4, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  exacts [kACxN4_0]
theorem covACxN4 : ∀ x < 3 ^ 4, ∃ ch ∈ chACxN4, x ∈ ch.1 := by decide +kernel

theorem alphas4 : ∀ α ∈ ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ), ∃ p ∈ ([2, 3, 4] : List ℕ), α = (p : ℚ) / 6 := by
  intro α hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl
  · exact ⟨2, by simp, by norm_num⟩
  · exact ⟨3, by simp, by norm_num⟩
  · exact ⟨4, by simp, by norm_num⟩

theorem alphas4h : ∀ α ∈ ({1 / 2} : Finset ℚ), ∃ p ∈ ([2, 3, 4] : List ℕ), α = (p : ℚ) / 6 := by
  intro α hα
  simp only [Finset.mem_singleton] at hα
  subst hα
  exact ⟨3, by simp, by norm_num⟩

/-- **No mismatch, four states, weights 1/3, 1/2, 2/3.** -/
theorem no_mismatch4 (W : Finset (Fin 4) → ℚ) (hW : IsCapacity W) :
    (viol Tmin ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W ↔ ¬ DS W) ∧
    (viol Tmax ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W ↔ ¬ DDS W) ∧
    (viol TUnion ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W ↔ ¬ (DS W ∧ DDS W)) ∧
    (viol AC ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W ↔ ¬ (DS W ∧ DDS W)) :=
  no_mismatch _ [2, 3, 4] (by simp) alphas4 decA_surj4 _ _ _ _ _ _ covTminN4 covTmaxN4 covACxN4
    kAllTminN4 kAllTmaxN4 kAllACxN4 k4_4 k5_4 W hW

/-- **No mismatch, four states, weight 1/2** (the weight of g5_partC4_fast.py). -/
theorem no_mismatch4_half (W : Finset (Fin 4) → ℚ) (hW : IsCapacity W) :
    (viol Tmin ({1 / 2} : Finset ℚ) W ↔ ¬ DS W) ∧
    (viol Tmax ({1 / 2} : Finset ℚ) W ↔ ¬ DDS W) ∧
    (viol TUnion ({1 / 2} : Finset ℚ) W ↔ ¬ (DS W ∧ DDS W)) ∧
    (viol AC ({1 / 2} : Finset ℚ) W ↔ ¬ (DS W ∧ DDS W)) :=
  no_mismatch _ [2, 3, 4] (by simp) alphas4h decA_surj4 _ _ _ _ _ _ covTminN4 covTmaxN4 covACxN4
    kAllTminN4 kAllTmaxN4 kAllACxN4 k4_4 k5_4 W hW

end RduEv

#print axioms RduEv.no_mismatch4
#print axioms RduEv.no_mismatch4_half
