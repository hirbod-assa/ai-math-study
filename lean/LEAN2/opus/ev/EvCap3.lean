/-
rdu:ev (opus/ev), assertion (2), three states: the finite convexity test (acts {0,1,2}^3, weights
1/3, 1/2, 2/3, as in t4_ceu_convexity.py and g5_t4_exhaustive.py part C) agrees with the characterisation
for every capacity (in particular for the 129 and the 571 grid capacities).
-/
import EvCapData3

namespace RduEv

theorem decA_surj3 : ∀ X ∈ actGrid 3, ∃ x < 3 ^ 3, decA 3 x = X := by
  intro X hX
  simp only [actGrid, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at hX
  have h0 := hX 0
  have h1 := hX 1
  have h2 := hX 2
  refine ⟨(X 0).toNat + 3 * (X 1).toNat + 9 * (X 2).toNat, by omega, ?_⟩
  funext i
  fin_cases i <;> simp [decA] <;> omega

theorem kTminN3_0 : allOK 3 true false tabTminN3 (testsOf 3 tminF [2, 3, 4] (List.range' 0 27))
    idxTminN3_0 = true := by
  decide +kernel

theorem kAllTminN3 : ∀ ch ∈ chTminN3, allOK 3 true false tabTminN3 (testsOf 3 tminF [2, 3, 4] ch.1) ch.2 = true := by
  intro ch hch
  simp only [chTminN3, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  exacts [kTminN3_0]
theorem covTminN3 : ∀ x < 3 ^ 3, ∃ ch ∈ chTminN3, x ∈ ch.1 := by decide +kernel

theorem kTmaxN3_0 : allOK 3 false true tabTmaxN3 (testsOf 3 tmaxF [2, 3, 4] (List.range' 0 27))
    idxTmaxN3_0 = true := by
  decide +kernel

theorem kAllTmaxN3 : ∀ ch ∈ chTmaxN3, allOK 3 false true tabTmaxN3 (testsOf 3 tmaxF [2, 3, 4] ch.1) ch.2 = true := by
  intro ch hch
  simp only [chTmaxN3, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  exacts [kTmaxN3_0]
theorem covTmaxN3 : ∀ x < 3 ^ 3, ∃ ch ∈ chTmaxN3, x ∈ ch.1 := by decide +kernel

theorem kACxN3_0 : allOK 3 true true tabACxN3 (testsOf 3 (fun X Y => acF X Y && !(tminF X Y || tmaxF X Y)) [2, 3, 4] (List.range' 0 27))
    idxACxN3_0 = true := by
  decide +kernel

theorem kAllACxN3 : ∀ ch ∈ chACxN3, allOK 3 true true tabACxN3 (testsOf 3 (fun X Y => acF X Y && !(tminF X Y || tmaxF X Y)) [2, 3, 4] ch.1) ch.2 = true := by
  intro ch hch
  simp only [chACxN3, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  exacts [kACxN3_0]
theorem covACxN3 : ∀ x < 3 ^ 3, ∃ ch ∈ chACxN3, x ∈ ch.1 := by decide +kernel

theorem k4_3 : dsWitOK 3 = true := by decide +kernel
theorem k5_3 : ddsWitOK 3 = true := by decide +kernel

theorem alphas3 : ∀ α ∈ ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ), ∃ p ∈ ([2, 3, 4] : List ℕ), α = (p : ℚ) / 6 := by
  intro α hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl
  · exact ⟨2, by simp, by norm_num⟩
  · exact ⟨3, by simp, by norm_num⟩
  · exact ⟨4, by simp, by norm_num⟩

/-- **No mismatch, three states.** For every capacity `W` on three states, the finite convexity test on
`{0,1,2}^3` with weights `1/3, 1/2, 2/3` finds a violation for `T_min` iff DS fails, for `T_max` iff DDS
fails, and for `T_min ∪ T_max` and for AC iff DS ∧ DDS fails. -/
theorem no_mismatch3 (W : Finset (Fin 3) → ℚ) (hW : IsCapacity W) :
    (viol Tmin ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W ↔ ¬ DS W) ∧
    (viol Tmax ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W ↔ ¬ DDS W) ∧
    (viol TUnion ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W ↔ ¬ (DS W ∧ DDS W)) ∧
    (viol AC ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W ↔ ¬ (DS W ∧ DDS W)) :=
  no_mismatch _ [2, 3, 4] (by simp) alphas3 decA_surj3 _ _ _ _ _ _ covTminN3 covTmaxN3 covACxN3
    kAllTminN3 kAllTmaxN3 kAllACxN3 k4_3 k5_3 W hW

end RduEv

#print axioms RduEv.no_mismatch3
