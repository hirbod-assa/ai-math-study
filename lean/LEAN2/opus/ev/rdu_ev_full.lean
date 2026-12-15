/-
rdu:ev (opus/ev) -- bundle of the three assertions of Example rdu:ev (rdu.tex l. 402), with the grids and
tests of rduP:ev and of the scripts H12team/E5/t4_classes_and_grid.py, t4_ceu_convexity.py,
H12team/X1/g5_t4_exhaustive.py, g5_partC4_fast.py.

(1) Nullity of the additivity system `I(X+Y) = I(X) + I(Y)` over the class pairs with `X, Y, X+Y` in the
    grid `{-N..N}^3` (three states), `N = 2, 3, 4`, over `ℚ` (no modular arithmetic): 3 for `T_min`, `T_max`,
    `T_min ∪ T_max`, AC; 7 for the controls (comonotonic pairs, MMR pairs).
(2) The grid capacities: 129 on three states with values in `{0,1/2,1}`, 571 on three states with values in
    `{0,1/3,2/3,1}`, 7246 on four states with values in `{0,1/2,1}`; for each of them (indeed for every
    capacity on three or four states) the finite convexity test of the scripts (acts `{0,1,2}^n`, `Y` shifted
    so that `X ~ Y + c`, weights `1/3,1/2,2/3`; on four states also the script's weight `1/2` alone) finds a
    violation on `T_min` iff DS fails, on `T_max` iff DDS fails, on `T_min ∪ T_max` and on AC iff DS ∧ DDS
    fails: no mismatch.
(3) `T_max ∪ T_min ⊆ AC` on three and on four states (proved for every pair of integer acts, hence on
    every grid; it holds on every state space, `TUnion_AC`).
-/
import EvNullThm
import EvCap3
import EvCap4
import EvCapEnum

namespace RduEv

/-- "no mismatch" between the finite test with weights `alphas` and the characterisation, for `W`. -/
def NoMismatch {n : ℕ} (alphas : Finset ℚ) (W : Finset (Fin n) → ℚ) : Prop :=
  (viol Tmin alphas W ↔ ¬ DS W) ∧ (viol Tmax alphas W ↔ ¬ DDS W) ∧
    (viol TUnion alphas W ↔ ¬ (DS W ∧ DDS W)) ∧ (viol AC alphas W ↔ ¬ (DS W ∧ DDS W))

theorem rdu_ev_full :
    -- (1) nullities
    (∀ N ∈ ({2, 3, 4} : Finset ℕ),
      Module.finrank ℚ (sol Tmin N) = 3 ∧ Module.finrank ℚ (sol Tmax N) = 3 ∧
      Module.finrank ℚ (sol TUnion N) = 3 ∧ Module.finrank ℚ (sol AC N) = 3 ∧
      Module.finrank ℚ (sol Comon N) = 7 ∧ Module.finrank ℚ (sol MMR N) = 7) ∧
    -- (2) the counts
    (capSet 3 ({0, 1 / 2, 1} : Finset ℚ)).card = 129 ∧
    (capSet 3 ({0, 1 / 3, 2 / 3, 1} : Finset ℚ)).card = 571 ∧
    (capSet 4 ({0, 1 / 2, 1} : Finset ℚ)).card = 7246 ∧
    -- (2) no mismatch on each of them
    (∀ W ∈ capSet 3 ({0, 1 / 2, 1} : Finset ℚ), NoMismatch ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W) ∧
    (∀ W ∈ capSet 3 ({0, 1 / 3, 2 / 3, 1} : Finset ℚ), NoMismatch ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W) ∧
    (∀ W ∈ capSet 4 ({0, 1 / 2, 1} : Finset ℚ),
      NoMismatch ({1 / 2} : Finset ℚ) W ∧ NoMismatch ({1 / 3, 1 / 2, 2 / 3} : Finset ℚ) W) ∧
    -- (3) inclusion on three and four states
    (∀ X Y : Fin 3 → ℤ, TUnion X Y → AC X Y) ∧ (∀ X Y : Fin 4 → ℤ, TUnion X Y → AC X Y) := by
  refine ⟨ev_nullity, count129, count571, count7246, ?_, ?_, ?_, fun X Y h => TUnion_AC h,
    fun X Y h => TUnion_AC h⟩
  · intro W hW; exact no_mismatch3 W (mem_capSet.1 hW).2
  · intro W hW; exact no_mismatch3 W (mem_capSet.1 hW).2
  · intro W hW; exact ⟨no_mismatch4_half W (mem_capSet.1 hW).2, no_mismatch4 W (mem_capSet.1 hW).2⟩

end RduEv

#print axioms RduEv.rdu_ev_full
