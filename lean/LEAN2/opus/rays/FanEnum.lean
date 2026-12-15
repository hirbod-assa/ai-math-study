import FanPT
import FanRays1
import FanRays2
import FanRays3
import FanRays4
import FanRays5

/-!
# `amb:prop:rays`, last part of the first sentence: "so for n ≤ 5 the theorem also follows by enumeration"

For `n = 0, …, 5` (states `Fin n`): capacities `v⁺, v⁻`, `λ > 0` and (i)-(iii) imply that `V` is AC
superadditive, proved through the complete ray lists (`raysN_zsign`: no extreme ray has a sum of
mixed sign), Lemma GH, the cell decomposition and sorting (`suff_of_zsign`).  The analytic proof
`LPF.suff` is not used.
-/

set_option linter.all false

namespace FanO

lemma zsign0 : ∀ p : Pt 0, FanRay p → (∀ i, 0 ≤ p.1 i + p.2 i) ∨ (∀ i, p.1 i + p.2 i ≤ 0) := by
  intro p _; left; intro i; exact i.elim0

theorem suff_enum (n : ℕ) (hn : n ≤ 5) {vp vm : Finset (Fin n) → ℝ} {lam : ℝ}
    (hvp : LPF.IsCapacity vp) (hvm : LPF.IsCapacity vm) (hlam : 0 < lam) (hA : LPF.CondA vp vm lam) :
    LPF.ACSuperadditive (LPF.PT vp vm lam) := by
  interval_cases n
  · exact suff_of_zsign zsign0 hvp hvm hlam hA
  · exact suff_of_zsign rays1_zsign hvp hvm hlam hA
  · exact suff_of_zsign rays2_zsign hvp hvm hlam hA
  · exact suff_of_zsign rays3_zsign hvp hvm hlam hA
  · exact suff_of_zsign rays4_zsign hvp hvm hlam hA
  · exact suff_of_zsign rays5_zsign hvp hvm hlam hA

end FanO

#print axioms FanO.suff_enum
