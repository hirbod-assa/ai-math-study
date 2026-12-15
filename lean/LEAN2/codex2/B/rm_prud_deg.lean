/-
# rm:prud:deg
Degree-n dominance consistency is characterized by simple subgradient divided
differences through order n-1, and mean–upper-semideviation is consistent
exactly for p≥n-1 when 0<c≤1. This checks nonconsistency for p=1 on the
document's two four-point equally weighted laws. stopLossSq is the sum of
squared positive parts (four times the expectation); riskOne is the
mean plus c times the mean positive deviation. This uses the stop-loss
form of third-order dominance. The profile characterization and other exponents
are outside this check.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RMPrudDeg

def positivePart (x : ℝ) : ℝ := max x 0

def stopLossSq (a b d e t : ℝ) : ℝ :=
  positivePart (a-t)^2 + positivePart (b-t)^2 +
    positivePart (d-t)^2 + positivePart (e-t)^2

noncomputable def riskOne (c a b d e : ℝ) : ℝ :=
  let m := (a+b+d+e)/4
  m + c * (positivePart (a-m) + positivePart (b-m) +
    positivePart (d-m) + positivePart (e-m))/4

theorem p_one_witness (c : ℝ) (hc : 0 < c) :
    (∀ t, stopLossSq 0 1 3 4 t ≤ stopLossSq 0 (7/6) (5/2) (13/3) t) ∧
    riskOne c 0 (7/6) (5/2) (13/3) < riskOne c 0 1 3 4 := by
  constructor
  · intro t
    simp only [stopLossSq, positivePart]
    rw [add_assoc, add_assoc, add_assoc, add_assoc, add_le_add_iff_left]
    simp only [max_def]
    split_ifs <;> first
      | linarith
      | nlinarith [sq_nonneg (t-1), sq_nonneg (t-13/3)]
  · have hm : (0 + 7/6 + 5/2 + 13/3 : ℝ)/4 = 2 := by norm_num
    have hm' : (0 + 1 + 3 + 4 : ℝ)/4 = 2 := by norm_num
    simp only [riskOne, hm, hm', positivePart]
    norm_num [max_def]
    linarith

#print axioms p_one_witness
end RMPrudDeg
