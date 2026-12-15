/-
Benchmark only (not part of the proof): cost of evaluating, in the Lean kernel, the rational
partial sums of the alternating series  Φ(x) - 1/2 = (2π)^{-1/2} Σ_k (-1)^k x^{2k+1} / (2^k k! (2k+1))
at dyadic points `x = j / 2^13`, as a certificate for (ii)-(iv) would have to do at every node.
No soundness proof is attempted here; only `decide +kernel` timings are measured.
-/
import Mathlib

/-- `Σ_{k<n} (-1)^k x^{2k+1}/(2^k k! (2k+1))`, computed with exact rationals. -/
def serPhi (x : ℚ) : ℕ → ℚ × ℚ   -- (partial sum, next term numerator-part x^{2k+1}(-1)^k/(2^k k!))
  | 0 => (0, x)
  | n + 1 =>
    let p := serPhi x n
    (p.1 + p.2 / (2 * n + 1), p.2 * (-(x * x) / (2 * (n + 1))))

def S (x : ℚ) (n : ℕ) : ℚ := (serPhi x n).1

-- one evaluation at a coarse point, 30 terms
set_option maxRecDepth 100000 in
theorem b1 : S (-3/2) 30 < -(4331 / 10000) * 2506628 / 1000000 := by decide +kernel

-- one evaluation at a table node j/2^13 with 60 terms (the depth the proof text's table needs)
set_option maxRecDepth 100000 in
theorem b2 : S (-(12345 : ℚ) / 8192) 60 < 0 := by decide +kernel

-- one evaluation at |x| near 4 with 80 terms
set_option maxRecDepth 100000 in
theorem b3 : S (-(32767 : ℚ) / 8192) 80 < 0 := by decide +kernel
