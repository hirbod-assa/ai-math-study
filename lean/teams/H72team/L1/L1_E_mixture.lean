import Mathlib

/-!
# L1, target E: the mixture counterexample of P3 Prop 6.1 (as arithmetic)

A law on {0,1} is coded by p = P(X = 1) ∈ [0,1].  Its mean is p; its essential supremum is
1 if p > 0 and 0 if p = 0.  ρ = (E + ess sup)/2.  Mixing laws with weight λ mixes the codes:
mix λ p q = (1-λ) p + λ q.
Then ρ(δ_0) = 0, ρ(δ_1) = 1, ρ(½δ_0 + ½δ_1) = 3/4 > 1/2 = ½ρ(δ_0) + ½ρ(δ_1),
so ρ is not convex under mixtures of laws.
-/

namespace L1E

/-- ess sup of the law on {0,1} with P(X=1) = p (for p ∈ [0,1]). -/
noncomputable def esssup01 (p : ℝ) : ℝ := if 0 < p then 1 else 0

/-- ρ = (E + ess sup)/2 on laws on {0,1}. -/
noncomputable def rho01 (p : ℝ) : ℝ := (p + esssup01 p) / 2

/-- mixture of the laws coded by p and q with weight λ on q. -/
def mix (l p q : ℝ) : ℝ := (1 - l) * p + l * q

theorem rho_delta0 : rho01 0 = 0 := by simp [rho01, esssup01]

theorem rho_delta1 : rho01 1 = 1 := by norm_num [rho01, esssup01]

theorem rho_half : rho01 (mix (1/2) 0 1) = 3 / 4 := by norm_num [rho01, esssup01, mix]

/-- Failure of mixture-convexity: ρ(½δ₀+½δ₁) > ½ρ(δ₀) + ½ρ(δ₁). -/
theorem mixture_not_convex :
    rho01 (mix (1/2) 0 1) > (1/2) * rho01 0 + (1/2) * rho01 1 := by
  rw [rho_half, rho_delta0, rho_delta1]; norm_num

end L1E

#print axioms L1E.rho_delta0
#print axioms L1E.rho_delta1
#print axioms L1E.rho_half
#print axioms L1E.mixture_not_convex
