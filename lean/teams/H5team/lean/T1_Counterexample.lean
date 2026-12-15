/-
J05-H1, role L1 (Lean checker), target T1 (5 Dec 2026).

Counterexample to the frozen statement T0 for n = 3:
R = [[1,1,0],[1,1,0],[0,0,1]], θ = (1/2,1/2,0).

Lean-checked here:
* `R_psd`        : xᵀRx = (x₀+x₁)² + x₂² ≥ 0 (R is a valid correlation matrix: symmetric, unit
                   diagonal, positive semidefinite);  `R_ne_J` : R ≠ J (all-ones);
* `R_null`       : (1,−1,0)ᵀ R (1,−1,0) = 0, i.e. Var(Z₁ − Z₂) = 0 for Z ~ N(0,R);
* `theta_identity` : θ₁/u + θ₂/u + θ₃/w = 1/u for θ = (1/2,1/2,0) (algebraic identity,
                   valid for all reals, Lean's 1/0 = 0 included);
* `event_eq`     : if U₁ = U₂ pointwise then {Σθᵢ/Uᵢ > t} = {1/U₁ > t};
* `uniform_tail` : for t ≥ 1, Leb{u ∈ (0,1] : 1/u > t} = 1/t (Pareto(1) tail);
* `T1_main`      : on any measure space, if U₁ = U₂ a.e. and U₁ is uniform on (0,1],
                   P(Σθᵢ/Uᵢ > t) = 1/t for every t ≥ 1, so the strict inequality (W) fails.
By hand (not Lean-checked): Var(Z₁−Z₂)=0 ⇒ Z₁ = Z₂ a.s. ⇒ U₁ = Φ(Z₁) = U₂ a.s., and U₁ uniform.
-/
import Mathlib

open MeasureTheory Set

noncomputable section

namespace J05T1

/-- The correlation matrix of the counterexample. -/
def R : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 0; 0, 0, 1]

/-- The weights θ = (1/2, 1/2, 0). -/
def θ : Fin 3 → ℝ := ![1/2, 1/2, 0]

theorem R_symm : R.transpose = R := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem R_diag (i : Fin 3) : R i i = 1 := by
  fin_cases i <;> rfl

theorem R_quad (x : Fin 3 → ℝ) : x ⬝ᵥ (R.mulVec x) = (x 0 + x 1)^2 + (x 2)^2 := by
  simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem R_psd (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ (R.mulVec x) := by
  rw [R_quad]; positivity

theorem R_ne_J : R ≠ Matrix.of (fun _ _ => (1:ℝ)) := by
  intro h
  have := congrFun (congrFun h 0) 2
  simp [R] at this

theorem R_null : (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ (R.mulVec ![1, -1, 0]) = 0 := by
  rw [R_quad]; simp

theorem theta_simplex : (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [θ]
  · simp [θ, Fin.sum_univ_three]; norm_num

/-- Algebraic identity: with u₁ = u₂ = u, Σ θᵢ/uᵢ = 1/u. -/
theorem theta_identity (u w : ℝ) : θ 0 / u + θ 1 / u + θ 2 / w = 1 / u := by
  simp [θ]; ring

theorem theta_identity_vec (u : Fin 3 → ℝ) (h : u 0 = u 1) :
    ∑ i, θ i / u i = 1 / u 0 := by
  rw [Fin.sum_univ_three, ← h]; exact theta_identity _ _

/-- Event identity. -/
theorem event_eq {Ω : Type*} (U : Ω → Fin 3 → ℝ) (h : ∀ ω, U ω 0 = U ω 1) (t : ℝ) :
    {ω | t < ∑ i, θ i / U ω i} = {ω | t < 1 / U ω 0} := by
  ext ω; simp only [mem_setOf_eq, theta_identity_vec _ (h ω)]

/-- Pareto(1) tail of 1/U for U uniform on (0,1]. -/
theorem uniform_tail (t : ℝ) (ht : 1 ≤ t) :
    volume {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ t < 1 / u} = ENNReal.ofReal (1 / t) := by
  have ht0 : 0 < t := by linarith
  have : {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ t < 1 / u} = Ioo 0 (1 / t) := by
    ext u
    simp only [mem_setOf_eq, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨⟨hu0, _⟩, hut⟩
      refine ⟨hu0, ?_⟩
      rw [lt_div_iff₀ hu0] at hut
      rw [lt_div_iff₀ ht0]; linarith
    · rintro ⟨hu0, hut⟩
      rw [lt_div_iff₀ ht0] at hut
      refine ⟨⟨hu0, ?_⟩, ?_⟩
      · nlinarith
      · rw [lt_div_iff₀ hu0]; linarith
  rw [this, Real.volume_Ioo, sub_zero]

/-- T1: if U₁ = U₂ a.e. and U₁ has the uniform law on (0,1], then P(Σθᵢ/Uᵢ > t) = 1/t for
every t ≥ 1; hence the strict inequality (W) fails at every level. -/
theorem T1_main {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → Fin 3 → ℝ)
    (hU0 : Measurable (fun ω => U ω 0))
    (hEq : ∀ᵐ ω ∂P, U ω 0 = U ω 1)
    (hlaw : P.map (fun ω => U ω 0) = volume.restrict (Ioc (0:ℝ) 1))
    (t : ℝ) (ht : 1 ≤ t) :
    P {ω | t < ∑ i, θ i / U ω i} = ENNReal.ofReal (1 / t) := by
  have hae : {ω | t < ∑ i, θ i / U ω i} =ᵐ[P] {ω | t < 1 / U ω 0} := by
    filter_upwards [hEq] with ω hω
    simp only [eq_iff_iff]
    show t < ∑ i, θ i / U ω i ↔ t < 1 / U ω 0
    rw [theta_identity_vec _ hω]
  rw [measure_congr hae]
  have hm : MeasurableSet {x : ℝ | t < 1 / x} :=
    measurableSet_lt measurable_const (by fun_prop)
  have : {ω | t < 1 / U ω 0} = (fun ω => U ω 0) ⁻¹' {x : ℝ | t < 1 / x} := rfl
  rw [this, ← Measure.map_apply hU0 hm, hlaw, Measure.restrict_apply hm]
  rw [← uniform_tail t ht]
  congr 1
  ext u; simp only [mem_inter_iff, mem_setOf_eq]; exact and_comm

/-- (W) fails: P(Σθᵢ/Uᵢ > t) is not > 1/t. -/
theorem T1_W_fails {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → Fin 3 → ℝ)
    (hU0 : Measurable (fun ω => U ω 0))
    (hEq : ∀ᵐ ω ∂P, U ω 0 = U ω 1)
    (hlaw : P.map (fun ω => U ω 0) = volume.restrict (Ioc (0:ℝ) 1))
    (t : ℝ) (ht : 1 ≤ t) :
    ¬ (ENNReal.ofReal (1 / t) < P {ω | t < ∑ i, θ i / U ω i}) := by
  rw [T1_main P U hU0 hEq hlaw t ht]; exact lt_irrefl _

end J05T1

#print axioms J05T1.R_psd
#print axioms J05T1.R_ne_J
#print axioms J05T1.R_null
#print axioms J05T1.theta_identity
#print axioms J05T1.theta_identity_vec
#print axioms J05T1.event_eq
#print axioms J05T1.uniform_tail
#print axioms J05T1.T1_main
#print axioms J05T1.T1_W_fails
