/-
dep:mix:lim. Bernoulli deficits equal the fractional part of n p, and
an example with unbounded quadratic tail has a divergent deficit ratio.
Here the floor differences are the Bernoulli coordinates in the proof.
Their sum is a floor or ceiling of n p for each phase u in [0,1).
This checks the coupling's pointwise arithmetic and nonconvergence
of the proposed fractional part formula at p = 1/2. The marginal laws,
optimization, and the unbounded-tail example are outside this check.
-/
import Mathlib

open scoped BigOperators

theorem dep_bernoulli_floor_coupling (n : ℕ) {p u : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hu' : u < 1) :
    (∀ i : ℕ, ⌊u + (↑(i + 1) : ℝ) * p⌋ - ⌊u + (i : ℝ) * p⌋ ∈ ({0, 1} : Set ℤ)) ∧
    ⌊(n : ℝ) * p⌋ ≤ ∑ i ∈ Finset.range n,
      (⌊u + (↑(i + 1) : ℝ) * p⌋ - ⌊u + (i : ℝ) * p⌋) ∧
    (∑ i ∈ Finset.range n, (⌊u + (↑(i + 1) : ℝ) * p⌋ - ⌊u + (i : ℝ) * p⌋))
      ≤ ⌊(n : ℝ) * p⌋ + 1 := by
  have step (x y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
      ⌊x⌋ ≤ ⌊x + y⌋ ∧ ⌊x + y⌋ ≤ ⌊x⌋ + 1 := by
    refine ⟨Int.floor_mono (by linarith), ?_⟩
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)
  have huf : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using And.intro hu hu')
  constructor
  · intro i
    have h := step (u + (i : ℝ) * p) p hp hp'
    have he : u + (↑(i + 1) : ℝ) * p = u + (i : ℝ) * p + p := by push_cast; ring
    rw [he]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · have ht := Finset.sum_range_sub (fun i : ℕ => ⌊u + (i : ℝ) * p⌋) n
    rw [ht]
    simp [huf]
    simpa [add_comm] using step ((n : ℝ) * p) u hu hu'.le

open Filter Topology

theorem dep_bernoulli_deficit_oscillation :
    ¬ Tendsto (fun n : ℕ => (n : ℝ) / 2 - ⌊(n : ℝ) / 2⌋) atTop (𝓝 0) := by
  intro h
  have he := (Metric.tendsto_nhds.mp h) (1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hodd := hN (2 * N + 1) (by omega)
  have heq : ((2 * N + 1 : ℕ) : ℝ) / 2 = (N : ℝ) + 1 / 2 := by
    push_cast
    ring
  have hfloor : ⌊(N : ℝ) + 1 / 2⌋ = (N : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [Real.dist_eq, sub_zero, heq, hfloor] at hodd
  push_cast at hodd
  have heval : (N : ℝ) + 1 / 2 - (N : ℝ) = 1 / 2 := by ring
  rw [heval] at hodd
  norm_num at hodd

#print axioms dep_bernoulli_floor_coupling
#print axioms dep_bernoulli_deficit_oscillation
