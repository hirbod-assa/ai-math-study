/-
dep:mix:lim, part (i), on every atomless probability space (wave 5, group B, 11 Dec 2026).

Claim (dep.tex): "(i) For G = Bernoulli(p), Delta_n = np - floor(np); ..." with
W_n = sup{ essinf(X_1+...+X_n) : X_i ~ G } over all joint laws on an atomless probability space and
Delta_n = n mu - W_n, mu = p.

Lean: `BernoulliMarginal μ p X` (from dep_mix_lim.lean, copied unchanged): X measurable, a.s. in {0,1},
P(X=1) = p. W_n is the greatest t for which some coupling has X_1+...+X_n >= t a.s. (the supremum of the
essential infima; each essential infimum is itself an a.s. lower bound). `dep_bernoulli_W_atomless`:
on EVERY atomless probability space (EqAtomless.Atomless) this greatest value is floor(np), so
Delta_n = np - floor(np). The coupling is the floor (phase) coupling of dep_mix_lim.lean composed with
a uniform variable (AtomlessUniform.exists_uniform_Ico); the upper bound holds on any probability space.
The Bernoulli tail is also proved identically zero above one. The p = 1/2
oscillation is proved in the imported phase module. Difference from the document: none for part (i). Part (ii) is not covered.
-/
import dep_mix_lim
import AtomlessUniform

open MeasureTheory Set

theorem dep_bernoulli_W_atomless {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ) (n : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsGreatest {t : ℝ | ∃ X : ℕ → Ω → ℝ,
      (∀ i, BernoulliMarginal μ p (X i)) ∧
      ∀ᵐ ω ∂μ, t ≤ ∑ i ∈ Finset.range n, X i ω}
      (↑⌊(n : ℝ)*p⌋ : ℝ) := by
  obtain ⟨W, hW, hmap⟩ := AtomlessUniform.exists_uniform_Ico ha
  have hmap' : μ.map W = bernoulliPhase := hmap
  obtain ⟨hm, hl⟩ := dep_bernoulli_phase_coupling n hp hp'
  refine ⟨⟨fun i ω => bernoulliFloor p i (W ω), fun i => ⟨(hm i).1.comp hW, ?_, ?_⟩, ?_⟩, ?_⟩
  · apply ae_of_ae_map (p := fun u => bernoulliFloor p i u ∈ {0, 1}) hW.aemeasurable
    rw [hmap']; exact (hm i).2.1
  · have hA : MeasurableSet {u | bernoulliFloor p i u = 1} :=
      measurableSet_eq_fun (hm i).1 measurable_const
    have := (hm i).2.2
    rw [← hmap', measureReal_def, Measure.map_apply hW hA] at this
    exact this
  · apply ae_of_ae_map (p := fun u => (↑⌊(n : ℝ) * p⌋ : ℝ) ≤
      ∑ i ∈ Finset.range n, bernoulliFloor p i u) hW.aemeasurable
    rw [hmap']; exact hl
  · rintro t ⟨X, hX, ht⟩
    exact dep_bernoulli_coupling_optimal μ n X hX ht

theorem dep_bernoulli_deficit_atomless {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ) (n : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (Wn : ℝ)
    (hW : IsGreatest {t : ℝ | ∃ X : ℕ → Ω → ℝ,
      (∀ i, BernoulliMarginal μ p (X i)) ∧
      ∀ᵐ ω ∂μ, t ≤ ∑ i ∈ Finset.range n, X i ω} Wn) :
    (n : ℝ) * p - Wn = (n : ℝ) * p - ⌊(n : ℝ) * p⌋ := by
  rw [hW.unique (dep_bernoulli_W_atomless μ ha n hp hp')]

#print axioms dep_bernoulli_W_atomless
#print axioms dep_bernoulli_deficit_atomless

/-- Bernoulli survival vanishes above one, independently of the realisation. -/
theorem dep_bernoulli_zero_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {p t : ℝ} (hX : BernoulliMarginal μ p X) (ht : 1 ≤ t) :
    μ.real {ω | t < X ω} = 0 := by
  have h : μ {ω | t < X ω} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hX.2.1] with ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with hω | hω <;> simp only [Set.mem_setOf_eq, hω, not_lt] <;> linarith
  simp [measureReal_def, h]

#print axioms dep_bernoulli_zero_tail
