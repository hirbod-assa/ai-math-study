/-
dep:mix:lim. Bernoulli deficits equal the fractional part of n p, and
an example with unbounded quadratic tail has a divergent deficit ratio.
Here the floor differences are the Bernoulli coordinates in the proof.
Their sum is a floor or ceiling of n p for each phase u in [0,1).
bernoulliPhase is Lebesgue measure restricted to [0,1).
BernoulliMarginal expresses a measurable Bernoulli(p) variable by its two
values and the probability of one. The greatest a.s. lower bound on
the uniform phase space is W_n; the upper bound applies on any probability
space. This proves part (i), including nonconvergence at p=1/2.
The unbounded-tail example in part (ii) is outside this check.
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

open MeasureTheory Set

/-- Uniform phase on the unit interval in the floor coupling. -/
noncomputable def bernoulliPhase : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure bernoulliPhase := by
  constructor
  simp [bernoulliPhase, Real.volume_Ico]

private theorem floor_indicator_on_unit (c u : ℝ) (hc : c ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Ico (0 : ℝ) 1) :
    (↑⌊u + c⌋ : ℝ) = (Ico (1-c) 1).indicator (fun _ => (1 : ℝ)) u := by
  by_cases h : 1 - c ≤ u
  · have hf : ⌊u + c⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [hc.2, hu.2])
    simp [hf, indicator_of_mem (show u ∈ Ico (1-c) 1 from ⟨h, hu.2⟩)]
  · have hf : ⌊u + c⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [hc.1, hu.1])
    simp [hf, indicator_of_notMem (show u ∉ Ico (1-c) 1 from fun hz => h hz.1)]

private theorem floor_phase_mean (x : ℝ) :
    Integrable (fun u : ℝ => (↑⌊u + x⌋ : ℝ)) bernoulliPhase ∧
    (∫ u, (↑⌊u + x⌋ : ℝ) ∂bernoulliPhase) = x := by
  let c := Int.fract x
  have hc : c ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  let ind := (Ico (1-c) 1).indicator (fun _ : ℝ => (1 : ℝ))
  have hi : Integrable ind bernoulliPhase := (integrable_const 1).indicator measurableSet_Ico
  have hm : (∫ u, ind u ∂bernoulliPhase) = c := by
    change (∫ u, (Ico (1-c) 1).indicator (1 : ℝ → ℝ) u ∂bernoulliPhase) = c
    rw [integral_indicator_one measurableSet_Ico, bernoulliPhase,
      measureReal_restrict_apply measurableSet_Ico]
    have hset : Ico (1-c) 1 ∩ Ico (0 : ℝ) 1 = Ico (1-c) 1 :=
      inter_eq_left.mpr (Ico_subset_Ico_left (by linarith [hc.2]))
    rw [hset, Real.volume_real_Ico_of_le (by linarith [hc.1])]
    ring
  have he : (fun u : ℝ => (↑⌊u + x⌋ : ℝ)) =ᵐ[bernoulliPhase]
      (fun u => ind u + (↑⌊x⌋ : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ico 0 1) measurableSet_Ico] with u hu
    have hu' : u + x = u + c + (↑⌊x⌋ : ℝ) := by
      have := Int.fract_add_floor x
      dsimp [c]
      linarith
    rw [hu', Int.floor_add_intCast, Int.cast_add, floor_indicator_on_unit c u hc hu]
  refine ⟨(hi.add (integrable_const _)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hi (integrable_const _), hm, integral_const]
  simpa only [smul_eq_mul, probReal_univ, one_mul, c] using Int.fract_add_floor x

/-- A Bernoulli coupling has an integer-valued sum, so its mean bounds
every almost-sure lower bound by the floor of that mean. -/
theorem dep_bernoulli_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Ω → ℝ} (hS : Integrable S μ) {m t : ℝ}
    (hmean : ∫ ω, S ω ∂μ = m) (hint : ∀ᵐ ω ∂μ, ∃ k : ℤ, S ω = k)
    (ht : ∀ᵐ ω ∂μ, t ≤ S ω) :
    t ≤ (↑⌊m⌋ : ℝ) := by
  by_contra! h
  have hl : ∀ᵐ ω ∂μ, (↑(⌊m⌋ + 1) : ℝ) ≤ S ω := by
    filter_upwards [hint, ht] with ω hω hτω
    obtain ⟨k, hk⟩ := hω
    rw [hk] at hτω ⊢
    exact_mod_cast (show ⌊m⌋ + 1 ≤ k by exact Int.add_one_le_iff.mpr (by exact_mod_cast h.trans_le hτω))
  have hi := integral_mono_ae (integrable_const (↑(⌊m⌋ + 1) : ℝ)) hS hl
  simp [hmean] at hi
  linarith [Int.lt_floor_add_one m]

noncomputable def bernoulliFloor (p : ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  (↑⌊u + (↑(i + 1) : ℝ) * p⌋ : ℝ) - ↑⌊u + (i : ℝ) * p⌋

theorem dep_bernoulli_phase_coupling (n : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∀ i, Measurable (bernoulliFloor p i) ∧
      (∀ᵐ u ∂bernoulliPhase, bernoulliFloor p i u ∈ ({0, 1} : Set ℝ)) ∧
      bernoulliPhase.real {u | bernoulliFloor p i u = 1} = p) ∧
    (∀ᵐ u ∂bernoulliPhase, (↑⌊(n : ℝ) * p⌋ : ℝ) ≤
      ∑ i ∈ Finset.range n, bernoulliFloor p i u) := by
  have ha : ∀ᵐ u ∂bernoulliPhase, u ∈ Ico (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  constructor
  · intro i
    have hm : Measurable (bernoulliFloor p i) := by
      unfold bernoulliFloor
      fun_prop
    have hb : ∀ᵐ u ∂bernoulliPhase, bernoulliFloor p i u ∈ ({0, 1} : Set ℝ) := by
      filter_upwards [ha] with u hu
      have h := (dep_bernoulli_floor_coupling n hp hp' hu.1 hu.2).1 i
      simp only [mem_insert_iff, mem_singleton_iff] at h ⊢
      rw [bernoulliFloor, ← Int.cast_sub]
      rcases h with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    refine ⟨hm, hb, ?_⟩
    let A := {u | bernoulliFloor p i u = 1}
    have hA : MeasurableSet A := measurableSet_eq_fun hm measurable_const
    have he : bernoulliFloor p i =ᵐ[bernoulliPhase] A.indicator (1 : ℝ → ℝ) := by
      filter_upwards [hb] with u hu
      simp only [mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with hu | hu <;> simp [A, hu]
    change bernoulliPhase.real A = p
    rw [← integral_indicator_one (μ := bernoulliPhase) hA, ← integral_congr_ae he]
    obtain ⟨hf, ef⟩ := floor_phase_mean ((↑(i+1) : ℝ) * p)
    obtain ⟨hg, eg⟩ := floor_phase_mean ((i : ℝ) * p)
    change (∫ u, ((↑⌊u + (↑(i+1) : ℝ) * p⌋ : ℝ) - ↑⌊u + (i : ℝ) * p⌋) ∂bernoulliPhase) = p
    rw [integral_sub hf hg, ef, eg]
    push_cast
    ring
  · filter_upwards [ha] with u hu
    have h := (dep_bernoulli_floor_coupling n hp hp' hu.1 hu.2).2.1
    have hc : (↑⌊(n : ℝ) * p⌋ : ℝ) ≤ ↑(∑ i ∈ Finset.range n, (⌊u + (↑(i + 1) : ℝ) * p⌋ - ⌊u + (i : ℝ) * p⌋)) := by exact_mod_cast h
    push_cast at hc
    simpa [bernoulliFloor] using hc

#print axioms dep_bernoulli_upper
#print axioms dep_bernoulli_phase_coupling

/-- The Bernoulli marginal conditions, expressed by its two-point support and
mass at one. -/
def BernoulliMarginal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ (∀ᵐ ω ∂μ, X ω ∈ ({0, 1} : Set ℝ)) ∧ μ.real {ω | X ω = 1} = p

private theorem bernoulli_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {p : ℝ} {X : Ω → ℝ} (h : BernoulliMarginal μ p X) :
    Integrable X μ ∧ ∫ ω, X ω ∂μ = p := by
  let A := {ω | X ω = 1}
  have hA : MeasurableSet A := measurableSet_eq_fun h.1 measurable_const
  have he : X =ᵐ[μ] A.indicator (1 : Ω → ℝ) := by
    filter_upwards [h.2.1] with ω hω
    simp only [mem_insert_iff, mem_singleton_iff] at hω
    rcases hω with hω | hω <;> simp [A, hω]
  refine ⟨((integrable_const (1 : ℝ)).indicator hA).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_indicator_one hA]
  exact h.2.2

theorem dep_bernoulli_coupling_optimal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) {p t : ℝ} (X : ℕ → Ω → ℝ)
    (hX : ∀ i, BernoulliMarginal μ p (X i))
    (ht : ∀ᵐ ω ∂μ, t ≤ ∑ i ∈ Finset.range n, X i ω) :
    t ≤ (↑⌊(n : ℝ)*p⌋ : ℝ) := by
  have hm i := bernoulli_mean μ (hX i)
  apply dep_bernoulli_upper μ
    (integrable_finset_sum _ (fun i _ => (hm i).1)) _ _ ht
  · rw [integral_finset_sum _ (fun i _ => (hm i).1)]
    simp [fun i => (hm i).2]
  · have hInt : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∃ z : ℤ, (∑ i ∈ Finset.range k, X i ω) = z := by
      intro k
      induction k with
      | zero => exact Eventually.of_forall (fun _ => ⟨0, by simp⟩)
      | succ k ih =>
        filter_upwards [ih, (hX k).2.1] with ω hω hk
        obtain ⟨z, hz⟩ := hω
        rw [Finset.sum_range_succ, hz]
        simp only [mem_insert_iff, mem_singleton_iff] at hk
        rcases hk with h | h
        · exact ⟨z, by simp [h]⟩
        · exact ⟨z+1, by simp [h]⟩
    exact hInt n

/-- The uniform phase space realizes the maximal almost-sure lower bound.
The preceding theorem bounds every coupling on any probability space. -/
theorem dep_bernoulli_W (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsGreatest {t : ℝ | ∃ X : ℕ → ℝ → ℝ,
      (∀ i, BernoulliMarginal bernoulliPhase p (X i)) ∧
      ∀ᵐ u ∂bernoulliPhase, t ≤ ∑ i ∈ Finset.range n, X i u}
      (↑⌊(n : ℝ)*p⌋ : ℝ) := by
  obtain ⟨hm, hl⟩ := dep_bernoulli_phase_coupling n hp hp'
  refine ⟨⟨bernoulliFloor p, hm, hl⟩, ?_⟩
  rintro t ⟨X, hX, ht⟩
  exact dep_bernoulli_coupling_optimal bernoulliPhase n X hX ht

#print axioms dep_bernoulli_coupling_optimal
#print axioms dep_bernoulli_W
