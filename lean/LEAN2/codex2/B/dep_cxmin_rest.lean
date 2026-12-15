/-
dep:cxmin:rest. Stop-loss minima and the minimum gap are attained, and
the gap is Lipschitz under changes of margins. The document also gives
a finite enumeration of counterexamples.

marginalGap is the document's supremum regret for a single coupling.
We take minimum attainment for each level as a hypothesis and prove
that a zero supremum regret is exactly simultaneous optimality. Given
the two directional cost transfers and both levels of attainment,
we prove the document's gap Lipschitz estimate with δ representing
the sum of the Wasserstein distances.
The theorem uses real suprema with an explicit boundedness hypothesis.
The added compact-space theorem proves both attainments from compactness
and continuity of the costs. The closedness corollary assumes a continuous
optimal gap. Compactness of the concrete coupling space, Wasserstein
transport, equivalence with convex order and the search remain outside
this check.
-/
import Mathlib

noncomputable def marginalGap {C : Type*} (cost : C → ℝ → ℝ)
    (m : ℝ → ℝ) (c : C) : ℝ :=
  ⨆ t : ℝ, cost c t - m t

theorem dep_cxmin_gap_zero {C : Type*} (cost : C → ℝ → ℝ)
    (m : ℝ → ℝ) (c : C)
    (hmin : ∀ t, IsLeast (Set.range (fun j => cost j t)) (m t))
    (hb : BddAbove (Set.range (fun t => cost c t - m t))) :
    marginalGap cost m c = 0 ↔ ∀ j t, cost c t ≤ cost j t := by
  constructor
  · intro hz j t
    have h := le_ciSup hb t
    change cost c t - m t ≤ marginalGap cost m c at h
    rw [hz] at h
    linarith [(hmin t).2 (Set.mem_range_self j)]
  · intro h
    have hc (t : ℝ) : cost c t = m t := by
      obtain ⟨j, hj⟩ := (hmin t).1
      exact le_antisymm (hj ▸ h j t) ((hmin t).2 (Set.mem_range_self c))
    simp [marginalGap, hc]

#print axioms dep_cxmin_gap_zero

private theorem transfer_gap {A B : Type*} (F : A → ℝ → ℝ) (F' : B → ℝ → ℝ)
    (u u' : ℝ → ℝ) (K K' δ : ℝ)
    (fw : ∀ a, ∃ b, ∀ t, |F a t - F' b t| ≤ δ)
    (bw : ∀ b, ∃ a, ∀ t, |F' b t - F a t| ≤ δ)
    (mn : ∀ t, IsLeast (Set.range (fun a => F a t)) (u t))
    (mn' : ∀ t, IsLeast (Set.range (fun b => F' b t)) (u' t))
    (bd : ∀ a, BddAbove (Set.range (fun t => F a t - u t)))
    (gp : IsLeast (Set.range (marginalGap F u)) K)
    (gp' : IsLeast (Set.range (marginalGap F' u')) K') :
    K' ≤ K + 2 * δ := by
  obtain ⟨a, ha⟩ := gp.1
  obtain ⟨b, hb⟩ := fw a
  apply (gp'.2 (Set.mem_range_self b)).trans
  apply ciSup_le
  intro t
  obtain ⟨b₀, hb₀⟩ := (mn' t).1
  obtain ⟨a₀, ha₀⟩ := bw b₀
  have hu := (mn t).2 (Set.mem_range_self a₀)
  have hbd := le_ciSup (bd a) t
  change F a t - u t ≤ marginalGap F u a at hbd
  have hf := (abs_le.mp (hb t)).1
  have hf' := (abs_le.mp (ha₀ t)).1
  change F' b t - u' t ≤ K + 2 * δ
  linarith

theorem dep_cxmin_gap_lipschitz {C D : Type*} (cost : C → ℝ → ℝ)
    (cost' : D → ℝ → ℝ) (m m' : ℝ → ℝ) (G G' δ : ℝ)
    (forward : ∀ c, ∃ d, ∀ t, |cost c t - cost' d t| ≤ δ)
    (backward : ∀ d, ∃ c, ∀ t, |cost' d t - cost c t| ≤ δ)
    (min₁ : ∀ t, IsLeast (Set.range (fun c => cost c t)) (m t))
    (min₂ : ∀ t, IsLeast (Set.range (fun d => cost' d t)) (m' t))
    (bound₁ : ∀ c, BddAbove (Set.range (fun t => cost c t - m t)))
    (bound₂ : ∀ d, BddAbove (Set.range (fun t => cost' d t - m' t)))
    (gap₁ : IsLeast (Set.range (marginalGap cost m)) G)
    (gap₂ : IsLeast (Set.range (marginalGap cost' m')) G') :
    |G - G'| ≤ 2 * δ := by
  have h₁ := transfer_gap cost cost' m m' G G' δ forward backward min₁ min₂ bound₁ gap₁ gap₂
  have h₂ := transfer_gap cost' cost m' m G' G δ backward forward min₂ min₁ bound₂ gap₂ gap₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms dep_cxmin_gap_lipschitz

/-- On a compact coupling set with continuous stop-loss costs and bounded
regret per coupling, both minimizations attain their optima. -/
theorem dep_cxmin_gap_attains_on_compact {C : Type*} [TopologicalSpace C]
    {s : Set C} (hs : IsCompact s) (hne : s.Nonempty)
    (cost : C → ℝ → ℝ) (hc : ∀ t, ContinuousOn (fun c => cost c t) s)
    (m : ℝ → ℝ) (hm : ∀ t, m t = sInf ((fun c => cost c t) '' s))
    (hb : ∀ c ∈ s, BddAbove (Set.range (fun t => cost c t - m t))) :
    (∀ t, IsLeast ((fun c => cost c t) '' s) (m t)) ∧
    ∃ c ∈ s, IsMinOn (marginalGap cost m) s c := by
  constructor
  · intro t
    obtain ⟨a, ha⟩ := (hs.image_of_continuousOn (hc t)).exists_isLeast (hne.image _)
    rwa [hm, ha.csInf_eq]
  · have hl : LowerSemicontinuousOn (marginalGap cost m) s := by
      exact lowerSemicontinuousOn_ciSup hb
        (fun t => ((hc t).sub continuousOn_const).lowerSemicontinuousOn)
    exact hl.exists_isMinOn hne hs

/-- Under a continuous optimal gap and attainment, the zero-gap set is
closed, so its complement is open. -/
theorem dep_cxmin_zero_gap_closed {M : Type*} [TopologicalSpace M]
    (G : M → ℝ) (hG : Continuous G) (HasMinimum : M → Prop)
    (h : ∀ x, HasMinimum x ↔ G x = 0) :
    IsClosed {x | HasMinimum x} ∧ IsOpen {x | ¬ HasMinimum x} := by
  have he : {x | HasMinimum x} = G ⁻¹' {0} := by ext x; exact h x
  have hc : IsClosed {x | HasMinimum x} := he ▸ isClosed_singleton.preimage hG
  exact ⟨hc, hc.isOpen_compl⟩

#print axioms dep_cxmin_gap_attains_on_compact
#print axioms dep_cxmin_zero_gap_closed
