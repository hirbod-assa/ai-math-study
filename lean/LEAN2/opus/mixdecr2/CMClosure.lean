/-
CMClosure (opus/mixdecr2, 12 Dec 2026): closure of complete mixability under weak convergence on a
fixed compact set, proved from Mathlib's compactness of the space of finite measures supported in a
compact set (Prokhorov, `isCompact_setOfPred_finiteMeasure_le_of_isCompact`).

`cm_closure`: if joint laws π_k on R^n are supported in C^n (C compact), their i-th marginals
converge weakly to P (bounded continuous test functions), and |Σ z_i - s| <= ε_k π_k-a.s. with
ε_k -> 0, then there is a joint law ρ with all marginals P and Σ z_i = s ρ-a.s.
This is the document's external result (E2) in a form strong enough to also give (E1) from
discrete approximations (CMLattice).
-/
import Mathlib

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace MixDecr2

/-- a cluster point of a sequence along which a continuous real functional converges -/
theorem eq_of_mapClusterPt {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X}
    (hx : MapClusterPt x atTop u) {F : X → ℝ} (hF : Continuous F) {L : ℝ}
    (hL : Tendsto (fun k => F (u k)) atTop (𝓝 L)) : F x = L := by
  have h1 : MapClusterPt (F x) atTop (F ∘ u) := hx.continuousAt_comp hF.continuousAt
  have h2 : ClusterPt (F x) (𝓝 L) := h1.clusterPt.mono hL
  exact eq_of_nhds_neBot h2.neBot

/-- the bounded continuous function `z ↦ g (z i)` -/
noncomputable def evalBCF {n : ℕ} (g : ℝ →ᵇ ℝ) (i : Fin n) : (Fin n → ℝ) →ᵇ ℝ :=
  g.compContinuous ⟨fun z => z i, continuous_apply i⟩

/-- the bounded continuous function `z ↦ min |Σ z_i - s| 1` -/
noncomputable def gapBCF (n : ℕ) (s : ℝ) : (Fin n → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min |∑ i, z i - s| 1, by fun_prop⟩ 1 (fun z w => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := min_le_right |∑ i, z i - s| 1
      have h2 := min_le_right |∑ i, w i - s| 1
      have h3 : 0 ≤ min |∑ i, z i - s| 1 := le_min (abs_nonneg _) zero_le_one
      have h4 : 0 ≤ min |∑ i, w i - s| 1 := le_min (abs_nonneg _) zero_le_one
      rw [abs_le]; constructor <;> linarith)

theorem gapBCF_apply (n : ℕ) (s : ℝ) (z : Fin n → ℝ) : gapBCF n s z = min |∑ i, z i - s| 1 := rfl

/-- **Closure of complete mixability** (compact support). -/
theorem cm_closure {n : ℕ} {C : Set ℝ} (hC : IsCompact C) {P : Measure ℝ} [IsProbabilityMeasure P]
    (π : ℕ → Measure (Fin n → ℝ)) (hπp : ∀ k, IsProbabilityMeasure (π k))
    (hπC : ∀ k, π k (Set.pi univ (fun _ => C))ᶜ = 0)
    (hmarg : ∀ (i : Fin n) (g : ℝ →ᵇ ℝ),
      Tendsto (fun k => ∫ z, g (z i) ∂(π k)) atTop (𝓝 (∫ x, g x ∂P)))
    (s : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hsum : ∀ k, ∀ᵐ z ∂(π k), |∑ i, z i - s| ≤ ε k) :
    ∃ ρ : Measure (Fin n → ℝ), IsProbabilityMeasure ρ ∧ (∀ i, ρ.map (fun z => z i) = P) ∧
      ∀ᵐ z ∂ρ, ∑ i, z i = s := by
  set K : Set (Fin n → ℝ) := Set.pi univ (fun _ => C)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => hC)
  have hS := isCompact_setOfPred_finiteMeasure_le_of_isCompact (E := Fin n → ℝ) 1 hK
  set μk : ℕ → FiniteMeasure (Fin n → ℝ) := fun k => ⟨π k, by have := hπp k; infer_instance⟩
  have hmass : ∀ k, (μk k).mass = 1 := fun k => by
    have := hπp k
    rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass]
    simp [μk]
  have hmem : ∀ k, μk k ∈ {μ : FiniteMeasure (Fin n → ℝ) | μ.mass ≤ 1 ∧ μ Kᶜ = 0} := fun k => by
    refine ⟨(hmass k).le, ?_⟩
    rw [FiniteMeasure.coeFn_def]
    simp [μk, hπC k]
  obtain ⟨ν, _, hν⟩ := hS.exists_mapClusterPt (f := atTop) (u := μk)
    (tendsto_principal.2 (Eventually.of_forall hmem))
  -- integrals against bounded continuous functions pass to the cluster point
  have hlim : ∀ (G : (Fin n → ℝ) →ᵇ ℝ) (L : ℝ),
      Tendsto (fun k => ∫ z, G z ∂(π k)) atTop (𝓝 L) → ∫ z, G z ∂(ν : Measure (Fin n → ℝ)) = L :=
    fun G L hL => eq_of_mapClusterPt hν
      (FiniteMeasure.continuous_integral_boundedContinuousFunction G) hL
  set ρ : Measure (Fin n → ℝ) := (ν : Measure (Fin n → ℝ))
  have hνm : ν.mass = 1 := by
    have := eq_of_mapClusterPt hν (F := fun μ : FiniteMeasure (Fin n → ℝ) => (μ.mass : ℝ))
      (by fun_prop) (L := 1) (by simp only [hmass]; exact tendsto_const_nhds)
    exact_mod_cast this
  have hρp : IsProbabilityMeasure ρ := ⟨by
    rw [← FiniteMeasure.ennreal_mass, hνm]; rfl⟩
  refine ⟨ρ, hρp, fun i => ?_, ?_⟩
  · -- marginals
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (measurable_pi_apply i).aemeasurable g.continuous.aestronglyMeasurable]
    exact hlim (evalBCF g i) _ (hmarg i g)
  · -- the sum
    have h0 : ∫ z, gapBCF n s z ∂ρ = 0 := by
      refine hlim (gapBCF n s) 0 ?_
      have hε' : Tendsto (fun k => |ε k|) atTop (𝓝 0) := by
        simpa using hε.abs
      refine squeeze_zero (fun k => ?_) (fun k => ?_) hε'
      · exact integral_nonneg fun z => by rw [gapBCF_apply]; exact le_min (abs_nonneg _) zero_le_one
      · have := hπp k
        calc ∫ z, gapBCF n s z ∂(π k) ≤ ∫ _z, |ε k| ∂(π k) := by
              refine integral_mono_ae ((gapBCF n s).integrable (μ := π k)) (integrable_const _) ?_
              filter_upwards [hsum k] with z hz
              rw [gapBCF_apply]
              exact (min_le_left _ _).trans (hz.trans (le_abs_self _))
          _ = |ε k| := by simp
    have hae := (integral_eq_zero_iff_of_nonneg (fun z => by
      rw [gapBCF_apply]; exact le_min (abs_nonneg _) zero_le_one) ((gapBCF n s).integrable (μ := ρ))).1 h0
    filter_upwards [hae] with z hz
    simp only [Pi.zero_apply, gapBCF_apply] at hz
    rcases min_eq_iff.1 hz with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact sub_eq_zero.1 (abs_eq_zero.1 h1)
    · exact absurd h1 one_ne_zero

end MixDecr2

#print axioms MixDecr2.cm_closure
