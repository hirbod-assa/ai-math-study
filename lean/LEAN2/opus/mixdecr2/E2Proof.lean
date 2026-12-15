/-
E2Proof (opus/mixdecr2, 12 Dec 2026): the document's external result (E2) (closure of complete
mixability under weak convergence on a fixed compact set), exactly as stated in
mixdecr/DecrAtom.lean (`MixDecr.HypE2`), is proved (`hypE2_proof`) from `cm_closure` (CMClosure),
i.e. from Mathlib's compactness of finite measures supported in a compact set.
-/
import DecrAtom
import CMClosure

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace MixDecr2
open MixDecr

/-- on a law supported in a compact `C`, the mean is the integral of a bounded continuous clamp -/
theorem mean_eq_clamp {C : Set ℝ} (hC : IsCompact C) {μ : Measure ℝ} (hμ : μ Cᶜ = 0) :
    ∫ x, x ∂μ = ∫ x, max (sInf C) (min x (sSup C)) ∂μ := by
  refine integral_congr_ae ?_
  have : ∀ᵐ x ∂μ, x ∈ C := ae_iff.2 (by exact hμ)
  filter_upwards [this] with x hx
  have h1 : sInf C ≤ x := csInf_le hC.bddBelow hx
  have h2 : x ≤ sSup C := le_csSup hC.bddAbove hx
  rw [min_eq_left h2, max_eq_right h1]

/-- **(E2) is true** (the document's `HypE2`, as stated). -/
theorem hypE2_proof : HypE2 := by
  intro n hn C hC P Pk hP hPk hPC hPkC hCM hw
  choose π hπp hπm hπs using hCM
  set lo := sInf C
  set hi := sSup C
  set clamp : ℝ → ℝ := fun x => max lo (min x hi)
  have hcl : Continuous clamp := by fun_prop
  have hclb : ∃ M, ∀ x, |clamp x| ≤ M := ⟨|lo| + |hi|, fun x => by
    simp only [clamp]
    rw [abs_le]; constructor
    · have := neg_abs_le lo; have := abs_nonneg hi
      have := le_max_left lo (min x hi); linarith
    · have := le_abs_self hi; have := abs_nonneg lo
      rcases le_total lo (min x hi) with h | h
      · rw [max_eq_right h]; have := min_le_right x hi; linarith
      · rw [max_eq_left h]; have := le_abs_self lo; have := abs_nonneg hi; linarith⟩
  have hmean : Tendsto (fun k => ∫ x, x ∂(Pk k)) atTop (𝓝 (∫ x, x ∂P)) := by
    have := hw clamp hcl hclb
    rw [mean_eq_clamp hC hPC]
    exact this.congr fun k => (mean_eq_clamp hC (hPkC k)).symm
  set m := ∫ x, x ∂P
  have hε : Tendsto (fun k => (n : ℝ) * |∫ x, x ∂(Pk k) - m|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => |∫ x, x ∂(Pk k) - m|) atTop (𝓝 0) := by
      have := (hmean.sub_const m).abs
      simpa using this
    simpa using h1.const_mul (n : ℝ)
  have hπC : ∀ k, π k (Set.pi univ (fun _ => C))ᶜ = 0 := by
    intro k
    have hsub : (Set.pi univ (fun _ : Fin n => C))ᶜ ⊆ ⋃ i, (fun z : Fin n → ℝ => z i) ⁻¹' Cᶜ := by
      intro z hz
      rw [mem_compl_iff, Set.mem_univ_pi, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      exact mem_iUnion.2 ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    rw [← Measure.map_apply (measurable_pi_apply i) hC.isClosed.measurableSet.compl, hπm k i]
    exact hPkC k
  obtain ⟨ρ, hρp, hρm, hρs⟩ := cm_closure hC π hπp hπC
    (fun i g => by
      have h := hw g g.continuous ⟨‖g‖, fun x => by
        rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm x⟩
      refine h.congr fun k => ?_
      rw [← hπm k i, integral_map (measurable_pi_apply i).aemeasurable
        g.continuous.aestronglyMeasurable])
    ((n : ℝ) * m) _ hε
    (fun k => by
      filter_upwards [hπs k] with z hz
      rw [hz, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)])
  exact ⟨ρ, hρp, hρm, hρs⟩

end MixDecr2

#print axioms MixDecr2.hypE2_proof
