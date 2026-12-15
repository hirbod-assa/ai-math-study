/-
# rm:spec:thm -- the spectral risk measure rho_mu and its analytic properties.

`rho μ F = ∫ ES_α(F) μ(dα)` for a probability measure `μ` on `[0,1)` (hypothesis
`μ (Ico 0 1)ᶜ = 0`).  `κ(μ)` is the number of points of the support of `μ` in `(0,1)`.

Lower-bound ingredients (Lemma rmP:spec:conc and the family facts (c), (d)):
* `rho_mix_ge`, `rho_mix_gt`: `ρ` of a mixture is `≥` the mixture of the `ρ`'s, and
  `>` when the VaRs differ at a support point of `μ` in `(0,1)`.
* `rho_contOn`: `ρ(F_{θ,t})` is continuous on `V` (dominated convergence).
* `rho_fam_lt`: `t ↦ ρ(F_{θ,t})` is strictly increasing.
-/

import Mathlib
import Core
import Plq
import Family
import Mix

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace RMC

/-- The spectral risk measure. -/
noncomputable def rho (μ : Measure ℝ) (F : Ms) : ℝ := ∫ α, ES α F ∂μ

/-- Support points of `μ` in `(0,1)`. -/
noncomputable def suppIn (μ : Measure ℝ) : Set ℝ := μ.support ∩ Ioo (0:ℝ) 1

/-- `κ(μ) ∈ {0,1,…,∞}`: the number of points of the support of `μ` in `(0,1)`. -/
noncomputable def kappa (μ : Measure ℝ) : ℕ∞ := (suppIn μ).encard

/-! ### ES: basic regularity -/

lemma Ms.nonneg_of_mem (F : Ms) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ F.Q u :=
  le_trans F.nonneg0 (F.strictMonoOn.monotoneOn ⟨le_refl 0, zero_le_one⟩ hu hu.1)

lemma Ms.le_one (F : Ms) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : F.Q u ≤ F.Q 1 :=
  F.strictMonoOn.monotoneOn hu ⟨zero_le_one, le_refl 1⟩ hu.2

lemma ES_nonneg (F : Ms) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : 0 ≤ ES α F := by
  unfold ES
  apply mul_nonneg (inv_nonneg.2 (by linarith))
  exact intervalIntegral.integral_nonneg hα1.le
    (fun u hu => F.nonneg_of_mem ⟨hα0.trans hu.1, hu.2⟩)

lemma ES_le (F : Ms) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : ES α F ≤ F.Q 1 := by
  unfold ES
  have hα : α ∈ Icc (0:ℝ) 1 := ⟨hα0, hα1.le⟩
  have h1 : ∫ u in α..1, F.Q u ≤ ∫ u in α..1, F.Q 1 :=
    intervalIntegral.integral_mono_on hα1.le (F.integrableOn_self' α 1 hα mem_Icc01_one)
      intervalIntegrable_const (fun u hu => F.le_one ⟨hα0.trans hu.1, hu.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hpos : 0 < 1 - α := by linarith
  have hne : 1 - α ≠ 0 := hpos.ne'
  calc (1 - α)⁻¹ * ∫ u in α..1, F.Q u ≤ (1 - α)⁻¹ * ((1 - α) * F.Q 1) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpos.le)
    _ = F.Q 1 := by field_simp

lemma ES_contOn (F : Ms) : ContinuousOn (fun α => ES α F) (Ico 0 1) := by
  have h1 : ContinuousOn (fun α => ∫ u in α..1, F.Q u) (uIcc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (a := 1)
      (F.integrableOn_self' 0 1 mem_Icc01_zero mem_Icc01_one)
      (by rw [uIcc_of_le zero_le_one]; exact mem_Icc01_one)
    have : (fun α => ∫ u in α..1, F.Q u) = fun α => -∫ u in (1:ℝ)..α, F.Q u := by
      funext α; exact intervalIntegral.integral_symm 1 α
    rw [this]; exact h.neg
  have h2 : ContinuousOn (fun α : ℝ => (1 - α)⁻¹) (Ico 0 1) :=
    (continuousOn_const.sub continuousOn_id).inv₀ (fun α hα => by
      have := hα.2; exact (sub_pos.2 this).ne')
  exact h2.mul (h1.mono (by rw [uIcc_of_le zero_le_one]; exact Ico_subset_Icc_self))

lemma ae_mem_Ico {μ : Measure ℝ} (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) : ∀ᵐ α ∂μ, α ∈ Ico (0:ℝ) 1 := by
  rw [ae_iff]; exact hs

lemma ES_aesm (μ : Measure ℝ) (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) (F : Ms) :
    AEStronglyMeasurable (fun α => ES α F) μ := by
  have := (ES_contOn F).aestronglyMeasurable (μ := μ) measurableSet_Ico
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_Ico hs)] at this

lemma ES_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) (F : Ms) :
    Integrable (fun α => ES α F) μ := by
  refine Integrable.of_bound (ES_aesm μ hs F) (F.Q 1) ?_
  filter_upwards [ae_mem_Ico hs] with α hα
  rw [Real.norm_eq_abs, abs_of_nonneg (ES_nonneg F hα.1 hα.2)]
  exact ES_le F hα.1 hα.2

lemma measure_Ico_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) :
    0 < μ (Ico (0:ℝ) 1) := by
  have := measure_univ_le_add_compl (μ := μ) (Ico (0:ℝ) 1)
  rw [hs, add_zero, measure_univ] at this
  exact lt_of_lt_of_le one_pos this

lemma integral_lt_of_lt_Ico (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hlt : ∀ α ∈ Ico (0:ℝ) 1, f α < g α) : ∫ α, f α ∂μ < ∫ α, g α ∂μ := by
  have hd : Integrable (fun α => g α - f α) μ := hg.sub hf
  have hnn : 0 ≤ᵐ[μ] (fun α => g α - f α) := by
    filter_upwards [ae_mem_Ico hs] with α hα
    exact sub_nonneg.2 (hlt α hα).le
  have hsupp : Ico (0:ℝ) 1 ⊆ Function.support (fun α => g α - f α) :=
    fun α hα => ne_of_gt (sub_pos.2 (hlt α hα))
  have := (integral_pos_iff_support_of_nonneg_ae hnn hd).2
    (lt_of_lt_of_le (measure_Ico_pos μ hs) (measure_mono hsupp))
  rw [integral_sub hg hf] at this
  linarith

lemma integral_le_of_le_Ico (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ α ∈ Ico (0:ℝ) 1, f α ≤ g α) : ∫ α, f α ∂μ ≤ ∫ α, g α ∂μ := by
  apply integral_mono_ae hf hg
  filter_upwards [ae_mem_Ico hs] with α hα
  exact hle α hα

/-! ### ρ under mixing (Lemma rmP:spec:conc) -/

lemma rho_mix_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Ico (0:ℝ) 1)ᶜ = 0)
    {H F G : Ms} {a : ℝ} (hmix : IsMix H F G a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a * rho μ F + (1 - a) * rho μ G ≤ rho μ H := by
  have hF := ES_integrable μ hs F
  have hG := ES_integrable μ hs G
  have hH := ES_integrable μ hs H
  have e : a * rho μ F + (1 - a) * rho μ G = ∫ α, (a * ES α F + (1 - a) * ES α G) ∂μ := by
    unfold rho
    rw [integral_add (hF.const_mul a) (hG.const_mul (1 - a)), integral_const_mul,
      integral_const_mul]
  rw [e]
  exact integral_le_of_le_Ico μ hs ((hF.const_mul a).add (hG.const_mul (1 - a))) hH
    (fun α hα => ES_mix_ge hmix ha0 ha1 hα.1 hα.2)

lemma rho_mix_gt (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Ico (0:ℝ) 1)ᶜ = 0)
    {H F G : Ms} {a : ℝ} (hmix : IsMix H F G a) (ha0 : 0 < a) (ha1 : a < 1)
    {α0 : ℝ} (hα0 : α0 ∈ μ.support) (hα0I : α0 ∈ Ioo (0:ℝ) 1) (hne : F.Q α0 ≠ G.Q α0) :
    a * rho μ F + (1 - a) * rho μ G < rho μ H := by
  have hF := ES_integrable μ hs F
  have hG := ES_integrable μ hs G
  have hH := ES_integrable μ hs H
  have hmixi : Integrable (fun α => a * ES α F + (1 - a) * ES α G) μ :=
    (hF.const_mul a).add (hG.const_mul (1 - a))
  have hdi : Integrable (fun α => ES α H - (a * ES α F + (1 - a) * ES α G)) μ := hH.sub hmixi
  have hdnn : 0 ≤ᵐ[μ] (fun α => ES α H - (a * ES α F + (1 - a) * ES α G)) := by
    filter_upwards [ae_mem_Ico hs] with α hα
    have := ES_mix_ge hmix ha0.le ha1.le hα.1 hα.2
    exact sub_nonneg.2 this
  have hU : IsOpen (Ioo (0:ℝ) 1 ∩ (fun β => F.Q β - G.Q β) ⁻¹' {0}ᶜ) := by
    apply ContinuousOn.isOpen_inter_preimage
    · exact (F.contOn.sub G.contOn).mono Ioo_subset_Icc_self
    · exact isOpen_Ioo
    · exact isOpen_compl_singleton
  have hα0U : α0 ∈ Ioo (0:ℝ) 1 ∩ (fun β => F.Q β - G.Q β) ⁻¹' {0}ᶜ :=
    ⟨hα0I, by simpa [sub_eq_zero] using hne⟩
  have hμU : 0 < μ (Ioo (0:ℝ) 1 ∩ (fun β => F.Q β - G.Q β) ⁻¹' {0}ᶜ) :=
    ((Measure.mem_support_iff_forall α0).1 hα0) _ (hU.mem_nhds hα0U)
  have hsupp : Ioo (0:ℝ) 1 ∩ (fun β => F.Q β - G.Q β) ⁻¹' {0}ᶜ ⊆
      Function.support (fun α => ES α H - (a * ES α F + (1 - a) * ES α G)) := by
    intro β hβ
    have hβne : F.Q β ≠ G.Q β := by
      have := hβ.2
      simpa [sub_eq_zero] using this
    have := ES_mix_gt hmix ha0 ha1 hβ.1.1 hβ.1.2 hβne
    exact ne_of_gt (sub_pos.2 this)
  have hpos := (integral_pos_iff_support_of_nonneg_ae hdnn hdi).2
    (lt_of_lt_of_le hμU (measure_mono hsupp))
  rw [integral_sub hH hmixi, integral_add (hF.const_mul a) (hG.const_mul (1 - a)),
    integral_const_mul, integral_const_mul] at hpos
  unfold rho
  linarith

/-! ### The family: continuity and strict monotonicity in `t` -/

section Family

variable {k : ℕ} (D : FamData k)

lemma rho_contOn (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) :
    ContinuousOn (fun p => rho μ (D.fam p)) D.V := by
  unfold rho
  refine continuousOn_of_dominated (bound := fun _ => D.B) ?_ ?_ ?_ ?_
  · intro p _; exact ES_aesm μ hs (D.fam p)
  · intro p hp
    filter_upwards [ae_mem_Ico hs] with α hα
    rw [Real.norm_eq_abs, abs_of_nonneg (ES_nonneg _ hα.1 hα.2)]
    have := ES_le (D.fam p) hα.1 hα.2
    have h1 : (D.fam p).Q 1 = D.B := by rw [D.fam_Q hp]; exact D.famQ_one p
    rwa [h1] at this
  · exact integrable_const _
  · refine Filter.Eventually.of_forall (fun α => ?_)
    have hc : Continuous (fun p : (Fin (k+1) → ℝ) × ℝ => ∫ u in α..1, D.famQ p u) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun p u => D.famQ p u) D.famQ_cont α 1
    have hc2 : ContinuousOn (fun p : (Fin (k+1) → ℝ) × ℝ => (1 - α)⁻¹ * ∫ u in α..1, D.famQ p u)
        D.V := (continuous_const.mul hc).continuousOn
    refine hc2.congr (fun p hp => ?_)
    simp only [ES, D.fam_Q hp]

lemma famQ_cont_u (p : (Fin (k+1) → ℝ) × ℝ) : Continuous (D.famQ p) := by
  have h1 : Continuous (fun u : ℝ => (p, u)) := continuous_const.prodMk continuous_id
  have h2 := Continuous.comp (g := fun q : ((Fin (k+1) → ℝ) × ℝ) × ℝ => D.famQ q.1 q.2)
    (f := fun u : ℝ => (p, u)) D.famQ_cont h1
  exact h2

lemma ES_fam_lt {θ : Fin (k+1) → ℝ} {t t' : ℝ} (hp : (θ, t) ∈ D.V) (hp' : (θ, t') ∈ D.V)
    (htt : t < t') {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ES α (D.fam (θ, t)) < ES α (D.fam (θ, t')) := by
  unfold ES
  simp only [D.fam_Q hp, D.fam_Q hp']
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 (by linarith))
  have hcont : ∀ p, Continuous (D.famQ p) := fun p => famQ_cont_u D p
  have hint : ∀ p a b, IntervalIntegrable (D.famQ p) volume a b :=
    fun p a b => (hcont p).intervalIntegrable a b
  set c := max α (D.α (Fin.last k)) with hc
  have hc1 : c < 1 := max_lt hα1 D.hα1
  have hαc : α ≤ c := le_max_left _ _
  have hak : D.α (Fin.last k) ≤ c := le_max_right _ _
  have hg : Continuous (fun u => D.famQ (θ, t') u - D.famQ (θ, t) u) :=
    (hcont _).sub (hcont _)
  have hsub : (∫ u in α..1, D.famQ (θ, t') u) - (∫ u in α..1, D.famQ (θ, t) u) =
      ∫ u in α..1, (D.famQ (θ, t') u - D.famQ (θ, t) u) :=
    (intervalIntegral.integral_sub (hint _ _ _) (hint _ _ _)).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := α) (b := c) (c := (1:ℝ)) (hg.intervalIntegrable (μ := volume) α c)
    (hg.intervalIntegrable (μ := volume) c 1)
  have h1 : 0 ≤ ∫ u in α..c, (D.famQ (θ, t') u - D.famQ (θ, t) u) := by
    apply intervalIntegral.integral_nonneg hαc
    intro u hu
    have hu1 : u ≤ 1 := le_trans hu.2 hc1.le
    exact sub_nonneg.2 (D.famQ_t_nonneg θ htt.le hu1)
  have h2 : 0 < ∫ u in c..1, (D.famQ (θ, t') u - D.famQ (θ, t) u) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable (μ := volume) c 1) _ hc1
    intro u hu
    exact sub_pos.2 (D.famQ_t_pos θ htt (lt_of_le_of_lt hak hu.1) hu.2)
  linarith

lemma rho_fam_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Ico (0:ℝ) 1)ᶜ = 0)
    {θ : Fin (k+1) → ℝ} {t t' : ℝ} (hp : (θ, t) ∈ D.V) (hp' : (θ, t') ∈ D.V) (htt : t < t') :
    rho μ (D.fam (θ, t)) < rho μ (D.fam (θ, t')) :=
  integral_lt_of_lt_Ico μ hs (ES_integrable μ hs _) (ES_integrable μ hs _)
    (fun α hα => ES_fam_lt D hp hp' htt hα.1 hα.2)

end Family

end RMC

#print axioms RMC.rho_mix_gt
#print axioms RMC.rho_contOn
#print axioms RMC.rho_fam_lt
