/-
# rm:spec:thm -- assembly.

For a probability measure `μ` on `[0,1)` (`μ (Ico 0 1)ᶜ = 0`):

* `rm_spec_count_backtest`: `ρ_μ` is `k`-e-backtestable iff `κ(μ) ≤ k`
  (so `min {k : k-e-backtestable} = κ(μ)`, with `min ∅ = ∞`).
* `rm_spec_count_convex`: the same with "`(ρ_μ,φ)` has convex level sets for some
  weakly continuous `φ : M_s → ℝ^k`".
* `rm_spec_one`: `ρ_μ` is 1-e-backtestable iff `ρ_μ = l • ES_α + (1-l) • E`.
* `rm_spec_infinite`: infinitely many support points in `(0,1)` ⟹ never backtestable.

No hypothesis beyond the definitions (opus/spec3): the former hypothesis
`InvarianceOfDomain` is replaced by `noInjLowerDim` (no continuous injection from a
nonempty open subset of `ℝ^{m+1}` into `ℝ^m`), proved from Brouwer's fixed-point
theorem (ext/fpt-src) in `NoInj.lean`.
-/

import Mathlib
import Core
import Plq
import Family
import Mix
import MixVar
import Rho
import NoInj
import Skeleton
import Upper
import LowerBound

open Set MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace RMC

/-! ### Finite spectra: `ρ_μ` is a finite combination of ES's -/

lemma integral_eq_finsum (μ : Measure ℝ) (N : Finset ℝ) (hN : μ (↑N : Set ℝ)ᶜ = 0)
    {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∑ x ∈ N, μ.real {x} * f x := by
  have h1 : μ.restrict (↑N : Set ℝ) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hN)
  have h2 : (⋃ i ∈ N, ({i} : Set ℝ)) = ↑N := by ext x; simp
  have h3 : ∫ x in (↑N : Set ℝ), f x ∂μ = ∫ x, f x ∂μ := by rw [h1]
  rw [← h3, ← h2, integral_biUnion_finset N (fun i _ => measurableSet_singleton i)
    (fun i _ j _ hij => Set.disjoint_singleton.2 hij) (fun i _ => hf.integrableOn)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_singleton, smul_eq_mul]

theorem finSpec_of_finite (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) (hfin : (suppIn μ).Finite) :
    ∃ (m : ℕ) (S : FinSpec m), (m : ℕ∞) = kappa μ ∧ ∀ F : Ms, rho μ F = S.rho F := by
  classical
  let T : Finset ℝ := hfin.toFinset
  have hT : ∀ x, x ∈ T ↔ x ∈ suppIn μ := fun x => hfin.mem_toFinset
  have hcard : T.card = T.card := rfl
  let e : Fin T.card ↪o ℝ := T.orderEmbOfFin hcard
  have hmemT : ∀ i, e i ∈ T := fun i => Finset.orderEmbOfFin_mem T hcard i
  have hIoo : ∀ i, e i ∈ Ioo (0:ℝ) 1 := fun i => ((hT _).1 (hmemT i)).2
  have h0T : (0:ℝ) ∉ T := fun h => by have := ((hT _).1 h).2; exact lt_irrefl _ this.1
  have himg : Finset.univ.image e = T := Finset.image_orderEmbOfFin_univ T hcard
  have hsumT : ∀ g : ℝ → ℝ, ∑ x ∈ T, g x = ∑ i : Fin T.card, g (e i) := by
    intro g
    have h := Finset.sum_image (f := g) (s := (Finset.univ : Finset (Fin T.card))) (g := e)
      (fun x _ y _ hxy => e.injective hxy)
    calc ∑ x ∈ T, g x = ∑ x ∈ Finset.univ.image e, g x := by rw [himg]
      _ = ∑ i : Fin T.card, g (e i) := h
  let N : Finset ℝ := insert 0 T
  have hN : μ (↑N : Set ℝ)ᶜ = 0 := by
    have hsub : (↑N : Set ℝ)ᶜ ⊆ (Ico (0:ℝ) 1)ᶜ ∪ μ.supportᶜ := by
      intro x hx
      by_contra hx2
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx2
      apply hx
      by_cases hx0 : x = 0
      · simp [N, hx0]
      · have hxI : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx2.1.1 (Ne.symm hx0), hx2.1.2⟩
        have : x ∈ T := (hT x).2 ⟨hx2.2, hxI⟩
        simp [N, this]
    exact measure_mono_null hsub (measure_union_null hs Measure.measure_compl_support)
  have hsumw : μ.real {0} + ∑ i : Fin T.card, μ.real {e i} = 1 := by
    have := integral_eq_finsum μ N hN (f := fun _ => (1:ℝ)) (integrable_const 1)
    simp only [integral_const, smul_eq_mul, mul_one, probReal_univ,
      one_mul] at this
    rw [this, Finset.sum_insert h0T, hsumT (fun x => μ.real {x})]
  let S : FinSpec T.card :=
    { w0 := μ.real {0}
      α := fun i => e i
      w := fun i => μ.real {e i}
      hα := hIoo
      hw0 := measureReal_nonneg
      hw := fun i => measureReal_nonneg
      hsum := hsumw }
  refine ⟨T.card, S, ?_, ?_⟩
  · have := hfin.encard_eq_coe_toFinset_card
    unfold kappa
    exact this.symm
  · intro F
    have hint := ES_integrable μ hs F
    unfold rho
    rw [integral_eq_finsum μ N hN hint, Finset.sum_insert h0T,
      hsumT (fun x => μ.real {x} * ES x F), ES_zero]
    rfl

/-! ### Upper bound -/

theorem backtestable_of_kappa_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) {k : ℕ} (hk : kappa μ ≤ k) :
    Backtestable (rho μ) k ∧ ConvexCount (rho μ) k := by
  have hfin : (suppIn μ).Finite := Set.finite_of_encard_le_coe hk
  obtain ⟨m, S, hm, hρ⟩ := finSpec_of_finite μ hs hfin
  have hmk : m ≤ k := by rw [← hm] at hk; exact_mod_cast hk
  have hρ' : rho μ = S.rho := funext hρ
  rw [hρ']
  exact ⟨Backtestable.mono hmk (show Backtestable S.rho m from
      ⟨S.phi, S.phi_weaklyContinuous, S.stat, S.isBacktest⟩),
    ConvexCount.mono hmk (show ConvexCount S.rho m from
      ⟨S.phi, S.phi_weaklyContinuous, S.convex⟩)⟩

/-! ### The count -/

theorem rm_spec_count (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Ico (0:ℝ) 1)ᶜ = 0)
    (k : ℕ) :
    (Backtestable (rho μ) k ↔ kappa μ ≤ k) ∧ (ConvexCount (rho μ) k ↔ kappa μ ≤ k) := by
  refine ⟨⟨fun hb => ?_, fun h => (backtestable_of_kappa_le μ hs h).1⟩,
    ⟨fun hc => ?_, fun h => (backtestable_of_kappa_le μ hs h).2⟩⟩
  · by_contra hlt
    exact (lower_bound_mu μ hs (ENat.natCast_add_one_le_iff.2 (not_le.1 hlt))).1 hb
  · by_contra hlt
    exact (lower_bound_mu μ hs (ENat.natCast_add_one_le_iff.2 (not_le.1 hlt))).2 hc

/-- `min {k : ρ_μ is k-e-backtestable} = κ(μ)`, with `min ∅ = ∞`. -/
theorem rm_spec_count_backtest (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) :
    sInf ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | Backtestable (rho μ) k}) = kappa μ := by
  refine le_antisymm ?_ ?_
  · cases hκ : kappa μ using ENat.recTopCoe with
    | top => exact le_top
    | coe m =>
      exact sInf_le ⟨m, ((rm_spec_count μ hs m).1.2 (by rw [hκ])), rfl⟩
  · refine le_sInf ?_
    rintro x ⟨n, hn, rfl⟩
    exact (rm_spec_count μ hs n).1.1 hn

/-- The same count with convex level sets. -/
theorem rm_spec_count_convex (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) :
    sInf ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | ConvexCount (rho μ) k}) = kappa μ := by
  refine le_antisymm ?_ ?_
  · cases hκ : kappa μ using ENat.recTopCoe with
    | top => exact le_top
    | coe m =>
      exact sInf_le ⟨m, ((rm_spec_count μ hs m).2.2 (by rw [hκ])), rfl⟩
  · refine le_sInf ?_
    rintro x ⟨n, hn, rfl⟩
    exact (rm_spec_count μ hs n).2.1 hn

/-- Infinitely many support points in `(0,1)`: never `k`-e-backtestable, for any finite `k`. -/
theorem rm_spec_infinite (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) (hinf : (suppIn μ).Infinite)
    (k : ℕ) : ¬ Backtestable (rho μ) k ∧ ¬ ConvexCount (rho μ) k := by
  have h : kappa μ = ⊤ := hinf.encard_eq
  have hk : (k : ℕ∞) + 1 ≤ kappa μ := by rw [h]; exact le_top
  exact lower_bound_mu μ hs hk

/-- If `suppIn μ` is finite, then `μ` restricted to `(0,1)` is a finite sum of atoms. -/
theorem finiteAtomic_of_suppIn_finite (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hfin : (suppIn μ).Finite) :
    ∃ T : Finset ℝ, μ.restrict (Ioo (0:ℝ) 1) = ∑ x ∈ T, μ {x} • Measure.dirac x := by
  classical
  refine ⟨hfin.toFinset, ?_⟩
  have hTsub : (↑hfin.toFinset : Set ℝ) ⊆ Ioo 0 1 := fun x hx =>
    (hfin.mem_toFinset.1 (Finset.mem_coe.1 hx)).2
  have hae : Ioo (0:ℝ) 1 =ᵐ[μ] (↑hfin.toFinset : Set ℝ) := by
    rw [ae_eq_set]
    constructor
    · have hsub : Ioo (0:ℝ) 1 \ (↑hfin.toFinset : Set ℝ) ⊆ μ.supportᶜ := fun x hx hxs =>
        hx.2 (Finset.mem_coe.2 (hfin.mem_toFinset.2 ⟨hxs, hx.1⟩))
      exact measure_mono_null hsub Measure.measure_compl_support
    · rw [Set.diff_eq_empty.2 hTsub]; exact measure_empty
  rw [Measure.restrict_congr_set hae]
  have h2 : (⋃ i ∈ hfin.toFinset, ({i} : Set ℝ)) = ↑hfin.toFinset := by ext x; simp
  rw [← h2, Measure.restrict_biUnion_finset (fun i _ j _ hij => Set.disjoint_singleton.2 hij)
    (fun i => measurableSet_singleton i), Measure.sum_fintype,
    Finset.sum_coe_sort hfin.toFinset (fun x => μ.restrict {x})]
  apply Finset.sum_congr rfl
  intro x _
  exact Measure.restrict_singleton μ x

/-- A spectrum whose restriction to `(0,1)` is not a finite sum of atoms (e.g. one with a
density) is never `k`-e-backtestable. -/
theorem rm_spec_not_atomic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ico (0:ℝ) 1)ᶜ = 0)
    (hna : ¬ ∃ T : Finset ℝ, μ.restrict (Ioo (0:ℝ) 1) = ∑ x ∈ T, μ {x} • Measure.dirac x)
    (k : ℕ) : ¬ Backtestable (rho μ) k ∧ ¬ ConvexCount (rho μ) k := by
  refine rm_spec_infinite μ hs ?_ k
  intro hfin
  exact hna (finiteAtomic_of_suppIn_finite μ hfin)

/-- `ρ_μ` is `1`-e-backtestable iff `ρ_μ = l ES_α + (1-l) E`. -/
theorem rm_spec_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Ico (0:ℝ) 1)ᶜ = 0)
    :
    Backtestable (rho μ) 1 ↔ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ F : Ms, rho μ F = l * ES α F + (1 - l) * Emean F := by
  constructor
  · intro hb
    have hk : kappa μ ≤ 1 := (rm_spec_count μ hs 1).1.1 hb
    have hfin : (suppIn μ).Finite := Set.finite_of_encard_le_coe (k := 1) (by simpa [kappa] using hk)
    obtain ⟨m, S, hm, hρ⟩ := finSpec_of_finite μ hs hfin
    have hm1 : m ≤ 1 := by rw [← hm] at hk; exact_mod_cast hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm1 with rfl | rfl
    · refine ⟨0, le_rfl, zero_le_one, 1/2, by norm_num, by norm_num, fun F => ?_⟩
      have h1 := S.hsum
      simp at h1
      rw [hρ F]
      simp [FinSpec.rho, h1]
    · refine ⟨S.w 0, S.hw 0, ?_, S.α 0, (S.hα 0).1, (S.hα 0).2, fun F => ?_⟩
      · have := S.hsum; simp at this; linarith [S.hw0]
      · have h1 := S.hsum
        simp at h1
        rw [hρ F]
        simp [FinSpec.rho]
        rw [show S.w0 = 1 - S.w 0 by linarith]
        ring
  · rintro ⟨l, hl0, hl1, α, hα0, hα1, hF⟩
    let S : FinSpec 1 :=
      { w0 := 1 - l
        α := fun _ => α
        w := fun _ => l
        hα := fun _ => ⟨hα0, hα1⟩
        hw0 := by linarith
        hw := fun _ => hl0
        hsum := by simp }
    have hρ : rho μ = S.rho := by
      funext F
      rw [hF F]
      simp [S, FinSpec.rho]
      ring
    rw [hρ]
    exact ⟨S.phi, S.phi_weaklyContinuous, S.stat, S.isBacktest⟩

end RMC

#print axioms RMC.rm_spec_count
#print axioms RMC.rm_spec_count_backtest
#print axioms RMC.rm_spec_count_convex
#print axioms RMC.rm_spec_infinite
#print axioms RMC.rm_spec_one
#print axioms RMC.rm_spec_not_atomic
#print axioms RMC.lower_bound_mu
#print axioms RMC.backtestable_of_kappa_le
#print axioms RMC.noInjLowerDim
