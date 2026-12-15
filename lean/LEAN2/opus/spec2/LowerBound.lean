/-
# rm:spec:thm -- the lower bound (fewer than κ reports never suffice).

* `not_backtestable`, `not_convexCount`: abstract lower bound from `LowerData`
  (fibre lemma rmP:spec:fibre + invariance of domain).
* `FamData.lowerData`: the concrete family F_{θ,t} of the proof gives `LowerData` for ρ_μ.
* `lower_bound_mu`: for every `k` with `k + 1 ≤ κ(μ)`, ρ_μ is not `k`-e-backtestable
  and has no weakly continuous `ℝ^k`-report with convex level sets
  (assuming `InvarianceOfDomain`).
-/

import Mathlib
import Core
import Plq
import Family
import Mix
import Rho
import Skeleton

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace RMC

/-! ### Abstract lower bound -/

section Abstract
variable {ρ : Ms → ℝ} {k : ℕ}

theorem not_backtestable (L : LowerData ρ k) (hIoD : InvarianceOfDomain) : ¬ Backtestable ρ k := by
  rintro ⟨φ, hφ, e, he⟩
  refine L.core hIoD hφ ?_
  intro p hp p' hp' hρ hz
  by_contra hne
  obtain ⟨H, hH⟩ := L.hmix p hp p' hp'
  have hlt := L.hstrict p hp p' hp' H hH hne hρ
  have hmeasf : Measurable (fun x => e x (ρ (L.fam p)) (φ (L.fam p))) :=
    he.meas.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have h1 := he.valid (L.fam p) (ρ (L.fam p)) le_rfl
  have h2 : lawExp (L.fam p') (fun x => e x (ρ (L.fam p)) (φ (L.fam p))) ≤ 1 := by
    have := he.valid (L.fam p') (ρ (L.fam p)) (le_of_eq hρ.symm)
    rwa [← hz] at this
  have hmixv := hH _ hmeasf
  have hpow := he.power (L.fam p) H hlt
  rw [hmixv] at hpow
  have hle : ENNReal.ofReal (1/2) * lawExp (L.fam p) (fun x => e x (ρ (L.fam p)) (φ (L.fam p))) +
      ENNReal.ofReal (1 - 1/2) *
        lawExp (L.fam p') (fun x => e x (ρ (L.fam p)) (φ (L.fam p))) ≤ 1 := by
    calc _ ≤ ENNReal.ofReal (1/2) * 1 + ENNReal.ofReal (1 - 1/2) * 1 := by gcongr
      _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  exact absurd hpow (not_lt.2 hle)

theorem not_convexCount (L : LowerData ρ k) (hIoD : InvarianceOfDomain) : ¬ ConvexCount ρ k := by
  rintro ⟨φ, hφ, hc⟩
  refine L.core hIoD hφ ?_
  intro p hp p' hp' hρ hz
  by_contra hne
  obtain ⟨H, hH⟩ := L.hmix p hp p' hp'
  have hlt := L.hstrict p hp p' hp' H hH hne hρ
  have := (hc (L.fam p) (L.fam p') H (1/2) (by norm_num) (by norm_num) hρ hz hH).1
  linarith

end Abstract

/-! ### The concrete family -/

namespace FamData
variable {k : ℕ} (D : FamData k)

lemma α_mem (i : Fin (k+1)) : D.α i ∈ Ioo (0:ℝ) 1 := by
  constructor
  · exact lt_of_lt_of_le D.hα0 (D.hα.monotone (show (⟨0, Nat.succ_pos k⟩ : Fin (k+1)) ≤ i from Nat.zero_le _))
  · exact lt_of_le_of_lt (D.hα.monotone (Fin.le_last i)) D.hα1

lemma mem_V_default (hB : D.ustar < D.B) : (D.α, D.ustar) ∈ D.V := by
  intro j hj
  have hcases : j = 0 ∨ (1 ≤ j ∧ j ≤ k) ∨ j = k+1 ∨ j = k+2 := by omega
  rcases hcases with h | ⟨h1, h2⟩ | h | h
  · subst h
    have e1 : D.Y (D.α, D.ustar) (0 + 1) = D.α ⟨0, Nat.succ_pos k⟩ :=
      D.Y_mid (D.α, D.ustar) ⟨0, Nat.succ_pos k⟩
    rw [D.Y_zero, e1]
    exact D.hα0
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e1 : D.Y (D.α, D.ustar) (i + 1) = D.α ⟨i, by omega⟩ :=
      D.Y_mid (D.α, D.ustar) ⟨i, by omega⟩
    have e2 : D.Y (D.α, D.ustar) (i + 1 + 1) = D.α ⟨i + 1, by omega⟩ :=
      D.Y_mid (D.α, D.ustar) ⟨i + 1, by omega⟩
    rw [e1, e2]
    exact D.hα (show (⟨i, by omega⟩ : Fin (k+1)) < ⟨i + 1, by omega⟩ from Nat.lt_succ_self i)
  · subst h
    have e1 : D.Y (D.α, D.ustar) (k + 1) = D.α ⟨k, Nat.lt_succ_self k⟩ :=
      D.Y_mid (D.α, D.ustar) ⟨k, Nat.lt_succ_self k⟩
    have e2 : D.Y (D.α, D.ustar) (k + 2) = D.ustar := D.Y_t (D.α, D.ustar)
    show D.Y (D.α, D.ustar) (k + 1) < D.Y (D.α, D.ustar) (k + 2)
    rw [e1, e2]
    exact D.α_lt_ustar
  · subst h
    have e2 : D.Y (D.α, D.ustar) (k + 2) = D.ustar := D.Y_t (D.α, D.ustar)
    show D.Y (D.α, D.ustar) (k + 2) < D.Y (D.α, D.ustar) (k + 3)
    rw [e2, D.Y_last]
    exact hB

lemma fam_quantile_cont : ∀ p ∈ D.V, ∀ δ > 0, ∃ η > 0, ∀ p' ∈ D.V, dist p' p < η →
    ∀ u ∈ Icc (0:ℝ) 1, |(D.fam p').Q u - (D.fam p).Q u| < δ := by
  intro p hp δ hδ
  have hK : IsCompact (Metric.closedBall p 1 ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall p 1).prod isCompact_Icc
  have hUC := hK.uniformContinuousOn_of_continuous D.famQ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨η0, hη0, hη0'⟩ := hUC δ hδ
  refine ⟨min η0 1, lt_min hη0 one_pos, fun p' hp' hd u hu => ?_⟩
  have hd1 : dist p' p < 1 := lt_of_lt_of_le hd (min_le_right _ _)
  have hd0 : dist p' p < η0 := lt_of_lt_of_le hd (min_le_left _ _)
  have hm1 : (p', u) ∈ Metric.closedBall p 1 ×ˢ Icc (0:ℝ) 1 :=
    ⟨Metric.mem_closedBall.2 hd1.le, hu⟩
  have hm2 : (p, u) ∈ Metric.closedBall p 1 ×ˢ Icc (0:ℝ) 1 :=
    ⟨Metric.mem_closedBall.2 (by simp), hu⟩
  have hdist : dist (p', u) (p, u) < η0 := by
    rw [Prod.dist_eq]; simpa using hd0
  have := hη0' _ hm1 _ hm2 hdist
  rw [D.fam_Q hp', D.fam_Q hp, ← Real.dist_eq]
  exact this

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The concrete lower-bound data for `ρ_μ`: levels `α_i` in the support of `μ`. -/
noncomputable def lowerData (hs : μ (Ico (0:ℝ) 1)ᶜ = 0) (hD : ∀ i, D.α i ∈ μ.support)
    (hB : D.ustar < D.B) : LowerData (rho μ) k where
  V := D.V
  hV := D.V_open
  fam := D.fam
  hne := ⟨(D.α, D.ustar), D.mem_V_default hB⟩
  hmix := by
    intro p hp p' hp'
    refine exists_mix (D.fam p) (D.fam p') D.hB ?_ ?_ ?_ ?_ (1/2) (by norm_num) (by norm_num)
    · rw [D.fam_Q hp]; exact D.famQ_zero p
    · rw [D.fam_Q hp]; exact D.famQ_one p
    · rw [D.fam_Q hp']; exact D.famQ_zero p'
    · rw [D.fam_Q hp']; exact D.famQ_one p'
  hstrict := by
    intro p hp p' hp' H hH hne hρ
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hne' : (D.fam p).Q (D.α i) ≠ (D.fam p').Q (D.α i) := by
      rw [D.fam_var hp i, D.fam_var hp' i]; exact hi
    have := rho_mix_gt μ hs hH (by norm_num) (by norm_num) (hD i) (D.α_mem i) hne'
    linarith
  hρcont := rho_contOn D μ hs
  hρmono := fun θ t t' hp hp' htt => rho_fam_lt D μ hs hp hp' htt
  hQcont := D.fam_quantile_cont

end FamData

/-! ### The lower bound for `ρ_μ` -/

theorem lower_bound_mu (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Ico (0:ℝ) 1)ᶜ = 0)
    (hIoD : InvarianceOfDomain) {k : ℕ} (hk : ((k : ℕ∞) + 1 ≤ kappa μ)) :
    ¬ Backtestable (rho μ) k ∧ ¬ ConvexCount (rho μ) k := by
  obtain ⟨t, hts, hte⟩ := Set.exists_subset_encard_eq (s := suppIn μ) (k := (k : ℕ∞) + 1) hk
  have hfin : t.Finite := Set.finite_of_encard_eq_coe (k := k + 1) (by rw [hte]; norm_cast)
  have hcard : hfin.toFinset.card = k + 1 := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [hte] at this
    exact_mod_cast this.symm
  let e : Fin (k+1) ↪o ℝ := hfin.toFinset.orderEmbOfFin hcard
  have hmem : ∀ i, e i ∈ suppIn μ := fun i =>
    hts (hfin.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard i))
  let D : FamData k :=
    { α := e
      hα := e.strictMono
      hα0 := (hmem _).2.1
      hα1 := (hmem _).2.2
      B := 1
      hB := one_pos }
  have hL := D.lowerData μ hs (fun i => (hmem i).1) D.ustar_lt_one
  exact ⟨not_backtestable hL hIoD, not_convexCount hL hIoD⟩

end RMC

#print axioms RMC.not_backtestable
#print axioms RMC.not_convexCount
#print axioms RMC.lower_bound_mu
