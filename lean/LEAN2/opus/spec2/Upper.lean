/-
# rm:spec:thm -- the upper bound: κ reports suffice (finite spectrum).

A finite spectrum `μ = w₀ δ₀ + ∑ᵢ wᵢ δ_{αᵢ}` (`FinSpec`), with `m` atoms `αᵢ ∈ (0,1)`.
Report `φ F = (VaR_{α_i}(F))_i`.  Statistic (a ratio statistic from the document):

  e(x,r,z) = (w₀ x₊ + ∑ᵢ wᵢ (x - zᵢ)₊ / (1-αᵢ)) / (r - ∑ᵢ wᵢ zᵢ)   if r > ∑ᵢ wᵢ zᵢ,   ∞ otherwise.

* `FinSpec.isBacktest`: it is a backtest e-statistic for `(ρ, φ)` (validity and power).
* `FinSpec.convex`: `(ρ, φ)` has convex level sets.
-/

import Mathlib
import Core
import Mix
import MixVar
import Skeleton

open Set MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace RMC

structure FinSpec (m : ℕ) where
  w0 : ℝ
  α : Fin m → ℝ
  w : Fin m → ℝ
  hα : ∀ i, α i ∈ Ioo (0:ℝ) 1
  hw0 : 0 ≤ w0
  hw : ∀ i, 0 ≤ w i
  hsum : w0 + ∑ i, w i = 1

namespace FinSpec
variable {m : ℕ} (S : FinSpec m)

/-- The spectral risk measure of the finite spectrum. -/
noncomputable def rho (F : Ms) : ℝ := S.w0 * Emean F + ∑ i, S.w i * ES (S.α i) F

/-- The report: VaR at the atoms. -/
def phi (F : Ms) : Fin m → ℝ := fun i => F.Q (S.α i)

noncomputable def mfun (z : Fin m → ℝ) : ℝ := ∑ i, S.w i * z i

noncomputable def gfun (r : ℝ) (z : Fin m → ℝ) (y : ℝ) : ℝ :=
  (S.w0 * max y 0 + ∑ i, S.w i * max (y - z i) 0 / (1 - S.α i)) / (r - S.mfun z)

open Classical in
/-- The ratio e-statistic. -/
noncomputable def stat (x r : ℝ) (z : Fin m → ℝ) : ℝ≥0∞ :=
  if S.mfun z < r then ENNReal.ofReal (S.gfun r z x) else ⊤

/-! ### Strict inequalities `VaR < ES`, `0 < mean` -/

lemma ES_gt (F : Ms) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) : F.Q β < ES β F := by
  have hβ' : β ∈ Icc (0:ℝ) 1 := ⟨hβ.1.le, hβ.2.le⟩
  have h1mb : 0 < 1 - β := sub_pos.2 hβ.2
  have hne : 1 - β ≠ 0 := h1mb.ne'
  have hpos : 0 < ∫ u in β..(1:ℝ), (F.Q u - F.Q β) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (F.integrableOn_sub (F.Q β) β 1 hβ' mem_Icc01_one)
    · intro u hu
      have := F.strictMonoOn hβ' ⟨(hβ.1.trans hu.1).le, hu.2.le⟩ hu.1
      linarith
    · exact hβ.2
  rw [intervalIntegral.integral_sub (F.integrableOn_self' β 1 hβ' mem_Icc01_one)
    intervalIntegrable_const] at hpos
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hpos
  have h2 : (1 - β) * F.Q β < ∫ u in β..1, F.Q u := by linarith
  unfold ES
  calc F.Q β = (1 - β)⁻¹ * ((1 - β) * F.Q β) := by field_simp
    _ < (1 - β)⁻¹ * ∫ u in β..1, F.Q u := mul_lt_mul_of_pos_left h2 (inv_pos.2 h1mb)

lemma Emean_pos (F : Ms) : 0 < Emean F := by
  unfold Emean
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (F.integrableOn_self' 0 1 mem_Icc01_zero mem_Icc01_one)
  · intro u hu
    have := F.strictMonoOn mem_Icc01_zero ⟨hu.1.le, hu.2.le⟩ hu.1
    linarith [F.nonneg0]
  · exact zero_lt_one

lemma rho_sub_pos (F : Ms) : 0 < S.rho F - S.mfun (S.phi F) := by
  have e : S.rho F - S.mfun (S.phi F) =
      S.w0 * Emean F + ∑ i, S.w i * (ES (S.α i) F - F.Q (S.α i)) := by
    simp only [rho, mfun, phi, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  have hd : ∀ i, 0 < ES (S.α i) F - F.Q (S.α i) := fun i => sub_pos.2 (ES_gt F (S.hα i))
  by_contra hle
  push_neg at hle
  have h1 : 0 ≤ S.w0 * Emean F := mul_nonneg S.hw0 (Emean_pos F).le
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ S.w i * (ES (S.α i) F - F.Q (S.α i)) :=
    fun i _ => mul_nonneg (S.hw i) (hd i).le
  have h3 := Finset.sum_nonneg h2
  have hw0 : S.w0 * Emean F = 0 := by linarith
  have hs : ∑ i, S.w i * (ES (S.α i) F - F.Q (S.α i)) = 0 := by linarith
  have hw0' : S.w0 = 0 := (mul_eq_zero.1 hw0).resolve_right (Emean_pos F).ne'
  have hwi := (Finset.sum_eq_zero_iff_of_nonneg h2).1 hs
  have hw : ∀ i, S.w i = 0 := fun i =>
    (mul_eq_zero.1 (hwi i (Finset.mem_univ i))).resolve_right (hd i).ne'
  have := S.hsum
  simp [hw0', hw] at this

/-! ### The expectation of the statistic -/

lemma lawExp_ofReal (F : Ms) {g : ℝ → ℝ} (hg : Continuous g) (hnn : ∀ y, 0 ≤ g y) :
    lawExp F (fun y => ENNReal.ofReal (g y)) = ENNReal.ofReal (∫ u in (0:ℝ)..1, g (F.Q u)) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hint : IntegrableOn (fun u => g (F.Q u)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      ((hg.comp_continuousOn F.contOn).intervalIntegrable_of_Icc zero_le_one)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun u => hnn _))]
  rfl

lemma gfun_cont (r : ℝ) (z : Fin m → ℝ) : Continuous (S.gfun r z) := by
  unfold gfun
  refine Continuous.div_const (Continuous.add (continuous_const.mul (continuous_id.max continuous_const))
    (continuous_finsetSum _ (fun i _ => Continuous.div_const (continuous_const.mul
      ((continuous_id.sub continuous_const).max continuous_const)) _))) _

lemma gfun_nonneg {r : ℝ} {z : Fin m → ℝ} (hr : S.mfun z < r) (y : ℝ) : 0 ≤ S.gfun r z y := by
  unfold gfun
  refine div_nonneg (add_nonneg (mul_nonneg S.hw0 (le_max_right _ _))
    (Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (S.hw i) (le_max_right _ _))
      (sub_pos.2 (S.hα i).2).le)) (sub_pos.2 hr).le

lemma int_gfun (F : Ms) {r : ℝ} {z : Fin m → ℝ} :
    ∫ u in (0:ℝ)..1, S.gfun r z (F.Q u) =
      (S.w0 * Emean F + ∑ i, S.w i * (hinge (S.α i) F (z i) - z i)) / (r - S.mfun z) := by
  unfold gfun
  rw [intervalIntegral.integral_div]
  congr 1
  have hA : IntervalIntegrable (fun u => S.w0 * max (F.Q u) 0) volume 0 1 := by
    have := (F.integrableOn_hinge 0).const_mul S.w0
    simpa using this
  have hBi : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable (fun u => S.w i * max (F.Q u - z i) 0 / (1 - S.α i)) volume 0 1 :=
    fun i _ => (((F.integrableOn_hinge (z i)).const_mul (S.w i)).div_const (1 - S.α i))
  have hB : IntervalIntegrable (fun u => ∑ i, S.w i * max (F.Q u - z i) 0 / (1 - S.α i)) volume 0 1 :=
    by simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ hBi
  rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum hBi]
  congr 1
  · rw [Emean_eq_hinge_zero]; simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    unfold hinge
    have hne : (1 - S.α i) ≠ 0 := (sub_pos.2 (S.hα i).2).ne'
    field_simp
    ring

lemma lawExp_stat (F : Ms) {r : ℝ} {z : Fin m → ℝ} (hr : S.mfun z < r) :
    lawExp F (fun x => S.stat x r z) =
      ENNReal.ofReal ((S.w0 * Emean F + ∑ i, S.w i * (hinge (S.α i) F (z i) - z i)) /
        (r - S.mfun z)) := by
  have h1 : (fun x => S.stat x r z) = fun x => ENNReal.ofReal (S.gfun r z x) := by
    funext x; simp [stat, hr]
  rw [h1, lawExp_ofReal F (S.gfun_cont r z) (S.gfun_nonneg hr), S.int_gfun]

/-- At the truthful report the numerator is `ρ - m(z)`. -/
lemma numer_truth (F : Ms) :
    S.w0 * Emean F + ∑ i, S.w i * (hinge (S.α i) F (S.phi F i) - S.phi F i) =
      S.rho F - S.mfun (S.phi F) := by
  have : ∀ i, hinge (S.α i) F (S.phi F i) = ES (S.α i) F := fun i =>
    hinge_eq_ES F (S.α i) (S.hα i).1.le (S.hα i).2
  simp only [this, rho, mfun, mul_sub, Finset.sum_sub_distrib]
  ring

/-- For every report the numerator is at least `ρ - m(z)`. -/
lemma numer_ge (F : Ms) (z : Fin m → ℝ) :
    S.rho F - S.mfun z ≤ S.w0 * Emean F + ∑ i, S.w i * (hinge (S.α i) F (z i) - z i) := by
  have hge : ∀ i, ES (S.α i) F ≤ hinge (S.α i) F (z i) := fun i => by
    rw [← hinge_eq_ES F (S.α i) (S.hα i).1.le (S.hα i).2]
    exact hinge_ge F (S.α i) (S.hα i).1.le (S.hα i).2 (z i)
  have : ∑ i, S.w i * ES (S.α i) F ≤ ∑ i, S.w i * hinge (S.α i) F (z i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hge i) (S.hw i)
  simp only [rho, mfun, mul_sub, Finset.sum_sub_distrib]
  linarith

/-! ### The statistic is a backtest e-statistic -/

lemma stat_meas : Measurable (fun q : ℝ × ℝ × (Fin m → ℝ) => S.stat q.1 q.2.1 q.2.2) := by
  have hset : MeasurableSet {q : ℝ × ℝ × (Fin m → ℝ) | S.mfun q.2.2 < q.2.1} := by
    have hm : Measurable (fun q : ℝ × ℝ × (Fin m → ℝ) => S.mfun q.2.2) := by
      unfold mfun
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact measurable_const.mul ((measurable_pi_apply i).comp measurable_snd.snd)
    exact measurableSet_lt hm measurable_snd.fst
  have hg : Measurable (fun q : ℝ × ℝ × (Fin m → ℝ) => S.gfun q.2.1 q.2.2 q.1) := by
    unfold gfun
    refine Measurable.div ?_ ?_
    · refine Measurable.add (measurable_const.mul (measurable_fst.max measurable_const)) ?_
      refine Finset.measurable_sum _ (fun i _ => ?_)
      refine Measurable.div_const (measurable_const.mul ?_) _
      have hzi : Measurable (fun q : ℝ × ℝ × (Fin m → ℝ) => q.2.2 i) :=
        (measurable_pi_apply i).comp measurable_snd.snd
      exact (measurable_fst.sub hzi).max measurable_const
    · have : Measurable (fun q : ℝ × ℝ × (Fin m → ℝ) => S.mfun q.2.2) := by
        unfold mfun
        refine Finset.measurable_sum _ (fun i _ => ?_)
        exact measurable_const.mul ((measurable_pi_apply i).comp measurable_snd.snd)
      exact measurable_snd.fst.sub this
  unfold stat
  exact Measurable.ite hset hg.ennreal_ofReal measurable_const

theorem isBacktest : IsBacktest S.rho S.phi S.stat where
  meas := S.stat_meas
  valid := by
    intro F r hr
    have hlt : S.mfun (S.phi F) < r := by
      have := S.rho_sub_pos F; linarith
    rw [S.lawExp_stat F hlt, S.numer_truth F]
    rw [ENNReal.ofReal_le_one]
    have hD : 0 < r - S.mfun (S.phi F) := sub_pos.2 hlt
    rw [div_le_one hD]
    linarith
  power := by
    intro F₀ F hlt
    have hlt0 : S.mfun (S.phi F₀) < S.rho F₀ := by
      have := S.rho_sub_pos F₀; linarith
    rw [S.lawExp_stat F hlt0, ENNReal.one_lt_ofReal]
    have hD : 0 < S.rho F₀ - S.mfun (S.phi F₀) := sub_pos.2 hlt0
    rw [one_lt_div hD]
    have := S.numer_ge F (S.phi F₀)
    linarith

/-! ### Weak continuity (for uniform convergence of quantile functions) and convex level sets -/

lemma phi_weaklyContinuous : WeaklyContinuous S.phi := by
  intro F ε hε
  refine ⟨ε, hε, fun G hG => ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  have := hG (S.α i) ⟨(S.hα i).1.le, (S.hα i).2.le⟩
  rw [Real.dist_eq]
  exact this

theorem convex : ConvexLevelSets S.rho S.phi := by
  intro F G H a ha0 ha1 hρ hz hmix
  have hFG : ∀ i, F.Q (S.α i) = G.Q (S.α i) := fun i => congrFun hz i
  have hHF : ∀ i, H.Q (S.α i) = F.Q (S.α i) := fun i =>
    mix_var hmix ha0 ha1 (S.hα i).1 (S.hα i).2 (hFG i)
  have hES : ∀ i, ES (S.α i) H = a * ES (S.α i) F + (1 - a) * ES (S.α i) G := by
    intro i
    rw [← hinge_eq_ES H (S.α i) (S.hα i).1.le (S.hα i).2, hHF i,
      hinge_mix hmix ha0.le ha1.le]
    exact mix_eq_at_common F G _ a (S.hα i).1.le (S.hα i).2 (hFG i)
  have hsum : ∑ i, S.w i * ES (S.α i) H =
      a * ∑ i, S.w i * ES (S.α i) F + (1 - a) * ∑ i, S.w i * ES (S.α i) G := by
    simp only [hES]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hρH : S.rho H = a * S.rho F + (1 - a) * S.rho G := by
    unfold rho
    rw [Emean_mix hmix ha0.le ha1.le, hsum]
    ring
  refine ⟨?_, funext hHF⟩
  rw [hρH, ← hρ]
  ring

end FinSpec

end RMC
