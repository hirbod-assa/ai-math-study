/-
# WassPareto — rm:wass:thm (b), Pareto benchmark

(a) Statement (APPROACH/claims/rm.tex, rm:wass:thm (b), Pareto half): for `F_0` a Pareto law with tail
index `α > 1`, WUVS fails for every `ε > 0`. Proved in the stronger form of the document's proof: for
every `θ ∈ (0,1)`, `D(θ,t) < 0` for all large `t` (`wass_b_pareto`, `wass_b_pareto_not_wuvs`).

(b) Lean definitions against the document.
* Pareto law with scale `x_m > 0` and index `α`: `F̄₀(x) = (x/x_m)^{-α}` for `x ≥ x_m`, quantile
  `F_0^{-1}(u) = x_m (1-u)^{-1/α}`. Only `F_0^{-1}` enters the definition of `G_ε`.
* `Φ α s q = s q − (α/(α−1)) s^{1−1/α} + q^{1−α}/(α−1)`: the document's `s(q − ES_s) + π₀(q)` for the
  standard law (`x_m = 1`); `integral_eq` proves it equals `∫_{1-s}^1 (q − F_0^{-1}(u))_+ du` for
  `q ≥ F_0^{-1}(1-s)`, and `integral_eq_zero` that the integral is `0` below.
* `Qp α ε s`: the root `q ≥ s^{-1/α}` of `Φ α s q = ε` (exists, unique: `exists_root`, `Qp_unique`);
  `qpar α ε u = Qp α ε (1-u)` is the quantile function of `G_ε` at level `u`, and
  `qpar_solves`/`qpar_unique`: it is the unique solution of the document's defining equation.
* `Gpar α ε`: image of the uniform law on (0,1) under `qpar α ε` (the law with that quantile function).
* General scale: `qparx α xm ε u = xm · qpar α (ε/xm) u` solves the defining equation for
  `F_0^{-1}(u) = xm (1-u)^{-1/α}` uniquely (`qparx_solves`, `qparx_unique`); `Gparx α xm ε` is its law
  (`Gparx_eq`).

(c) Differences. None in the statement. The proof differs from the document's in form: instead of the
regular-variation criterion (Potter bounds, uniform convergence theorem) it proves directly
`ρ(y)/y^{1/α} → (α/(α−1)) ε^{1−1/α}` for `ρ(y) = y² Ḡ(y) − ε y` (`rho_tendsto`; this is the document's
`r(y) ~ (α/(α−1)) (y/ε)^{1/α}`), and feeds the envelopes `(1 ± δ) c y^{1/α}` into `WassUL.D_upper`.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import WassScale
import rm_wass_parts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Set Real Filter
open scoped Topology

namespace WassPareto

/-- The closed form `s(q - ES_s) + π₀(q)` for the standard Pareto law `F̄₀(x) = x^{-α}`, `x ≥ 1`. -/
noncomputable def Φ (α s q : ℝ) : ℝ := s * q - α / (α - 1) * s ^ (1 - 1 / α) + q ^ (1 - α) / (α - 1)

variable {α : ℝ}

lemma rp_inv {s : ℝ} (hα : 1 < α) (hs : 0 < s) : (s ^ (-(1 / α))) ^ (-α) = s := by
  rw [← Real.rpow_mul hs.le]; field_simp; simp

lemma Φ_zero {s : ℝ} (hα : 1 < α) (hs : 0 < s) : Φ α s (s ^ (-(1 / α))) = 0 := by
  unfold Φ
  have hα0 : 0 < α := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  have e1 : s * s ^ (-(1 / α)) = s ^ (1 - 1 / α) := by
    rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one]
  have e2 : (s ^ (-(1 / α))) ^ (1 - α) = s ^ (1 - 1 / α) := by
    rw [← Real.rpow_mul hs.le]; congr 1; field_simp; ring
  rw [e1, e2]; field_simp; ring

/-- the defining integral of the document for the standard Pareto law -/
theorem integral_eq {s q : ℝ} (hα : 1 < α) (hs : 0 < s) (hs1 : s ≤ 1) (hq : s ^ (-(1 / α)) ≤ q) :
    ∫ u in (1 - s)..1, max (q - (1 - u) ^ (-(1 / α))) 0 = Φ α s q := by
  have hα0 : 0 < α := by linarith
  have hspos : 0 < s ^ (-(1 / α)) := Real.rpow_pos_of_pos hs _
  have hq0 : 0 < q := hspos.trans_le hq
  set f : ℝ → ℝ := fun v => max (q - v ^ (-(1 / α))) 0 with hf
  have hsub : (∫ u in (1 - s)..1, f (1 - u)) = ∫ v in (0:ℝ)..s, f v := by
    rw [intervalIntegral.integral_comp_sub_left f 1]; norm_num
  change (∫ u in (1 - s)..1, f (1 - u)) = _
  rw [hsub]
  set v0 := q ^ (-α) with hv0
  have hv0pos : 0 < v0 := Real.rpow_pos_of_pos hq0 _
  have hv0s : v0 ≤ s := by
    rw [hv0]
    calc q ^ (-α) ≤ (s ^ (-(1 / α))) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hspos hq (by linarith)
      _ = s := rp_inv hα hs
  have hfm : Measurable f := by
    rw [hf]; exact (measurable_const.sub (measurable_id.pow_const _)).max measurable_const
  have hfb : ∀ v, 0 ≤ v → |f v| ≤ q := by
    intro v hv
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [Real.rpow_nonneg hv (-(1 / α))]) hq0.le
  have hII : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (integrableOn_const (C := q) (by simp [Real.volume_Icc])).mono' hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (fun v hv => ?_))
    rw [Real.norm_eq_abs]; exact hfb v (ha.trans hv.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 v0 le_rfl hv0pos.le)
    (hII v0 s hv0pos.le hv0s)]
  have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (0:ℝ) := by rw [ae_iff]; simp
  have hA : ∫ v in (0:ℝ)..v0, f v = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
    · simp
    refine Eventually.of_forall (fun v hv => ?_)
    rw [uIoc_of_le hv0pos.le] at hv
    have hv0' : 0 < v := hv.1
    simp only [hf]
    apply max_eq_right
    have : q ≤ v ^ (-(1 / α)) := by
      calc q = v0 ^ (-(1 / α)) := by
            rw [hv0, ← Real.rpow_mul hq0.le]; field_simp; simp
        _ ≤ v ^ (-(1 / α)) := Real.rpow_le_rpow_of_nonpos hv0' hv.2 (by
            have : 0 < 1 / α := by positivity
            linarith)
    linarith
  have hB : ∫ v in v0..s, f v = ∫ v in v0..s, (q - v ^ (-(1 / α))) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hv0s] at hv
    have hv' : 0 < v := hv0pos.trans_le hv.1
    simp only [hf]
    apply max_eq_left
    have : v ^ (-(1 / α)) ≤ q := by
      calc v ^ (-(1 / α)) ≤ v0 ^ (-(1 / α)) := Real.rpow_le_rpow_of_nonpos hv0pos hv.1 (by
            have : 0 < 1 / α := by positivity
            linarith)
        _ = q := by rw [hv0, ← Real.rpow_mul hq0.le]; field_simp; simp
    linarith
  have h0 : (0:ℝ) ∉ uIcc v0 s := by rw [uIcc_of_le hv0s]; intro h; linarith [h.1]
  rw [hA, hB, intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)),
    integral_rpow (Or.inr ⟨by
      have : 1 / α < 1 := by rw [div_lt_one hα0]; exact hα
      intro h; linarith, h0⟩), intervalIntegral.integral_const, smul_eq_mul]
  have e1 : v0 ^ (-(1 / α) + 1) = q ^ (1 - α) := by
    rw [hv0, ← Real.rpow_mul hq0.le]; congr 1; field_simp; ring
  have e2 : q * v0 = q ^ (1 - α) := by
    rw [hv0, sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_one]
  rw [e1, show -(1 / α) + 1 = 1 - 1 / α by ring]
  unfold Φ
  have hα1 : α - 1 ≠ 0 := by linarith
  have hk : (1 - 1 / α) = (α - 1) / α := by field_simp
  rw [hk]
  have e3 : (s - v0) * q = s * q - q ^ (1 - α) := by rw [← e2]; ring
  rw [e3]
  have e4 : ∀ X : ℝ, X / ((α - 1) / α) = α / (α - 1) * X := fun X => by field_simp
  rw [e4]
  have e5 : q ^ (1 - α) / (α - 1) = α / (α - 1) * q ^ (1 - α) - q ^ (1 - α) := by
    field_simp; ring
  rw [e5]; ring

/-- below the benchmark quantile the defining integral vanishes -/
theorem integral_eq_zero {s q : ℝ} (hα : 1 < α) (hs : 0 < s) (hq : q < s ^ (-(1 / α))) :
    ∫ u in (1 - s)..1, max (q - (1 - u) ^ (-(1 / α))) 0 = 0 := by
  have hα0 : 0 < α := by linarith
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
  · simp
  have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (1:ℝ) := by rw [ae_iff]; simp
  filter_upwards [hne] with u hu1 hu
  rw [uIoc_of_le (by linarith)] at hu
  have h : 0 < 1 - u := by
    rcases hu.2.lt_or_eq with h' | h'
    · linarith
    · exact absurd h' hu1
  apply max_eq_right
  have : s ^ (-(1 / α)) ≤ (1 - u) ^ (-(1 / α)) :=
    Real.rpow_le_rpow_of_nonpos h (by linarith [hu.1]) (by
      have : 0 < 1 / α := by positivity
      linarith)
  linarith


lemma one_sub_inv_pos (hα : 1 < α) : 0 < 1 - 1 / α := by
  have : 1 / α < 1 := by rw [div_lt_one (by linarith)]; exact hα
  linarith

/-- strict monotonicity in `q` on `[s^{-1/α}, ∞)` -/
lemma Φ_strictMono_q {s : ℝ} (hα : 1 < α) (hs : 0 < s) :
    StrictMonoOn (Φ α s) (Ici (s ^ (-(1 / α)))) := by
  have hα0 : 0 < α := by linarith
  have hspos : 0 < s ^ (-(1 / α)) := Real.rpow_pos_of_pos hs _
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro q hq
    have hq0 : 0 < q := hspos.trans_le hq
    unfold Φ
    exact (((continuousAt_id.const_mul s).sub continuousAt_const).add
      ((Real.continuousAt_rpow_const q _ (Or.inl hq0.ne')).div_const _)).continuousWithinAt
  · intro q hq
    rw [interior_Ici] at hq
    have hq0 : 0 < q := hspos.trans hq
    have hd : HasDerivAt (Φ α s) (s * 1 - 0 + (1 - α) * q ^ (1 - α - 1) / (α - 1)) q := by
      unfold Φ
      exact (((hasDerivAt_id q).const_mul s).sub (hasDerivAt_const q _)).add
        ((Real.hasDerivAt_rpow_const (Or.inl hq0.ne')).div_const _)
    rw [hd.deriv]
    have hlt : q ^ (-α) < s := by
      calc q ^ (-α) < (s ^ (-(1 / α))) ^ (-α) := Real.rpow_lt_rpow_of_neg hspos hq (by linarith)
        _ = s := rp_inv hα hs
    have e : s * 1 - 0 + (1 - α) * q ^ (1 - α - 1) / (α - 1) = s - q ^ (-α) := by
      rw [show 1 - α - 1 = -α by ring]; field_simp; ring
    rw [e]; linarith

/-- strict monotonicity in `s` on `[q^{-α}, ∞)` -/
lemma Φ_strictMono_s {q : ℝ} (hα : 1 < α) (hq : 0 < q) :
    StrictMonoOn (fun s => Φ α s q) (Ici (q ^ (-α))) := by
  have hα0 : 0 < α := by linarith
  have hb := one_sub_inv_pos hα
  have hqpos : 0 < q ^ (-α) := Real.rpow_pos_of_pos hq _
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro s hs
    unfold Φ
    exact ((((continuousAt_id.mul continuousAt_const)).sub
      (continuousAt_const.mul (Real.continuousAt_rpow_const s _ (Or.inr hb.le)))).add
      continuousAt_const).continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 < s := hqpos.trans hs
    have hd : HasDerivAt (fun s => Φ α s q)
        (1 * q - α / (α - 1) * ((1 - 1 / α) * s ^ (1 - 1 / α - 1)) + 0) s := by
      unfold Φ
      exact (((hasDerivAt_id s).mul_const q).sub
        ((Real.hasDerivAt_rpow_const (Or.inl hs0.ne')).const_mul _)).add (hasDerivAt_const s _)
    rw [hd.deriv]
    have hlt : s ^ (-(1 / α)) < q := by
      calc s ^ (-(1 / α)) < (q ^ (-α)) ^ (-(1 / α)) :=
            Real.rpow_lt_rpow_of_neg hqpos hs (by have : 0 < 1 / α := by positivity
                                                  linarith)
        _ = q := by rw [← Real.rpow_mul hq.le]; field_simp; simp
    have e : 1 * q - α / (α - 1) * ((1 - 1 / α) * s ^ (1 - 1 / α - 1)) + 0
        = q - s ^ (-(1 / α)) := by
      rw [show 1 - 1 / α - 1 = -(1 / α) by ring]
      have hα1 : α - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [e]; linarith

lemma exists_root {ε s : ℝ} (hα : 1 < α) (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ q, s ^ (-(1 / α)) ≤ q ∧ Φ α s q = ε := by
  have hα0 : 0 < α := by linarith
  have hb := one_sub_inv_pos hα
  have hspos : 0 < s ^ (-(1 / α)) := Real.rpow_pos_of_pos hs _
  set k := α / (α - 1) with hk
  have hk0 : 0 < k := div_pos hα0 (by linarith)
  set M := s ^ (-(1 / α)) + (ε + k) / s with hM
  have hM1 : s ^ (-(1 / α)) ≤ M := by have : 0 < (ε + k) / s := by positivity
                                      linarith
  have hcont : ContinuousOn (Φ α s) (Icc (s ^ (-(1 / α))) M) := by
    intro q hq
    have hq0 : 0 < q := hspos.trans_le hq.1
    unfold Φ
    exact (((continuousAt_id.const_mul s).sub continuousAt_const).add
      ((Real.continuousAt_rpow_const q _ (Or.inl hq0.ne')).div_const _)).continuousWithinAt
  have hMε : ε ≤ Φ α s M := by
    unfold Φ
    have h1 : s ^ (1 - 1 / α) ≤ 1 := Real.rpow_le_one hs.le hs1 hb.le
    have h2 : 0 ≤ M ^ (1 - α) / (α - 1) :=
      div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
    have h3 : s * M = s * s ^ (-(1 / α)) + (ε + k) := by rw [hM]; field_simp
    have h4 : 0 < s * s ^ (-(1 / α)) := mul_pos hs hspos
    rw [h3]
    have : α / (α - 1) * s ^ (1 - 1 / α) ≤ k := by
      rw [hk]; exact mul_le_of_le_one_right hk0.le h1
    linarith
  obtain ⟨q, hq, hqe⟩ := intermediate_value_Icc hM1 hcont
    ⟨by rw [Φ_zero hα hs]; exact hε.le, hMε⟩
  exact ⟨q, hq.1, hqe⟩


/-- `Q(s)`: the root `q ≥ s^{-1/α}` of `Φ α s q = ε` (the quantile of `G_ε` at level `1-s`). -/
noncomputable def Qp (α ε s : ℝ) : ℝ :=
  if h : 1 < α ∧ 0 < ε ∧ 0 < s ∧ s ≤ 1 then
    Classical.choose (exists_root h.1 h.2.1 h.2.2.1 h.2.2.2) else 0

variable {ε : ℝ}

lemma Qp_spec {s : ℝ} (hα : 1 < α) (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1) :
    s ^ (-(1 / α)) ≤ Qp α ε s ∧ Φ α s (Qp α ε s) = ε := by
  unfold Qp; rw [dif_pos ⟨hα, hε, hs, hs1⟩]
  exact Classical.choose_spec (exists_root hα hε hs hs1)

lemma Qp_unique {s q : ℝ} (hα : 1 < α) (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1)
    (hq : s ^ (-(1 / α)) ≤ q) (hqe : Φ α s q = ε) : Qp α ε s = q :=
  (Φ_strictMono_q hα hs).injOn (Qp_spec hα hε hs hs1).1 hq (by rw [(Qp_spec hα hε hs hs1).2, hqe])

lemma Qp_pos {s : ℝ} (hα : 1 < α) (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1) : 0 < Qp α ε s :=
  (Real.rpow_pos_of_pos hs _).trans_le (Qp_spec hα hε hs hs1).1

lemma Qp_ge_one {s : ℝ} (hα : 1 < α) (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1) : 1 ≤ Qp α ε s := by
  have hα0 : 0 < α := by linarith
  have : 1 ≤ s ^ (-(1 / α)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (by
    have : 0 < 1 / α := by positivity
    linarith)
  exact this.trans (Qp_spec hα hε hs hs1).1

lemma Qp_strictAnti {s s' : ℝ} (hα : 1 < α) (hε : 0 < ε) (hs : 0 < s) (hss' : s < s')
    (hs'1 : s' ≤ 1) : Qp α ε s' < Qp α ε s := by
  have hα0 : 0 < α := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hs' : 0 < s' := by linarith
  by_contra hc; push Not at hc
  obtain ⟨h1, h2⟩ := Qp_spec hα hε hs hs1
  obtain ⟨h1', h2'⟩ := Qp_spec hα hε hs' hs'1
  set q' := Qp α ε s'
  have hq'0 : 0 < q' := Qp_pos hα hε hs' hs'1
  have hsq : s ^ (-(1 / α)) ≤ q' := h1.trans hc
  have hmono : Φ α s (Qp α ε s) ≤ Φ α s q' := (Φ_strictMono_q hα hs).monotoneOn h1 hsq hc
  have hsge : q' ^ (-α) ≤ s := by
    calc q' ^ (-α) ≤ (s ^ (-(1 / α))) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hs _) hsq (by linarith)
      _ = s := rp_inv hα hs
  have hstrict : Φ α s q' < Φ α s' q' :=
    Φ_strictMono_s hα hq'0 (show s ∈ Ici (q' ^ (-α)) from hsge)
      (show s' ∈ Ici (q' ^ (-α)) from hsge.trans hss'.le) hss'
  linarith

lemma Qp_surj {y : ℝ} (hα : 1 < α) (hε : 0 < ε) (hy : Qp α ε 1 ≤ y) :
    ∃ s, 0 < s ∧ s ≤ 1 ∧ Qp α ε s = y := by
  have hα0 : 0 < α := by linarith
  have hb := one_sub_inv_pos hα
  have hy1 : 1 ≤ y := (Qp_ge_one hα hε one_pos le_rfl).trans hy
  have hy0 : 0 < y := by linarith
  set s0 := y ^ (-α) with hs0
  have hs0pos : 0 < s0 := Real.rpow_pos_of_pos hy0 _
  have hs01 : s0 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
  have hys0 : s0 ^ (-(1 / α)) = y := by
    rw [hs0, ← Real.rpow_mul hy0.le]; field_simp; simp
  have hcont : ContinuousOn (fun s => Φ α s y) (Icc s0 1) := by
    intro s hs
    unfold Φ
    exact ((((continuousAt_id.mul continuousAt_const)).sub
      (continuousAt_const.mul (Real.continuousAt_rpow_const s _ (Or.inr hb.le)))).add
      continuousAt_const).continuousWithinAt
  have hlo : Φ α s0 y = 0 := by rw [← hys0]; exact Φ_zero hα hs0pos
  have hhi : ε ≤ Φ α 1 y := by
    obtain ⟨h1, h2⟩ := Qp_spec hα hε one_pos le_rfl
    rw [← h2]
    exact (Φ_strictMono_q hα one_pos).monotoneOn h1 (h1.trans hy) hy
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc hs01 hcont ⟨by rw [hlo]; exact hε.le, hhi⟩
  have hspos : 0 < s := hs0pos.trans_le hs.1
  refine ⟨s, hspos, hs.2, Qp_unique hα hε hspos hs.2 ?_ hse⟩
  calc s ^ (-(1 / α)) ≤ s0 ^ (-(1 / α)) := Real.rpow_le_rpow_of_nonpos hs0pos hs.1 (by
        have : 0 < 1 / α := by positivity
        linarith)
    _ = y := hys0

/-- The quantile function of `G_ε`: `qpar α ε u = Q(1-u)`. -/
noncomputable def qpar (α ε u : ℝ) : ℝ := Qp α ε (1 - u)

/-- `qpar` solves the document's defining equation for `F_0^{-1}(u) = (1-u)^{-1/α}`. -/
theorem qpar_solves {u : ℝ} (hα : 1 < α) (hε : 0 < ε) (h0 : 0 ≤ u) (h1 : u < 1) :
    ∫ v in u..1, max (qpar α ε u - (1 - v) ^ (-(1 / α))) 0 = ε := by
  have hs : 0 < 1 - u := by linarith
  have hs1 : 1 - u ≤ 1 := by linarith
  have := integral_eq hα hs hs1 (Qp_spec hα hε hs hs1).1
  rw [show (1 - (1 - u)) = u by ring] at this
  unfold qpar; rw [this, (Qp_spec hα hε hs hs1).2]

theorem qpar_unique {u q : ℝ} (hα : 1 < α) (hε : 0 < ε) (h0 : 0 ≤ u) (h1 : u < 1)
    (hq : ∫ v in u..1, max (q - (1 - v) ^ (-(1 / α))) 0 = ε) : q = qpar α ε u := by
  have hs : 0 < 1 - u := by linarith
  have hs1 : 1 - u ≤ 1 := by linarith
  by_cases hql : (1 - u) ^ (-(1 / α)) ≤ q
  · have := integral_eq hα hs hs1 hql
    rw [show (1 - (1 - u)) = u by ring] at this
    rw [this] at hq
    unfold qpar; exact (Qp_unique hα hε hs hs1 hql hq).symm
  · push Not at hql
    have := integral_eq_zero hα hs hql
    rw [show (1 - (1 - u)) = u by ring] at this
    rw [this] at hq; linarith

lemma qpar_strictMonoOn (hα : 1 < α) (hε : 0 < ε) : StrictMonoOn (qpar α ε) (Ico 0 1) := by
  intro u hu v hv huv
  unfold qpar
  exact Qp_strictAnti hα hε (by linarith [hv.2]) (by linarith) (by linarith [hu.1])

/-- The worst-case law `G_ε` for the standard Pareto benchmark. -/
noncomputable def Gpar (α ε : ℝ) : Measure ℝ := (volume.restrict (Ioo (0:ℝ) 1)).map (qpar α ε)

instance unif_prob : IsProbabilityMeasure (volume.restrict (Ioo (0:ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]; simp⟩

instance (α ε : ℝ) : IsProbabilityMeasure (Gpar α ε) := by unfold Gpar; infer_instance

lemma qpar_aemeas (hα : 1 < α) (hε : 0 < ε) :
    AEMeasurable (qpar α ε) (volume.restrict (Ioo (0:ℝ) 1)) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    ((qpar_strictMonoOn hα hε).monotoneOn.mono Ioo_subset_Ico_self)

lemma Gpar_apply (hα : 1 < α) (hε : 0 < ε) {S : Set ℝ} (hS : MeasurableSet S) :
    Gpar α ε S = volume (qpar α ε ⁻¹' S ∩ Ioo 0 1) := by
  rw [Gpar, Measure.map_apply_of_aemeasurable (qpar_aemeas hα hε) hS,
    Measure.restrict_apply' measurableSet_Ioo]

lemma Gpar_nonneg (hα : 1 < α) (hε : 0 < ε) : Gpar α ε (Iio 0) = 0 := by
  rw [Gpar_apply hα hε measurableSet_Iio]
  have : qpar α ε ⁻¹' Iio 0 ∩ Ioo 0 1 = ∅ := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioo, mem_empty_iff_false,
      iff_false, not_and]
    intro h hu0 hu1
    have := Qp_pos hα hε (s := 1 - u) (by linarith) (by linarith)
    unfold qpar at h; linarith
  rw [this, measure_empty]

/-- `Ḡ(Q(s)) = s`. -/
theorem Gbar_Qp {s : ℝ} (hα : 1 < α) (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1) :
    WassUL.Gbar (Gpar α ε) (Qp α ε s) = s := by
  rw [WassUL.Gbar, measureReal_def, Gpar_apply hα hε measurableSet_Ioi]
  have hset : qpar α ε ⁻¹' Ioi (Qp α ε s) ∩ Ioo 0 1 = Ioo (1 - s) 1 := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
    unfold qpar
    constructor
    · rintro ⟨h, hu0, hu1⟩
      refine ⟨?_, hu1⟩
      by_contra hc; push Not at hc
      rcases hc.lt_or_eq with hc | hc
      · have := Qp_strictAnti hα hε hs (show s < 1 - u by linarith) (by linarith)
        linarith
      · rw [show 1 - u = s by linarith] at h; linarith
    · rintro ⟨hu0, hu1⟩
      exact ⟨Qp_strictAnti hα hε (by linarith) (by linarith) hs1, by linarith, hu1⟩
  rw [hset, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring


/-- the equation at `y ≥ Q(1)`, with `s = Ḡ(y)` -/
lemma eq_at {y : ℝ} (hα : 1 < α) (hε : 0 < ε) (hy : Qp α ε 1 ≤ y) :
    0 < WassUL.Gbar (Gpar α ε) y ∧ WassUL.Gbar (Gpar α ε) y ≤ 1 ∧
      Φ α (WassUL.Gbar (Gpar α ε) y) y = ε := by
  obtain ⟨s, hs, hs1, hsy⟩ := Qp_surj hα hε hy
  rw [← hsy, Gbar_Qp hα hε hs hs1]
  exact ⟨hs, hs1, (Qp_spec hα hε hs hs1).2⟩

/-- `ρ(y)/y^{1/α} → (α/(α-1)) ε^{1-1/α}` where `ρ(y) = y² Ḡ(y) − ε y`. -/
theorem rho_tendsto (hα : 1 < α) (hε : 0 < ε) :
    Tendsto (fun y => (y ^ 2 * WassUL.Gbar (Gpar α ε) y - ε * y) / y ^ (1 / α)) atTop
      (𝓝 (α / (α - 1) * ε ^ (1 - 1 / α))) := by
  have hα0 : 0 < α := by linarith
  have hb := one_sub_inv_pos hα
  set β := 1 / α with hβ
  set k := α / (α - 1) with hk
  have hk0 : 0 < k := div_pos hα0 (by linarith)
  set G := WassUL.Gbar (Gpar α ε) with hG
  -- error term
  set e : ℝ → ℝ := fun y => k * (ε + k) ^ (1 - β) * y ^ (-(1 - β)) + y ^ (-(α - 1)) / (α - 1)
    with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop hb).const_mul (k * (ε + k) ^ (1 - β))
    have h2 := (tendsto_rpow_neg_atTop (show 0 < α - 1 by linarith)).div_const (α - 1)
    have h3 := h1.add h2
    rw [mul_zero, zero_div, zero_add] at h3
    exact h3
  have hev : ∀ᶠ y in atTop, Qp α ε 1 ≤ y := eventually_ge_atTop _
  -- the identity for s y
  have hsy : ∀ᶠ y in atTop, |G y * y - ε| ≤ e y := by
    filter_upwards [hev] with y hy
    obtain ⟨hs, hs1, heq⟩ := eq_at hα hε hy
    have hy1 : 1 ≤ y := (Qp_ge_one hα hε one_pos le_rfl).trans hy
    have hy0 : 0 < y := by linarith
    unfold Φ at heq
    set s := G y
    have hpowA : 0 ≤ y ^ (1 - α) / (α - 1) := div_nonneg (Real.rpow_nonneg hy0.le _) (by linarith)
    have hs_le : s ^ (1 - β) ≤ 1 := Real.rpow_le_one hs.le hs1 hb.le
    have hsup : s ≤ (ε + k) / y := by
      rw [le_div_iff₀ hy0]
      have : k * s ^ (1 - β) ≤ k := mul_le_of_le_one_right hk0.le hs_le
      nlinarith
    have hsp : s ^ (1 - β) ≤ (ε + k) ^ (1 - β) * y ^ (-(1 - β)) := by
      calc s ^ (1 - β) ≤ ((ε + k) / y) ^ (1 - β) := Real.rpow_le_rpow hs.le hsup hb.le
        _ = (ε + k) ^ (1 - β) * y ^ (-(1 - β)) := by
          rw [Real.div_rpow (by positivity) hy0.le, Real.rpow_neg hy0.le, div_eq_mul_inv]
    have hyA : y ^ (1 - α) = y ^ (-(α - 1)) := by congr 1; ring
    have hkp : 0 ≤ k * s ^ (1 - β) := mul_nonneg hk0.le (Real.rpow_nonneg hs.le _)
    rw [abs_le]
    have hid : s * y - ε = k * s ^ (1 - β) - y ^ (1 - α) / (α - 1) := by
      rw [hk, hβ]; linarith
    rw [hid, he]; simp only
    rw [← hyA]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hsp hk0.le]
    · nlinarith [mul_le_mul_of_nonneg_left hsp hk0.le]
  have hsy_t : Tendsto (fun y => G y * y) atTop (𝓝 ε) := by
    have hlo : Tendsto (fun y => ε - e y) atTop (𝓝 ε) := by simpa using tendsto_const_nhds.sub he0
    have hhi : Tendsto (fun y => ε + e y) atTop (𝓝 ε) := by simpa using tendsto_const_nhds.add he0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hsy] with y hy; linarith [(abs_le.mp hy).1]
    · filter_upwards [hsy] with y hy; linarith [(abs_le.mp hy).2]
  -- the formula for ρ / y^β
  have hexp : 0 < α + β - 2 := by
    have := RMWassParts.pareto_exponent hα; rw [hβ]; linarith
  have hlim : Tendsto (fun y => k * (G y * y) ^ (1 - β) - y ^ (-(α + β - 2)) / (α - 1)) atTop
      (𝓝 (k * ε ^ (1 - β) - 0 / (α - 1))) :=
    ((hsy_t.rpow_const (Or.inr hb.le)).const_mul k).sub
      ((tendsto_rpow_neg_atTop hexp).div_const _)
  rw [zero_div, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with y hy
  obtain ⟨hs, hs1, heq⟩ := eq_at hα hε hy
  have hy1 : 1 ≤ y := (Qp_ge_one hα hε one_pos le_rfl).trans hy
  have hy0 : 0 < y := by linarith
  unfold Φ at heq
  rw [← hk, ← hβ] at heq
  rw [hG]
  generalize WassUL.Gbar (Gpar α ε) y = s at hs hs1 heq ⊢
  have hyb : 0 < y ^ β := Real.rpow_pos_of_pos hy0 _
  have e1 : (s * y) ^ (1 - β) = s ^ (1 - β) * y ^ (1 - β) := Real.mul_rpow hs.le hy0.le
  have e2 : y ^ (1 - β) * y ^ β = y := by
    rw [← Real.rpow_add hy0]; simp
  have e3 : y ^ (-(α + β - 2)) * y ^ β = y ^ (2 - α) := by
    rw [← Real.rpow_add hy0]; congr 1; ring
  have e4 : y ^ (2 - α) = y * y ^ (1 - α) := by
    rw [show (2 - α) = 1 + (1 - α) by ring, Real.rpow_add hy0, Real.rpow_one]
  have L1 : (s * y) ^ (1 - β) * y ^ β = s ^ (1 - β) * y := by rw [e1, mul_assoc, e2]
  have L2 : y ^ (-(α + β - 2)) * y ^ β = y * y ^ (1 - α) := by rw [e3, e4]
  rw [eq_div_iff hyb.ne']
  calc (k * (s * y) ^ (1 - β) - y ^ (-(α + β - 2)) / (α - 1)) * y ^ β
      = k * ((s * y) ^ (1 - β) * y ^ β) - (y ^ (-(α + β - 2)) * y ^ β) / (α - 1) := by ring
    _ = k * (s ^ (1 - β) * y) - (y * y ^ (1 - α)) / (α - 1) := by rw [L1, L2]
    _ = y ^ 2 * s - ε * y := by
        have : y * (s * y - k * s ^ (1 - β) + y ^ (1 - α) / (α - 1)) = y * ε := by rw [heq]
        linear_combination -this

/-- `TailHyp` for the standard Pareto benchmark, with envelopes `(1 ± δ) c y^{1/α}`. -/
theorem tailHyp_par {δ : ℝ} (hα : 1 < α) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ y0 : ℝ, WassUL.TailHyp (Gpar α ε) ε y0 ((1 + δ) * (α / (α - 1) * ε ^ (1 - 1 / α))) (1 / α)
      (fun y => (1 - δ) * (α / (α - 1) * ε ^ (1 - 1 / α)) * y ^ (1 / α))
      (fun y => (1 + δ) * (α / (α - 1) * ε ^ (1 - 1 / α)) * y ^ (1 / α)) := by
  have hα0 : 0 < α := by linarith
  set c := α / (α - 1) * ε ^ (1 - 1 / α) with hc
  have hc0 : 0 < c := mul_pos (div_pos hα0 (by linarith)) (Real.rpow_pos_of_pos hε _)
  have hlim := rho_tendsto hα hε
  rw [← hc] at hlim
  have hev := hlim.eventually (Metric.ball_mem_nhds c (show 0 < δ * c by positivity))
  obtain ⟨y1, hy1⟩ := eventually_atTop.mp hev
  set y0 := max (max y1 1) (Qp α ε 1) with hy0
  have hy01 : 1 ≤ y0 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨y0, ?_⟩
  have key : ∀ y ≥ y0, (1 - δ) * c * y ^ (1 / α) ≤ y ^ 2 * WassUL.Gbar (Gpar α ε) y - ε * y ∧
      y ^ 2 * WassUL.Gbar (Gpar α ε) y - ε * y ≤ (1 + δ) * c * y ^ (1 / α) := by
    intro y hy
    have h := hy1 y ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hy)
    simp only [Real.dist_eq, abs_lt] at h
    have hy0' : 0 < y := by linarith
    have hyb : 0 < y ^ (1 / α) := Real.rpow_pos_of_pos hy0' _
    obtain ⟨h1, h2⟩ := h
    rw [lt_sub_iff_add_lt, sub_lt_iff_lt_add] at *
    constructor
    · have : (c - δ * c) < (y ^ 2 * WassUL.Gbar (Gpar α ε) y - ε * y) / y ^ (1 / α) := by linarith
      rw [lt_div_iff₀ hyb] at this; nlinarith
    · have : (y ^ 2 * WassUL.Gbar (Gpar α ε) y - ε * y) / y ^ (1 / α) < δ * c + c := by linarith
      rw [div_lt_iff₀ hyb] at this; nlinarith
  have hGy : ∀ y ≥ y0, WassUL.Gbar (Gpar α ε) y
      = ε / y + (y ^ 2 * WassUL.Gbar (Gpar α ε) y - ε * y) / y ^ 2 := by
    intro y hy
    have hy0' : 0 < y := by linarith
    field_simp; ring
  refine
    { nonneg := Gpar_nonneg hα hε
      eps_pos := hε
      y0_ge := hy01
      K_nonneg := by positivity
      gam_lt := by rw [div_lt_one hα0]; exact hα
      lower := fun y hy => ?_
      upper := fun y hy => ?_
      lo_nonneg := fun y hy => ?_
      hi_mono := ?_
      hi_bound := fun y hy => le_rfl }
  · rw [hGy y hy]
    have hy0' : 0 < y := by linarith
    have := (key y hy).1
    gcongr
  · rw [hGy y hy]
    have hy0' : 0 < y := by linarith
    have := (key y hy).2
    gcongr
  · have hy0' : 0 < y := by linarith
    have : 0 ≤ 1 - δ := by linarith
    positivity
  · intro u hu v hv huv
    simp only [mem_Ici] at hu hv
    have : u ^ (1 / α) ≤ v ^ (1 / α) := Real.rpow_le_rpow (by linarith) huv (by positivity)
    have : 0 ≤ (1 + δ) * c := by positivity
    simp only; nlinarith


lemma pow_div_rpow {a t β : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    a ^ 2 * (t / a) ^ β = a ^ (2 - β) * t ^ β := by
  rw [Real.div_rpow ht ha.le, Real.rpow_sub ha, Real.rpow_two]; field_simp

/-- **rm:wass:thm (b), standard Pareto benchmark** `F̄₀(x) = x^{-α}`, `x ≥ 1`, `α > 1`:
for every `ε > 0` and `θ ∈ (0,1)`, `D(θ,t) < 0` for all large `t`. -/
theorem wass_b_pareto_std (hα : 1 < α) (hε : 0 < ε) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ t in atTop, WassA.Dfun (Gpar α ε) θ t < 0 := by
  have hα0 : 0 < α := by linarith
  set β := 1 / α with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := by rw [hβ, div_lt_one hα0]; exact hα
  set a := θ with ha
  set b := 1 - θ with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  set m := a ^ (2 - β) + b ^ (2 - β) with hm
  have hm1 : m < 1 := RMWassParts.pow_sum_lt_one hθ0 hθ1 hβ1
  have hm0 : 0 < m := by positivity
  set δ := (1 - m) / (2 * (1 + m)) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; apply div_pos <;> linarith
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by linarith)]; linarith
  set g := (1 - δ) - (1 + δ) * m with hg
  have hg0 : 0 < g := by
    have h1m : 0 < 1 + m := by linarith
    have : δ * (1 + m) = (1 - m) / 2 := by rw [hδ]; field_simp
    have e : g = (1 - m) - δ * (1 + m) := by rw [hg]; ring
    rw [e, this]; linarith
  set c := α / (α - 1) * ε ^ (1 - 1 / α) with hc
  have hc0 : 0 < c := mul_pos (div_pos hα0 (by linarith)) (Real.rpow_pos_of_pos hε _)
  obtain ⟨y0, h⟩ := tailHyp_par hα hε hδ0 hδ1
  rw [← hc, ← hβ] at h
  obtain ⟨C, hC⟩ := WassUL.D_upper h hθ0 hθ1
  set A := 2 * a * b * ε ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have hlog := (isLittleO_log_rpow_atTop hβ0).bound (show 0 < g * c / (2 * A) by positivity)
  have hpow : ∀ᶠ t in atTop, 2 * |C| / (g * c) < t ^ β :=
    (tendsto_rpow_atTop hβ0).eventually_gt_atTop _
  filter_upwards [hC, hlog, hpow, eventually_gt_atTop 1] with t ht hl hp ht1
  have ht0 : 0 < t := by linarith
  have htb : 0 < t ^ β := Real.rpow_pos_of_pos ht0 _
  rw [show a ^ 2 * ((1 + δ) * c * (t / a) ^ β) = (1 + δ) * c * (a ^ 2 * (t / a) ^ β) by ring,
    show (1 - a) ^ 2 * ((1 + δ) * c * (t / (1 - a)) ^ β)
      = (1 + δ) * c * (b ^ 2 * (t / b) ^ β) by rw [hb]; ring,
    pow_div_rpow hθ0 ht0.le, pow_div_rpow hb0 ht0.le] at ht
  have hl' : log t ≤ g * c / (2 * A) * t ^ β := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htb] at hl
    exact (le_abs_self _).trans hl
  have hAl : A * log t ≤ g * c / 2 * t ^ β := by
    have := mul_le_mul_of_nonneg_left hl' hA0.le
    calc A * log t ≤ A * (g * c / (2 * A) * t ^ β) := this
      _ = g * c / 2 * t ^ β := by field_simp
  have hCp : |C| < g * c / 2 * t ^ β := by
    rw [div_lt_iff₀ (by positivity)] at hp; linarith
  have hrhs : 2 * a * (1 - a) * ε ^ 2 * log t + (1 + δ) * c * (a ^ (2 - β) * t ^ β)
      + (1 + δ) * c * (b ^ (2 - β) * t ^ β) - (1 - δ) * c * t ^ β + C
      = A * log t - g * c * t ^ β + C := by
    rw [hA, hg, hm, hb]; ring
  rw [hrhs] at ht
  have : t ^ 2 * WassA.Dfun (Gpar α ε) θ t < 0 := by
    unfold WassA.Dfun; unfold WassUL.Gbar at ht
    linarith [le_abs_self C]
  by_contra hD; push Not at hD
  have := mul_nonneg (sq_nonneg t) hD
  linarith


/-! ### General scale `x_m` -/

/-- quantile of `G_ε` for the Pareto law with scale `xm`: `xm · qpar α (ε/xm)`. -/
noncomputable def qparx (α xm ε u : ℝ) : ℝ := xm * qpar α (ε / xm) u

theorem qparx_solves {xm u : ℝ} (hα : 1 < α) (hxm : 0 < xm) (hε : 0 < ε) (h0 : 0 ≤ u) (h1 : u < 1) :
    ∫ v in u..1, max (qparx α xm ε u - xm * (1 - v) ^ (-(1 / α))) 0 = ε :=
  WassScale.root_scale (F := fun v => (1 - v) ^ (-(1 / α))) hxm
    (qpar_solves hα (div_pos hε hxm) h0 h1)

theorem qparx_unique {xm u q : ℝ} (hα : 1 < α) (hxm : 0 < xm) (hε : 0 < ε) (h0 : 0 ≤ u)
    (h1 : u < 1) (hq : ∫ v in u..1, max (q - xm * (1 - v) ^ (-(1 / α))) 0 = ε) :
    q = qparx α xm ε u := by
  have hq' : ∫ v in u..1, max (q - xm * (1 - v) ^ (-(1 / α))) 0 = (ε / xm) / (1 / xm) := by
    rw [hq]; field_simp
  have h2 := WassScale.root_scale (F := fun v => xm * (1 - v) ^ (-(1 / α)))
    (show 0 < 1 / xm by positivity) hq'
  have e : ∀ v, 1 / xm * (xm * (1 - v) ^ (-(1 / α))) = (1 - v) ^ (-(1 / α)) := by
    intro v; field_simp
  simp_rw [e] at h2
  have := qpar_unique hα (div_pos hε hxm) h0 h1 h2
  unfold qparx; rw [← this]; field_simp

/-- `G_ε` for the Pareto law with scale `xm`. -/
noncomputable def Gparx (α xm ε : ℝ) : Measure ℝ := (Gpar α (ε / xm)).map (fun y => xm * y)

instance (α xm ε : ℝ) : IsProbabilityMeasure (Gparx α xm ε) := by unfold Gparx; infer_instance

/-- `Gparx` is the law whose quantile function is `qparx`. -/
theorem Gparx_eq {xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) (hε : 0 < ε) :
    Gparx α xm ε = (volume.restrict (Ioo (0:ℝ) 1)).map (qparx α xm ε) := by
  unfold Gparx Gpar
  have hg : Measurable (fun y : ℝ => xm * y) := measurable_const.mul measurable_id
  rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (qpar_aemeas hα (div_pos hε hxm))]
  rfl

/-- **rm:wass:thm (b), Pareto.** For every `θ ∈ (0,1)`: `D(θ,t) < 0` for all large `t`. -/
theorem wass_b_pareto {xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) (hε : 0 < ε) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) : ∀ᶠ t in atTop, WassA.Dfun (Gparx α xm ε) θ t < 0 :=
  WassScale.eventually_scale hxm (wass_b_pareto_std hα (div_pos hε hxm) hθ0 hθ1)

/-- **rm:wass:thm (b), Pareto:** WUVS fails for every `ε > 0`. -/
theorem wass_b_pareto_not_wuvs {xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) (hε : 0 < ε) :
    ¬ WassScale.WUVS (Gparx α xm ε) :=
  WassScale.not_wuvs_of_eventually (by norm_num : (0:ℝ) < 1 / 2) (by norm_num)
    (wass_b_pareto hα hxm hε (by norm_num) (by norm_num))

end WassPareto

#print axioms WassPareto.wass_b_pareto
#print axioms WassPareto.wass_b_pareto_not_wuvs
#print axioms WassPareto.qparx_solves
#print axioms WassPareto.qparx_unique
#print axioms WassPareto.Gparx_eq
