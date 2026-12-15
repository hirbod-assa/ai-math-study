/-
# WassExpLam — `F_0 = Exp(λ)`: scaling, and the necessity half of the final sentence of rm:wass:thm

(a) Content.
* Scaling statement of Lemma rmP:wass:exp: for `F_0 = Exp(λ)` (`F_0^{-1}(u) = -log(1-u)/λ`) the
  quantile of `G_ε` at level `u` is `qexp (λε) u / λ` (`qexpl_solves`, `qexpl_unique`), so `G_ε` is the
  law of `Y/λ` with `Y ~` the worst-case law for `Exp(1)` and radius `λε` (`Gexpl`, `Gexpl_eq`).
* `wass_a_lam`: for `0 < ε < 1/λ` and every `θ ∈ (0,1)`, `D(θ,t) < 0` for all large `t`.
* `hence_necessity`: for `0 < ε < 1/λ`, `G_ε` is not WUVS. This is the "only radii in `[1/λ,∞)`"
  half of the final sentence ("the radii for which `G_ε` is WUVS are exactly `[1/λ,∞)`").
The other half (every `ε ≥ 1/λ` gives WUVS) needs part (c); see WassC.

(b) Definitions. `Gexpl λ ε = (Gexp (λε)).map (· / λ)` (written `(1/λ) * ·`).

(c) Differences. None.
-/
import WassScale

open MeasureTheory Set Real Filter

namespace WassExpLam

/-- quantile of `G_ε` for `Exp(λ)` -/
noncomputable def qexpl (lam ε u : ℝ) : ℝ := 1 / lam * WassExp.qexp (lam * ε) u

theorem qexpl_solves {lam ε u : ℝ} (hl : 0 < lam) (hε : 0 < ε) (h0 : 0 ≤ u) (h1 : u < 1) :
    ∫ v in u..1, max (qexpl lam ε u - 1 / lam * (-log (1 - v))) 0 = ε := by
  have h := WassExp.qexp_solves (ε := lam * ε) (by positivity) h0 h1
  have h' : ∫ v in u..1, max (WassExp.qexp (lam * ε) u - (-log (1 - v))) 0 = ε / (1 / lam) := by
    rw [h]; field_simp
  exact WassScale.root_scale (F := fun v => -log (1 - v)) (by positivity) h'

theorem qexpl_unique {lam ε u q : ℝ} (hl : 0 < lam) (hε : 0 < ε) (h0 : 0 ≤ u) (h1 : u < 1)
    (hq : ∫ v in u..1, max (q - 1 / lam * (-log (1 - v))) 0 = ε) : q = qexpl lam ε u := by
  have hq' : ∫ v in u..1, max (q - 1 / lam * (-log (1 - v))) 0 = (lam * ε) / lam := by
    rw [hq]; field_simp
  have h2 := WassScale.root_scale (F := fun v => 1 / lam * (-log (1 - v))) hl hq'
  have e : ∀ v, lam * (1 / lam * (-log (1 - v))) = -log (1 - v) := by intro v; field_simp
  simp_rw [e] at h2
  have := WassExp.qexp_unique (by positivity) h0 h1 h2
  unfold qexpl; rw [← this]; field_simp

/-- `G_ε` for `Exp(λ)`. -/
noncomputable def Gexpl (lam ε : ℝ) : Measure ℝ := (WassExp.Gexp (lam * ε)).map (fun y => 1 / lam * y)

instance (lam ε : ℝ) : IsProbabilityMeasure (Gexpl lam ε) := by unfold Gexpl; infer_instance

theorem Gexpl_eq (lam ε : ℝ) :
    Gexpl lam ε = (volume.restrict (Ioo (0:ℝ) 1)).map (qexpl lam ε) := by
  unfold Gexpl WassExp.Gexp
  have hg : Measurable (fun y : ℝ => 1 / lam * y) := measurable_const.mul measurable_id
  rw [Measure.map_map hg (WassExp.qexp_meas _)]
  rfl

theorem wass_a_lam {lam ε θ : ℝ} (hl : 0 < lam) (hε : 0 < ε) (hε1 : ε < 1 / lam)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) : ∀ᶠ t in atTop, WassA.Dfun (Gexpl lam ε) θ t < 0 := by
  have h1 : lam * ε < 1 := by rw [lt_div_iff₀ hl] at hε1; linarith
  exact WassScale.eventually_scale (by positivity) (WassA.wass_a (by positivity) h1 hθ0 hθ1)

/-- **Final sentence of rm:wass:thm, necessity half:** for `ε < 1/λ`, `G_ε` is not WUVS. -/
theorem hence_necessity {lam ε : ℝ} (hl : 0 < lam) (hε : 0 < ε) (hε1 : ε < 1 / lam) :
    ¬ WassScale.WUVS (Gexpl lam ε) :=
  WassScale.not_wuvs_of_eventually (by norm_num : (0:ℝ) < 1 / 2) (by norm_num)
    (wass_a_lam hl hε hε1 (by norm_num) (by norm_num))

end WassExpLam

#print axioms WassExpLam.qexpl_solves
#print axioms WassExpLam.qexpl_unique
#print axioms WassExpLam.Gexpl_eq
#print axioms WassExpLam.hence_necessity
