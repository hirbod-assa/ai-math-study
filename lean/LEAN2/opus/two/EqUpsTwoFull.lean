/-
eq:ups:two (theorem "two agents with constant wealth"), bundled statement (opus worker).

Modelling (see EqUpsTwoLayer for the definitions):
* `(Ω, P)` a probability space; ER for constant wealth = a measurable `U` with law uniform on
  `[0,1]` (`ER P`); `x > 0` the constant total wealth.
* allocation `(Y1, Y2)`: measurable, `Y1, Y2 ≥ 0`, `Y1 + Y2 = x` pointwise (`IsAlloc`).
* weighting function `w`: nondecreasing on `[0,1]`, maps `[0,1]` into `[0,1]`, `w 0 = 0`,
  `w 1 = 1` (`IsWeighting`, haiku definition, unchanged); `ρ_w(Y) = ∫_0^∞ w(P(Y > t)) dt`
  (`rho`, haiku definition, unchanged); distortion agents use `rho w_i P`, RDU agents use
  `rduU w_i u_i P Y = ρ_{w_i}(u_i(Y))`.
* `UPS(x)`: `equpsSet` (haiku definition, unchanged) for distortion agents, `rduSet` for RDU
  agents; `K(x) = UPS(x) - ℝ²₊`: `KSet`; Pareto optimality `IsPO`; `λ`-optimality `IsLamOpt`
  (with `λ ∈ ℝ²₊ \ {0}` written `0 ≤ l1`, `0 ≤ l2`, `l1 ≠ 0 ∨ l2 ≠ 0`); jackpot `IsJackpot`;
  `S_Y = surv P Y`; `M_λ = Mlam`, `M^(1) = Mone`, `M^(2) = Mtwo`.
* "a.e. `t ∈ [0,x)`" is `∀ᵐ t ∂(volume.restrict (Ico 0 x))`.
-/
import EqUpsTwoPareto
open MeasureTheory Set Filter
open scoped Pointwise

namespace EqUpsTwoOpus
open EqUpsTwo

theorem eq_ups_two_full {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hER : ER P) {x : ℝ} (hx : 0 < x) :
    -- (a) distortion agents, arbitrary weighting functions
    (∀ w1 w2 : ℝ → ℝ, IsWeighting w1 → IsWeighting w2 →
      equpsSet P x w1 w2 = x • convexHull ℝ ((fun s => (w1 s, w2 (1 - s))) '' Icc (0:ℝ) 1) ∧
        Convex ℝ (equpsSet P x w1 w2)) ∧
    -- (b) RDU agents, concave increasing continuous utilities with u_i(0) = 0
    (∀ w1 w2 u1 u2 : ℝ → ℝ, IsWeighting w1 → IsWeighting w2 →
      ConcaveOn ℝ (Ici 0) u1 → MonotoneOn u1 (Ici 0) → ContinuousOn u1 (Ici 0) → u1 0 = 0 →
      ConcaveOn ℝ (Ici 0) u2 → MonotoneOn u2 (Ici 0) → ContinuousOn u2 (Ici 0) → u2 0 = 0 →
      Convex ℝ (KSet (rduSet P x w1 w2 u1 u2)) ∧
        ∀ Y1 Y2 : Ω → ℝ, IsPO (rduU w1 u1 P) (rduU w2 u2 P) x Y1 Y2 →
          ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ (l1 ≠ 0 ∨ l2 ≠ 0) ∧
            IsLamOpt (rduU w1 u1 P) (rduU w2 u2 P) x l1 l2 Y1 Y2) ∧
    -- (c) distortion agents, continuous weighting functions
    (∀ w1 w2 : ℝ → ℝ, IsWeighting w1 → IsWeighting w2 →
      ContinuousOn w1 (Icc 0 1) → ContinuousOn w2 (Icc 0 1) →
      (∀ Y1 Y2 : Ω → ℝ, IsAlloc x Y1 Y2 →
        (IsPO (rho w1 P) (rho w2 P) x Y1 Y2 ↔
          (∃ l1 l2 : ℝ, 0 < l1 ∧ 0 < l2 ∧
              ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ Mlam w1 w2 l1 l2) ∨
          (∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ Mone w1 w2) ∨
          (∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ Mtwo w1 w2))) ∧
      (∀ Y1 Y2 : Ω → ℝ, IsAlloc x Y1 Y2 →
        (IsJackpot P x Y1 Y2 ↔ ∀ t ∈ Ico (0:ℝ) x, surv P Y1 t = surv P Y1 0)) ∧
      ((∃ Y1 Y2 : Ω → ℝ, IsPO (rho w1 P) (rho w2 P) x Y1 Y2 ∧ ¬ IsJackpot P x Y1 Y2) ↔
        (∃ l1 l2 : ℝ, 0 < l1 ∧ 0 < l2 ∧
            ∃ s ∈ Mlam w1 w2 l1 l2, ∃ s' ∈ Mlam w1 w2 l1 l2, s ≠ s') ∨
        (∃ s ∈ Mone w1 w2, ∃ s' ∈ Mone w1 w2, s ≠ s') ∨
        (∃ s ∈ Mtwo w1 w2, ∃ s' ∈ Mtwo w1 w2, s ≠ s'))) := by
  refine ⟨fun w1 w2 hw1 hw2 => part_a P hER hx hw1 hw2, ?_, ?_⟩
  · intro w1 w2 u1 u2 hw1 hw2 hu1c hu1m _ hu10 hu2c hu2m _ hu20
    exact part_b P hER hx hw1 hw2 hu1c hu1m hu10 hu2c hu2m hu20
  · intro w1 w2 hw1 hw2 hc1 hc2
    exact ⟨fun Y1 Y2 hA => po_iff P hER hx hw1 hw2 hc1 hc2 hA,
      fun Y1 Y2 hA => jackpot_iff P hx hA,
      nonjackpot_iff P hER hx hw1 hw2 hc1 hc2⟩

/-- The H-RDU remark of (b): two agents with a common concave nondecreasing utility `u`,
`u(0) = 0`, and a common weighting function (no shape condition on `w`, any `x > 0`,
in particular `x > x0`). -/
theorem eq_ups_two_HRDU {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hER : ER P) {x : ℝ} (hx : 0 < x) {w u : ℝ → ℝ} (hw : IsWeighting w)
    (huc : ConcaveOn ℝ (Ici 0) u) (hum : MonotoneOn u (Ici 0)) (hu0 : u 0 = 0) :
    Convex ℝ (KSet (rduSet P x w w u u)) ∧
      ∀ Y1 Y2 : Ω → ℝ, IsPO (rduU w u P) (rduU w u P) x Y1 Y2 →
        ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ (l1 ≠ 0 ∨ l2 ≠ 0) ∧
          IsLamOpt (rduU w u P) (rduU w u P) x l1 l2 Y1 Y2 :=
  part_b P hER hx hw hw huc hum hu0 huc hum hu0

#print axioms eq_ups_two_full
#print axioms eq_ups_two_HRDU

end EqUpsTwoOpus
