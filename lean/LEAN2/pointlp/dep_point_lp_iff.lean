/-
dep:point:lp (Proposition, APPROACH/claims/dep.tex l.180-182; proof APPROACH/proofs/dep.tex Part C;
reading of the "iff" at l.3178): the two halves combined.

(a) Statement in words. Let p ≥ 1. Every mean-zero f ∈ L^p admits a pair g =d g' (any probability space,
any dependence) with g - g' =d f and g ∈ L^q if and only if q ≤ p - 1; for q > p - 1 there is f, bounded
below, for which no such pair exists on any space.

(b) Lean. `lp_iff`: for p ≥ 1 and every real q, "for every law μ of a mean-zero f ∈ L^p there are a
probability space (Ω : Type, P) and measurable g, g' with P.map g = P.map g', P.map (g - g') = μ and
InLq q P g" holds iff q ≤ p - 1. `InLq q P g` = (0 < q → Integrable (|g|^q) P): the document's
"g ∈ L^q, and for q ≤ 0 no integrability is required". The forward direction is `DepPointLp.lp_fail`
(codex2/B/dep_point_lp.lean, whose counterexample is also bounded below: μ(Iio (-1)) = 0, restated in
`lp_fail_bounded`); the backward direction is `DepPointLpExist.lp_exist_le`
(pointlp/dep_point_lp_exist.lean). L^p, mean, law: `Integrable (|x|^p) μ`, `Integrable id μ ∧ ∫ x dμ = 0`,
`Measure.map`, exactly as in `lp_fail`.

(c) Differences. "Any space" ranges over probability spaces on types in `Type` (universe 0), as in
`lp_fail`. Otherwise none beyond those listed in the two source files.

Build (module chain): the two source files are compiled to pointlp/lib/dep_point_lp.olean and
pointlp/lib/dep_point_lp_exist.olean; this file is checked with LEAN_PATH=pointlp/lib.
-/
import dep_point_lp
import dep_point_lp_exist

open MeasureTheory Set

namespace DepPointLpIff
open DepPointLp DepPointLpExist

/-- **Proposition dep:point:lp** (both halves). -/
theorem lp_iff {p q : ℝ} (hp : 1 ≤ p) :
    (∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x => x) μ → ∫ x, x ∂μ = 0 →
      Integrable (fun x => |x| ^ p) μ →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (g g' : Ω → ℝ),
        IsProbabilityMeasure P ∧ Measurable g ∧ Measurable g' ∧
        P.map g = P.map g' ∧ P.map (fun ω => g ω - g' ω) = μ ∧ InLq q P g) ↔ q ≤ p - 1 := by
  constructor
  · intro h
    by_contra hq
    have hq' : p - 1 < q := lt_of_not_ge hq
    obtain ⟨μ, hμ, hi, hm, hpi, -, hno⟩ := lp_fail hp hq'
    obtain ⟨Ω, inst, P, g, g', hP, hg, hg', hl, hd, hL⟩ := h μ hμ hi hm hpi
    exact @hno Ω inst P hP g g' hg hg' hl hd (hL (by linarith))
  · intro hq μ hμ hi hm hpi
    obtain ⟨Ω, inst, P, g, g', hP, hg, hg', hl, hd, hL, -⟩ := lp_exist_le hp hq μ hi hm hpi
    exact ⟨Ω, inst, P, g, g', hP, hg, hg', hl, hd, hL⟩

/-- the failure half with "bounded below" kept (re-export of `lp_fail`) -/
theorem lp_fail_bounded {p q : ℝ} (hp : 1 ≤ p) (hq : p - 1 < q) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable (fun x => x) μ ∧ ∫ x, x ∂μ = 0 ∧
      Integrable (fun x => |x| ^ p) μ ∧ μ (Iio (-1)) = 0 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g g' : Ω → ℝ),
        Measurable g → Measurable g' → P.map g = P.map g' → P.map (fun ω => g ω - g' ω) = μ →
        ¬ Integrable (fun ω => |g ω| ^ q) P :=
  lp_fail hp hq

end DepPointLpIff

#print axioms DepPointLpIff.lp_iff
#print axioms DepPointLpIff.lp_fail_bounded
