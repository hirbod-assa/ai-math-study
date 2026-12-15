/-
JnBridge (opus/jn, 12 Dec 2026): for constant wealth, assumption ER of eq.tex (a random variable
`U` uniform on `[0,1]`; independence from a constant `X` is automatic) is equivalent to `P`
atomless (eq.tex l.28: "for constant X the two are equivalent").

* `ER μ` is EqUpsRedOpus.ER (opus/red): `∃ U measurable, μ.map U = Lebesgue on [0,1]`;
* `EqAtomless.Atomless μ` (codex2/A, used by opus/stack): every event of positive probability
  contains an event of strictly smaller positive probability.
Atomless ⇒ uniform: AtomlessUniform.exists_uniform (wave5/B, copied unchanged);
uniform ⇒ atomless: EqUniformLaw.atomless_of_uniform (codex2/A, copied unchanged).
The laws on `(0,1)` and `[0,1]` agree (`Ioo_ae_eq_Icc`).
-/
import RedBase
import AtomlessUniform

open MeasureTheory Set

namespace JnBridge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ER_of_atomless (ha : EqAtomless.Atomless μ) : EqUpsRedOpus.ER μ := by
  obtain ⟨W, hW, hmap⟩ := AtomlessUniform.exists_uniform ha
  exact ⟨W, hW, hmap.trans (Measure.restrict_congr_set Ioo_ae_eq_Icc)⟩

theorem atomless_of_ER (h : EqUpsRedOpus.ER μ) : EqAtomless.Atomless μ := by
  obtain ⟨U, hU, hmap⟩ := h
  exact EqUniformLaw.atomless_of_uniform U hU
    (hmap.trans (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm)

theorem ER_iff_atomless : EqUpsRedOpus.ER μ ↔ EqAtomless.Atomless μ :=
  ⟨atomless_of_ER, ER_of_atomless⟩

end JnBridge

#print axioms JnBridge.ER_iff_atomless
