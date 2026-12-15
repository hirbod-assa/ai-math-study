import RmMainIf

/-!
# rm:prud:main and rm:prud:reform (rm.tex lines 20 and 28)

Setting (as in `RmPrudQ`, opus/rm_prudex/rm_prud_ex_full2.lean, imported unchanged): `P` a probability
measure with `EqAtomless.Atomless P`; `L^∞` = everywhere-bounded measurable functions (`Bdd`);
`X ≤_3 Y` = `Le3U P X Y` (utility definition: `E u(X) ≤ E u(Y)` for `u` three times differentiable
with `u', u'', u''' ≥ 0`); `ρ : (Ω → ℝ) → ℝ`, properties asked on `Bdd` variables only.
Definitions `CondS`, `Cons3`, `Subgrad`, `IsSimple`, `supp`, `ConvexOnSupp`, `CondH`, `CondC`:
RmMainBasic.lean.

* `rm_prud_main_a_to_c` : (S) + `≤_3`-consistent ⇒ (c).  (Atomlessness not needed.)
* `rm_prud_main_c_to_b` : (c) ⇒ (H).
* `rm_prud_main_b_to_a` : (H) ⇒ `≤_3`-consistent (law invariance, monotonicity, cash additivity,
  atomless; convexity not needed).
* `rm_prud_main_full`   : under (S) on an atomless space, (a) ⇔ (b), (b) ⇔ (c), (a) ⇔ (c).
* `rm_prud_reform`      : law-invariant, monotone, cash-additive `ρ` on an atomless space:
  (H) ⇔ (convex ∧ `≤_3`-consistent).
-/

open MeasureTheory RmPrudP2 RmPrudQ

noncomputable section
namespace RmMain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- (a) ⇒ (c) -/
theorem rm_prud_main_a_to_c {ρ : (Ω → ℝ) → ℝ} (hS : CondS P ρ) (ha : Cons3 P ρ) : CondC P ρ :=
  cons_to_C hS ha

/-- (c) ⇒ (b) -/
theorem rm_prud_main_c_to_b {ρ : (Ω → ℝ) → ℝ} (hC : CondC P ρ) : CondH P ρ := fun X hX => by
  obtain ⟨φ, -, -, hφ, hs⟩ := hC X hX
  exact ⟨φ, hφ, hs⟩

/-- (b) ⇒ (a) -/
theorem rm_prud_main_b_to_a {ρ : (Ω → ℝ) → ℝ} (hat : EqAtomless.Atomless P) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) (hH : CondH P ρ) : Cons3 P ρ :=
  H_to_cons hat hl hm hc hH

/-- **Theorem rm:prud:main.** Under (S) on an atomless space: (a) `ρ` is `≤_3`-consistent ⇔ (b) (H)
⇔ (c) every simple `X` has a non-negative, non-decreasing, convex profile `φ` on `supp X` with
`φ(X) ∈ ∂ρ(X)`. -/
theorem rm_prud_main_full {ρ : (Ω → ℝ) → ℝ} (hat : EqAtomless.Atomless P) (hS : CondS P ρ) :
    (Cons3 P ρ ↔ CondH P ρ) ∧ (CondH P ρ ↔ CondC P ρ) ∧ (Cons3 P ρ ↔ CondC P ρ) := by
  obtain ⟨hl, hcv, hm, hc⟩ := hS
  have ab : Cons3 P ρ → CondH P ρ := fun h =>
    rm_prud_main_c_to_b (rm_prud_main_a_to_c ⟨hl, hcv, hm, hc⟩ h)
  have ba : CondH P ρ → Cons3 P ρ := rm_prud_main_b_to_a hat hl hm hc
  have ac : Cons3 P ρ → CondC P ρ := rm_prud_main_a_to_c ⟨hl, hcv, hm, hc⟩
  have cb : CondC P ρ → CondH P ρ := rm_prud_main_c_to_b
  exact ⟨⟨ab, ba⟩, ⟨fun h => ac (ba h), cb⟩, ⟨ac, fun h => ba (cb h)⟩⟩

/-- **Theorem rm:prud:reform.** For law-invariant, monotone, cash-additive `ρ` on an atomless space
(convexity not assumed): (H) ⇔ (`ρ` convex and `≤_3`-consistent). -/
theorem rm_prud_reform {ρ : (Ω → ℝ) → ℝ} (hat : EqAtomless.Atomless P) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) : CondH P ρ ↔ (ConvexRM ρ ∧ Cons3 P ρ) := by
  constructor
  · intro hH
    exact ⟨H_convex hm hc hH, H_to_cons hat hl hm hc hH⟩
  · rintro ⟨hcv, hcons⟩
    exact rm_prud_main_c_to_b (rm_prud_main_a_to_c ⟨hl, hcv, hm, hc⟩ hcons)

end RmMain
end

#print axioms RmMain.rm_prud_main_a_to_c
#print axioms RmMain.rm_prud_main_c_to_b
#print axioms RmMain.rm_prud_main_b_to_a
#print axioms RmMain.rm_prud_main_full
#print axioms RmMain.rm_prud_reform
#print axioms RmMain.H_convex
