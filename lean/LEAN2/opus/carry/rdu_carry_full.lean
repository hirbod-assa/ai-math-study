/-
rdu:carry — bundle of all four parts (opus/carry, 12 Dec 2026).

Theorem (document, label rdu:carry): Let `T ∈ {T_min, T_max, T_min ∪ T_max}`. The known results for AC
remain true with "AC" replaced by "in T":
 (a) affinity, (b) independence, (c) bookmaking, (d) convexity.

`k : Kind` selects `T` (`.min`, `.max`, `.both`).  For real outcomes with the usual order the classes
`TK k realR` are literally `Tmin`, `Tmax`, `Tmin ∪ Tmax` of the checked file RduFiniteAdd.lean
(`TK_min_real`, `TK_max_real`, `TK_both_real`, all `rfl`).  For general outcomes, `TK k R` uses the
preference order `R` on outcomes, as the document prescribes.

Generality: every part is over an arbitrary measurable state space `Ω` (finite or infinite) with
bounded measurable acts; (b) and (d) are over an arbitrary mixture space of outcomes; probabilities are
finitely additive (`Probability`), `E_P` is `Represents P I` (rdu_thmB, checked).
(a) `carry_a` and (c) `carry_c` are the checked theorems of rdu_carry.lean (codex2/C, unedited copy),
specialised here to the three classes; (b) `carry_b` (CarryB*.lean) and (d) `carry_d` (CarryD.lean) are new.
No published theorem enters as a hypothesis: the AC convexity theorem used by the document's proof of (d)
is replaced by a direct proof (`concave_of_twoCell`), and the mixture-space step of (b) is proved
(`strict_mix`, `MP`, `range_exists`, gluing in CarryB.lean).
-/
import CarryB

noncomputable section

open Set RduThmB LPDEA.D448

namespace RduCarry

/-- **rdu:carry, all parts**, for `T = TK k`. -/
theorem rdu_carry_full {Ω : Type*} [MeasurableSpace Ω] {C : Type*} [MixSpace C] (k : Kind) :
    -- (a) affinity (outcomes ℝ)
    (∀ (D : Set (Act Ω)) (I : Act Ω → ℝ) (c : ℝ), Convex ℝ D → constant Ω c ∈ interior D →
      AffineAlong (TK k realR) D I → (ContinuousOn I D ∨ MonotoneOnActs D I) →
      AffineAlong (fun _ _ => True) D I) ∧
    -- (b) independence (outcomes in the mixture space `C`)
    (Nonempty Ω → ∀ (R : C → C → Prop) (pref : (Ω → C) → (Ω → C) → Prop), WeakOrd R →
      (∀ x y, pref (cst Ω x) (cst Ω y) ↔ R x y) → (IndepAxioms k R pref ↔ SEU R pref)) ∧
    -- (c) bookmaking (outcomes ℝ, usual order)
    (∀ pref : Act Ω → Act Ω → Prop,
      (∃ (P : Probability Ω) (I : Act Ω → ℝ), Represents P I ∧ ∀ X Y, pref X Y ↔ I Y ≤ I X) ↔
        Bookmaking (TK k realR) pref) ∧
    -- (d) convexity (outcomes in the mixture space `C`, nondegenerate expected utility)
    (∀ (P : Probability Ω) (I : Act Ω → ℝ) (U : C → ℝ), Represents P I → MixCont U → NonDeg P →
      (ConvexP (IsAct (Ru U)) (seuPref I U) ↔ ConcaveU U) ∧
      (TConvexP (TK k (Ru U)) (IsAct (Ru U)) (seuPref I U) ↔ ConcaveU U)) := by
  refine ⟨fun D I c hD hc haff hreg => carry_a (tcl_TK k) hD hc haff hreg,
    fun hne R pref hR hpR => ?_, fun pref => carry_c (tcl_TK k) pref,
    fun P I U hI hU hnd => carry_d P I hI U hU hnd k⟩
  haveI := hne
  exact carry_b k R hR pref hpR

/-- The three classes of the statement, for real outcomes, are the original ones. -/
theorem classes_real {Ω : Type*} :
    TK (Ω := Ω) .min realR = Tmin ∧ TK (Ω := Ω) .max realR = Tmax ∧
      TK (Ω := Ω) .both realR = fun X Y => Tmin X Y ∨ Tmax X Y :=
  ⟨rfl, rfl, rfl⟩

/-- Sanity: the mixture-space axioms are satisfiable (every real vector space, e.g. `ℝ`). -/
example : MixSpace ℝ := MixSpace.ofModule ℝ

end RduCarry

#print axioms RduCarry.rdu_carry_full
#print axioms RduCarry.classes_real
#print axioms RduCarry.carry_b
#print axioms RduCarry.carry_d
#print axioms RduCarry.concave_of_twoCell
#print axioms RduThmB.carry_a
#print axioms RduThmB.carry_c
