/-
rdu:carry(b) — independence, outcomes ℝ (SPECIALISED).

FAITHFULNESS (Haiku helper, 11 Dec 2026).

(a) Label and statement in words. `rdu:carry`, part (b): for T in {Tmin, Tmax, Tmin ∪ Tmax}, a preference
on acts is a weak order that is monotone, mixture continuous and satisfies T-independence if and only if
it has a subjective expected utility (SEU) representation with affine utility. Acts are bounded measurable
maps Ω → C. Here C is the outcome set; in the document C is a general mixture space.

(b) Definitions against the document.
* `Act Ω`, `constant Ω x`, `Probability Ω`, `Represents P I`, `expectation_iff`, `nonnegative_of_represents`
  are the bounded measurable acts, constant acts, finitely additive probabilities, the expectation
  E_P (continuous linear extension of event probabilities), and the characterisation of E_P, all from
  `rdu_thmB.lean` (checked file; re-used unedited via the olean in lib/).
* `Tcl T` (from `RduFiniteAdd.lean`): T contains Tmin or T contains Tmax. This holds for the three classes of
  the statement (`tcl_Tmin`, `tcl_Tmax`, `tcl_union` below). Pairs with one constant act lie in every such T.
* `mixA α X Y = α•X + (1-α)•Y` (pointwise statewise mixture).
* `MixCont pref`: for all acts X, Y, Z, the sets {α ∈ [0,1] : αX+(1-α)Z ≽ Y} and {α ∈ [0,1] : Y ≽ αX+(1-α)Z}
  are closed (document: "{α∈[0,1]: ...} and {α: ...} are closed"; the second is stated relative to [0,1]).
* `TIndep T pref`: X ∼ x (x a real constant), (X,C) ∈ T, 0<α<1 imply αX+(1-α)C ∼ αx+(1-α)C.
* Monotone: `∀ X Y, (∀ ω, Y ω ≤ X ω) → pref X Y` (document: X(ω) ≽ Y(ω) ∀ω implies X ≽ Y, with the usual order on ℝ).
* Weak order: `pref` total and transitive.
* `ConstUsual pref`: pref (constant x) (constant y) ↔ y ≤ x (document: "for C = ℝ the order is the usual one").
* SEU with affine utility: for outcomes ℝ, the affine utility is taken as the identity U(x) = x; the
  representation is `∃ P I, Represents P I ∧ ∀ X Y, pref X Y ↔ I Y ≤ I X`, i.e. X ≽ Y iff E_P X ≥ E_P Y.

(c) Differences from the document (narrowings, all deliberate and reported).
1. Outcomes are ℝ with the usual order (`ConstUsual` is an explicit hypothesis, the document's convention for
   C = ℝ). The document's (b) is for an arbitrary mixture space C with the mixture-space theorem; that is NOT
   formalised here (no Herstein–Milnor theorem in Mathlib). This is the SPECIALISED part.
2. The affine utility is the identity. Any increasing affine utility a x + b (a > 0) gives the same preference
   (E_P(aX+b) = a E_P X + b), and a < 0 is incompatible with monotonicity; this equivalence is not written
   out in Lean.
3. The state space is an arbitrary measurable space (as in the document); no finite restriction.
4. T is allowed to be any class containing Tmin or Tmax (Tcl); this includes the three classes of the statement.
5. Proof route: the document transfers the mixture-space representation to [0,1]-valued acts and applies
   part (a). Here the certainty equivalent is built directly on all bounded acts (by connectedness of [0,1]
   and mixture continuity on segments of constants), and T-additivity is derived from midpoint T-affinity
   with the pair (X+Z, 0). Then `expectation_iff` gives E_P. Part (a) is not needed for this step.

Main theorems: `RduCarryB.carry_b` (general T with Tcl T: SEUreal pref ↔ Axioms T pref), and
`carry_b_Tmin`, `carry_b_Tmax`, `carry_b_union` (the three classes of the statement).
`Axioms T pref` is: weak order, monotone, mixture continuous, T-independent, usual order on ℝ.
-/
import rdu_thmB

noncomputable section

open LPDEA.D448 RduThmB Set

namespace RduCarryB

local instance (priority := 1) stateTopology (α : Type*) : TopologicalSpace α := ⊥

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Statewise mixture of acts. -/
def mixA (α : ℝ) (X Y : Act Ω) : Act Ω := α • X + (1 - α) • Y

@[simp] lemma mixA_val (α : ℝ) (X Y : Act Ω) (w : Ω) :
    (mixA α X Y).val w = α * X.val w + (1 - α) * Y.val w := rfl

lemma act_ext' {X Y : Act Ω} (h : ∀ w, X.val w = Y.val w) : X = Y :=
  Subtype.ext (BoundedContinuousFunction.ext h)

lemma mixA_const (α x y : ℝ) :
    mixA α (constant Ω x) (constant Ω y) = constant Ω (α * x + (1 - α) * y) :=
  act_ext' (fun w => by simp)

lemma mixA_half_comm (X Y : Act Ω) : mixA (1/2) X Y = mixA (1/2) Y X :=
  act_ext' (fun w => by simp [mixA_val] <;> ring)

/-- Indifference of two acts. -/
abbrev Indiff (pref : Act Ω → Act Ω → Prop) (X Y : Act Ω) : Prop := pref X Y ∧ pref Y X

/-- Mixture continuity (document: the two sets of weights in [0,1] are closed). -/
def MixCont (pref : Act Ω → Act Ω → Prop) : Prop :=
  ∀ X Y Z : Act Ω,
    IsClosed (Icc (0:ℝ) 1 ∩ {α | pref (mixA α X Z) Y}) ∧
    IsClosed (Icc (0:ℝ) 1 ∩ {α | pref Y (mixA α X Z)})

/-- T-independence for outcomes in ℝ: X ∼ x, (X,C) ∈ T, 0<α<1 give αX+(1-α)C ∼ αx+(1-α)C. -/
def TIndep (T : (Ω → ℝ) → (Ω → ℝ) → Prop) (pref : Act Ω → Act Ω → Prop) : Prop :=
  ∀ (X C : Act Ω) (x α : ℝ), T X.val C.val → Indiff pref X (constant Ω x) →
    0 < α → α < 1 → Indiff pref (mixA α X C) (mixA α (constant Ω x) C)

/-- The usual order on the outcomes ℝ (document: for C = ℝ the order is the usual one). -/
def ConstUsual (pref : Act Ω → Act Ω → Prop) : Prop :=
  ∀ x y : ℝ, pref (constant Ω x) (constant Ω y) ↔ y ≤ x

/-- SEU representation with identity (affine, increasing) utility. -/
def SEUreal (pref : Act Ω → Act Ω → Prop) : Prop :=
  ∃ (P : Probability Ω) (I : Act Ω → ℝ), Represents P I ∧ ∀ X Y, pref X Y ↔ I Y ≤ I X

/-- The axioms of the statement (weak order, monotone, mixture continuous, T-independent,
usual order on outcomes). -/
def Axioms (T : (Ω → ℝ) → (Ω → ℝ) → Prop) (pref : Act Ω → Act Ω → Prop) : Prop :=
  (∀ X Y, pref X Y ∨ pref Y X) ∧ (∀ X Y Z, pref X Y → pref Y Z → pref X Z) ∧
    (∀ X Y : Act Ω, (∀ w, Y.val w ≤ X.val w) → pref X Y) ∧
    MixCont pref ∧ TIndep T pref ∧ ConstUsual pref

lemma tcl_Tmin : Tcl (Tmin (Ω := Ω)) := Or.inl fun _ _ h => h
lemma tcl_Tmax : Tcl (Tmax (Ω := Ω)) := Or.inr fun _ _ h => h
lemma tcl_union : Tcl (fun X Y : Ω → ℝ => Tmin X Y ∨ Tmax X Y) :=
  Or.inl fun _ _ h => Or.inl h

lemma tcl_const {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : Tcl T) (X : Act Ω) (x : ℝ) :
    T X.val (constant Ω x).val := by
  rcases hT with h | h
  · exact h _ _ (fun _ => Or.inr fun _ => le_rfl)
  · exact h _ _ (fun _ => Or.inr fun _ => le_rfl)

lemma pref_congr {pref : Act Ω → Act Ω → Prop}
    (htr : ∀ X Y Z, pref X Y → pref Y Z → pref X Z)
    {X X' Y Y' : Act Ω} (hX : Indiff pref X X') (hY : Indiff pref Y Y') :
    pref X Y ↔ pref X' Y' :=
  ⟨fun h => htr _ _ _ hX.2 (htr _ _ _ h hY.1),
   fun h => htr _ _ _ hX.1 (htr _ _ _ h hY.2)⟩

lemma indiff_trans {pref : Act Ω → Act Ω → Prop}
    (htr : ∀ X Y Z, pref X Y → pref Y Z → pref X Z)
    {X Y Z : Act Ω} (h1 : Indiff pref X Y) (h2 : Indiff pref Y Z) : Indiff pref X Z :=
  ⟨htr _ _ _ h1.1 h2.1, htr _ _ _ h2.2 h1.2⟩

/-- Existence of a certainty equivalent (monotonicity, weak order and mixture continuity on
segments between two constants; [0,1] is connected). -/
lemma ce_exists {pref : Act Ω → Act Ω → Prop}
    (htot : ∀ X Y, pref X Y ∨ pref Y X)
    (hmono : ∀ X Y : Act Ω, (∀ w, Y.val w ≤ X.val w) → pref X Y)
    (hmc : MixCont pref) (X : Act Ω) : ∃ x : ℝ, Indiff pref X (constant Ω x) := by
  obtain ⟨M, m, hb⟩ : ∃ M m : ℝ, ∀ w, m ≤ X.val w ∧ X.val w ≤ M := by
    refine ⟨‖X‖, -‖X‖, fun w => ?_⟩
    have h' : ‖X.val w‖ ≤ ‖X‖ := BoundedContinuousFunction.norm_coe_le_norm X.val w
    have h'' := abs_le.mp (by simpa [Real.norm_eq_abs] using h')
    exact ⟨h''.1, h''.2⟩
  have hcl := (hmc (constant Ω M) X (constant Ω m)).1
  have hcl' := (hmc (constant Ω M) X (constant Ω m)).2
  have h1 : pref (mixA 1 (constant Ω M) (constant Ω m)) X :=
    hmono _ _ (fun w => by simp [(hb w).2])
  have h0 : pref X (mixA 0 (constant Ω M) (constant Ω m)) :=
    hmono _ _ (fun w => by simp [(hb w).1])
  have hex : ∃ p ∈ Icc (0:ℝ) 1, pref (mixA p (constant Ω M) (constant Ω m)) X ∧
      pref X (mixA p (constant Ω M) (constant Ω m)) := by
    by_contra H
    push_neg at H
    have hdisj : Icc (0:ℝ) 1 ∩ ((Icc (0:ℝ) 1 ∩ {α | pref (mixA α (constant Ω M) (constant Ω m)) X}) ∩
        (Icc (0:ℝ) 1 ∩ {α | pref X (mixA α (constant Ω M) (constant Ω m))})) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hp, ⟨_, a⟩, ⟨_, b⟩⟩
      exact H p hp a b
    have hcov : Icc (0:ℝ) 1 ⊆ (Icc (0:ℝ) 1 ∩ {α | pref (mixA α (constant Ω M) (constant Ω m)) X}) ∪
        (Icc (0:ℝ) 1 ∩ {α | pref X (mixA α (constant Ω M) (constant Ω m))}) := by
      intro p hp
      rcases htot (mixA p (constant Ω M) (constant Ω m)) X with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc _ _ hcl hcl' hcov hdisj
      with hs | hs
    · have h0' := hs (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
      exact H 0 ⟨le_rfl, zero_le_one⟩ h0'.2 h0
    · have h1' := hs (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
      exact H 1 ⟨zero_le_one, le_rfl⟩ h1 h1'.2
  obtain ⟨p, _, hp1, hp2⟩ := hex
  rw [mixA_const] at hp1 hp2
  exact ⟨p * M + (1 - p) * m, ⟨hp2, hp1⟩⟩

/-- Backward direction: an SEU representation gives the axioms. -/
theorem seu_axioms {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (pref : Act Ω → Act Ω → Prop)
    (hrep : SEUreal pref) : Axioms T pref := by
  obtain ⟨P, I, ⟨L, hLI, hL⟩, hpref⟩ := hrep
  subst hLI
  have hc1 : L (constant Ω 1) = 1 := by rw [← RduThmB.indicator_univ, hL]; exact P.normalized
  have hc : ∀ x, L (constant Ω x) = x := by
    intro x
    have e : constant Ω x = x • constant Ω 1 := by
      apply Subtype.ext
      exact BoundedContinuousFunction.ext (fun w => by
        change x = x * 1
        simp)
    rw [e, L.map_smul, hc1, smul_eq_mul, mul_one]
  have hlin : ∀ (a b : ℝ) (X Y : Act Ω), L (a • X + b • Y) = a * L X + b * L Y := by
    intro a b X Y
    rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨fun X Y => ?_, fun X Y Z h1 h2 => ?_, fun X Y h => ?_, fun X Y Z => ⟨?_, ?_⟩,
    fun X C x α _ hX ha0 ha1 => ?_, fun x y => ?_⟩
  · rw [hpref, hpref]; exact le_total _ _
  · rw [hpref] at h1 h2 ⊢; exact le_trans h2 h1
  · rw [hpref]
    have hn := nonnegative_of_represents ⟨L, rfl, hL⟩ (X := X - Y)
      (fun w => sub_nonneg.mpr (h w))
    rw [L.map_sub, sub_nonneg] at hn
    exact hn
  · have hset : {α : ℝ | pref (mixA α X Z) Y} = {α | L Y ≤ α * L X + (1 - α) * L Z} := by
      ext α; simp only [mem_setOf_eq, hpref, mixA, hlin]
    rw [hset]
    exact isClosed_Icc.inter (isClosed_le continuous_const (by fun_prop))
  · have hset : {α : ℝ | pref Y (mixA α X Z)} = {α | α * L X + (1 - α) * L Z ≤ L Y} := by
      ext α; simp only [mem_setOf_eq, hpref, mixA, hlin]
    rw [hset]
    exact isClosed_Icc.inter (isClosed_le (by fun_prop) continuous_const)
  · obtain ⟨hx1, hx2⟩ := hX
    have hLX : L X = x := by
      have h1 := (hpref X (constant Ω x)).mp hx1
      have h2 := (hpref (constant Ω x) X).mp hx2
      rw [hc] at h1 h2
      exact le_antisymm h2 h1
    constructor
    · rw [hpref]; simp [mixA, hlin, hc, hLX]
    · rw [hpref]; simp [mixA, hlin, hc, hLX]
  · rw [hpref, hc, hc]

/-- Forward direction: the axioms give an SEU representation. -/
theorem axioms_seu {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : Tcl T) (pref : Act Ω → Act Ω → Prop)
    (hA : Axioms T pref) : SEUreal pref := by
  obtain ⟨htot, htr, hmono, hmc, hind, hconst⟩ := hA
  classical
  choose I hI using ce_exists htot hmono hmc
  have hcu : ∀ X x, Indiff pref X (constant Ω x) → I X = x := by
    intro X x hx
    have h1 : pref (constant Ω x) (constant Ω (I X)) := htr _ _ _ hx.2 (hI X).1
    have h2 : pref (constant Ω (I X)) (constant Ω x) := htr _ _ _ (hI X).2 hx.1
    exact le_antisymm ((hconst _ _).mp h1) ((hconst _ _).mp h2)
  have hc : ∀ x, I (constant Ω x) = x := fun x =>
    hcu _ _ ⟨(htot _ _).elim id id, (htot _ _).elim id id⟩
  have hrep : ∀ X Y, pref X Y ↔ I Y ≤ I X := fun X Y => by
    rw [← hconst (I X) (I Y)]
    exact pref_congr htr (hI X) (hI Y)
  have hmono' : ∀ X Y : Act Ω, (∀ w, X.val w ≤ Y.val w) → I X ≤ I Y :=
    fun X Y h => (hrep Y X).mp (hmono Y X h)
  -- midpoint T-affinity: ½X+½Z ∼ ½c_x+½Z = ½Z+½c_x ∼ ½c_z+½c_x
  have haff : ∀ X Z : Act Ω, T X.val Z.val →
      I (mixA (1/2) X Z) = (1/2) * I X + (1 - 1/2) * I Z := by
    intro X Z hXZ
    have h1 := hind X Z (I X) (1/2) hXZ (hI X) (by norm_num) (by norm_num)
    have h2 := hind Z (constant Ω (I X)) (I Z) (1/2) (tcl_const hT Z (I X)) (hI Z)
      (by norm_num) (by norm_num)
    rw [mixA_half_comm (constant Ω (I X)) Z] at h1
    have h3 := indiff_trans htr h1 h2
    rw [mixA_const] at h3
    have h4 := hcu _ _ h3
    linarith
  -- T-additivity from midpoint affinity and the pair (X+Z, 0)
  have hadd : ∀ X Z : Act Ω, T X.val Z.val → I (X + Z) = I X + I Z := by
    intro X Z hXZ
    have h := haff (X + Z) (constant Ω 0) (tcl_const hT (X + Z) 0)
    rw [hc 0] at h
    have heq : mixA (1/2) (X + Z) (constant Ω 0) = mixA (1/2) X Z :=
      act_ext' (fun w => by simp [mixA_val] <;> ring)
    rw [heq] at h
    have h2 := haff X Z hXZ
    linarith
  obtain ⟨P, hP, _⟩ := (expectation_iff hT I).mpr ⟨hc 1, hmono', fun X Z h => hadd X Z h⟩
  exact ⟨P, I, hP, hrep⟩

/-- rdu:carry(b) for outcomes ℝ, for any T containing Tmin or Tmax. -/
theorem carry_b {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : Tcl T) (pref : Act Ω → Act Ω → Prop) :
    SEUreal pref ↔ Axioms T pref :=
  ⟨seu_axioms pref, axioms_seu hT pref⟩

theorem carry_b_Tmin (pref : Act Ω → Act Ω → Prop) :
    SEUreal pref ↔ Axioms (Tmin (Ω := Ω)) pref := carry_b tcl_Tmin pref

theorem carry_b_Tmax (pref : Act Ω → Act Ω → Prop) :
    SEUreal pref ↔ Axioms (Tmax (Ω := Ω)) pref := carry_b tcl_Tmax pref

theorem carry_b_union (pref : Act Ω → Act Ω → Prop) :
    SEUreal pref ↔ Axioms (fun X Y : Ω → ℝ => Tmin X Y ∨ Tmax X Y) pref :=
  carry_b tcl_union pref

end RduCarryB

#print axioms RduCarryB.carry_b
#print axioms RduCarryB.carry_b_Tmin
#print axioms RduCarryB.carry_b_Tmax
#print axioms RduCarryB.carry_b_union
