/-
rdu:carry(d) — convexity under nondegenerate expected utility (SPECIALISED to finite state spaces;
CONDITIONAL on the published AC convexity theorem, stated as the explicit hypothesis `PublishedAC2`).

FAITHFULNESS (Haiku helper, 11 Dec 2026).

(a) Label and statement in words. `rdu:carry`, part (d): under nondegenerate expected utility (an SEU
representation with finitely additive P, mixture-continuous U, and some event of probability in (0,1)),
the following are equivalent: convexity of the preference (X ∼ Y, α ∈ (0,1) ⇒ αX+(1-α)Y ≽ X, for all
pairs); T-convexity (the same for pairs in T); concavity of U. The document proves the easy implications and
cites the published AC convexity theorem for "T-convexity ⇒ concavity of U", applied on a two-cell algebra
{∅, A, A^c, Ω} with 0 < P(A) < 1.

(b) Definitions against the document.
* Acts: `Ω → ℝ` on a finite state space Ω (SPECIALISED: the document allows any measurable state space
  with bounded measurable acts; here every act is simple, and P is a weight vector w).
* `seuPref w U X Y`: X ≽ Y iff Σ_ω w_ω U(X_ω) ≥ Σ_ω w_ω U(Y_ω) (SEU with finitely additive P = Σ w_ω δ_ω).
* `Nondeg w`: some event E (a Finset) has probability Σ_{ω∈E} w_ω in (0,1) (document: "some event has
  probability in (0,1)").
* `MixC U`: for all x, y, α ↦ U(αx+(1-α)y) is continuous on [0,1] (document: "mixture continuous").
* `mixF α X Y ω = αX ω + (1-α) Y ω`: statewise mixture of acts.
* `ConvexP pref`: ∀ X Y, pref X Y → pref Y X → ∀ α ∈ (0,1), pref (mixF α X Y) X (document: convex).
* `TConvexP T pref`: the same for pairs with T X Y (document: T-convex); `Tcl T` (from `RduFiniteAdd`) says T contains
  Tmin or Tmax, so it holds for the three classes of the statement.
* AC pairs (document: no ω, ω' with X(ω) > X(ω') and Y(ω) > Y(ω')): `ACpair f g` for acts on Bool.
* `ConcaveOn ℝ univ U`: Mathlib concavity.
* `PublishedAC2` (the CONDITIONAL hypothesis): the published AC convexity theorem for a two-state space
  with weights (p, 1-p), p ∈ (0,1), U mixture continuous: if the preference on Bool acts is convex on AC pairs
  then U is concave. This is the form in which the document uses it (restriction to the two-cell algebra).

(c) Differences from the document.
1. Finite state space Ω with DecidableEq (SPECIALISED). The document's general state space is not covered.
2. Outcomes are ℝ (as in the document's (d), which is for C = ℝ) with the identity as the utility; U is an arbitrary
   function ℝ → ℝ subject to MixC.
3. The published theorem enters only as the hypothesis `PublishedAC2`, a Prop, not as a Lean axiom. It is
   stated for the two-state model used by the document. Nothing in this file verifies it; if it were false the
   conditional result would be vacuous.
4. The reduction from Ω to the two-cell model uses E from `Nondeg`: the lift f ↦ (ω ↦ f true on E, f false off E)
   and the AC pairs lift to Tmin ∩ Tmax pairs (the document's Proposition classes(iv)); both are proved here.

Main theorem: `RduCarryD.carry_d`: under w ≥ 0, Σ w = 1, Nondeg w, MixC U, Tcl T and PublishedAC2,
  (ConvexP (seuPref w U) ↔ ConcaveOn ℝ univ U) ∧ (TConvexP T (seuPref w U) ↔ ConcaveOn ℝ univ U).
-/
import RduFiniteAdd
import Mathlib.Analysis.Convex.Function

noncomputable section

open LPDEA.D448 Set Finset

namespace RduCarryD

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Statewise mixture of finite-state acts. -/
def mixF (α : ℝ) (X Y : Ω → ℝ) : Ω → ℝ := fun ω => α * X ω + (1 - α) * Y ω

/-- SEU preference on finite-state acts: X ≽ Y iff E_w U(X) ≥ E_w U(Y). -/
def seuPref (w : Ω → ℝ) (U : ℝ → ℝ) (X Y : Ω → ℝ) : Prop :=
  ∑ ω, w ω * U (Y ω) ≤ ∑ ω, w ω * U (X ω)

/-- Mixture continuity of U. -/
def MixC (U : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, ContinuousOn (fun α : ℝ => U (α * x + (1 - α) * y)) (Icc 0 1)

/-- Nondegeneracy: an event E with probability in (0,1). -/
def Nondeg (w : Ω → ℝ) : Prop :=
  ∃ E : Finset Ω, 0 < ∑ ω, (if ω ∈ E then w ω else 0) ∧ ∑ ω, (if ω ∈ E then w ω else 0) < 1

/-- Convexity of a preference (all pairs). -/
def ConvexP (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  ∀ X Y, pref X Y → pref Y X → ∀ α ∈ Ioo (0:ℝ) 1, pref (mixF α X Y) X

/-- T-convexity of a preference (pairs in T). -/
def TConvexP (T : (Ω → ℝ) → (Ω → ℝ) → Prop) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  ∀ X Y, T X Y → pref X Y → pref Y X → ∀ α ∈ Ioo (0:ℝ) 1, pref (mixF α X Y) X

/-- Anticomonotonic pair on two states: no states a, b with f a > f b and g a > g b. -/
def ACpair (f g : Bool → ℝ) : Prop := ∀ a b : Bool, ¬ (f a > f b ∧ g a > g b)

/-- Statewise mixture on the two-state space. -/
def mixB (α : ℝ) (f g : Bool → ℝ) : Bool → ℝ := fun b => α * f b + (1 - α) * g b

/-- SEU on the two-state space with weights (p, 1-p). -/
def seu2 (p : ℝ) (U : ℝ → ℝ) (f g : Bool → ℝ) : Prop :=
  p * U (g true) + (1 - p) * U (g false) ≤ p * U (f true) + (1 - p) * U (f false)

/-- CONDITIONAL hypothesis: the published AC convexity theorem, on the two-state space (the form
used in the document's proof of (d)): for p ∈ (0,1) and mixture-continuous U, convexity of the SEU
preference on AC pairs implies that U is concave. -/
def PublishedAC2 : Prop :=
  ∀ (p : ℝ) (U : ℝ → ℝ), 0 < p → p < 1 →
    (∀ x y : ℝ, ContinuousOn (fun α : ℝ => U (α * x + (1 - α) * y)) (Icc 0 1)) →
    (∀ f g : Bool → ℝ, ACpair f g → seu2 p U f g → seu2 p U g f →
        ∀ α ∈ Ioo (0:ℝ) 1, seu2 p U (mixB α f g) f) →
    ConcaveOn ℝ univ U

/-- Lift of a two-state act to Ω: value f true on E, f false off E. -/
def liftE (E : Finset Ω) (f : Bool → ℝ) : Ω → ℝ := fun ω => if ω ∈ E then f true else f false

lemma sum_lift (w : Ω → ℝ) (E : Finset Ω) (U : ℝ → ℝ) (f : Bool → ℝ) :
    ∑ ω, w ω * U (liftE E f ω) =
      (∑ ω, (if ω ∈ E then w ω else 0)) * U (f true) +
        (∑ ω, (if ω ∈ E then 0 else w ω)) * U (f false) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  unfold liftE
  split_ifs <;> ring

lemma sum_split (w : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) (E : Finset Ω) :
    ∑ ω, (if ω ∈ E then 0 else w ω) = 1 - ∑ ω, (if ω ∈ E then w ω else 0) := by
  have h : ∀ ω, (if ω ∈ E then w ω else 0) + (if ω ∈ E then 0 else w ω) = w ω :=
    fun ω => by split_ifs <;> ring
  have h2 := Finset.sum_congr rfl (fun ω (_ : ω ∈ (Finset.univ : Finset Ω)) => h ω)
  rw [Finset.sum_add_distrib, hw1] at h2
  linarith

/-- The reduction: the SEU preference of the lifted acts is the two-state SEU with weight q. -/
lemma seu_lift (w : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) (E : Finset Ω) (U : ℝ → ℝ) (f g : Bool → ℝ) :
    seuPref w U (liftE E f) (liftE E g) ↔
      seu2 (∑ ω, (if ω ∈ E then w ω else 0)) U f g := by
  unfold seuPref seu2
  rw [sum_lift, sum_lift, sum_split w hw1 E]

omit [Fintype Ω] in
lemma mixF_lift (α : ℝ) (E : Finset Ω) (f g : Bool → ℝ) :
    mixF α (liftE E f) (liftE E g) = liftE E (mixB α f g) := by
  funext ω
  unfold mixF liftE mixB
  split_ifs <;> rfl

omit [Fintype Ω] in
/-- The lift of an AC pair is in Tmin and in Tmax. -/
lemma lift_T (E : Finset Ω) {f g : Bool → ℝ} (hAC : ACpair f g) :
    Tmin (liftE E f) (liftE E g) ∧ Tmax (liftE E f) (liftE E g) := by
  constructor
  · intro ω
    by_cases hω : ω ∈ E
    · by_cases hf : f true ≤ f false
      · left
        intro ω'
        by_cases hω' : ω' ∈ E <;> simp [liftE, hω, hω', hf]
      · right
        have hg : g true ≤ g false := by
          by_contra hg
          exact hAC true false ⟨not_le.mp hf, not_le.mp hg⟩
        intro ω'
        by_cases hω' : ω' ∈ E <;> simp [liftE, hω, hω', hg]
    · by_cases hf : f false ≤ f true
      · left
        intro ω'
        by_cases hω' : ω' ∈ E <;> simp [liftE, hω, hω', hf]
      · right
        have hg : g false ≤ g true := by
          by_contra hg
          exact hAC false true ⟨not_le.mp hf, not_le.mp hg⟩
        intro ω'
        by_cases hω' : ω' ∈ E <;> simp [liftE, hω, hω', hg]
  · intro ω
    by_cases hω : ω ∈ E
    · by_cases hf : f false ≤ f true
      · left
        intro ω'
        by_cases hω' : ω' ∈ E <;> simp [liftE, hω, hω', hf]
      · right
        have hg : g false ≤ g true := by
          by_contra hg
          exact hAC false true ⟨not_le.mp hf, not_le.mp hg⟩
        intro ω'
        by_cases hω' : ω' ∈ E <;> simp [liftE, hω, hω', hg]
    · by_cases hf : f true ≤ f false
      · left
        intro ω'
        by_cases hω' : ω' ∈ E <;> simp [liftE, hω, hω', hf]
      · right
        have hg : g true ≤ g false := by
          by_contra hg
          exact hAC true false ⟨not_le.mp hf, not_le.mp hg⟩
        intro ω'
        by_cases hω' : ω' ∈ E <;> simp [liftE, hω, hω', hg]

omit [DecidableEq Ω] in
/-- Concave utility gives convex SEU preference (finite Jensen, statewise). -/
theorem concave_convexP (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (U : ℝ → ℝ)
    (hC : ConcaveOn ℝ univ U) : ConvexP (seuPref w U) := by
  intro X Y hXY hYX α hα
  obtain ⟨hα0, hα1⟩ := hα
  have hXY' : seuPref w U X Y := hXY
  unfold seuPref at hXY hYX ⊢
  have hpt : ∀ ω, α * U (X ω) + (1 - α) * U (Y ω) ≤ U (mixF α X Y ω) := fun ω => by
    have := hC.2 (mem_univ (X ω)) (mem_univ (Y ω)) hα0.le (by linarith : (0:ℝ) ≤ 1 - α)
      (by ring)
    simpa [smul_eq_mul, mixF] using this
  have hsum : ∑ ω, w ω * (α * U (X ω) + (1 - α) * U (Y ω)) ≤
      ∑ ω, w ω * U (mixF α X Y ω) :=
    Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hw0 ω))
  have hsplit : ∑ ω, w ω * (α * U (X ω) + (1 - α) * U (Y ω)) =
      α * ∑ ω, w ω * U (X ω) + (1 - α) * ∑ ω, w ω * U (Y ω) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  have hEq : ∑ ω, w ω * U (X ω) = ∑ ω, w ω * U (Y ω) := le_antisymm hYX hXY
  rw [hsplit, ← hEq] at hsum
  have h1 : α * ∑ ω, w ω * U (X ω) + (1 - α) * ∑ ω, w ω * U (X ω) = ∑ ω, w ω * U (X ω) := by
    ring
  linarith

/-- The two-state reduction gives the converse under the published hypothesis. -/
theorem tconvex_concave (w : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) (U : ℝ → ℝ) (E : Finset Ω)
    (hp0 : 0 < ∑ ω, (if ω ∈ E then w ω else 0)) (hp1 : ∑ ω, (if ω ∈ E then w ω else 0) < 1)
    (hMC : MixC U) (hpub : PublishedAC2) (T : (Ω → ℝ) → (Ω → ℝ) → Prop) (hT : Tcl T)
    (hTc : TConvexP T (seuPref w U)) : ConcaveOn ℝ univ U := by
  apply hpub _ U hp0 hp1 hMC
  intro f g hAC hfg hgf α hα
  have hpair : T (liftE E f) (liftE E g) := by
    rcases hT with h | h
    · exact h _ _ (lift_T E hAC).1
    · exact h _ _ (lift_T E hAC).2
  have hfg' : seuPref w U (liftE E f) (liftE E g) := (seu_lift w hw1 E U f g).mpr hfg
  have hgf' : seuPref w U (liftE E g) (liftE E f) := (seu_lift w hw1 E U g f).mpr hgf
  have key := hTc _ _ hpair hfg' hgf' α hα
  rw [mixF_lift] at key
  exact (seu_lift w hw1 E U _ f).mp key

/-- rdu:carry(d), finite state space, conditional on the published two-state AC convexity theorem. -/
theorem carry_d (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (U : ℝ → ℝ)
    (hnd : Nondeg w) (hMC : MixC U) (hpub : PublishedAC2)
    (T : (Ω → ℝ) → (Ω → ℝ) → Prop) (hT : Tcl T) :
    (ConvexP (seuPref w U) ↔ ConcaveOn ℝ univ U) ∧
      (TConvexP T (seuPref w U) ↔ ConcaveOn ℝ univ U) := by
  obtain ⟨E, hp0, hp1⟩ := hnd
  have hcv : ConcaveOn ℝ univ U → ConvexP (seuPref w U) := concave_convexP w hw0 U
  have hcvT : ConvexP (seuPref w U) → TConvexP T (seuPref w U) := fun hc X Y _ h1 h2 α hα =>
    hc X Y h1 h2 α hα
  have hc2 : TConvexP T (seuPref w U) → ConcaveOn ℝ univ U :=
    tconvex_concave w hw1 U E hp0 hp1 hMC hpub T hT
  exact ⟨⟨fun hc => hc2 (hcvT hc), hcv⟩, ⟨fun hc => hc2 hc, fun hc => hcvT (hcv hc)⟩⟩

/-- The three classes of the statement (each contains Tmin or Tmax, so Tcl holds). -/
theorem carry_d_Tmin (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (U : ℝ → ℝ)
    (hnd : Nondeg w) (hMC : MixC U) (hpub : PublishedAC2) :
    TConvexP (Tmin (Ω := Ω)) (seuPref w U) ↔ ConcaveOn ℝ univ U :=
  (carry_d w hw0 hw1 U hnd hMC hpub _ (Or.inl fun _ _ h => h)).2

theorem carry_d_Tmax (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (U : ℝ → ℝ)
    (hnd : Nondeg w) (hMC : MixC U) (hpub : PublishedAC2) :
    TConvexP (Tmax (Ω := Ω)) (seuPref w U) ↔ ConcaveOn ℝ univ U :=
  (carry_d w hw0 hw1 U hnd hMC hpub _ (Or.inr fun _ _ h => h)).2

theorem carry_d_union (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (U : ℝ → ℝ)
    (hnd : Nondeg w) (hMC : MixC U) (hpub : PublishedAC2) :
    TConvexP (fun X Y : Ω → ℝ => Tmin X Y ∨ Tmax X Y) (seuPref w U) ↔ ConcaveOn ℝ univ U :=
  (carry_d w hw0 hw1 U hnd hMC hpub _ (Or.inl fun _ _ h => Or.inl h)).2

end RduCarryD

#print axioms RduCarryD.carry_d
#print axioms RduCarryD.concave_convexP
#print axioms RduCarryD.tconvex_concave
#print axioms RduCarryD.lift_T
#print axioms RduCarryD.carry_d_Tmin
#print axioms RduCarryD.carry_d_Tmax
#print axioms RduCarryD.carry_d_union
