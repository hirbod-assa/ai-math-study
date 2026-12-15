/-
rdu:carry — common definitions for parts (b) and (d) (opus/carry, 12 Dec 2026).

* `MixSpace C`: a Herstein–Milnor mixture space (the "usual identities"): a mixing operation
  `mix α x y` (read `α x + (1-α) y`) with, for `α, β ∈ [0,1]`,
    `mix 1 x y = x`,  `mix α x y = mix (1-α) y x`,  `mix α (mix β x y) y = mix (α β) x y`.
  A convex subset of a real vector space is an example (`MixSpace.ofModule` for a whole module).
  We derive the segment identity `mix α (mix s x y) (mix t x y) = mix (α s + (1-α) t) x y`.
* Acts with values in `C`, relative to a weak order `R` on `C` (`R x y` reads `x ≽ y`):
  `IsAct R X` iff `{ω | X ω ≽ x}` and `{ω | X ω ≼ x}` are measurable for every outcome `x` and the range of
  `X` lies between two outcomes (the document's definition).  Acts are mixed statewise (`mixA`).
* `TK k R`: the classes `T_min`, `T_max`, `T_min ∪ T_max` (`k = min, max, both`) defined with the order `R`
  on outcomes; for real outcomes with the usual order (`realR`) they are literally the classes
  `LPDEA.D448.Tmin`, `Tmax` of the checked file `RduFiniteAdd.lean` (`TK_min_real`, `TK_max_real`).
* `toAct f`: a real function packaged as a bounded measurable act (junk `0` if it is not one).
-/
import rdu_carry

noncomputable section

open Set Filter Topology RduThmB LPDEA.D448

namespace RduCarry

/-! ### Mixture spaces -/

/-- A mixture space in the sense of Herstein and Milnor. -/
class MixSpace (C : Type*) where
  mix : ℝ → C → C → C
  mix_one : ∀ x y : C, mix 1 x y = x
  mix_comm : ∀ (α : ℝ) (x y : C), α ∈ Icc (0:ℝ) 1 → mix α x y = mix (1 - α) y x
  mix_assoc : ∀ (α β : ℝ) (x y : C), α ∈ Icc (0:ℝ) 1 → β ∈ Icc (0:ℝ) 1 →
    mix α (mix β x y) y = mix (α * β) x y

open MixSpace

/-- Any real vector space (hence, by restriction, any convex subset) is a mixture space. -/
def MixSpace.ofModule (V : Type*) [AddCommGroup V] [Module ℝ V] : MixSpace V where
  mix α x y := α • x + (1 - α) • y
  mix_one x y := by simp
  mix_comm α x y _ := by rw [add_comm]; congr 2; ring
  mix_assoc α β x y _ _ := by
    simp only [smul_add, smul_smul]
    rw [add_assoc, ← add_smul]
    congr 2; ring

variable {C : Type*} [MixSpace C]

lemma mix_zero (x y : C) : mix 0 x y = y := by
  rw [mix_comm 0 x y ⟨le_rfl, zero_le_one⟩, sub_zero, mix_one]

lemma mix_self (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (y : C) : mix α y y = y := by
  have h := mix_assoc α 0 y y hα ⟨le_rfl, zero_le_one⟩
  rwa [mix_zero, mul_zero, mix_zero] at h

/-- Two points on one segment. -/
lemma mix_two (α l : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (hl : l ∈ Icc (0:ℝ) 1) (a y : C) :
    mix α a (mix l a y) = mix (α + (1 - α) * l) a y := by
  have h1 : (1 - α) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have h2 : (1 - l) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hl.2], by linarith [hl.1]⟩
  have h3 : (α + (1 - α) * l) ∈ Icc (0:ℝ) 1 :=
    ⟨by nlinarith [hα.1, hα.2, hl.1, hl.2], by nlinarith [hα.1, hα.2, hl.1, hl.2]⟩
  rw [mix_comm α a _ hα, mix_comm l a y hl, mix_assoc _ _ _ _ h1 h2, mix_comm _ a y h3]
  congr 1; ring

/-- The segment identity. -/
lemma mix_seg (α s t : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (x y : C) : mix α (mix s x y) (mix t x y) = mix (α * s + (1 - α) * t) x y := by
  have key : ∀ (α s t : ℝ), α ∈ Icc (0:ℝ) 1 → s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → t ≤ s →
      mix α (mix s x y) (mix t x y) = mix (α * s + (1 - α) * t) x y := by
    intro α s t hα hs ht hts
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · have ht0 : t = 0 := le_antisymm (h0 ▸ hts) ht.1
      subst ht0; rw [← h0, mix_zero, mix_self α hα]
      rw [show α * 0 + (1 - α) * 0 = (0:ℝ) by ring, mix_zero]
    · have hq : t / s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).2 hts⟩
      have e : mix t x y = mix (t / s) (mix s x y) y := by
        rw [mix_assoc _ _ _ _ hq hs, div_mul_cancel₀ _ hpos.ne']
      have hm : (α + (1 - α) * (t / s)) ∈ Icc (0:ℝ) 1 :=
        ⟨by nlinarith [hα.1, hα.2, hq.1, hq.2], by nlinarith [hα.1, hα.2, hq.1, hq.2]⟩
      rw [e, mix_two α _ hα hq, mix_assoc _ _ _ _ hm hs]
      congr 1; field_simp
  rcases le_total t s with h | h
  · exact key α s t hα hs ht h
  · have h1 : (1 - α) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    rw [mix_comm α _ _ hα, key (1 - α) t s h1 ht hs h]
    congr 1; ring

/-! ### Acts with values in a mixture space -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A weak order (complete and transitive). `R x y` reads `x ≽ y`. -/
structure WeakOrd {β : Type*} (R : β → β → Prop) : Prop where
  total : ∀ x y, R x y ∨ R y x
  trans : ∀ x y z, R x y → R y z → R x z

lemma WeakOrd.refl {β : Type*} {R : β → β → Prop} (h : WeakOrd R) (x : β) : R x x :=
  (h.total x x).elim id id

/-- Acts relative to the weak order `R` on outcomes. -/
def IsAct (R : C → C → Prop) (X : Ω → C) : Prop :=
  (∀ x, MeasurableSet {ω | R (X ω) x}) ∧ (∀ x, MeasurableSet {ω | R x (X ω)}) ∧
    ∃ lo hi : C, ∀ ω, R hi (X ω) ∧ R (X ω) lo

/-- The constant act. -/
def cst (Ω : Type*) (x : C) : Ω → C := fun _ => x

/-- Statewise mixture of acts. -/
def mixA (α : ℝ) (X Y : Ω → C) : Ω → C := fun ω => mix α (X ω) (Y ω)

lemma isAct_cst {R : C → C → Prop} (hR : WeakOrd R) (x : C) : IsAct R (cst Ω x) :=
  ⟨fun y => (MeasurableSet.const (R x y) : MeasurableSet {_ω : Ω | R x y}),
    fun y => (MeasurableSet.const (R y x) : MeasurableSet {_ω : Ω | R y x}), x, x,
    fun _ => ⟨hR.refl x, hR.refl x⟩⟩

lemma mixA_cst (α : ℝ) (x y : C) : mixA α (cst Ω x) (cst Ω y) = cst Ω (mix α x y) := rfl

/-! ### The classes `T_min`, `T_max` and their union, for an order on outcomes -/

/-- `ω ∈ argmin X` for the order `R` (`X ω` is a worst value). -/
def ArgminR {β : Type*} (R : β → β → Prop) (X : Ω → β) (ω : Ω) : Prop := ∀ ω', R (X ω') (X ω)
/-- `ω ∈ argmax X` for the order `R` (`X ω` is a best value). -/
def ArgmaxR {β : Type*} (R : β → β → Prop) (X : Ω → β) (ω : Ω) : Prop := ∀ ω', R (X ω) (X ω')

inductive Kind | min | max | both

/-- `T_min`, `T_max`, `T_min ∪ T_max` for the order `R` on outcomes. -/
def TK {β : Type*} : Kind → (β → β → Prop) → (Ω → β) → (Ω → β) → Prop
  | .min, R, X, Y => ∀ ω, ArgminR R X ω ∨ ArgminR R Y ω
  | .max, R, X, Y => ∀ ω, ArgmaxR R X ω ∨ ArgmaxR R Y ω
  | .both, R, X, Y => (∀ ω, ArgminR R X ω ∨ ArgminR R Y ω) ∨ (∀ ω, ArgmaxR R X ω ∨ ArgmaxR R Y ω)

/-- The usual order on real outcomes (`realR a b` reads `a ≽ b`, i.e. `b ≤ a`). -/
def realR : ℝ → ℝ → Prop := fun a b => b ≤ a

lemma TK_min_real : (TK (Ω := Ω) .min realR) = Tmin := rfl
lemma TK_max_real : (TK (Ω := Ω) .max realR) = Tmax := rfl
lemma TK_both_real : (TK (Ω := Ω) .both realR) = fun X Y => Tmin X Y ∨ Tmax X Y := rfl

lemma tcl_TK (k : Kind) : Tcl (TK (Ω := Ω) k realR) := by
  cases k
  · exact Or.inl fun _ _ h => h
  · exact Or.inr fun _ _ h => h
  · exact Or.inl fun _ _ h => Or.inl h

/-- A pair with a constant act (on either side) lies in every class. -/
lemma TK_const_right {β : Type*} {R : β → β → Prop} (hR : ∀ x, R x x) (k : Kind)
    (X : Ω → β) (x : β) : TK k R X (fun _ => x) := by
  cases k
  · exact fun _ => Or.inr fun _ => hR x
  · exact fun _ => Or.inr fun _ => hR x
  · exact Or.inl fun _ => Or.inr fun _ => hR x

lemma TK_const_left {β : Type*} {R : β → β → Prop} (hR : ∀ x, R x x) (k : Kind)
    (X : Ω → β) (x : β) : TK k R (fun _ => x) X := by
  cases k
  · exact fun _ => Or.inl fun _ => hR x
  · exact fun _ => Or.inl fun _ => hR x
  · exact Or.inl fun _ => Or.inl fun _ => hR x

/-- The classes are preserved by a map that reflects and preserves the orders. -/
lemma TK_map {β γ : Type*} {R : β → β → Prop} {R' : γ → γ → Prop} (φ : β → γ)
    (hφ : ∀ a b, R a b → R' (φ a) (φ b)) (k : Kind) (X Y : Ω → β) (h : TK k R X Y) :
    TK k R' (φ ∘ X) (φ ∘ Y) := by
  cases k
  · exact fun ω => (h ω).imp (fun h' ω' => hφ _ _ (h' ω')) (fun h' ω' => hφ _ _ (h' ω'))
  · exact fun ω => (h ω).imp (fun h' ω' => hφ _ _ (h' ω')) (fun h' ω' => hφ _ _ (h' ω'))
  · exact h.imp (fun h ω => (h ω).imp (fun h' ω' => hφ _ _ (h' ω')) (fun h' ω' => hφ _ _ (h' ω')))
      (fun h ω => (h ω).imp (fun h' ω' => hφ _ _ (h' ω')) (fun h' ω' => hφ _ _ (h' ω')))

/-- Order-equivalent relations give the same classes. -/
lemma TK_congr {β : Type*} {R R' : β → β → Prop} (h : ∀ a b, R a b ↔ R' a b) (k : Kind)
    (X Y : Ω → β) : TK k R X Y ↔ TK k R' X Y :=
  ⟨TK_map (R := R) (R' := R') id (fun a b => (h a b).1) k X Y,
   TK_map (R := R') (R' := R) id (fun a b => (h a b).2) k X Y⟩

/-! ### Real functions as acts -/

local instance (priority := 1) stateTopology (α : Type*) : TopologicalSpace α := ⊥

open Classical in
/-- A real function as a bounded measurable act (`0` if it is not one). -/
def toAct (f : Ω → ℝ) : Act Ω :=
  if h : Measurable f ∧ ∃ c : ℝ, ∀ w, ‖f w‖ ≤ c then actOf f h.1 h.2.choose h.2.choose_spec else 0

lemma toAct_val {f : Ω → ℝ} (hf : Measurable f) (hb : ∃ c : ℝ, ∀ w, ‖f w‖ ≤ c) (w : Ω) :
    (toAct f).val w = f w := by
  unfold toAct
  split_ifs with h
  · rfl
  · exact absurd ⟨hf, hb⟩ h

lemma act_ext {X Y : Act Ω} (h : ∀ w, X.val w = Y.val w) : X = Y :=
  Subtype.ext (BoundedContinuousFunction.ext h)

@[simp] lemma smul_val (a : ℝ) (X : Act Ω) (w : Ω) : (a • X).val w = a * X.val w := rfl
@[simp] lemma sub_val (X Y : Act Ω) (w : Ω) : (X - Y).val w = X.val w - Y.val w := rfl
@[simp] lemma zero_val (w : Ω) : (0 : Act Ω).val w = 0 := rfl

lemma indicatorAct_val (s : Event Ω) (w : Ω) :
    (indicatorAct s).val w = s.val.indicator (fun _ => (1:ℝ)) w := rfl

lemma act_bound (X : Act Ω) (w : Ω) : |X.val w| ≤ ‖X‖ := X.val.norm_coe_le_norm w

/-- Properties of a representing functional `I = E_P`. -/
lemma rep_const {P : Probability Ω} {I : Act Ω → ℝ} (h : Represents P I) (c : ℝ) :
    I (constant Ω c) = c := by
  obtain ⟨L, rfl, hL⟩ := h
  have hc1 : L (constant Ω 1) = 1 := by rw [← RduThmB.indicator_univ, hL]; exact P.normalized
  have e : constant Ω c = c • constant Ω 1 := act_ext (fun w => by simp)
  rw [e, L.map_smul, hc1, smul_eq_mul, mul_one]

lemma rep_mono {P : Probability Ω} {I : Act Ω → ℝ} (h : Represents P I) {X Y : Act Ω}
    (hXY : ∀ w, X.val w ≤ Y.val w) : I X ≤ I Y := by
  obtain ⟨L, rfl, hL⟩ := h
  have hn := nonnegative_of_represents ⟨L, rfl, hL⟩ (X := Y - X)
    (fun w => by simp only [sub_val]; linarith [hXY w])
  rwa [L.map_sub, sub_nonneg] at hn

lemma rep_add {P : Probability Ω} {I : Act Ω → ℝ} (h : Represents P I) (X Y : Act Ω) :
    I (X + Y) = I X + I Y := by
  obtain ⟨L, rfl, _⟩ := h
  exact L.map_add X Y

lemma rep_smul {P : Probability Ω} {I : Act Ω → ℝ} (h : Represents P I) (a : ℝ) (X : Act Ω) :
    I (a • X) = a * I X := by
  obtain ⟨L, rfl, _⟩ := h
  rw [L.map_smul, smul_eq_mul]

lemma rep_ind {P : Probability Ω} {I : Act Ω → ℝ} (h : Represents P I) (s : Event Ω) :
    I (indicatorAct s) = P.mass s := by
  obtain ⟨L, rfl, hL⟩ := h
  exact hL s

/-- `I (toAct f) = I (toAct g)` style computations: equality of acts from equality of values. -/
lemma toAct_eq_of {f : Ω → ℝ} (hf : Measurable f) (hb : ∃ c : ℝ, ∀ w, ‖f w‖ ≤ c) (Z : Act Ω)
    (h : ∀ w, f w = Z.val w) : toAct f = Z :=
  act_ext (fun w => by rw [toAct_val hf hb, h])

/-! ### Utility of an act -/

/-- The order on outcomes induced by a utility. -/
def Ru (U : C → ℝ) : C → C → Prop := fun a b => U b ≤ U a

/-- Mixture continuity of a utility. -/
def MixCont (U : C → ℝ) : Prop :=
  ∀ x y : C, ContinuousOn (fun α : ℝ => U (mix α x y)) (Icc 0 1)

lemma isAct_Ru_iff {U : C → ℝ} {R : C → C → Prop} (h : ∀ a b, R a b ↔ U b ≤ U a) (X : Ω → C) :
    IsAct R X ↔ IsAct (Ru U) X := by
  unfold IsAct Ru
  simp only [h]

/-- For a mixture-continuous utility, `U ∘ X` is a bounded measurable real function for every act. -/
lemma util_measurable {U : C → ℝ} (hU : MixCont U) {X : Ω → C} (hX : IsAct (Ru U) X) :
    Measurable (fun ω => U (X ω)) ∧ ∃ c : ℝ, ∀ w, ‖U (X w)‖ ≤ c := by
  obtain ⟨h1, _, lo, hi, hb⟩ := hX
  refine ⟨measurable_of_Ici fun t => ?_, |U lo| + |U hi|, fun w => ?_⟩
  · change MeasurableSet {ω | t ≤ U (X ω)}
    by_cases hlo : t ≤ U lo
    · have : {ω | t ≤ U (X ω)} = univ :=
        eq_univ_of_forall fun ω => le_trans hlo (hb ω).2
      rw [this]; exact MeasurableSet.univ
    by_cases hhi : U hi < t
    · have : {ω | t ≤ U (X ω)} = ∅ :=
        eq_empty_of_forall_notMem fun ω (h : t ≤ U (X ω)) => by
          have := (hb ω).1; simp only [Ru] at this; linarith
      rw [this]; exact MeasurableSet.empty
    push_neg at hlo hhi
    have hc := hU hi lo
    obtain ⟨α, _, hα⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc
      (show t ∈ Icc (U (mix 0 hi lo)) (U (mix 1 hi lo)) by
        rw [mix_zero, mix_one]; exact ⟨hlo.le, hhi⟩)
    have := h1 (mix α hi lo)
    simp only [Ru] at this
    change U (mix α hi lo) = t at hα
    rwa [hα] at this
  · rw [Real.norm_eq_abs, abs_le]
    have := (hb w).1; have := (hb w).2
    simp only [Ru] at *
    constructor <;> cases abs_cases (U lo) <;> cases abs_cases (U hi) <;> linarith

end RduCarry
