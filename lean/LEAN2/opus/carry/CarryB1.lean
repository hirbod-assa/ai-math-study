/-
rdu:carry (b), first half: the representation on the acts between two strictly ranked outcomes.

Setting (document, "Preference statements"): outcomes form a mixture space `C` (`MixSpace`); `R` is a
weak order on `C` (`R x y` reads `x ≽ y`), which is the preference order on outcomes
(`pref (cst x) (cst y) ↔ R x y`); acts are the maps `Ω → C` that are measurable and bounded for `R`
(`IsAct R`); `pref` is a relation on acts.  The axioms of (b) are collected in `IndepAxioms k R pref`
(`k` selects `T_min`, `T_max` or `T_min ∪ T_max`, defined with `R`): weak order on acts, monotone,
mixture continuous, `T`-independent.

This file follows the document's proof: for outcomes `lo ≺ hi`, every act `X` between `lo` and `hi` is
indifferent to a unique `p* = p hi + (1-p) lo` (`MP X = p`); `MP` is `T`-affine on the acts
`f* : ω ↦ (f ω)*` (`T`-independence twice, once with a constant act); `I(f) = MP(f*)` is then a
monotone `T`-affine functional on `D = {f : Ω → [0,1]}` (bounded measurable), whose interior contains the
constant `1/2`, so part (a) (`carry_a`, the checked file rdu_carry.lean) makes it affine and
`affine_extension` + `expectation_iff` (checked) give `I = E_P` for a finitely additive `P`.
The mixture space theorem is not needed separately: on outcomes `MP` itself is the affine utility.
The strict monotonicity `p > q ⇒ p* ≻ q*` (Herstein–Milnor) is proved from mixture continuity and
indifference-independence on outcomes (`strict_mix`).
-/
import CarryD

noncomputable section

open Set Filter Topology RduThmB LPDEA.D448

namespace RduCarry

open MixSpace

variable {C : Type*} [MixSpace C]

/-- Indifference and strict preference for an order `Q` on outcomes. -/
def Ind (Q : C → C → Prop) (x y : C) : Prop := Q x y ∧ Q y x
def Str (Q : C → C → Prop) (x y : C) : Prop := Q x y ∧ ¬ Q y x

/-- The outcome-level consequences of the axioms. -/
structure OutAx (Q : C → C → Prop) : Prop where
  wo : WeakOrd Q
  cont : ∀ x y z : C, IsClosed {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ Q (mix α x z) y} ∧
    IsClosed {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ Q y (mix α x z)}
  indep : ∀ (x y z : C) (α : ℝ), Ind Q x y → 0 < α → α < 1 → Ind Q (mix α x z) (mix α y z)

section outcome

variable {Q : C → C → Prop}

lemma OutAx.flip (h : OutAx Q) : OutAx (fun a b => Q b a) where
  wo := ⟨fun x y => (h.wo.total x y).symm, fun x y z h1 h2 => h.wo.trans _ _ _ h2 h1⟩
  cont x y z := ⟨(h.cont x y z).2, (h.cont x y z).1⟩
  indep x y z α hxy h0 h1 :=
    ⟨(h.indep x y z α ⟨hxy.2, hxy.1⟩ h0 h1).2, (h.indep x y z α ⟨hxy.2, hxy.1⟩ h0 h1).1⟩

/-- If `x ≻ y` then `x ≻ l x + (1-l) y` for `l < 1`. -/
lemma strict_mix (h : OutAx Q) {x y : C} (hxy : Str Q x y) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) :
    Str Q x (mix l x y) := by
  by_contra hns
  have hm : Q (mix l x y) x := by
    rcases h.wo.total x (mix l x y) with h1 | h1
    · by_contra h2; exact hns ⟨h1, h2⟩
    · exact h1
  have hc := h.cont x x y
  have hpc := (isPreconnected_closed_iff).1 (isPreconnected_Icc (a := (0:ℝ)) (b := l))
  have cover : Icc (0:ℝ) l ⊆ {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ Q (mix α x y) x} ∪
      {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ Q x (mix α x y)} := by
    intro β hβ
    have hb : β ∈ Icc (0:ℝ) 1 := ⟨hβ.1, by linarith [hβ.2]⟩
    rcases h.wo.total (mix β x y) x with q | q
    · exact Or.inl ⟨hb, q⟩
    · exact Or.inr ⟨hb, q⟩
  obtain ⟨β, hβ, ⟨-, hβ1⟩, ⟨-, hβ2⟩⟩ := hpc _ _ hc.1 hc.2 cover
    ⟨l, right_mem_Icc.2 hl0, ⟨hl0, hl1.le⟩, hm⟩
    ⟨0, left_mem_Icc.2 hl0, ⟨le_rfl, zero_le_one⟩, by rw [mix_zero]; exact hxy.1⟩
  have hβ0 : 0 < β := by
    rcases eq_or_lt_of_le hβ.1 with e | e
    · rw [← e, mix_zero] at hβ1; exact absurd hβ1 hxy.2
    · exact e
  have hβ1' : β < 1 := lt_of_le_of_lt hβ.2 hl1
  have step : ∀ γ : ℝ, 0 < γ → γ < 1 → Ind Q (mix γ x y) (mix (γ * β) x y) := by
    intro γ h0 h1
    have r := h.indep x (mix β x y) y γ ⟨hβ2, hβ1⟩ h0 h1
    rwa [mix_assoc _ _ _ _ ⟨h0.le, h1.le⟩ ⟨hβ0.le, hβ1'.le⟩] at r
  have chain : ∀ n : ℕ, Ind Q x (mix (β ^ (n + 1)) x y) := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]; exact ⟨hβ2, hβ1⟩
    | succ n ih =>
      have hp0 : 0 < β ^ (n + 1) := pow_pos hβ0 _
      have hp1 : β ^ (n + 1) < 1 := pow_lt_one₀ hβ0.le hβ1' (by omega)
      have s := step _ hp0 hp1
      rw [show β ^ (n + 1) * β = β ^ (n + 1 + 1) by ring] at s
      exact ⟨h.wo.trans _ _ _ ih.1 s.1, h.wo.trans _ _ _ s.2 ih.2⟩
  have hlim : Tendsto (fun n : ℕ => β ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1').comp (tendsto_add_atTop_nat 1)
  have hmem : (0:ℝ) ∈ {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ Q (mix α x y) x} :=
    hc.1.mem_of_tendsto hlim (Eventually.of_forall fun n =>
      ⟨⟨(pow_pos hβ0 _).le, (pow_lt_one₀ hβ0.le hβ1' (by omega)).le⟩, (chain n).2⟩)
  have h0 := hmem.2
  rw [mix_zero] at h0
  exact hxy.2 h0

/-- If `x ≻ y` then `l x + (1-l) y ≻ y` for `l > 0`. -/
lemma strict_mix' (h : OutAx Q) {x y : C} (hxy : Str Q x y) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    Str Q (mix l x y) y := by
  have h' := strict_mix h.flip (x := y) (y := x) ⟨hxy.1, hxy.2⟩ (l := 1 - l) (by linarith)
    (by linarith)
  rw [← mix_comm l x y ⟨hl0.le, hl1⟩] at h'
  exact ⟨h'.1, h'.2⟩

/-- `p* = p hi + (1-p) lo`. -/
def star (lo hi : C) (p : ℝ) : C := mix p hi lo

lemma star_one (lo hi : C) : star lo hi 1 = hi := mix_one hi lo
lemma star_zero (lo hi : C) : star lo hi 0 = lo := mix_zero hi lo

lemma star_strict (h : OutAx Q) {lo hi : C} (hlh : Str Q hi lo) {p q : ℝ} (hq : 0 ≤ q)
    (hqp : q < p) (hp : p ≤ 1) : Str Q (star lo hi p) (star lo hi q) := by
  have hp0 : 0 < p := lt_of_le_of_lt hq hqp
  have h1 : Str Q (star lo hi p) lo := strict_mix' h hlh hp0 hp
  have hr : q / p ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hq hp0.le, (div_le_one hp0).2 hqp.le⟩
  have h2 := strict_mix h h1 hr.1 ((div_lt_one hp0).2 hqp)
  unfold star at h2 ⊢
  rwa [mix_assoc _ _ _ _ hr ⟨hp0.le, hp⟩, div_mul_cancel₀ _ hp0.ne'] at h2

lemma star_le_iff (h : OutAx Q) {lo hi : C} (hlh : Str Q hi lo) {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) : Q (star lo hi p) (star lo hi q) ↔ q ≤ p := by
  constructor
  · intro hpq
    by_contra hc
    rw [not_le] at hc
    exact (star_strict h hlh hp.1 hc hq.2).2 hpq
  · intro hqp
    rcases eq_or_lt_of_le hqp with e | e
    · rw [e]; exact h.wo.refl _
    · exact (star_strict h hlh hq.1 e hp.2).1

end outcome

/-! ### Acts and the axioms of (b) -/

variable {Ω : Type*} [MeasurableSpace Ω]

local instance (priority := 1) stateTopologyB (α : Type*) : TopologicalSpace α := ⊥

/-- `x` lies between `lo` and `hi`. -/
def Btw (R : C → C → Prop) (lo hi x : C) : Prop := R hi x ∧ R x lo
/-- The act `X` lies between `lo` and `hi`. -/
def Between (R : C → C → Prop) (lo hi : C) (X : Ω → C) : Prop := ∀ ω, Btw R lo hi (X ω)

/-- The axioms of rdu:carry (b): weak order, monotone, mixture continuous, `T`-independence
(`T = TK k R`), all on acts. -/
structure IndepAxioms (k : Kind) (R : C → C → Prop) (pref : (Ω → C) → (Ω → C) → Prop) : Prop where
  total : ∀ X Y, IsAct R X → IsAct R Y → pref X Y ∨ pref Y X
  trans : ∀ X Y Z, IsAct R X → IsAct R Y → IsAct R Z → pref X Y → pref Y Z → pref X Z
  mono : ∀ X Y, IsAct R X → IsAct R Y → (∀ ω, R (X ω) (Y ω)) → pref X Y
  mixcont : ∀ X Y Z, IsAct R X → IsAct R Y → IsAct R Z →
    IsClosed {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ pref (mixA α X Z) Y} ∧
    IsClosed {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ pref Y (mixA α X Z)}
  indep : ∀ (X Z : Ω → C) (x : C) (α : ℝ), IsAct R X → IsAct R Z → TK k R X Z →
    pref X (cst Ω x) → pref (cst Ω x) X → 0 < α → α < 1 →
    pref (mixA α X Z) (mixA α (cst Ω x) Z) ∧ pref (mixA α (cst Ω x) Z) (mixA α X Z)

/-- The standing setting of (b) plus its axioms. -/
structure Hyp (k : Kind) (R : C → C → Prop) (pref : (Ω → C) → (Ω → C) → Prop) : Prop where
  hR : WeakOrd R
  hpR : ∀ x y, pref (cst Ω x) (cst Ω y) ↔ R x y
  ax : IndepAxioms k R pref

open Classical in
/-- The matching probability: `X ∼ (MP X)*`. -/
def MP (pref : (Ω → C) → (Ω → C) → Prop) (lo hi : C) (X : Ω → C) : ℝ :=
  if h : ∃ p ∈ Icc (0:ℝ) 1, pref X (cst Ω (star lo hi p)) ∧ pref (cst Ω (star lo hi p)) X
  then h.choose else 0

/-- `MP` on outcomes (the utility on `[lo, hi]`). -/
def mpO (pref : (Ω → C) → (Ω → C) → Prop) (lo hi x : C) : ℝ := MP pref lo hi (cst Ω x)

/-- The act `ω ↦ (f ω)*`. -/
def seg (lo hi : C) (f : Ω → ℝ) : Ω → C := fun ω => star lo hi (f ω)

lemma TK_map' {β γ : Type*} {R : β → β → Prop} {R' : γ → γ → Prop} (S : β → Prop) (φ : β → γ)
    (hφ : ∀ a b, S a → S b → R a b → R' (φ a) (φ b)) (k : Kind) (X Y : Ω → β)
    (hX : ∀ ω, S (X ω)) (hY : ∀ ω, S (Y ω)) (h : TK k R X Y) :
    TK k R' (fun ω => φ (X ω)) (fun ω => φ (Y ω)) := by
  cases k
  · exact fun ω => (h ω).imp (fun h' ω' => hφ _ _ (hX _) (hX _) (h' ω'))
      (fun h' ω' => hφ _ _ (hY _) (hY _) (h' ω'))
  · exact fun ω => (h ω).imp (fun h' ω' => hφ _ _ (hX _) (hX _) (h' ω'))
      (fun h' ω' => hφ _ _ (hY _) (hY _) (h' ω'))
  · exact h.imp
      (fun h ω => (h ω).imp (fun h' ω' => hφ _ _ (hX _) (hX _) (h' ω'))
        (fun h' ω' => hφ _ _ (hY _) (hY _) (h' ω')))
      (fun h ω => (h ω).imp (fun h' ω' => hφ _ _ (hX _) (hX _) (h' ω'))
        (fun h' ω' => hφ _ _ (hY _) (hY _) (h' ω')))

section hyp

variable {k : Kind} {R : C → C → Prop} {pref : (Ω → C) → (Ω → C) → Prop}

lemma Hyp.out (H : Hyp k R pref) : OutAx R where
  wo := H.hR
  cont x y z := by
    have h := H.ax.mixcont (cst Ω x) (cst Ω y) (cst Ω z) (isAct_cst H.hR x) (isAct_cst H.hR y)
      (isAct_cst H.hR z)
    simp only [mixA_cst, H.hpR] at h
    exact h
  indep x y z α hxy h0 h1 := by
    have h := H.ax.indep (cst Ω x) (cst Ω z) y α (isAct_cst H.hR x) (isAct_cst H.hR z)
      (TK_const_left H.hR.refl k (cst Ω z) x) ((H.hpR x y).2 hxy.1) ((H.hpR y x).2 hxy.2) h0 h1
    simp only [mixA_cst, H.hpR] at h
    exact h

lemma Hyp.ind_trans (H : Hyp k R pref) {x y z : C} (h1 : Ind R x y) (h2 : Ind R y z) : Ind R x z :=
  ⟨H.hR.trans _ _ _ h1.1 h2.1, H.hR.trans _ _ _ h2.2 h1.2⟩

variable (H : Hyp k R pref) {lo hi : C} (hlh : Str R hi lo)
include H hlh

lemma mp_exists {X : Ω → C} (hX : IsAct R X) (hb : Between R lo hi X) :
    ∃ p ∈ Icc (0:ℝ) 1, pref X (cst Ω (star lo hi p)) ∧ pref (cst Ω (star lo hi p)) X := by
  have hc := H.ax.mixcont (cst Ω hi) X (cst Ω lo) (isAct_cst H.hR hi) hX (isAct_cst H.hR lo)
  have hpc := (isPreconnected_closed_iff).1 (isPreconnected_Icc (a := (0:ℝ)) (b := 1))
  have cover : Icc (0:ℝ) 1 ⊆ {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ pref (mixA α (cst Ω hi) (cst Ω lo)) X} ∪
      {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ pref X (mixA α (cst Ω hi) (cst Ω lo))} := by
    intro β hβ
    rcases H.ax.total (mixA β (cst Ω hi) (cst Ω lo)) X
      (by rw [mixA_cst]; exact isAct_cst H.hR _) hX with q | q
    · exact Or.inl ⟨hβ, q⟩
    · exact Or.inr ⟨hβ, q⟩
  have n1 : pref (mixA 1 (cst Ω hi) (cst Ω lo)) X := by
    rw [mixA_cst, mix_one]
    exact H.ax.mono _ _ (isAct_cst H.hR hi) hX (fun ω => (hb ω).1)
  have n2 : pref X (mixA 0 (cst Ω hi) (cst Ω lo)) := by
    rw [mixA_cst, mix_zero]
    exact H.ax.mono _ _ hX (isAct_cst H.hR lo) (fun ω => (hb ω).2)
  obtain ⟨p, hp, ⟨-, h1⟩, ⟨-, h2⟩⟩ := hpc _ _ hc.1 hc.2 cover
    ⟨1, right_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, n1⟩
    ⟨0, left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one, n2⟩
  exact ⟨p, hp, h2, h1⟩

lemma MP_spec {X : Ω → C} (hX : IsAct R X) (hb : Between R lo hi X) :
    MP pref lo hi X ∈ Icc (0:ℝ) 1 ∧ pref X (cst Ω (star lo hi (MP pref lo hi X))) ∧
      pref (cst Ω (star lo hi (MP pref lo hi X))) X := by
  have h := mp_exists H hlh hX hb
  rw [MP, dif_pos h]
  exact h.choose_spec

lemma MP_eq {X : Ω → C} (hX : IsAct R X) (hb : Between R lo hi X) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (h1 : pref X (cst Ω (star lo hi p))) (h2 : pref (cst Ω (star lo hi p)) X) :
    MP pref lo hi X = p := by
  obtain ⟨hm, s1, s2⟩ := MP_spec H hlh hX hb
  have a1 := H.ax.trans _ _ _ (isAct_cst H.hR _) hX (isAct_cst H.hR _) s2 h1
  have a2 := H.ax.trans _ _ _ (isAct_cst H.hR _) hX (isAct_cst H.hR _) h2 s1
  rw [H.hpR, star_le_iff H.out hlh hm hp] at a1
  rw [H.hpR, star_le_iff H.out hlh hp hm] at a2
  linarith

lemma MP_rep {X Y : Ω → C} (hX : IsAct R X) (hbX : Between R lo hi X) (hY : IsAct R Y)
    (hbY : Between R lo hi Y) : pref X Y ↔ MP pref lo hi Y ≤ MP pref lo hi X := by
  obtain ⟨mX, sX1, sX2⟩ := MP_spec H hlh hX hbX
  obtain ⟨mY, sY1, sY2⟩ := MP_spec H hlh hY hbY
  rw [← star_le_iff H.out hlh mX mY, ← H.hpR]
  constructor
  · intro h
    exact H.ax.trans _ _ _ (isAct_cst H.hR _) hX (isAct_cst H.hR _) sX2
      (H.ax.trans _ _ _ hX hY (isAct_cst H.hR _) h sY1)
  · intro h
    exact H.ax.trans _ _ _ hX (isAct_cst H.hR _) hY sX1
      (H.ax.trans _ _ _ (isAct_cst H.hR _) (isAct_cst H.hR _) hY h sY2)

lemma between_cst {x : C} (hx : Btw R lo hi x) : Between R lo hi (cst Ω x) := fun _ => hx

lemma mpO_spec {x : C} (hx : Btw R lo hi x) :
    mpO pref lo hi x ∈ Icc (0:ℝ) 1 ∧ Ind R x (star lo hi (mpO pref lo hi x)) := by
  obtain ⟨m, s1, s2⟩ := MP_spec H hlh (isAct_cst H.hR x) (between_cst H hlh hx)
  exact ⟨m, (H.hpR _ _).1 s1, (H.hpR _ _).1 s2⟩

lemma mpO_eq {x : C} (hx : Btw R lo hi x) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (h : Ind R x (star lo hi p)) : mpO pref lo hi x = p :=
  MP_eq H hlh (isAct_cst H.hR x) (between_cst H hlh hx) hp ((H.hpR _ _).2 h.1) ((H.hpR _ _).2 h.2)

lemma mpO_rep {x y : C} (hx : Btw R lo hi x) (hy : Btw R lo hi y) :
    R x y ↔ mpO pref lo hi y ≤ mpO pref lo hi x := by
  rw [← H.hpR]
  exact MP_rep H hlh (isAct_cst H.hR x) (between_cst H hlh hx) (isAct_cst H.hR y)
    (between_cst H hlh hy)

lemma btw_star {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : Btw R lo hi (star lo hi p) := by
  constructor
  · have := (star_le_iff H.out hlh (p := 1) (q := p) ⟨zero_le_one, le_rfl⟩ hp).2 hp.2
    rwa [star_one] at this
  · have := (star_le_iff H.out hlh (p := p) (q := 0) hp ⟨le_rfl, zero_le_one⟩).2 hp.1
    rwa [star_zero] at this

lemma btw_of_ind {x y : C} (hy : Btw R lo hi y) (h : Ind R x y) : Btw R lo hi x :=
  ⟨H.hR.trans _ _ _ hy.1 h.2, H.hR.trans _ _ _ h.1 hy.2⟩

lemma mpO_lo : mpO pref lo hi lo = 0 := by
  have hb : Btw R lo hi lo := by
    have := btw_star H hlh (p := 0) ⟨le_rfl, zero_le_one⟩; rwa [star_zero] at this
  exact mpO_eq H hlh hb ⟨le_rfl, zero_le_one⟩ (by rw [star_zero]; exact ⟨H.hR.refl _, H.hR.refl _⟩)

lemma mpO_hi : mpO pref lo hi hi = 1 := by
  have hb : Btw R lo hi hi := by
    have := btw_star H hlh (p := 1) ⟨zero_le_one, le_rfl⟩; rwa [star_one] at this
  exact mpO_eq H hlh hb ⟨zero_le_one, le_rfl⟩ (by rw [star_one]; exact ⟨H.hR.refl _, H.hR.refl _⟩)

/-- `MP` is affine on outcomes between `lo` and `hi` (and mixtures stay between). -/
lemma mpO_affine {x y : C} (hx : Btw R lo hi x) (hy : Btw R lo hi y) {α : ℝ}
    (hα : α ∈ Icc (0:ℝ) 1) : Btw R lo hi (mix α x y) ∧
      mpO pref lo hi (mix α x y) = α * mpO pref lo hi x + (1 - α) * mpO pref lo hi y := by
  rcases eq_or_lt_of_le hα.1 with e | e0
  · subst e; rw [mix_zero]; exact ⟨hy, by ring⟩
  rcases eq_or_lt_of_le hα.2 with e | e1
  · subst e; rw [mix_one]; exact ⟨hx, by ring⟩
  obtain ⟨hp, hxp⟩ := mpO_spec H hlh hx
  obtain ⟨hq, hyq⟩ := mpO_spec H hlh hy
  set p := mpO pref lo hi x
  set q := mpO pref lo hi y
  have i1 := H.out.indep x (star lo hi p) y α hxp e0 e1
  have i2 := H.out.indep y (star lo hi q) (star lo hi p) (1 - α) hyq (by linarith) (by linarith)
  have h1α : (1 - α) ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [mix_comm α (star lo hi p) y hα] at i1
  have e2 : mix (1 - α) (star lo hi q) (star lo hi p) = star lo hi (α * p + (1 - α) * q) := by
    unfold star
    rw [mix_seg _ _ _ h1α hq hp]
    congr 1; ring
  rw [e2] at i2
  have hr : α * p + (1 - α) * q ∈ Icc (0:ℝ) 1 :=
    ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩
  have hi := H.ind_trans i1 i2
  have hb := btw_of_ind H hlh (btw_star H hlh hr) hi
  exact ⟨hb, mpO_eq H hlh hb hr hi⟩

/-! #### The acts `f*` -/

lemma seg_meas {f : Ω → ℝ} (hf : Measurable f) (hf01 : ∀ ω, f ω ∈ Icc (0:ℝ) 1) (x : C) :
    MeasurableSet {ω | R (seg lo hi f ω) x} ∧ MeasurableSet {ω | R x (seg lo hi f ω)} := by
  have bs := fun ω => btw_star H hlh (hf01 ω)
  by_cases h1 : R hi x
  · by_cases h2 : R x lo
    · obtain ⟨hq, hxq⟩ := mpO_spec H hlh ⟨h1, h2⟩
      set q := mpO pref lo hi x
      have e1 : {ω | R (seg lo hi f ω) x} = {ω | q ≤ f ω} := by
        ext ω
        simp only [mem_ofPred_eq, seg]
        rw [← star_le_iff H.out hlh (hf01 ω) hq]
        exact ⟨fun h => H.hR.trans _ _ _ h hxq.1, fun h => H.hR.trans _ _ _ h hxq.2⟩
      have e2 : {ω | R x (seg lo hi f ω)} = {ω | f ω ≤ q} := by
        ext ω
        simp only [mem_ofPred_eq, seg]
        rw [← star_le_iff H.out hlh hq (hf01 ω)]
        exact ⟨fun h => H.hR.trans _ _ _ hxq.2 h, fun h => H.hR.trans _ _ _ hxq.1 h⟩
      rw [e1, e2]
      exact ⟨measurableSet_le measurable_const hf, measurableSet_le hf measurable_const⟩
    · have hl : R lo x := (H.hR.total x lo).resolve_left h2
      have e1 : {ω | R (seg lo hi f ω) x} = univ :=
        eq_univ_of_forall fun ω => H.hR.trans _ _ _ (bs ω).2 hl
      have e2 : {ω | R x (seg lo hi f ω)} = ∅ :=
        eq_empty_of_forall_notMem fun ω (h : R x _) => h2 (H.hR.trans _ _ _ h (bs ω).2)
      rw [e1, e2]
      exact ⟨MeasurableSet.univ, MeasurableSet.empty⟩
  · have hh : R x hi := (H.hR.total hi x).resolve_left h1
    have e1 : {ω | R (seg lo hi f ω) x} = ∅ :=
      eq_empty_of_forall_notMem fun ω (h : R _ x) => h1 (H.hR.trans _ _ _ (bs ω).1 h)
    have e2 : {ω | R x (seg lo hi f ω)} = univ :=
      eq_univ_of_forall fun ω => H.hR.trans _ _ _ hh (bs ω).1
    rw [e1, e2]
    exact ⟨MeasurableSet.empty, MeasurableSet.univ⟩

lemma seg_isAct {f : Ω → ℝ} (hf : Measurable f) (hf01 : ∀ ω, f ω ∈ Icc (0:ℝ) 1) :
    IsAct R (seg lo hi f) ∧ Between R lo hi (seg lo hi f) :=
  ⟨⟨fun x => (seg_meas H hlh hf hf01 x).1, fun x => (seg_meas H hlh hf hf01 x).2, lo, hi,
    fun ω => btw_star H hlh (hf01 ω)⟩, fun ω => btw_star H hlh (hf01 ω)⟩

omit H hlh in
lemma seg_mix {α : ℝ} (hα : α ∈ Icc (0:ℝ) 1) {f g : Ω → ℝ} (hf01 : ∀ ω, f ω ∈ Icc (0:ℝ) 1)
    (hg01 : ∀ ω, g ω ∈ Icc (0:ℝ) 1) :
    mixA α (seg lo hi f) (seg lo hi g) = seg lo hi (fun ω => α * f ω + (1 - α) * g ω) := by
  funext ω
  exact mix_seg α (f ω) (g ω) hα (hf01 ω) (hg01 ω) hi lo

lemma seg_TK {f g : Ω → ℝ} (hf01 : ∀ ω, f ω ∈ Icc (0:ℝ) 1) (hg01 : ∀ ω, g ω ∈ Icc (0:ℝ) 1)
    (hT : TK k realR f g) : TK k R (seg lo hi f) (seg lo hi g) :=
  TK_map' (fun t => t ∈ Icc (0:ℝ) 1) (star lo hi)
    (fun a b ha hb hab => (star_le_iff H.out hlh ha hb).2 hab) k f g hf01 hg01 hT

/-- `MP` is `T`-affine on the acts `f*`. -/
lemma MP_Taffine {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ ω, f ω ∈ Icc (0:ℝ) 1) (hg01 : ∀ ω, g ω ∈ Icc (0:ℝ) 1) (hT : TK k realR f g)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    MP pref lo hi (seg lo hi (fun ω => α * f ω + (1 - α) * g ω)) =
      α * MP pref lo hi (seg lo hi f) + (1 - α) * MP pref lo hi (seg lo hi g) := by
  obtain ⟨hX, hbX⟩ := seg_isAct H hlh hf hf01
  obtain ⟨hY, hbY⟩ := seg_isAct H hlh hg hg01
  obtain ⟨hp, sX1, sX2⟩ := MP_spec H hlh hX hbX
  obtain ⟨hq, sY1, sY2⟩ := MP_spec H hlh hY hbY
  set p := MP pref lo hi (seg lo hi f)
  set q := MP pref lo hi (seg lo hi g)
  have hα : α ∈ Icc (0:ℝ) 1 := ⟨h0.le, h1.le⟩
  have h1α : (1 - α) ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hr : α * p + (1 - α) * q ∈ Icc (0:ℝ) 1 :=
    ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩
  have hfg01 : ∀ ω, α * f ω + (1 - α) * g ω ∈ Icc (0:ℝ) 1 := fun ω =>
    ⟨by nlinarith [(hf01 ω).1, (hg01 ω).1], by nlinarith [(hf01 ω).2, (hg01 ω).2]⟩
  have hpg01 : ∀ ω, α * p + (1 - α) * g ω ∈ Icc (0:ℝ) 1 := fun ω =>
    ⟨by nlinarith [hp.1, (hg01 ω).1], by nlinarith [hp.2, (hg01 ω).2]⟩
  -- first use of `T`-independence: the pair `(f*, g*)`
  have i1 := H.ax.indep _ _ (star lo hi p) α hX hY (seg_TK H hlh hf01 hg01 hT) sX1 sX2 h0 h1
  -- second use: the pair `(g*, p*)`, which contains a constant act
  have i2 := H.ax.indep _ (cst Ω (star lo hi p)) (star lo hi q) (1 - α) hY (isAct_cst H.hR _)
    (TK_const_right H.hR.refl k _ _) sY1 sY2 (by linarith) (by linarith)
  have e1 : mixA α (cst Ω (star lo hi p)) (seg lo hi g) =
      mixA (1 - α) (seg lo hi g) (cst Ω (star lo hi p)) := by
    funext ω; exact mix_comm α _ _ hα
  have e1' : mixA α (cst Ω (star lo hi p)) (seg lo hi g) =
      seg lo hi (fun ω => α * p + (1 - α) * g ω) := by
    funext ω; exact mix_seg α p (g ω) hα hp (hg01 ω) hi lo
  have e2 : mixA (1 - α) (cst Ω (star lo hi q)) (cst Ω (star lo hi p)) =
      cst Ω (star lo hi (α * p + (1 - α) * q)) := by
    funext ω
    show mix (1 - α) (mix q hi lo) (mix p hi lo) = mix (α * p + (1 - α) * q) hi lo
    rw [mix_seg _ _ _ h1α hq hp]
    congr 1; ring
  rw [e2, ← e1] at i2
  rw [seg_mix hα hf01 hg01] at i1
  have aW : IsAct R (mixA α (cst Ω (star lo hi p)) (seg lo hi g)) := by
    rw [e1']; exact (seg_isAct H hlh (measurable_const.add (measurable_const.mul hg)) hpg01).1
  obtain ⟨hZ, hbZ⟩ := seg_isAct H hlh ((measurable_const.mul hf).add (measurable_const.mul hg))
    hfg01
  exact MP_eq H hlh hZ hbZ hr
    (H.ax.trans _ _ _ hZ aW (isAct_cst H.hR _) i1.1 i2.1)
    (H.ax.trans _ _ _ (isAct_cst H.hR _) aW hZ i2.2 i1.2)

end hyp

end RduCarry
