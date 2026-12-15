/-
rdu:carry (b) — independence with maxmin relatedness, on a mixture space of outcomes (opus/carry).

Statement (document): Let `T ∈ {T_min, T_max, T_min ∪ T_max}`. A preference is a weak order that is
monotone, mixture continuous and satisfies `T`-independence iff it has an SEU representation with affine
utility.

Formalised (`carry_b`): `C` any mixture space (`MixSpace`, Herstein–Milnor identities), `Ω` any nonempty
measurable space, `R` a weak order on `C` that is the preference order on outcomes
(`pref (cst x) (cst y) ↔ R x y`), acts = maps `Ω → C` measurable and bounded for `R` (`IsAct R`).
  `IndepAxioms k R pref ↔ SEU R pref`
where `SEU R pref` = there are a finitely additive probability `P`, `I = E_P` (`Represents P I`) and an
affine (mixture-preserving) `U : C → ℝ` with `X ≽ Y ↔ E_P U(X) ≥ E_P U(Y)` for all acts.

Proof: CarryB1/CarryB2 give, for every pair `lo ≺ hi`, an expected-utility representation on the acts
between `lo` and `hi` (`RangeRep`).  Here the representations are glued: fix a base pair `lo0 ≺ hi0`;
for nested ranges the utilities are positive affine transforms of each other (`nested`), so the utility
normalised to `0` at `lo0` and `1` at `hi0` does not depend on the range (`Ug_eq`); the probabilities
agree, because `P(E)` is read off the act `hi0` on `E`, `lo0` off `E` in every range (`I_eq_base`).
Every act lies between two outcomes, every pair of acts in a common range.  If all outcomes are
indifferent, all acts are indifferent (monotonicity) and a Dirac probability with `U = 0` works
(this needs `Ω` nonempty, as does the existence of any probability).
-/
import CarryB2

noncomputable section

open Set Filter Topology RduThmB LPDEA.D448

namespace RduCarry

open MixSpace

variable {C : Type*} [MixSpace C] {Ω : Type*} [MeasurableSpace Ω]

local instance (priority := 1) stateTopologyB3 (α : Type*) : TopologicalSpace α := ⊥

/-- SEU representation with affine utility: `X ≽ Y ↔ E_P U(X) ≥ E_P U(Y)` on acts. -/
def SEU (R : C → C → Prop) (pref : (Ω → C) → (Ω → C) → Prop) : Prop :=
  ∃ (P : Probability Ω) (I : Act Ω → ℝ) (U : C → ℝ), Represents P I ∧
    (∀ x y : C, ∀ α ∈ Icc (0:ℝ) 1, U (mix α x y) = α * U x + (1 - α) * U y) ∧
    ∀ X Y : Ω → C, IsAct R X → IsAct R Y → (pref X Y ↔ eu I U Y ≤ eu I U X)

/-! ### Small facts -/

lemma toAct_const (c : ℝ) : toAct (fun _ : Ω => c) = constant Ω c :=
  toAct_eq_of measurable_const ⟨|c|, fun _ => by rw [Real.norm_eq_abs]⟩ _ fun _ => rfl

lemma rep_twoCell {P : Probability Ω} {I : Act Ω → ℝ} (hI : Represents P I) (A : Event Ω)
    (φ : C → ℝ) (u v : C) :
    I (toAct (fun ω => φ (twoCell A.val u v ω))) = P.mass A * φ u + (1 - P.mass A) * φ v := by
  set Z : Act Ω := φ u • indicatorAct A + φ v • indicatorAct (complEv A) with hZ
  have hpt : ∀ w, φ (twoCell A.val u v w) = Z.val w := by
    intro w
    rw [hZ, add_value, smul_val, smul_val, indicatorAct_val, indicatorAct_val]
    by_cases h : w ∈ A.val
    · have h' : w ∉ (complEv A).val := fun h2 => h2 h
      rw [twoCell_pos h, Set.indicator_of_mem h, Set.indicator_of_notMem h']; ring
    · have h' : w ∈ (complEv A).val := h
      rw [twoCell_neg h, Set.indicator_of_notMem h, Set.indicator_of_mem h']; ring
  have e : (fun ω => φ (twoCell A.val u v ω)) = fun ω => Z.val ω := funext hpt
  have hm : Measurable (fun ω => φ (twoCell A.val u v ω)) := by rw [e]; exact Z.property
  have hb : ∃ c : ℝ, ∀ w, ‖φ (twoCell A.val u v w)‖ ≤ c :=
    ⟨‖Z‖, fun w => by rw [hpt, Real.norm_eq_abs]; exact act_bound Z w⟩
  rw [toAct_eq_of hm hb Z hpt, hZ, rep_add hI, rep_smul hI, rep_smul hI, rep_ind hI, rep_ind hI,
    mass_compl]
  ring

open Classical in
/-- The smaller of two outcomes. -/
def lowR (R : C → C → Prop) (a b : C) : C := if R a b then b else a
open Classical in
/-- The larger of two outcomes. -/
def upR (R : C → C → Prop) (a b : C) : C := if R a b then a else b

section wo

variable {R : C → C → Prop} (hR : WeakOrd R)
include hR

lemma lowR_1 (a b : C) : R a (lowR R a b) := by
  unfold lowR; split_ifs with h
  · exact h
  · exact hR.refl a
lemma lowR_2 (a b : C) : R b (lowR R a b) := by
  unfold lowR; split_ifs with h
  · exact hR.refl b
  · exact (hR.total a b).resolve_left h
lemma upR_1 (a b : C) : R (upR R a b) a := by
  unfold upR; split_ifs with h
  · exact hR.refl a
  · exact (hR.total a b).resolve_left h
lemma upR_2 (a b : C) : R (upR R a b) b := by
  unfold upR; split_ifs with h
  · exact h
  · exact hR.refl b

lemma str_of_sub {lo0 hi0 lo hi : C} (h0 : Str R hi0 lo0) (hl : R lo0 lo) (hh : R hi hi0) :
    Str R hi lo :=
  ⟨hR.trans _ _ _ hh (hR.trans _ _ _ h0.1 hl),
    fun h => h0.2 (hR.trans _ _ _ hl (hR.trans _ _ _ h hh))⟩

lemma btw_sub {lo1 hi1 lo2 hi2 x : C} (hl : R lo1 lo2) (hh : R hi2 hi1) (hx : Btw R lo1 hi1 x) :
    Btw R lo2 hi2 x :=
  ⟨hR.trans _ _ _ hh hx.1, hR.trans _ _ _ hx.2 hl⟩

lemma twoCell_isActR {A : Set Ω} (hA : MeasurableSet A) (u v : C) : IsAct R (twoCell A u v) := by
  refine ⟨fun x => twoCell_set_measurable hA (fun c => R c x) u v,
    fun x => twoCell_set_measurable hA (fun c => R x c) u v, lowR R u v, upR R u v, fun ω => ?_⟩
  by_cases h : ω ∈ A
  · rw [twoCell_pos h]; exact ⟨upR_1 hR u v, lowR_1 hR u v⟩
  · rw [twoCell_neg h]; exact ⟨upR_2 hR u v, lowR_2 hR u v⟩

end wo

/-! ### Consequences of a range representation -/

section rr

variable {R : C → C → Prop} {pref : (Ω → C) → (Ω → C) → Prop}

lemma rr_btw_lo (hR : WeakOrd R) {lo hi : C} (hlh : Str R hi lo) : Btw R lo hi lo :=
  ⟨hlh.1, hR.refl lo⟩
lemma rr_btw_hi (hR : WeakOrd R) {lo hi : C} (hlh : Str R hi lo) : Btw R lo hi hi :=
  ⟨hR.refl hi, hlh.1⟩

lemma rr_strict {lo hi : C} {mp : C → ℝ} {I : Act Ω → ℝ} (r : RangeRep R pref lo hi mp I)
    {x y : C} (hx : Btw R lo hi x) (hy : Btw R lo hi y) (h : Str R x y) : mp y < mp x := by
  have h1 := (r.mp_rep x y hx hy).1 h.1
  rcases eq_or_lt_of_le h1 with e | e
  · exact absurd ((r.mp_rep y x hy hx).2 e.symm.le) h.2
  · exact e

lemma rr_eq {lo hi : C} {mp : C → ℝ} {I : Act Ω → ℝ} (r : RangeRep R pref lo hi mp I)
    {x y : C} (hx : Btw R lo hi x) (hy : Btw R lo hi y) (h : Ind R x y) : mp x = mp y :=
  le_antisymm ((r.mp_rep y x hy hx).1 h.2) ((r.mp_rep x y hx hy).1 h.1)

lemma rr_unit (hR : WeakOrd R) {lo hi : C} (hlh : Str R hi lo) {mp : C → ℝ} {I : Act Ω → ℝ}
    (r : RangeRep R pref lo hi mp I) {x : C} (hx : Btw R lo hi x) : mp x ∈ Icc (0:ℝ) 1 := by
  have h1 := (r.mp_rep x lo hx (rr_btw_lo hR hlh)).1 hx.2
  have h2 := (r.mp_rep hi x (rr_btw_hi hR hlh) hx).1 hx.1
  rw [r.mp_lo] at h1; rw [r.mp_hi] at h2
  exact ⟨h1, h2⟩

/-- Nested ranges: the larger utility is a positive affine function of the smaller one. -/
lemma nested (hR : WeakOrd R) {lo1 hi1 lo2 hi2 : C} (h1 : Str R hi1 lo1) {mp1 mp2 : C → ℝ}
    {I1 I2 : Act Ω → ℝ} (r1 : RangeRep R pref lo1 hi1 mp1 I1) (r2 : RangeRep R pref lo2 hi2 mp2 I2)
    (hl : R lo1 lo2) (hh : R hi2 hi1) {x : C} (hx : Btw R lo1 hi1 x) :
    mp2 x = mp1 x * mp2 hi1 + (1 - mp1 x) * mp2 lo1 := by
  have hq := rr_unit hR h1 r1 hx
  obtain ⟨hz, hz1⟩ := r1.mp_affine hi1 lo1 (rr_btw_hi hR h1) (rr_btw_lo hR h1) (mp1 x) hq
  rw [r1.mp_hi, r1.mp_lo] at hz1
  have hzx : mp1 (mix (mp1 x) hi1 lo1) = mp1 x := by rw [hz1]; ring
  have hind : Ind R x (mix (mp1 x) hi1 lo1) :=
    ⟨(r1.mp_rep _ _ hx hz).2 hzx.le, (r1.mp_rep _ _ hz hx).2 hzx.ge⟩
  have e := rr_eq r2 (btw_sub hR hl hh hx) (btw_sub hR hl hh hz) hind
  obtain ⟨-, e2⟩ := r2.mp_affine hi1 lo1 (btw_sub hR hl hh (rr_btw_hi hR h1))
    (btw_sub hR hl hh (rr_btw_lo hR h1)) (mp1 x) hq
  rw [e, e2]

/-- Utility normalised to `0` at `lo0` and `1` at `hi0`. -/
def Nrm (mp : C → ℝ) (lo0 hi0 x : C) : ℝ := (mp x - mp lo0) / (mp hi0 - mp lo0)

lemma nested_nrm (hR : WeakOrd R) {lo0 hi0 : C} (h0 : Str R hi0 lo0) {lo1 hi1 lo2 hi2 : C}
    (h1 : Str R hi1 lo1) {mp1 mp2 : C → ℝ} {I1 I2 : Act Ω → ℝ}
    (r1 : RangeRep R pref lo1 hi1 mp1 I1) (r2 : RangeRep R pref lo2 hi2 mp2 I2)
    (hl : R lo1 lo2) (hh : R hi2 hi1) (b0 : Btw R lo1 hi1 lo0) (b1 : Btw R lo1 hi1 hi0)
    {x : C} (hx : Btw R lo1 hi1 x) : Nrm mp2 lo0 hi0 x = Nrm mp1 lo0 hi0 x := by
  have d1 := rr_strict r1 b1 b0 h0
  have d2 := rr_strict r2 (btw_sub hR hl hh b1) (btw_sub hR hl hh b0) h0
  have ex := nested hR h1 r1 r2 hl hh hx
  have el := nested hR h1 r1 r2 hl hh b0
  have eh := nested hR h1 r1 r2 hl hh b1
  unfold Nrm
  rw [div_eq_div_iff (by linarith) (by linarith), ex, el, eh]
  ring

end rr

/-! ### Gluing -/

open Classical in
/-- A chosen range representation for every pair of outcomes. -/
def rdat (R : C → C → Prop) (pref : (Ω → C) → (Ω → C) → Prop) (lo hi : C) :
    (C → ℝ) × (Act Ω → ℝ) :=
  if h : ∃ q : (C → ℝ) × (Act Ω → ℝ), RangeRep R pref lo hi q.1 q.2 then h.choose
  else (fun _ => 0, fun _ => 0)

/-- The global utility, normalised at a base pair `lo0 ≺ hi0`. -/
def Ug (R : C → C → Prop) (pref : (Ω → C) → (Ω → C) → Prop) (lo0 hi0 x : C) : ℝ :=
  Nrm (rdat R pref (lowR R lo0 x) (upR R hi0 x)).1 lo0 hi0 x

section glue

variable {k : Kind} {R : C → C → Prop} {pref : (Ω → C) → (Ω → C) → Prop}
  (H : Hyp k R pref)
include H

lemma rdat_spec {lo hi : C} (hlh : Str R hi lo) :
    RangeRep R pref lo hi (rdat R pref lo hi).1 (rdat R pref lo hi).2 := by
  have h : ∃ q : (C → ℝ) × (Act Ω → ℝ), RangeRep R pref lo hi q.1 q.2 := by
    obtain ⟨I, hI⟩ := range_exists H hlh
    exact ⟨(mpO pref lo hi, I), hI⟩
  rw [rdat, dif_pos h]
  exact h.choose_spec

variable {lo0 hi0 : C} (h0 : Str R hi0 lo0)
include h0

lemma Ug_eq {lo hi : C} {mp : C → ℝ} {I : Act Ω → ℝ} (r : RangeRep R pref lo hi mp I)
    (hl : R lo0 lo) (hh : R hi hi0) {x : C} (hx : Btw R lo hi x) :
    Ug R pref lo0 hi0 x = Nrm mp lo0 hi0 x := by
  have hR := H.hR
  set lx := lowR R lo0 x
  set hx' := upR R hi0 x
  have hs : Str R hx' lx := str_of_sub hR h0 (lowR_1 hR lo0 x) (upR_1 hR hi0 x)
  have rx := rdat_spec H hs
  have hl' : R lx lo := by
    show R (lowR R lo0 x) lo
    unfold lowR; split_ifs
    · exact hx.2
    · exact hl
  have hh' : R hi hx' := by
    show R hi (upR R hi0 x)
    unfold upR; split_ifs
    · exact hh
    · exact hx.1
  have b0 : Btw R lx hx' lo0 := ⟨hR.trans _ _ _ (upR_1 hR hi0 x) h0.1, lowR_1 hR lo0 x⟩
  have b1 : Btw R lx hx' hi0 := ⟨upR_1 hR hi0 x, hR.trans _ _ _ h0.1 (lowR_1 hR lo0 x)⟩
  have bx : Btw R lx hx' x := ⟨upR_2 hR hi0 x, lowR_2 hR lo0 x⟩
  exact (nested_nrm hR h0 hs rx r hl' hh' b0 b1 bx).symm

/-- All range representations containing the base use the same expectation. -/
lemma I_eq_base {lo hi : C} {mp : C → ℝ} {I : Act Ω → ℝ} (r : RangeRep R pref lo hi mp I)
    (hl : R lo0 lo) (hh : R hi hi0) : I = (rdat R pref lo0 hi0).2 := by
  have hR := H.hR
  have r0 := rdat_spec H h0
  set mp0 := (rdat R pref lo0 hi0).1
  set I0 := (rdat R pref lo0 hi0).2
  obtain ⟨P, hP⟩ := r.prob
  obtain ⟨P0, hP0⟩ := r0.prob
  have bl := rr_btw_lo hR h0
  have bh := rr_btw_hi hR h0
  have mass : ∀ E : Event Ω, P.mass E = P0.mass E := by
    intro E
    set q := P0.mass E
    have hq : q ∈ Icc (0:ℝ) 1 :=
      ⟨P0.nonnegative E, by have := mass_compl P0 E; have := P0.nonnegative (complEv E); linarith⟩
    set Z := twoCell E.val hi0 lo0
    have aZ : IsAct R Z := twoCell_isActR hR E.property hi0 lo0
    have bZ : Between R lo0 hi0 Z := fun ω => by
      by_cases h : ω ∈ E.val
      · rw [show Z ω = hi0 from twoCell_pos h]; exact bh
      · rw [show Z ω = lo0 from twoCell_neg h]; exact bl
    set m := mix q hi0 lo0
    obtain ⟨bm, hm⟩ := r0.mp_affine hi0 lo0 bh bl q hq
    rw [r0.mp_hi, r0.mp_lo] at hm
    have am : IsAct R (cst Ω m) := isAct_cst hR m
    have vZ0 : I0 (toAct (fun ω => mp0 (Z ω))) = q := by
      rw [rep_twoCell hP0, r0.mp_hi, r0.mp_lo]; ring
    have vm0 : I0 (toAct (fun _ : Ω => mp0 m)) = q := by
      rw [toAct_const, rep_const hP0, hm]; ring
    have p1 := (r0.pref_rep Z (cst Ω m) aZ am bZ (fun _ => bm)).2 (by
      show I0 (toAct (fun _ => mp0 m)) ≤ I0 (toAct (fun ω => mp0 (Z ω))); rw [vZ0, vm0])
    have p2 := (r0.pref_rep (cst Ω m) Z am aZ (fun _ => bm) bZ).2 (by
      show I0 (toAct (fun ω => mp0 (Z ω))) ≤ I0 (toAct (fun _ => mp0 m)); rw [vZ0, vm0])
    have sub : ∀ y, Btw R lo0 hi0 y → Btw R lo hi y := fun y hy => btw_sub hR hl hh hy
    have i1 := (r.pref_rep Z (cst Ω m) aZ am (fun ω => sub _ (bZ ω)) (fun _ => sub _ bm)).1 p1
    have i2 := (r.pref_rep (cst Ω m) Z am aZ (fun _ => sub _ bm) (fun ω => sub _ (bZ ω))).1 p2
    have eq : I (toAct (fun ω => mp (Z ω))) = I (toAct (fun _ : Ω => mp m)) :=
      le_antisymm (by simpa [cst] using i2) (by simpa [cst] using i1)
    rw [rep_twoCell hP, toAct_const, rep_const hP] at eq
    obtain ⟨-, hmr⟩ := r.mp_affine hi0 lo0 (sub _ bh) (sub _ bl) q hq
    rw [hmr] at eq
    have hd := rr_strict r (sub _ bh) (sub _ bl) h0
    have : (P.mass E - q) * (mp hi0 - mp lo0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  obtain ⟨L0, hL0, hL0P⟩ := hP0
  exact expectation_unique hP ⟨L0, hL0, fun s => (hL0P s).trans (mass s).symm⟩

/-- On any range containing the base: `mp = d · Ug + c` with `d > 0`. -/
lemma mp_via_Ug {lo hi : C} {mp : C → ℝ} {I : Act Ω → ℝ} (r : RangeRep R pref lo hi mp I)
    (hl : R lo0 lo) (hh : R hi hi0) {x : C} (hx : Btw R lo hi x) :
    mp x = (mp hi0 - mp lo0) * Ug R pref lo0 hi0 x + mp lo0 := by
  have hR := H.hR
  have hd := rr_strict r (btw_sub hR hl hh (rr_btw_hi hR h0)) (btw_sub hR hl hh (rr_btw_lo hR h0)) h0
  rw [Ug_eq H h0 r hl hh hx, Nrm, mul_div_cancel₀ _ (by linarith)]
  ring

/-- The representation on all acts, in the non-degenerate case. -/
theorem seu_of_axioms : SEU R pref := by
  have hR := H.hR
  have r0 := rdat_spec H h0
  obtain ⟨P0, hP0⟩ := r0.prob
  set I0 := (rdat R pref lo0 hi0).2
  refine ⟨P0, I0, Ug R pref lo0 hi0, hP0, ?_, ?_⟩
  · intro x y α hα
    set lo := lowR R (lowR R lo0 x) y
    set hi := upR R (upR R hi0 x) y
    have hl : R lo0 lo := hR.trans _ _ _ (lowR_1 hR lo0 x) (lowR_1 hR _ y)
    have hh : R hi hi0 := hR.trans _ _ _ (upR_1 hR _ y) (upR_1 hR hi0 x)
    have bx : Btw R lo hi x := ⟨hR.trans _ _ _ (upR_1 hR _ y) (upR_2 hR hi0 x),
      hR.trans _ _ _ (lowR_2 hR lo0 x) (lowR_1 hR _ y)⟩
    have by' : Btw R lo hi y := ⟨upR_2 hR _ y, lowR_2 hR _ y⟩
    have hs := str_of_sub hR h0 hl hh
    have r := rdat_spec H hs
    obtain ⟨bm, hm⟩ := r.mp_affine x y bx by' α hα
    have hd := rr_strict r (btw_sub hR hl hh (rr_btw_hi hR h0))
      (btw_sub hR hl hh (rr_btw_lo hR h0)) h0
    rw [Ug_eq H h0 r hl hh bm, Ug_eq H h0 r hl hh bx, Ug_eq H h0 r hl hh by', Nrm, Nrm, Nrm, hm]
    field_simp
    ring
  · intro X Y hX hY
    obtain ⟨loX, hiX, hbX⟩ := hX.2.2
    obtain ⟨loY, hiY, hbY⟩ := hY.2.2
    set lo := lowR R (lowR R lo0 loX) loY
    set hi := upR R (upR R hi0 hiX) hiY
    have hl : R lo0 lo := hR.trans _ _ _ (lowR_1 hR lo0 loX) (lowR_1 hR _ loY)
    have hh : R hi hi0 := hR.trans _ _ _ (upR_1 hR _ hiY) (upR_1 hR hi0 hiX)
    have bX : Between R lo hi X := fun ω =>
      ⟨hR.trans _ _ _ (hR.trans _ _ _ (upR_1 hR _ hiY) (upR_2 hR hi0 hiX)) (hbX ω).1,
        hR.trans _ _ _ (hbX ω).2 (hR.trans _ _ _ (lowR_2 hR lo0 loX) (lowR_1 hR _ loY))⟩
    have bY : Between R lo hi Y := fun ω =>
      ⟨hR.trans _ _ _ (upR_2 hR _ hiY) (hbY ω).1, hR.trans _ _ _ (hbY ω).2 (lowR_2 hR _ loY)⟩
    have hs := str_of_sub hR h0 hl hh
    have r := rdat_spec H hs
    set mp := (rdat R pref lo hi).1
    set I := (rdat R pref lo hi).2
    have hIeq : I = I0 := I_eq_base H h0 r hl hh
    have hd := rr_strict r (btw_sub hR hl hh (rr_btw_hi hR h0))
      (btw_sub hR hl hh (rr_btw_lo hR h0)) h0
    have hd0 : 0 < mp hi0 - mp lo0 := by linarith
    -- `I (mp ∘ Z) = d · E_P Ug(Z) + c` for acts between `lo` and `hi`
    have conv : ∀ Z : Ω → C, IsAct R Z → Between R lo hi Z →
        I (toAct (fun ω => mp (Z ω))) =
          (mp hi0 - mp lo0) * eu I0 (Ug R pref lo0 hi0) Z + mp lo0 := by
      intro Z hZ bZ
      obtain ⟨hm, h01⟩ := r.mp_meas Z hZ bZ
      have hU : ∀ ω, Ug R pref lo0 hi0 (Z ω) = (mp (Z ω) - mp lo0) / (mp hi0 - mp lo0) :=
        fun ω => by rw [eq_div_iff hd0.ne', mp_via_Ug H h0 r hl hh (bZ ω)]; ring
      have mU : Measurable (fun ω => Ug R pref lo0 hi0 (Z ω)) := by
        simp only [hU]; exact (hm.sub measurable_const).div_const _
      have bU : ∃ b : ℝ, ∀ w, ‖Ug R pref lo0 hi0 (Z w)‖ ≤ b := by
        refine ⟨(1 + |mp lo0|) / (mp hi0 - mp lo0), fun w => ?_⟩
        rw [hU, Real.norm_eq_abs, abs_div, abs_of_pos hd0]
        apply div_le_div_of_nonneg_right _ hd0.le
        have := h01 w
        calc |mp (Z w) - mp lo0| ≤ |mp (Z w)| + |mp lo0| := abs_sub _ _
          _ ≤ 1 + |mp lo0| := by rw [abs_of_nonneg this.1]; linarith [this.2]
      have e : toAct (fun ω => mp (Z ω)) =
          (mp hi0 - mp lo0) • toAct (fun ω => Ug R pref lo0 hi0 (Z ω)) + constant Ω (mp lo0) := by
        apply toAct_eq_of hm
          ⟨1, fun w => by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(h01 w).1], (h01 w).2⟩⟩
        intro w
        rw [add_value, smul_val, toAct_val mU bU, constant_value, mp_via_Ug H h0 r hl hh (bZ w)]
      rw [e, hIeq, rep_add hP0, rep_smul hP0, rep_const hP0]
      rfl
    rw [r.pref_rep X Y hX hY bX bY, conv X hX bX, conv Y hY bY]
    constructor
    · intro h
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hd0
      linarith
    · intro h
      have := mul_le_mul_of_nonneg_left h hd0.le
      linarith

end glue

/-! ### The converse and the degenerate case -/

section conv

variable {R : C → C → Prop} {pref : (Ω → C) → (Ω → C) → Prop}

lemma eu_cst {P : Probability Ω} {I : Act Ω → ℝ} (hI : Represents P I) (U : C → ℝ) (x : C) :
    eu I U (cst Ω x) = U x := by
  unfold eu
  rw [show (fun ω => U (cst Ω x ω)) = fun _ => U x from rfl, toAct_const, rep_const hI]

/-- An SEU preference with affine utility satisfies the axioms of (b). -/
theorem axioms_of_seu (k : Kind) (hR : WeakOrd R)
    (hpR : ∀ x y, pref (cst Ω x) (cst Ω y) ↔ R x y) (h : SEU R pref) : IndepAxioms k R pref := by
  obtain ⟨P, I, U, hI, hU, hrep⟩ := h
  have hUR : ∀ a b, R a b ↔ U b ≤ U a := by
    intro a b
    rw [← hpR, hrep _ _ (isAct_cst hR a) (isAct_cst hR b), eu_cst hI, eu_cst hI]
  have hMC : MixCont U := by
    intro x y
    have hc : Continuous (fun α : ℝ => α * U x + (1 - α) * U y) := by fun_prop
    exact hc.continuousOn.congr (fun α hα => hU x y α hα)
  have act_u : ∀ X : Ω → C, IsAct R X →
      Measurable (fun ω => U (X ω)) ∧ ∃ c : ℝ, ∀ w, ‖U (X w)‖ ≤ c :=
    fun X hX => util_measurable hMC ((isAct_Ru_iff hUR X).1 hX)
  have act_mix : ∀ X Z : Ω → C, IsAct R X → IsAct R Z → ∀ α ∈ Icc (0:ℝ) 1, IsAct R (mixA α X Z) := by
    intro X Z hX hZ α hα
    obtain ⟨mX, -⟩ := act_u X hX
    obtain ⟨mZ, -⟩ := act_u Z hZ
    obtain ⟨loX, hiX, hbX⟩ := hX.2.2
    obtain ⟨loZ, hiZ, hbZ⟩ := hZ.2.2
    have hval : ∀ ω, U (mixA α X Z ω) = α * U (X ω) + (1 - α) * U (Z ω) :=
      fun ω => hU _ _ α hα
    refine ⟨fun x => ?_, fun x => ?_, lowR R loX loZ, upR R hiX hiZ, fun ω => ?_⟩
    · have e : {ω | R (mixA α X Z ω) x} = {ω | U x ≤ α * U (X ω) + (1 - α) * U (Z ω)} := by
        ext ω; simp only [mem_ofPred_eq, hUR, hval]
      rw [e]; exact measurableSet_le measurable_const ((mX.const_mul α).add (mZ.const_mul _))
    · have e : {ω | R x (mixA α X Z ω)} = {ω | α * U (X ω) + (1 - α) * U (Z ω) ≤ U x} := by
        ext ω; simp only [mem_ofPred_eq, hUR, hval]
      rw [e]; exact measurableSet_le ((mX.const_mul α).add (mZ.const_mul _)) measurable_const
    · rw [hUR, hUR, hval]
      have a1 := (hUR _ _).1 (upR_1 hR hiX hiZ)
      have a2 := (hUR _ _).1 (upR_2 hR hiX hiZ)
      have a3 := (hUR _ _).1 (lowR_1 hR loX loZ)
      have a4 := (hUR _ _).1 (lowR_2 hR loX loZ)
      have b1 := (hUR _ _).1 (hbX ω).1
      have b2 := (hUR _ _).1 (hbX ω).2
      have b3 := (hUR _ _).1 (hbZ ω).1
      have b4 := (hUR _ _).1 (hbZ ω).2
      constructor <;> nlinarith [hα.1, hα.2]
  have eu_mix : ∀ X Z : Ω → C, IsAct R X → IsAct R Z → ∀ α ∈ Icc (0:ℝ) 1,
      eu I U (mixA α X Z) = α * eu I U X + (1 - α) * eu I U Z := by
    intro X Z hX hZ α hα
    obtain ⟨mX, bX⟩ := act_u X hX
    obtain ⟨mZ, bZ⟩ := act_u Z hZ
    obtain ⟨mM, bM⟩ := act_u _ (act_mix X Z hX hZ α hα)
    have e : toAct (fun ω => U (mixA α X Z ω)) =
        α • toAct (fun ω => U (X ω)) + (1 - α) • toAct (fun ω => U (Z ω)) := by
      apply toAct_eq_of mM bM
      intro w
      rw [add_value, smul_val, smul_val, toAct_val mX bX, toAct_val mZ bZ]
      exact hU _ _ α hα
    unfold eu
    rw [e, rep_add hI, rep_smul hI, rep_smul hI]
  refine ⟨fun X Y hX hY => ?_, fun X Y Z hX hY hZ h1 h2 => ?_, fun X Y hX hY hXY => ?_,
    fun X Y Z hX hY hZ => ?_, fun X Z x α hX hZ _ h1 h2 h0 h1' => ?_⟩
  · rw [hrep X Y hX hY, hrep Y X hY hX]; exact le_total _ _
  · rw [hrep _ _ hX hY] at h1; rw [hrep _ _ hY hZ] at h2
    rw [hrep _ _ hX hZ]; exact le_trans h2 h1
  · rw [hrep X Y hX hY]
    obtain ⟨mX, bX⟩ := act_u X hX
    obtain ⟨mY, bY⟩ := act_u Y hY
    apply rep_mono hI
    intro w
    rw [toAct_val mX bX, toAct_val mY bY]
    exact (hUR _ _).1 (hXY w)
  · have e1 : {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ pref (mixA α X Z) Y} =
        Icc 0 1 ∩ {α : ℝ | eu I U Y ≤ α * eu I U X + (1 - α) * eu I U Z} := by
      ext α
      simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨hα, hp⟩
        exact ⟨hα, by rw [← eu_mix X Z hX hZ α hα]; exact (hrep _ _ (act_mix X Z hX hZ α hα) hY).1 hp⟩
      · rintro ⟨hα, hp⟩
        exact ⟨hα, (hrep _ _ (act_mix X Z hX hZ α hα) hY).2 (by rw [eu_mix X Z hX hZ α hα]; exact hp)⟩
    have e2 : {α : ℝ | α ∈ Icc (0:ℝ) 1 ∧ pref Y (mixA α X Z)} =
        Icc 0 1 ∩ {α : ℝ | α * eu I U X + (1 - α) * eu I U Z ≤ eu I U Y} := by
      ext α
      simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨hα, hp⟩
        exact ⟨hα, by rw [← eu_mix X Z hX hZ α hα]; exact (hrep _ _ hY (act_mix X Z hX hZ α hα)).1 hp⟩
      · rintro ⟨hα, hp⟩
        exact ⟨hα, (hrep _ _ hY (act_mix X Z hX hZ α hα)).2 (by rw [eu_mix X Z hX hZ α hα]; exact hp)⟩
    have hc : Continuous (fun α : ℝ => α * eu I U X + (1 - α) * eu I U Z) := by fun_prop
    rw [e1, e2]
    exact ⟨isClosed_Icc.inter (isClosed_le continuous_const hc),
      isClosed_Icc.inter (isClosed_le hc continuous_const)⟩
  · have hc := isAct_cst (Ω := Ω) hR x
    have hα : α ∈ Icc (0:ℝ) 1 := ⟨h0.le, h1'.le⟩
    have u1 := (hrep _ _ hX hc).1 h1
    have u2 := (hrep _ _ hc hX).1 h2
    rw [eu_cst hI] at u1 u2
    have m1 := act_mix X Z hX hZ α hα
    have m2 := act_mix _ Z hc hZ α hα
    have e1 := eu_mix X Z hX hZ α hα
    have e2 := eu_mix _ Z hc hZ α hα
    rw [eu_cst hI] at e2
    have hx : eu I U X = U x := le_antisymm u2 u1
    exact ⟨(hrep _ _ m1 m2).2 (by rw [e1, e2, hx]), (hrep _ _ m2 m1).2 (by rw [e1, e2, hx])⟩

/-- If all outcomes are indifferent, the axioms give an SEU representation with `U = 0`. -/
theorem seu_of_degenerate [Nonempty Ω] {k : Kind} (ax : IndepAxioms k R pref)
    (hall : ∀ x y, R x y) : SEU R pref := by
  obtain ⟨ω0⟩ := ‹Nonempty Ω›
  obtain ⟨P, hP, -⟩ := (expectation_iff (Ω := Ω) (T := fun _ _ => True)
    (Or.inl fun _ _ _ => trivial) (fun X => X.val ω0)).2
    ⟨by simp, fun X Y h => h ω0, fun X Y _ => by simp⟩
  refine ⟨P, fun X => X.val ω0, fun _ => 0, hP, fun x y α _ => by ring, fun X Y hX hY => ?_⟩
  simp only [eu]
  exact ⟨fun _ => le_rfl, fun _ => ax.mono X Y hX hY fun ω => hall _ _⟩

end conv

/-- **rdu:carry (b)**: for `T = T_min`, `T_max` or `T_min ∪ T_max` (by `k`, defined with the preference
order `R` on outcomes), outcomes in an arbitrary mixture space, an arbitrary nonempty measurable state
space and acts measurable and bounded for `R`: the preference is a weak order that is monotone, mixture
continuous and `T`-independent iff it has an SEU representation (finitely additive `P`, affine `U`). -/
theorem carry_b [Nonempty Ω] (k : Kind) (R : C → C → Prop) (hR : WeakOrd R)
    (pref : (Ω → C) → (Ω → C) → Prop) (hpR : ∀ x y, pref (cst Ω x) (cst Ω y) ↔ R x y) :
    IndepAxioms k R pref ↔ SEU R pref := by
  constructor
  · intro ax
    have H : Hyp k R pref := ⟨hR, hpR, ax⟩
    by_cases hs : ∃ lo hi : C, Str R hi lo
    · obtain ⟨lo, hi, h0⟩ := hs
      exact seu_of_axioms H h0
    · apply seu_of_degenerate ax
      intro x y
      by_contra hxy
      exact hs ⟨x, y, (hR.total x y).resolve_left hxy, hxy⟩
  · exact axioms_of_seu k hR hpR

end RduCarry

#print axioms RduCarry.carry_b
