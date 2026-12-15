/-
rdu:carry (b), second step: on the acts between two outcomes `lo ≺ hi`, the preference is expected
utility with utility `mpO` (affine on outcomes between `lo` and `hi`) and a finitely additive `P`.
Uses part (a) (`carry_a`), `affine_extension` and `expectation_iff` from the checked files.
-/
import CarryB1

noncomputable section

open Set Filter Topology RduThmB LPDEA.D448

namespace RduCarry

open MixSpace

variable {C : Type*} [MixSpace C] {Ω : Type*} [MeasurableSpace Ω]

local instance (priority := 1) stateTopologyB2 (α : Type*) : TopologicalSpace α := ⊥

/-- Real acts with values in `[0,1]`. -/
def Dunit (Ω : Type*) [MeasurableSpace Ω] : Set (Act Ω) := {h | ∀ w, h.val w ∈ Icc (0:ℝ) 1}

/-- `I(f) = MP(f*)`. -/
def Ifun (pref : (Ω → C) → (Ω → C) → Prop) (lo hi : C) (h : Act Ω) : ℝ :=
  MP pref lo hi (seg lo hi (fun w => h.val w))

/-- The data of an expected-utility representation on the acts between `lo` and `hi`. -/
structure RangeRep (R : C → C → Prop) (pref : (Ω → C) → (Ω → C) → Prop) (lo hi : C)
    (mp : C → ℝ) (I : Act Ω → ℝ) : Prop where
  prob : ∃ P : Probability Ω, Represents P I
  mp_affine : ∀ x y, Btw R lo hi x → Btw R lo hi y → ∀ α ∈ Icc (0:ℝ) 1,
    Btw R lo hi (mix α x y) ∧ mp (mix α x y) = α * mp x + (1 - α) * mp y
  mp_rep : ∀ x y, Btw R lo hi x → Btw R lo hi y → (R x y ↔ mp y ≤ mp x)
  mp_lo : mp lo = 0
  mp_hi : mp hi = 1
  mp_meas : ∀ X : Ω → C, IsAct R X → Between R lo hi X →
    Measurable (fun ω => mp (X ω)) ∧ ∀ ω, mp (X ω) ∈ Icc (0:ℝ) 1
  pref_rep : ∀ X Y : Ω → C, IsAct R X → IsAct R Y → Between R lo hi X → Between R lo hi Y →
    (pref X Y ↔ I (toAct (fun ω => mp (Y ω))) ≤ I (toAct (fun ω => mp (X ω))))

section

variable {k : Kind} {R : C → C → Prop} {pref : (Ω → C) → (Ω → C) → Prop}
  (H : Hyp k R pref) {lo hi : C} (hlh : Str R hi lo)
include H hlh

lemma Ifun_const {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Ifun pref lo hi (constant Ω t) = t := by
  have e : seg lo hi (fun w => (constant Ω t).val w) = cst Ω (star lo hi t) :=
    funext fun w => by simp only [seg, constant_value, cst]
  have hb := btw_star H hlh ht
  have hr : pref (cst Ω (star lo hi t)) (cst Ω (star lo hi t)) := (H.hpR _ _).2 (H.hR.refl _)
  unfold Ifun
  rw [e]
  exact MP_eq H hlh (isAct_cst H.hR _) (between_cst H hlh hb) ht hr hr

lemma range_rep : ∃ (P : Probability Ω) (I : Act Ω → ℝ), Represents P I ∧
    ∀ f ∈ Dunit Ω, Ifun pref lo hi f = I f := by
  have hD : Convex ℝ (Dunit Ω) := by
    intro X hX Y hY a b ha hb hab w
    rw [add_value, smul_val, smul_val]
    exact ⟨by nlinarith [(hX w).1, (hY w).1], by nlinarith [(hX w).2, (hY w).2]⟩
  have hint : constant Ω (1/2) ∈ interior (Dunit Ω) := by
    apply interior_maximal _ Metric.isOpen_ball
      (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1/2))
    intro Y hY w
    rw [Metric.mem_ball, dist_eq_norm] at hY
    have := (act_bound (Y - constant Ω (1/2)) w).trans hY.le
    rw [sub_val, constant_value, abs_le] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hmono : MonotoneOnActs (Dunit Ω) (Ifun pref lo hi) := by
    intro X hX Y hY hXY
    obtain ⟨aX, bX⟩ := seg_isAct H hlh X.property hX
    obtain ⟨aY, bY⟩ := seg_isAct H hlh Y.property hY
    exact (MP_rep H hlh aY bY aX bX).1 (H.ax.mono _ _ aY aX fun ω =>
      (star_le_iff H.out hlh (hY ω) (hX ω)).2 (hXY ω))
  have haff : AffineAlong (TK k realR) (Dunit Ω) (Ifun pref lo hi) := by
    intro X hX Y hY hT a b ha hb hab
    rcases eq_or_lt_of_le ha with e | ha'
    · subst e
      obtain rfl : b = 1 := by linarith
      rw [zero_smul, zero_add, one_smul, zero_mul, zero_add, one_mul]
    rcases eq_or_lt_of_le hb with e | hb'
    · subst e
      obtain rfl : a = 1 := by linarith
      rw [zero_smul, add_zero, one_smul, zero_mul, add_zero, one_mul]
    obtain rfl : b = 1 - a := by linarith
    have e : seg lo hi (fun w => (a • X + (1 - a) • Y).val w) =
        seg lo hi (fun w => a * X.val w + (1 - a) * Y.val w) := by
      funext w; simp only [seg, add_value, smul_val]
    unfold Ifun
    rw [e]
    exact MP_Taffine H hlh X.property Y.property hX hY hT ha' (by linarith)
  have hA := carry_a (tcl_TK k) hD hint haff (Or.inr hmono)
  set c : Act Ω := constant Ω (1/2) with hc
  set E : Set (Act Ω) := {X | X + c ∈ Dunit Ω} with hE_def
  set J : Act Ω → ℝ := fun X => Ifun pref lo hi (X + c) - Ifun pref lo hi c with hJ
  have mid : ∀ (X Y : Act Ω) (a b : ℝ), a + b = 1 →
      a • X + b • Y + c = a • (X + c) + b • (Y + c) := by
    intro X Y a b hab
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have hEc : Convex ℝ E := fun X hX Y hY a b ha hb hab => by
    show a • X + b • Y + c ∈ Dunit Ω
    rw [mid X Y a b hab]; exact hD hX hY ha hb hab
  have hball : Metric.ball (0 : Act Ω) (1/2) ⊆ E := by
    intro X hX w
    rw [Metric.mem_ball, dist_zero_right] at hX
    have h2 := abs_le.1 ((act_bound X w).trans hX.le)
    rw [add_value, hc, constant_value]
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hJ0 : J 0 = 0 := by simp only [hJ, zero_add, sub_self]
  have hJaff : AffineAlong (fun _ _ => True) E J := by
    intro X hX Y hY _ a b ha hb hab
    simp only [hJ]
    rw [mid X Y a b hab, hA (X + c) hX (Y + c) hY trivial a b ha hb hab]
    have : Ifun pref lo hi c = a * Ifun pref lo hi c + b * Ifun pref lo hi c := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hJmono : MonotoneOnActs E J := by
    intro X hX Y hY hXY
    simp only [hJ]
    have := hmono (X + c) hX (Y + c) hY (fun w => by
      rw [add_value, add_value]; linarith [hXY w])
    linarith
  obtain ⟨L, hL⟩ := affine_extension (R := fun _ _ => True) (Or.inl fun _ _ _ => trivial)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial) hEc (by norm_num : (0:ℝ) < 1/2) hball hJ0
    hJaff (Or.inr hJmono)
  have hhalf : Ifun pref lo hi c = 1/2 := Ifun_const H hlh ⟨by norm_num, by norm_num⟩
  have hone : Ifun pref lo hi (constant Ω 1) = 1 := Ifun_const H hlh ⟨zero_le_one, le_rfl⟩
  have hcc : c + c = constant Ω 1 := act_ext fun w => by
    rw [add_value, hc, constant_value, constant_value]; norm_num
  have hLc : L c = 1/2 := by
    have h1 : c ∈ E := by
      show c + c ∈ Dunit Ω
      rw [hcc]; intro w; rw [constant_value]; exact ⟨zero_le_one, le_rfl⟩
    rw [hL c h1]; simp only [hJ]; rw [hcc, hone, hhalf]; norm_num
  have hL1 : L (constant Ω 1) = 1 := by
    rw [← hcc, L.map_add, hLc]; norm_num
  have h0E : (0 : Act Ω) ∈ E := by
    show 0 + c ∈ Dunit Ω
    rw [zero_add, hc]; intro w; rw [constant_value]; exact ⟨by norm_num, by norm_num⟩
  have hLmono : ActMonotone (⇑L) := by
    intro X Y hXY
    set Z := Y - X with hZdef
    have hZ : ∀ w, 0 ≤ Z.val w := fun w => by rw [hZdef, sub_val]; linarith [hXY w]
    set t : ℝ := 1 / (2 * (‖Z‖ + 1)) with ht_def
    have hpos : 0 < 2 * (‖Z‖ + 1) := by positivity
    have ht : 0 < t := by positivity
    have htZ : t * ‖Z‖ < 1/2 := by
      rw [ht_def, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hpos]; linarith [norm_nonneg Z]
    have hmem : t • Z ∈ E := by
      intro w
      rw [add_value, smul_val, hc, constant_value]
      have hb := act_bound Z w
      rw [abs_of_nonneg (hZ w)] at hb
      have : t * Z.val w ≤ t * ‖Z‖ := mul_le_mul_of_nonneg_left hb ht.le
      exact ⟨by nlinarith [hZ w], by linarith⟩
    have h1 := hJmono 0 h0E (t • Z) hmem (fun w => by
      rw [zero_val, smul_val]; exact mul_nonneg ht.le (hZ w))
    rw [hJ0, ← hL _ hmem, L.map_smul, smul_eq_mul] at h1
    have h2 : 0 ≤ L Z := (mul_nonneg_iff_of_pos_left ht).1 h1
    have h3 : L Z = L Y - L X := L.map_sub Y X
    linarith
  have hLD : ∀ f ∈ Dunit Ω, Ifun pref lo hi f = L f := by
    intro f hf
    have hm : f - c ∈ E := by
      show f - c + c ∈ Dunit Ω
      rw [sub_add_cancel]; exact hf
    have := hL _ hm
    simp only [hJ, sub_add_cancel] at this
    rw [L.map_sub, hLc, hhalf] at this
    linarith
  obtain ⟨P, hP, -⟩ := (expectation_iff (Ω := Ω) (T := fun _ _ => True)
    (Or.inl fun _ _ _ => trivial) ⇑L).2 ⟨hL1, hLmono, fun X Y _ => L.map_add X Y⟩
  exact ⟨P, ⇑L, hP, hLD⟩

lemma mp_meas {X : Ω → C} (hX : IsAct R X) (hb : Between R lo hi X) :
    Measurable (fun ω => mpO pref lo hi (X ω)) ∧ ∀ ω, mpO pref lo hi (X ω) ∈ Icc (0:ℝ) 1 := by
  have hs := fun ω => mpO_spec H hlh (hb ω)
  refine ⟨measurable_of_Ici fun t => ?_, fun ω => (hs ω).1⟩
  change MeasurableSet {ω | t ≤ mpO pref lo hi (X ω)}
  by_cases h0 : t ≤ 0
  · have : {ω | t ≤ mpO pref lo hi (X ω)} = univ :=
      eq_univ_of_forall fun ω => le_trans h0 (hs ω).1.1
    rw [this]; exact MeasurableSet.univ
  by_cases h1 : 1 < t
  · have : {ω | t ≤ mpO pref lo hi (X ω)} = ∅ :=
      eq_empty_of_forall_notMem fun ω (h : t ≤ _) => by linarith [(hs ω).1.2]
    rw [this]; exact MeasurableSet.empty
  rw [not_le] at h0
  rw [not_lt] at h1
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨h0.le, h1⟩
  have e : {ω | t ≤ mpO pref lo hi (X ω)} = {ω | R (X ω) (star lo hi t)} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [← star_le_iff H.out hlh (hs ω).1 htI]
    exact ⟨fun h => H.hR.trans _ _ _ (hs ω).2.1 h, fun h => H.hR.trans _ _ _ (hs ω).2.2 h⟩
  rw [e]
  exact hX.1 _

lemma MP_eq_I {I : Act Ω → ℝ} (hI : ∀ f ∈ Dunit Ω, Ifun pref lo hi f = I f) {X : Ω → C}
    (hX : IsAct R X) (hb : Between R lo hi X) :
    MP pref lo hi X = I (toAct (fun ω => mpO pref lo hi (X ω))) := by
  obtain ⟨hm, h01⟩ := mp_meas H hlh hX hb
  have hbd : ∃ c : ℝ, ∀ w, ‖mpO pref lo hi (X w)‖ ≤ c :=
    ⟨1, fun w => by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(h01 w).1], (h01 w).2⟩⟩
  have hF : toAct (fun ω => mpO pref lo hi (X ω)) ∈ Dunit Ω := fun w => by
    rw [toAct_val hm hbd]; exact h01 w
  rw [← hI _ hF]
  unfold Ifun
  have e : seg lo hi (fun w => (toAct (fun ω => mpO pref lo hi (X ω))).val w) =
      seg lo hi (fun ω => mpO pref lo hi (X ω)) := funext fun w => by
    simp only [seg]; rw [toAct_val hm hbd]
  rw [e]
  obtain ⟨aS, bS⟩ := seg_isAct H hlh hm h01
  have hs := fun ω => mpO_spec H hlh (hb ω)
  have i1 := H.ax.mono _ _ hX aS fun ω => (hs ω).2.1
  have i2 := H.ax.mono _ _ aS hX fun ω => (hs ω).2.2
  exact le_antisymm ((MP_rep H hlh aS bS hX hb).1 i2) ((MP_rep H hlh hX hb aS bS).1 i1)

theorem range_exists : ∃ I : Act Ω → ℝ, RangeRep R pref lo hi (mpO pref lo hi) I := by
  obtain ⟨P, I, hP, hI⟩ := range_rep H hlh
  refine ⟨I, ⟨P, hP⟩, fun x y hx hy α hα => mpO_affine H hlh hx hy hα,
    fun x y hx hy => mpO_rep H hlh hx hy, mpO_lo H hlh, mpO_hi H hlh,
    fun X hX hb => mp_meas H hlh hX hb, fun X Y hX hY hbX hbY => ?_⟩
  rw [MP_rep H hlh hX hbX hY hbY, MP_eq_I H hlh hI hX hbX, MP_eq_I H hlh hI hY hbY]

end

end RduCarry
