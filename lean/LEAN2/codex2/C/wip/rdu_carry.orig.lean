/-
rdu:carry(c) — bookmaking with minimum or maximum relatedness.

Act, TAdd, ActMonotone, Probability and Represents are the bounded
measurable acts, restricted additivity, pointwise monotonicity,
finitely additive probability, and expectation from rdu:thmB.
Indifferent and Bookmaking record the preference assumptions in part (c),
including the usual comparison on real constant outcomes. The theorem
allows any class containing Tmin or Tmax. Parts (b) and (d) are outside this result. Part (a) is formulated as
T-affinity of I on a convex domain D containing a real constant in its
sup-norm interior, and concludes full affinity on D.
-/
import rdu_thmB

noncomputable section

open LPDEA.D448

namespace RduThmB

variable {Ω : Type*} [MeasurableSpace Ω]

def Indifferent (pref : Act Ω → Act Ω → Prop) (X Y : Act Ω) : Prop :=
  pref X Y ∧ pref Y X

def Bookmaking (T : (Ω → ℝ) → (Ω → ℝ) → Prop) (pref : Act Ω → Act Ω → Prop) : Prop :=
  (∀ X Y, pref X Y ∨ pref Y X) ∧
  (∀ X Y Z, pref X Y → pref Y Z → pref X Z) ∧
  (∀ X Y : Act Ω, (∀ w, Y.val w ≤ X.val w) → pref X Y) ∧
  (∀ x y : ℝ, pref (constant Ω x) (constant Ω y) ↔ y ≤ x) ∧
  (∀ X : Act Ω, ∃ x : ℝ, Indifferent pref X (constant Ω x)) ∧
  ∀ (X Z : Act Ω) (x : ℝ), T X.val Z.val →
    Indifferent pref X (constant Ω x) →
    Indifferent pref (X+Z) (constant Ω x+Z)

theorem carry_c {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : Tcl T)
    (pref : Act Ω → Act Ω → Prop) :
    (∃ (P : Probability Ω) (I : Act Ω → ℝ), Represents P I ∧
        ∀ X Y, pref X Y ↔ I Y ≤ I X) ↔ Bookmaking T pref := by
  constructor
  · rintro ⟨P,I,hP,hrep⟩
    obtain ⟨L,rfl,hL⟩ := hP
    have hc1 : L (constant Ω 1) = 1 := by rw [← indicator_univ,hL]; exact P.normalized
    have hc (x : ℝ) : L (constant Ω x) = x := by
      have e : constant Ω x = x • constant Ω 1 := by
        apply Subtype.ext
        let : TopologicalSpace Ω := ⊥
        exact BoundedContinuousFunction.ext (fun w => by
          change x = x * 1
          simp)
      rw [e,L.map_smul,hc1,smul_eq_mul,mul_one]
    have hm : ActMonotone (L : Act Ω → ℝ) := by
      intro X Y hXY
      have hn := nonnegative_of_represents ⟨L,rfl,hL⟩ (X := Y-X)
        (fun w => sub_nonneg.mpr (hXY w))
      rwa [L.map_sub,sub_nonneg] at hn
    refine ⟨fun X Y => ?_,fun X Y Z hXY hYZ => ?_,fun X Y hXY => ?_,
      fun x y => ?_,fun X => ?_,fun X Z x _ hX => ?_⟩
    · simp only [hrep]; exact le_total _ _
    · exact (hrep X Z).mpr (((hrep Y Z).mp hYZ).trans ((hrep X Y).mp hXY))
    · exact (hrep X Y).mpr (hm hXY)
    · rw [hrep,hc,hc]
    · refine ⟨L X, ?_⟩
      simp [Indifferent,hrep,hc]
    · have he : L X = x := by
        unfold Indifferent at hX
        exact le_antisymm (by simpa only [hrep,hc] using hX.2)
          (by simpa only [hrep,hc] using hX.1)
      simp [Indifferent,hrep,L.map_add,hc,he]
  · rintro ⟨_,htrans,hmono,hconst,hCE,hbook⟩
    classical
    choose I hI using hCE
    have hrep (X Y : Act Ω) : pref X Y ↔ I Y ≤ I X := by
      constructor
      · intro h
        exact (hconst _ _).mp (htrans _ _ _ (htrans _ _ _ (hI X).2 h) (hI Y).1)
      · intro h
        exact htrans _ _ _ (htrans _ _ _ (hI X).1 ((hconst _ _).mpr h)) (hI Y).2
    have hc (x : ℝ) : I (constant Ω x) = x := by
      have h := hI (constant Ω x)
      exact le_antisymm ((hconst _ _).mp h.1) ((hconst _ _).mp h.2)
    have hm : ActMonotone I := fun _ _ h => (hrep _ _).mp (hmono _ _ h)
    have ha : TAdd T I := by
      intro X Z hXZ
      have h1 := hbook X Z (I X) hXZ (hI X)
      have ht : T Z.val (constant Ω (I X)).val := by
        rcases hT with h | h
        · exact h _ _ (fun _ => Or.inr fun _ => le_rfl)
        · exact h _ _ (fun _ => Or.inr fun _ => le_rfl)
      have h2 := hbook Z (constant Ω (I X)) (I Z) ht (hI Z)
      have e (A B : Act Ω) (hAB : Indifferent pref A B) : I A = I B :=
        le_antisymm ((hrep _ _).mp hAB.2) ((hrep _ _).mp hAB.1)
      have e1 := e _ _ h1
      have e2 := e _ _ h2
      rw [add_comm Z _, ← const_add, hc] at e2
      rw [e1,e2,add_comm]
    obtain ⟨P,hP,_⟩ := (expectation_iff hT I).mpr ⟨hc 1,hm,ha⟩
    exact ⟨P,I,hP,hrep⟩

def AffineAlong (T : (Ω → ℝ) → (Ω → ℝ) → Prop) (D : Set (Act Ω)) (I : Act Ω → ℝ) : Prop :=
  ∀ X ∈ D, ∀ Y ∈ D, T X.val Y.val → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    I (a • X + b • Y) = a*I X + b*I Y

def MonotoneOnActs (D : Set (Act Ω)) (I : Act Ω → ℝ) : Prop :=
  ∀ X ∈ D, ∀ Y ∈ D, (∀ w, X.val w ≤ Y.val w) → I X ≤ I Y

lemma affine_extension {R : (Ω → ℝ) → (Ω → ℝ) → Prop} (hR : Tcl R)
    (hzero : ∀ X, R X 0) (hscale : ∀ X Y t, 0 < t → R X Y → R (t • X) (t • Y))
    {D : Set (Act Ω)} {I : Act Ω → ℝ} (hD : Convex ℝ D)
    {δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball 0 δ ⊆ D) (hI0 : I 0 = 0)
    (haff : AffineAlong R D I) (hreg : ContinuousOn I D ∨ MonotoneOnActs D I) :
    ∃ L : Act Ω →L[ℝ] ℝ, ∀ X ∈ D, L X = I X := by
  have h0 : (0 : Act Ω) ∈ D := hball (Metric.mem_ball_self hδ)
  let scale (X : Act Ω) := δ/(δ+‖X‖+1)
  have scale_pos (X : Act Ω) : 0 < scale X := by
    exact div_pos hδ (by linarith [norm_nonneg X])
  have findD {X : Act Ω} {r : ℝ} (hr : 0 < r) (hb : r*‖X‖ < δ) : r • X ∈ D := by
    apply hball
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact hb
  have scaleD (X : Act Ω) : scale X • X ∈ D := by
    apply findD (scale_pos X)
    dsimp [scale]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg X] : 0 < δ+‖X‖+1)]
    nlinarith only [mul_pos hδ (show 0 < δ+1 by linarith)]
  let F (X : Act Ω) := I (scale X • X) / scale X
  have ray (X : Act Ω) (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s)
      (hsX : s • X ∈ D) : I (r • X) / r = I (s • X) / s := by
    have hs : 0 < s := hr.trans_le hrs
    have hq : r/s ≤ 1 := (div_le_one hs).mpr hrs
    have e := haff (s • X) hsX 0 h0 (hzero _) (r/s) (1-r/s)
      (div_nonneg hr.le hs.le) (sub_nonneg.mpr hq) (by ring)
    rw [smul_zero,add_zero,smul_smul,div_mul_cancel₀ _ hs.ne',hI0,mul_zero,add_zero] at e
    rw [e]
    field_simp
  have eval (X : Act Ω) (r : ℝ) (hr : 0 < r) (hrX : r • X ∈ D) :
      F X = I (r • X)/r := by
    rcases le_total (scale X) r with h | h
    · exact ray X _ _ (scale_pos X) h hrX
    · exact (ray X _ _ hr h (scaleD X)).symm
  have two_scales (X Y : Act Ω) : ∃ t > 0, t • X ∈ D ∧ t • Y ∈ D := by
    let d := δ+‖X‖+‖Y‖+1
    have hd : 0 < d := by dsimp [d]; linarith [norm_nonneg X,norm_nonneg Y]
    have ht := div_pos hδ hd
    refine ⟨δ/d,ht,findD ht ?_,findD ht ?_⟩
    · rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
      dsimp [d]
      nlinarith only [mul_pos hδ (show 0 < δ+‖Y‖+1 by linarith [norm_nonneg Y])]
    · rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
      dsimp [d]
      nlinarith only [mul_pos hδ (show 0 < δ+‖X‖+1 by linarith [norm_nonneg X])]
  have hF : TAdd R F := by
    intro X Y hXY
    obtain ⟨t,ht,htX,htY⟩ := two_scales X Y
    have ht2 : 0 < t/2 := by positivity
    have e : (1/2:ℝ) • (t • X) + (1/2:ℝ) • (t • Y) = (t/2) • (X+Y) := by
      rw [smul_add,smul_smul,smul_smul,show (1/2:ℝ)*t = t/2 by ring]
    have hr := hscale X.val Y.val t ht hXY
    have hmid : (t/2) • (X+Y) ∈ D := e ▸ hD htX htY (by norm_num) (by norm_num) (by norm_num)
    have he := haff _ htX _ htY hr (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    rw [e] at he
    rw [eval _ _ ht2 hmid,eval _ _ ht htX,eval _ _ ht htY,he]
    ring
  have hFreg : Continuous F ∨ ActMonotone F := by
    rcases hreg with h | h
    · left
      have hs : Continuous scale := continuous_const.div
        ((continuous_const.add continuous_norm).add continuous_const)
        (fun X => by linarith [norm_nonneg X])
      have hn : Continuous (fun X => I (scale X • X)) :=
        continuous_iff_continuousOn_univ.mpr
          (h.comp (hs.smul continuous_id).continuousOn (fun X _ => scaleD X))
      exact hn.div hs (fun X => (scale_pos X).ne')
    · right
      intro X Y hXY
      obtain ⟨t,ht,htX,htY⟩ := two_scales X Y
      rw [eval _ _ ht htX,eval _ _ ht htY]
      exact div_le_div_of_nonneg_right
        (h _ htX _ htY (fun w => mul_le_mul_of_nonneg_left (hXY w) ht.le)) ht.le
  obtain ⟨L,hL⟩ := linear_of_continuous_or_monotone hR hF hFreg
  refine ⟨L,fun X hX => ?_⟩
  have h := eval X 1 one_pos (by simpa using hX)
  rw [← hL,one_smul,div_one] at h
  exact h

theorem carry_a {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : Tcl T)
    {D : Set (Act Ω)} {I : Act Ω → ℝ} (hD : Convex ℝ D)
    {c : ℝ} (hc : constant Ω c ∈ interior D)
    (haff : AffineAlong T D I) (hreg : ContinuousOn I D ∨ MonotoneOnActs D I) :
    AffineAlong (fun _ _ => True) D I := by
  let C := constant Ω c
  let E := {X : Act Ω | X+C ∈ D}
  let J (X : Act Ω) := I (X+C)-I C
  have mid (X Y : Act Ω) {a b : ℝ} (hab : a+b=1) :
      a • (X+C) + b • (Y+C) = (a • X + b • Y)+C := by
    simp only [smul_add]
    rw [add_add_add_comm,← add_smul,hab,one_smul]
  have hE : Convex ℝ E := by
    intro X hX Y hY a b ha hb hab
    change (a • X+b • Y)+C ∈ D
    rw [← mid X Y hab]
    exact hD hX hY ha hb hab
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hc
  have hEball : Metric.ball 0 δ ⊆ E := by
    intro X hX
    apply interior_subset
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right]
    rwa [Metric.mem_ball,dist_zero_right] at hX
  have hj0 : J 0 = 0 := by simp [J]
  have hjreg : ContinuousOn J E ∨ MonotoneOnActs E J := by
    rcases hreg with h | h
    · exact Or.inl ((h.comp (continuous_id.add continuous_const).continuousOn
        (fun _ hX => hX)).sub continuousOn_const)
    · exact Or.inr fun X hX Y hY hXY => sub_le_sub_right
        (h _ hX _ hY (fun w => add_le_add_right (hXY w) _)) _
  have extL {R : (Ω → ℝ) → (Ω → ℝ) → Prop} (hr : Tcl R)
      (hzero : ∀ X, R X 0) (hscale : ∀ X Y t, 0 < t → R X Y → R (t • X) (t • Y))
      (hs : ∀ (X Y : Act Ω), R X.val Y.val → T (X+C).val (Y+C).val) :
      ∃ L : Act Ω →L[ℝ] ℝ, ∀ X ∈ E, L X = J X := by
    refine affine_extension hr hzero hscale hE hδ hEball hj0 ?_ hjreg
    intro X hX Y hY hXY a b ha hb hab
    have he := haff _ hX _ hY (hs X Y hXY) a b ha hb hab
    rw [mid X Y hab] at he
    unfold J
    nlinarith only [he, congrArg (fun z => z * I C) hab]
  have existsL : ∃ L : Act Ω →L[ℝ] ℝ, ∀ X ∈ E, L X = J X := by
    rcases hT with h | h
    · refine extL (R := Tmin) (Or.inl fun _ _ h => h) (fun _ _ => Or.inr fun _ => le_rfl) ?_ ?_
      · intro X Y t ht hXY w
        exact (hXY w).imp (fun hx w' => mul_le_mul_of_nonneg_left (hx w') ht.le)
          (fun hy w' => mul_le_mul_of_nonneg_left (hy w') ht.le)
      · intro X Y hXY
        apply h
        intro w
        exact (hXY w).imp (fun hx w' => add_le_add_right (hx w') c)
          (fun hy w' => add_le_add_right (hy w') c)
    · refine extL (R := Tmax) (Or.inr fun _ _ h => h) (fun _ _ => Or.inr fun _ => le_rfl) ?_ ?_
      · intro X Y t ht hXY w
        exact (hXY w).imp (fun hx w' => mul_le_mul_of_nonneg_left (hx w') ht.le)
          (fun hy w' => mul_le_mul_of_nonneg_left (hy w') ht.le)
      · intro X Y hXY
        apply h
        intro w
        exact (hXY w).imp (fun hx w' => add_le_add_right (hx w') c)
          (fun hy w' => add_le_add_right (hy w') c)
  obtain ⟨L,hL⟩ := existsL
  have eval (X : Act Ω) (hX : X ∈ D) : I X = L (X-C)+I C := by
    have he : X-C ∈ E := by change X-C+C ∈ D; rwa [sub_add_cancel]
    have h := hL _ he
    dsimp [J] at h
    rw [sub_add_cancel] at h
    linarith
  intro X hX Y hY _ a b ha hb hab
  have hM := hD hX hY ha hb hab
  rw [eval _ hM,eval _ hX,eval _ hY]
  have e : a • X + b • Y - C = a • (X-C) + b • (Y-C) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  rw [e,L.map_add,L.map_smul,L.map_smul]
  simp only [smul_eq_mul]
  nlinarith only [congrArg (fun z => z * I C) hab]

end RduThmB

#print axioms RduThmB.carry_c

#print axioms RduThmB.carry_a
