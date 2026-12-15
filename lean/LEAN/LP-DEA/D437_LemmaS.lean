/-
CREDIT result: Part D, Lemma 4.37 (pD:lem:S, "structure of cavex weighting functions")
Statement in words: Let w be continuous on [0,1], concave on [0,p0] and convex on [p0,1] for some
  p0 in [0,1] (no monotonicity needed).  Then either w is concave (w = wbar on [0,1]) or the contact
  set {w = wbar} equals [0,gamma] ∪ {1} with gamma < 1 and wbar affine on [gamma,1].  In particular
  every cavex w with gamma < 1 satisfies (W3_gamma): w < wbar on (gamma,1); and w = wbar on [0,beta].
Lean statement: `LPDEA.D437.lemmaS` (main), `LPDEA.D437.lemmaS_W3` (W3_gamma consequence),
  `LPDEA.D437.lemmaS_beta` (w = wbar on [0,beta]); `LPDEA.D437.wbar_isLeast` (the Lean wbar is the
  smallest concave majorant).
Definitions and fidelity:
  * w : R -> R, only its values on [0,1] matter; hypotheses `ContinuousOn w (Icc 0 1)`,
    `ConcaveOn ℝ (Icc 0 p0) w`, `ConvexOn ℝ (Icc p0 1) w`, `p0 ∈ Icc 0 1`  (partD.tex l.294,
    H12-note.tex l.263-264).  No monotonicity, no w(0)=0, w(1)=1 (as in the lemma).
  * `wbar w x := sInf {g x | g concave on [0,1], g >= w on [0,1]}`.  partD.tex l.22: "wbar is the
    smallest concave function on [0,1] with wbar >= w".  `wbar_isLeast` proves that this wbar is a
    concave majorant and lies below every concave majorant on [0,1], i.e. it IS that function.
  * contact set `C w = {p ∈ [0,1] | w p = wbar w p}` (H12-note.tex l.265).
  * gamma(w) = max{p in [0,1] : w = wbar on [0,p]} (partD.tex l.22): the gamma of the conclusion is
    proved to be the greatest element of that set (`IsGreatest`), so it is gamma(w).
  * beta(w) = inf{p in [0,1] : wbar affine on [p,1]} (partD.tex l.22); `lemmaS_beta` proves
    w = wbar on [0,beta] (both alternatives).
  * "affine on [gamma,1]": exists a b, forall x in [gamma,1], wbar x = a + b x.
Proof route: DIFFERENT from H12-note.tex l.268-279 (which uses 1-D Caratheodory and the components of
  the complement of C).  Here: if p0 = 1, w is concave.  If p0 < 1, let m be the minimal slope
  (w(1)-w(x))/(1-x) over x in [0,p0] (attained, continuity on a compact set) and L the line of slope
  m through (1,w(1)).  Then w <= L on [0,1] (on [p0,1] by convexity between p0 and 1).
  Case I: w = L at some t in (p0,1): then w = L on [p0,1] (a convex function below a line touching
  it inside), and gluing w|[0,p0] with L gives a concave function equal to w: w concave, C = [0,1].
  Case II: otherwise gamma := max{x in [0,p0] : w x = L x}; g := w on [0,gamma], L on [gamma,1] is a
  concave majorant (gluing lemma `glue`), hence wbar <= g, and wbar >= g by concavity of wbar; so
  wbar = g and C = [0,gamma] ∪ {1}.  This is the classical tangent-line description of the envelope
  that LLWW state without proof (l.1020-1022); it proves the same conclusion.
Not covered: nothing in the statement.  (The note's remark "beta <= gamma" is used in the form
  beta <= gamma inside `lemmaS_beta`.)
-/
import Mathlib

namespace LPDEA.D437

open Set

/-- `g` is a concave majorant of `w` on `[0,1]`. -/
def IsConcMaj (w g : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Icc (0:ℝ) 1) g ∧ ∀ x ∈ Icc (0:ℝ) 1, w x ≤ g x

/-- The concave envelope: pointwise infimum of all concave majorants on `[0,1]`. -/
noncomputable def wbar (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun g : ℝ → ℝ => g x) '' {g | IsConcMaj w g})

/-- Contact set `{p ∈ [0,1] : w p = wbar p}`. -/
def C (w : ℝ → ℝ) : Set ℝ := {p | p ∈ Icc (0:ℝ) 1 ∧ w p = wbar w p}

lemma maj_nonempty (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) :
    ∃ g, IsConcMaj w g := by
  obtain ⟨x0, -, hx0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hw
  exact ⟨fun _ => w x0, concaveOn_const _ (convex_Icc 0 1), fun x hx => hx0 hx⟩

lemma wbar_ge (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    w x ≤ wbar w x := by
  obtain ⟨g, hg⟩ := maj_nonempty w hw
  refine le_csInf ?_ ?_
  · exact ⟨g x, g, hg, rfl⟩
  rintro _ ⟨g', hg', rfl⟩
  exact hg'.2 x hx

lemma wbar_le (w g : ℝ → ℝ) (hg : IsConcMaj w g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    wbar w x ≤ g x := by
  refine csInf_le ?_ ?_
  rotate_left
  · exact ⟨g, hg, rfl⟩
  refine ⟨w x, ?_⟩
  rintro _ ⟨g', hg', rfl⟩
  exact hg'.2 x hx

lemma wbar_concave (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (wbar w) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨g, hg⟩ := maj_nonempty w hw
  refine le_csInf ?_ ?_
  · exact ⟨g (a • x + b • y), g, hg, rfl⟩
  rintro _ ⟨g', hg', rfl⟩
  have h1 := wbar_le w g' hg' hx
  have h2 := wbar_le w g' hg' hy
  have h3 := hg'.1.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h3 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Fidelity: the Lean `wbar` is the smallest concave function on `[0,1]` that is `≥ w`. -/
theorem wbar_isLeast (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) :
    IsConcMaj w (wbar w) ∧ ∀ g, IsConcMaj w g → ∀ x ∈ Icc (0:ℝ) 1, wbar w x ≤ g x :=
  ⟨⟨wbar_concave w hw, fun _ hx => wbar_ge w hw hx⟩, fun g hg _ hx => wbar_le w g hg hx⟩

/-- Gluing lemma: concave `f` on `[0,c]` below the line `L` with contact at `c`, followed by `L`
on `[c,1]`, is concave on `[0,1]`. -/
lemma glue (f : ℝ → ℝ) (α β c : ℝ) (hf : ConcaveOn ℝ (Icc 0 c) f)
    (hfc : f c = α + β * c) (hle : ∀ x ∈ Icc 0 c, f x ≤ α + β * x) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun x => if x ≤ c then f x else α + β * x) := by
  set g : ℝ → ℝ := fun x => if x ≤ c then f x else α + β * x with hgdef
  -- core inequality for x ≤ y
  have core : ∀ x y a b : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → x ≤ y → 0 ≤ a → 0 ≤ b →
      a + b = 1 → a * g x + b * g y ≤ g (a * x + b * y) := by
    intro x y a b hx hy hxy ha hb hab
    have ha' : a = 1 - b := by linarith
    have hzx : x ≤ a * x + b * y := by
      have : a * x + b * y - x = b * (y - x) := by rw [ha']; ring
      nlinarith [mul_nonneg hb (sub_nonneg.2 hxy)]
    have hzy : a * x + b * y ≤ y := by
      have : y - (a * x + b * y) = a * (y - x) := by rw [ha']; ring
      nlinarith [mul_nonneg ha (sub_nonneg.2 hxy)]
    by_cases hyc : y ≤ c
    · have hxc : x ≤ c := le_trans hxy hyc
      have hzc : a * x + b * y ≤ c := le_trans hzy hyc
      simp only [hgdef, hxc, hyc, hzc, ite_true]
      have := hf.2 (x := x) (y := y) ⟨hx.1, hxc⟩ ⟨hy.1, hyc⟩ ha hb hab
      simpa [smul_eq_mul] using this
    · push Not at hyc
      by_cases hxc : c < x
      · have hzc : ¬ (a * x + b * y ≤ c) := by push Not; linarith
        have hxc' : ¬ x ≤ c := by push Not; exact hxc
        have hyc' : ¬ y ≤ c := by push Not; exact hyc
        simp only [hgdef, hxc', hyc', hzc, ite_false]
        have : a * (α + β * x) + b * (α + β * y) = α + β * (a * x + b * y) := by
          have : a = 1 - b := by linarith
          subst this; ring
        linarith
      · push Not at hxc
        have hyc' : ¬ y ≤ c := by push Not; exact hyc
        have hx0c : x ∈ Icc 0 c := ⟨hx.1, hxc⟩
        by_cases hzc : a * x + b * y ≤ c
        · simp only [hgdef, hxc, hyc', hzc, ite_true, ite_false]
          rcases eq_or_lt_of_le hxc with hxeq | hxlt
          · -- x = c forces b = 0
            have hb0 : b = 0 := by
              rcases eq_or_lt_of_le hb with h | h
              · exact h.symm
              · exfalso
                have : a * x + b * y - c = b * (y - c) := by rw [ha', hxeq]; ring
                nlinarith [mul_pos h (sub_pos.2 hyc)]
            have ha1 : a = 1 := by linarith
            subst hb0; subst ha1; simp
          · set z := a * x + b * y with hz
            set μ := (c - z) / (c - x) with hμ
            have hcx : 0 < c - x := by linarith
            have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hcx.le
            have hμ1 : 0 ≤ 1 - μ := by
              rw [hμ, one_sub_div hcx.ne']; exact div_nonneg (by linarith) hcx.le
            have hcomb : μ * x + (1 - μ) * c = z := by
              rw [hμ]; field_simp; ring
            have hcc : c ∈ Icc 0 c := ⟨le_trans hx.1 hxc, le_rfl⟩
            have hfz := hf.2 hx0c hcc hμ0 hμ1 (by ring)
            simp only [smul_eq_mul] at hfz
            rw [hcomb] at hfz
            -- a - μ = b (y - c)/(c - x) ≥ 0
            have haμ : 0 ≤ a - μ := by
              have : a - μ = b * (y - c) / (c - x) := by
                rw [hμ, hz]; field_simp
                have : a = 1 - b := by linarith
                subst this; ring
              rw [this]; exact div_nonneg (mul_nonneg hb (by linarith)) hcx.le
            have hLx := hle x hx0c
            have key : a * f x + b * (α + β * y) ≤ μ * f x + (1 - μ) * f c := by
              rw [hfc]
              have hlin : μ * (α + β * x) + (1 - μ) * (α + β * c)
                  = a * (α + β * x) + b * (α + β * y) := by
                have e1 : μ * (α + β * x) + (1 - μ) * (α + β * c) = α + β * z := by
                  rw [← hcomb]; ring
                have e2 : a * (α + β * x) + b * (α + β * y) = α + β * z := by
                  rw [hz]; have : a = 1 - b := by linarith
                  subst this; ring
                rw [e1, e2]
              nlinarith [mul_le_mul_of_nonneg_left hLx haμ]
            linarith
        · simp only [hgdef, hxc, hyc', hzc, ite_true, ite_false]
          have hLx := hle x hx0c
          have : a * (α + β * x) + b * (α + β * y) = α + β * (a * x + b * y) := by
            have : a = 1 - b := by linarith
            subst this; ring
          nlinarith [mul_le_mul_of_nonneg_left hLx ha]
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hxy
  · exact core x y a b hx hy hxy ha hb hab
  · have := core y x b a hy hx hxy hb ha (by linarith)
    rw [add_comm (b * y)] at this; linarith

/-- If a concave majorant `g` equals `w` on `[0,c]` and is affine on `[c,1]` with `g 1 = w 1`,
then `wbar = g` on `[0,1]`. -/
lemma env_eq (w g : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) (hg : IsConcMaj w g) (c α β : ℝ)
    (hc : c ∈ Icc (0:ℝ) 1) (hgw : ∀ x ∈ Icc 0 c, g x = w x)
    (hgaff : ∀ x ∈ Icc c 1, g x = α + β * x) (hg1 : g 1 = w 1) :
    ∀ x ∈ Icc (0:ℝ) 1, wbar w x = g x := by
  intro x hx
  apply le_antisymm (wbar_le w g hg hx)
  by_cases hxc : x ≤ c
  · rw [hgw x ⟨hx.1, hxc⟩]; exact wbar_ge w hw hx
  · push Not at hxc
    have hc1 : c < 1 := lt_of_lt_of_le hxc hx.2
    set lam := (1 - x) / (1 - c) with hlam
    have h1c : 0 < 1 - c := by linarith
    have hl0 : 0 ≤ lam := div_nonneg (by linarith [hx.2]) h1c.le
    have hl1 : 0 ≤ 1 - lam := by
      rw [hlam, one_sub_div h1c.ne']; exact div_nonneg (by linarith) h1c.le
    have hcomb : lam * c + (1 - lam) * 1 = x := by rw [hlam]; field_simp; ring
    have hcI : c ∈ Icc (0:ℝ) 1 := hc
    have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hconc := (wbar_concave w hw).2 hcI h1I hl0 hl1 (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    have hwc := wbar_ge w hw hcI
    have hw1 := wbar_ge w hw h1I
    have hgc : g c = w c := hgw c ⟨hc.1, le_rfl⟩
    have hgx : g x = lam * g c + (1 - lam) * g 1 := by
      rw [hgaff x ⟨hxc.le, hx.2⟩, hgaff c ⟨le_rfl, hc.2⟩, hgaff 1 ⟨hc.2, le_rfl⟩, ← hcomb]; ring
    rw [hgx, hgc, hg1]
    nlinarith [mul_le_mul_of_nonneg_left hwc hl0, mul_le_mul_of_nonneg_left hw1 hl1]

/-- **Lemma 4.37 (Lemma S).** -/
theorem lemmaS (w : ℝ → ℝ) (p0 : ℝ) (hp0 : p0 ∈ Icc (0:ℝ) 1)
    (hw : ContinuousOn w (Icc 0 1)) (hcav : ConcaveOn ℝ (Icc 0 p0) w)
    (hvex : ConvexOn ℝ (Icc p0 1) w) :
    (C w = Icc 0 1 ∧ ConcaveOn ℝ (Icc (0:ℝ) 1) w) ∨
    (∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ C w = Icc 0 γ ∪ {1} ∧
      (∃ a b : ℝ, ∀ x ∈ Icc γ 1, wbar w x = a + b * x) ∧
      IsGreatest {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p, w x = wbar w x} γ) := by
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the concave case
  have concave_case : ConcaveOn ℝ (Icc (0:ℝ) 1) w →
      (C w = Icc 0 1 ∧ ConcaveOn ℝ (Icc (0:ℝ) 1) w) := by
    intro hconc
    refine ⟨?_, hconc⟩
    ext x; constructor
    · exact fun h => h.1
    · intro hx
      refine ⟨hx, le_antisymm (wbar_ge w hw hx) ?_⟩
      exact wbar_le w w ⟨hconc, fun _ _ => le_rfl⟩ hx
  rcases eq_or_lt_of_le hp0.2 with hp1 | hp1
  · left; subst hp1; exact concave_case hcav
  -- p0 < 1: minimal slope to (1, w 1) over [0,p0]
  have hsc : ContinuousOn (fun x => (w 1 - w x) / (1 - x)) (Icc 0 p0) := by
    apply ContinuousOn.div
    · exact continuousOn_const.sub (hw.mono (Icc_subset_Icc le_rfl hp1.le))
    · exact continuousOn_const.sub continuousOn_id
    · intro x hx; have := hx.2; linarith
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hp0.1) hsc
  set m := (w 1 - w x0) / (1 - x0) with hm
  set L : ℝ → ℝ := fun x => (w 1 - m) + m * x with hL
  have hL1 : L 1 = w 1 := by simp [hL]
  have hLp : ∀ x ∈ Icc 0 p0, w x ≤ L x := by
    intro x hx
    have h := hmin hx
    simp only [mem_setOf_eq] at h
    have h1x : 0 < 1 - x := by linarith [hx.2]
    rw [le_div_iff₀ h1x] at h
    simp only [hL]; nlinarith
  have hLx0 : w x0 = L x0 := by
    have h1x : (1 - x0) ≠ 0 := by linarith [hx0.2]
    simp only [hL, hm]; field_simp; ring
  have hLle : ∀ x ∈ Icc (0:ℝ) 1, w x ≤ L x := by
    intro x hx
    by_cases hxp : x ≤ p0
    · exact hLp x ⟨hx.1, hxp⟩
    · push Not at hxp
      set lam := (1 - x) / (1 - p0) with hlam
      have h1p : 0 < 1 - p0 := by linarith
      have hl0 : 0 ≤ lam := div_nonneg (by linarith [hx.2]) h1p.le
      have hl1 : 0 ≤ 1 - lam := by
        rw [hlam, one_sub_div h1p.ne']; exact div_nonneg (by linarith) h1p.le
      have hcomb : lam * p0 + (1 - lam) * 1 = x := by rw [hlam]; field_simp; ring
      have hconv := hvex.2 (⟨le_rfl, hp0.2⟩ : p0 ∈ Icc p0 1) (⟨hp1.le, le_rfl⟩ : (1:ℝ) ∈ Icc p0 1)
        hl0 hl1 (by ring)
      simp only [smul_eq_mul] at hconv
      rw [hcomb] at hconv
      have hp := hLp p0 ⟨hp0.1, le_rfl⟩
      have hLx : L x = lam * L p0 + (1 - lam) * L 1 := by rw [← hcomb]; simp only [hL]; ring
      rw [hLx, hL1]
      nlinarith [mul_le_mul_of_nonneg_left hp hl0]
  by_cases hI : ∃ t ∈ Ioo p0 1, w t = L t
  · -- Case I: w = L on [p0,1], hence w concave
    left
    obtain ⟨t, ht, hwt⟩ := hI
    have hwL : ∀ x ∈ Icc p0 1, w x = L x := by
      intro x hx
      have hxI : x ∈ Icc (0:ℝ) 1 := ⟨le_trans hp0.1 hx.1, hx.2⟩
      apply le_antisymm (hLle x hxI)
      rcases lt_trichotomy x t with hxt | hxt | hxt
      · -- t between x and 1
        set lam := (1 - t) / (1 - x) with hlam
        have h1x : 0 < 1 - x := by linarith [ht.2]
        have hl0 : 0 < lam := div_pos (by linarith [ht.2]) h1x
        have hl1 : 0 ≤ 1 - lam := by
          rw [hlam, one_sub_div h1x.ne']; exact div_nonneg (by linarith) h1x.le
        have hcomb : lam * x + (1 - lam) * 1 = t := by rw [hlam]; field_simp; ring
        have hconv := hvex.2 hx (⟨hp1.le, le_rfl⟩ : (1:ℝ) ∈ Icc p0 1) hl0.le hl1 (by ring)
        simp only [smul_eq_mul] at hconv
        rw [hcomb, hwt] at hconv
        have hLt : L t = lam * L x + (1 - lam) * L 1 := by rw [← hcomb]; simp only [hL]; ring
        rw [hLt, hL1] at hconv
        have : lam * L x ≤ lam * w x := by linarith
        exact le_of_mul_le_mul_left this hl0
      · rw [hxt, hwt]
      · -- t between p0 and x
        set lam := (t - p0) / (x - p0) with hlam
        have hxp : 0 < x - p0 := by linarith [ht.1]
        have hl0 : 0 < lam := div_pos (by linarith [ht.1]) hxp
        have hl1 : 0 ≤ 1 - lam := by
          rw [hlam, one_sub_div hxp.ne']; exact div_nonneg (by linarith) hxp.le
        have hcomb : lam * x + (1 - lam) * p0 = t := by rw [hlam]; field_simp; ring
        have hconv := hvex.2 hx (⟨le_rfl, hp0.2⟩ : p0 ∈ Icc p0 1) hl0.le hl1 (by ring)
        simp only [smul_eq_mul] at hconv
        rw [hcomb, hwt] at hconv
        have hp := hLp p0 ⟨hp0.1, le_rfl⟩
        have hLt : L t = lam * L x + (1 - lam) * L p0 := by rw [← hcomb]; simp only [hL]; ring
        rw [hLt] at hconv
        have : lam * L x ≤ lam * w x := by nlinarith [mul_le_mul_of_nonneg_left hp hl1]
        exact le_of_mul_le_mul_left this hl0
    have hglue := glue w (w 1 - m) m p0 hcav (by have := hwL p0 ⟨le_rfl, hp0.2⟩; simpa [hL] using this)
      (fun x hx => by simpa [hL] using hLp x hx)
    apply concave_case
    refine hglue.congr ?_
    intro x hx
    by_cases hxp : x ≤ p0
    · simp [hxp]
    · simp only [hxp, ite_false]
      have := hwL x ⟨(not_le.mp hxp).le, hx.2⟩
      simp only [hL] at this; exact this.symm
  · -- Case II
    right
    push Not at hI
    set A : Set ℝ := {x | x ∈ Icc 0 p0 ∧ w x = L x} with hA
    have hAcl : IsClosed A := by
      have hc : ContinuousOn (fun x => w x - L x) (Icc 0 p0) :=
        (hw.mono (Icc_subset_Icc le_rfl hp1.le)).sub (by simp only [hL]; fun_prop)
      have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0:ℝ)))
      convert this using 1
      ext x; simp [hA, sub_eq_zero]
    have hAne : A.Nonempty := ⟨x0, hx0, hLx0⟩
    have hAbdd : BddAbove A := ⟨p0, fun x hx => hx.1.2⟩
    set γ := sSup A with hγ
    have hγA : γ ∈ A := hAcl.csSup_mem hAne hAbdd
    have hγp : γ ≤ p0 := hγA.1.2
    have hγ0 : 0 ≤ γ := hγA.1.1
    have hγ1 : γ < 1 := lt_of_le_of_lt hγp hp1
    set g : ℝ → ℝ := fun x => if x ≤ γ then w x else (w 1 - m) + m * x with hg
    have hgconc : ConcaveOn ℝ (Icc (0:ℝ) 1) g :=
      glue w (w 1 - m) m γ (hcav.subset (Icc_subset_Icc le_rfl hγp) (convex_Icc 0 γ))
        (by have := hγA.2; simpa [hL] using this)
        (fun x hx => by simpa [hL] using hLp x ⟨hx.1, le_trans hx.2 hγp⟩)
    have hgmaj : IsConcMaj w g := by
      refine ⟨hgconc, fun x hx => ?_⟩
      by_cases hxg : x ≤ γ
      · simp [hg, hxg]
      · simp only [hg, hxg, ite_false]; simpa [hL] using hLle x hx
    have hgL : ∀ x ∈ Icc γ 1, g x = (w 1 - m) + m * x := by
      intro x hx
      by_cases hxg : x ≤ γ
      · have : x = γ := le_antisymm hxg hx.1
        subst this; simp only [hg, le_refl, ite_true]; simpa [hL] using hγA.2
      · simp [hg, hxg]
    have hwbar : ∀ x ∈ Icc (0:ℝ) 1, wbar w x = g x :=
      env_eq w g hw hgmaj γ (w 1 - m) m ⟨hγ0, hγ1.le⟩
        (fun x hx => by simp [hg, hx.2]) hgL
        (by rw [hgL 1 ⟨hγ1.le, le_rfl⟩]; ring)
    have hCeq : C w = Icc 0 γ ∪ {1} := by
      ext x
      simp only [C, mem_setOf_eq, mem_union, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨hx, hwx⟩
        by_contra hcon
        push Not at hcon
        have hxg : γ < x := hcon.1 hx.1
        have hx1 : x < 1 := lt_of_le_of_ne hx.2 hcon.2
        rw [hwbar x hx] at hwx
        have hgx : g x = L x := by simp only [hg, not_le.mpr hxg, ite_false, hL]
        rw [hgx] at hwx
        by_cases hxp : x ≤ p0
        · have : x ∈ A := ⟨⟨hx.1, hxp⟩, hwx⟩
          have := le_csSup hAbdd this
          linarith
        · exact hI x ⟨not_le.mp hxp, hx1⟩ hwx
      · rintro (hx | hx)
        · have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, le_trans hx.2 hγ1.le⟩
          refine ⟨⟨hx.1, le_trans hx.2 hγ1.le⟩, ?_⟩
          rw [hwbar x hxI]; simp [hg, hx.2]
        · subst hx
          refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
          rw [hwbar 1 h1I, hgL 1 ⟨hγ1.le, le_rfl⟩]; ring
    refine ⟨γ, hγ0, hγ1, hCeq, ⟨w 1 - m, m, fun x hx => ?_⟩, ?_, ?_⟩
    · rw [hwbar x ⟨le_trans hγ0 hx.1, hx.2⟩, hgL x hx]
    · refine ⟨⟨hγ0, hγ1.le⟩, fun x hx => ?_⟩
      have : x ∈ C w := by rw [hCeq]; exact Or.inl hx
      exact this.2
    · rintro p ⟨hp, hpC⟩
      by_contra hcon
      push Not at hcon
      set x := (γ + p) / 2
      have hxI : x ∈ Icc 0 p := ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
      have hxC : x ∈ C w := ⟨⟨hxI.1, le_trans hxI.2 hp.2⟩, hpC x hxI⟩
      rw [hCeq] at hxC
      rcases hxC with h | h
      · have := h.2; simp only [x] at this; linarith
      · simp only [x, mem_singleton_iff] at h; linarith [hp.2]

/-- "In particular every cavex `w` with `γ < 1` satisfies (W3_γ)": `w < wbar` on `(γ,1)`. -/
theorem lemmaS_W3 (w : ℝ → ℝ) (p0 : ℝ) (hp0 : p0 ∈ Icc (0:ℝ) 1)
    (hw : ContinuousOn w (Icc 0 1)) (hcav : ConcaveOn ℝ (Icc 0 p0) w)
    (hvex : ConvexOn ℝ (Icc p0 1) w) (γ : ℝ)
    (hγ : IsGreatest {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p, w x = wbar w x} γ) (hγ1 : γ < 1) :
    ∀ x ∈ Ioo γ 1, w x < wbar w x := by
  rcases lemmaS w p0 hp0 hw hcav hvex with ⟨hC, -⟩ | ⟨γ', -, -, hC, -, hγ'⟩
  · -- concave case: γ = 1, contradiction
    exfalso
    have : (1:ℝ) ∈ {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p, w x = wbar w x} := by
      refine ⟨⟨zero_le_one, le_rfl⟩, fun x hx => ?_⟩
      have : x ∈ C w := by rw [hC]; exact hx
      exact this.2
    linarith [hγ.2 this]
  · have he : γ = γ' := le_antisymm (hγ'.2 hγ.1) (hγ.2 hγ'.1)
    subst he
    intro x hx
    have hxI : x ∈ Icc (0:ℝ) 1 := ⟨le_trans hγ.1.1.1 hx.1.le, hx.2.le⟩
    refine lt_of_le_of_ne (wbar_ge w hw hxI) (fun hEq => ?_)
    have : x ∈ C w := ⟨hxI, hEq⟩
    rw [hC] at this
    rcases this with h | h
    · linarith [h.2, hx.1]
    · simp only [mem_singleton_iff] at h; linarith [hx.2]

/-- "In particular `w = wbar` on `[0,β]`", with `β = inf{p ∈ [0,1] : wbar affine on [p,1]}`. -/
theorem lemmaS_beta (w : ℝ → ℝ) (p0 : ℝ) (hp0 : p0 ∈ Icc (0:ℝ) 1)
    (hw : ContinuousOn w (Icc 0 1)) (hcav : ConcaveOn ℝ (Icc 0 p0) w)
    (hvex : ConvexOn ℝ (Icc p0 1) w) :
    let β := sInf {p | p ∈ Icc (0:ℝ) 1 ∧ ∃ a b : ℝ, ∀ x ∈ Icc p 1, wbar w x = a + b * x}
    ∀ x ∈ Icc 0 β, w x = wbar w x := by
  intro β x hx
  have hbdd : BddBelow {p | p ∈ Icc (0:ℝ) 1 ∧ ∃ a b : ℝ, ∀ x ∈ Icc p 1, wbar w x = a + b * x} :=
    ⟨0, fun p hp => hp.1.1⟩
  rcases lemmaS w p0 hp0 hw hcav hvex with ⟨hC, -⟩ | ⟨γ, hγ0, hγ1, hC, haff, -⟩
  · -- β ≤ 1 since wbar is affine on [1,1]
    have h1 : (1:ℝ) ∈ {p | p ∈ Icc (0:ℝ) 1 ∧ ∃ a b : ℝ, ∀ x ∈ Icc p 1, wbar w x = a + b * x} :=
      ⟨⟨zero_le_one, le_rfl⟩, wbar w 1, 0, fun y hy => by
        have : y = 1 := le_antisymm hy.2 hy.1
        subst this; ring⟩
    have hb1 : β ≤ 1 := csInf_le hbdd h1
    have : x ∈ C w := by rw [hC]; exact ⟨hx.1, le_trans hx.2 hb1⟩
    exact this.2
  · have hγmem : γ ∈ {p | p ∈ Icc (0:ℝ) 1 ∧ ∃ a b : ℝ, ∀ x ∈ Icc p 1, wbar w x = a + b * x} :=
      ⟨⟨hγ0, hγ1.le⟩, haff⟩
    have hbγ : β ≤ γ := csInf_le hbdd hγmem
    have : x ∈ C w := by rw [hC]; exact Or.inl ⟨hx.1, le_trans hx.2 hbγ⟩
    exact this.2

end LPDEA.D437

#print axioms LPDEA.D437.wbar_isLeast
#print axioms LPDEA.D437.lemmaS
#print axioms LPDEA.D437.lemmaS_W3
#print axioms LPDEA.D437.lemmaS_beta
