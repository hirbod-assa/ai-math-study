/-
eq:layer:main, file LayerShape (opus/layer): definitions of the Section eq:layer objects and the
shape facts used by both bounds.

Document objects (APPROACH/claims/eq.tex, Section eq:layer, "Definitions"):
* H : nondecreasing h : [0,1] → [0,1], h(0)=0, h(1)=1      -> `IsWeight h` (EqBase; h : ℝ → ℝ, only
  values on [0,1] matter; range in [0,1] follows from monotonicity and the end values).
* ρ_h(Y) = ∫_0^∞ h(P(Y>t)) dt                                -> `rho μ h Y` (EqBase, Bochner integral;
  for unbounded Y the extended-valued `rhoE` of LayerLower is used).
* □^n h(s) = inf{Σ h(x_i) : x_i ∈ [0,1], Σ x_i = s}          -> `boxn n h s` (same text as
  layercex/LayerCexII.boxn).
* □^n ρ_h(X) = inf{Σ ρ_h(X_i) : X_i ≥ 0, Σ X_i = X}           -> `boxRho μ n h X := sInf (costs μ n h X)`,
  `costs` = the costs of all allocations (`IsAlloc`: measurable, ≥ 0, summing to X pointwise).
* S-shaped: continuous, convex on [0,t0], concave on [t0,1], t0 ∈ [0,1]  -> `IsSShaped h` (same text as
  layercex/LayerCexCos.IsSShaped; continuity on [0,1]).
* strictly S-shaped (proof text, Lemma eqP:layer:qc): strictly convex on [0,t0], strictly concave on
  [t0,1]                                                     -> `IsStrictSShaped h`.

Proved here:
* `convex_incr`, `strict_convex_incr` (+ concave versions): f(x+c)+f(y) ≤ f(x)+f(y+c) for x ≤ y, c ≥ 0.
* `qc_incr`        : Lemma eqP:layer:qc, I_c(s2) ≥ min(I_c(s1), I_c(s3)) for s1 ≤ s2 ≤ s3 (S-shaped h).
* `qc_incr_strict` : the strict version for strictly S-shaped h, s1 < s2 < s3, c > 0.
* `box2_le`, `le_box2`, `box2_nonneg`, `box2_zero`, `box2_mono` : elementary facts on g = □^2 h
  (Lemma eqP:layer:facts (a), the parts that need no continuity).
-/
import EqBase
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open MeasureTheory Set EqBase

namespace LayerOpus

/-! ## Definitions -/

/-- `□^n h (s) = inf {Σ h(x_i) : x_i ∈ [0,1], Σ x_i = s}` -/
noncomputable def boxn (n : ℕ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {v | ∃ x : Fin n → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) ∧ ∑ i, x i = s ∧ v = ∑ i, h (x i)}

section risk
variable {Ω : Type*} [MeasurableSpace Ω]

/-- costs `Σ ρ_h(X_i)` of all allocations of `X` among `n` agents -/
def costs (μ : Measure Ω) (n : ℕ) (h : ℝ → ℝ) (X : Ω → ℝ) : Set ℝ :=
  {v | ∃ Y : Fin n → Ω → ℝ, IsAlloc X Y ∧ v = ∑ i, rho μ h (Y i)}

/-- `□^n ρ_h (X)` -/
noncomputable def boxRho (μ : Measure Ω) (n : ℕ) (h : ℝ → ℝ) (X : Ω → ℝ) : ℝ :=
  sInf (costs μ n h X)

end risk

/-- S-shaped, as in the claims file: continuous, convex on `[0,t0]`, concave on `[t0,1]` -/
def IsSShaped (h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Icc 0 1) ∧ ∃ t0 ∈ Icc (0:ℝ) 1, ConvexOn ℝ (Icc 0 t0) h ∧ ConcaveOn ℝ (Icc t0 1) h

/-- strictly S-shaped (proof file, Lemma eqP:layer:qc) -/
def IsStrictSShaped (h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Icc 0 1) ∧ ∃ t0 ∈ Icc (0:ℝ) 1,
    StrictConvexOn ℝ (Icc 0 t0) h ∧ StrictConcaveOn ℝ (Icc t0 1) h

/-! ## Increments of convex and concave functions -/

lemma convex_incr {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f) {x y c : ℝ} (hx : x ∈ S)
    (hyc : y + c ∈ S) (hxy : x ≤ y) (hc : 0 ≤ c) : f (x + c) + f y ≤ f x + f (y + c) := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0; simp only [add_zero]; linarith
  have hd : 0 < y + c - x := by linarith
  set a := c / (y + c - x) with ha
  have ha0 : 0 ≤ a := div_nonneg hpos.le hd.le
  have ha1 : a ≤ 1 := (div_le_one hd).2 (by linarith)
  have e1 : a * x + (1 - a) * (y + c) = y := by
    rw [ha]; field_simp; ring
  have e2 : (1 - a) * x + a * (y + c) = x + c := by
    rw [ha]; field_simp; ring
  have k1 := hf.2 hx hyc ha0 (by linarith : (0:ℝ) ≤ 1 - a) (by ring : a + (1 - a) = 1)
  have k2 := hf.2 hx hyc (by linarith : (0:ℝ) ≤ 1 - a) ha0 (by ring : (1 - a) + a = 1)
  simp only [smul_eq_mul] at k1 k2
  rw [e1] at k1; rw [e2] at k2
  linarith

lemma strict_convex_incr {S : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ S f) {x y c : ℝ}
    (hx : x ∈ S) (hyc : y + c ∈ S) (hxy : x < y) (hc : 0 < c) :
    f (x + c) + f y < f x + f (y + c) := by
  have hd : 0 < y + c - x := by linarith
  set a := c / (y + c - x) with ha
  have ha0 : 0 < a := div_pos hc hd
  have ha1 : a < 1 := (div_lt_one hd).2 (by linarith)
  have e1 : a * x + (1 - a) * (y + c) = y := by
    rw [ha]; field_simp; ring
  have e2 : (1 - a) * x + a * (y + c) = x + c := by
    rw [ha]; field_simp; ring
  have hne : x ≠ y + c := by intro e; linarith
  have k1 := hf.2 hx hyc hne ha0 (by linarith : (0:ℝ) < 1 - a) (by ring : a + (1 - a) = 1)
  have k2 := hf.2 hx hyc hne (by linarith : (0:ℝ) < 1 - a) ha0 (by ring : (1 - a) + a = 1)
  simp only [smul_eq_mul] at k1 k2
  rw [e1] at k1; rw [e2] at k2
  linarith

lemma concave_incr {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f) {x y c : ℝ} (hx : x ∈ S)
    (hyc : y + c ∈ S) (hxy : x ≤ y) (hc : 0 ≤ c) : f x + f (y + c) ≤ f (x + c) + f y := by
  have := convex_incr hf.neg hx hyc hxy hc
  simp only [Pi.neg_apply] at this
  linarith

lemma strict_concave_incr {S : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ S f) {x y c : ℝ}
    (hx : x ∈ S) (hyc : y + c ∈ S) (hxy : x < y) (hc : 0 < c) :
    f x + f (y + c) < f (x + c) + f y := by
  have := strict_convex_incr hf.neg hx hyc hxy hc
  simp only [Pi.neg_apply] at this
  linarith

/-! ## Lemma eqP:layer:qc: increments of an S-shaped function -/

section qc
variable {h : ℝ → ℝ} {t0 : ℝ}

/-- the convex combination used in the middle piece -/
lemma mid_comb {a b w : ℝ} (hab : a < b) :
    (b - w) / (b - a) * a + (w - a) / (b - a) * b = w ∧ (b - w) / (b - a) + (w - a) / (b - a) = 1 := by
  have hd : b - a ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · field_simp; ring

/-- middle piece, non-strict: on `[A,B]` the increment is concave -/
lemma mid_qc (hcv : ConvexOn ℝ (Icc 0 t0) h) (hcc : ConcaveOn ℝ (Icc t0 1) h) {m a w b : ℝ}
    (ha0 : 0 ≤ a) (hat : t0 ≤ a + m) (hbt : b ≤ t0) (hb1 : b + m ≤ 1) (haw : a ≤ w) (hwb : w ≤ b) :
    min (h (a + m) - h a) (h (b + m) - h b) ≤ h (w + m) - h w := by
  rcases haw.eq_or_lt with e | haw'
  · subst e; exact min_le_left _ _
  have hab : a < b := lt_of_lt_of_le haw' hwb
  obtain ⟨e1, e2⟩ := mid_comb (w := w) hab
  set θ := (b - w) / (b - a)
  set ψ := (w - a) / (b - a)
  have hθ : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hψ : 0 ≤ ψ := div_nonneg (by linarith) (by linarith)
  have k1 := hcv.2 (⟨ha0, by linarith⟩ : a ∈ Icc 0 t0) (⟨by linarith, hbt⟩ : b ∈ Icc 0 t0) hθ hψ e2
  have k2 := hcc.2 (⟨hat, by linarith⟩ : a + m ∈ Icc t0 1) (⟨by linarith, hb1⟩ : b + m ∈ Icc t0 1)
    hθ hψ e2
  simp only [smul_eq_mul] at k1 k2
  have e3 : θ * (a + m) + ψ * (b + m) = w + m := by
    have : θ * (a + m) + ψ * (b + m) = (θ * a + ψ * b) + (θ + ψ) * m := by ring
    rw [this, e1, e2]; ring
  rw [e1] at k1; rw [e3] at k2
  have hmin : min (h (a + m) - h a) (h (b + m) - h b) ≤
      θ * (h (a + m) - h a) + ψ * (h (b + m) - h b) := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (h (a + m) - h a) (h (b + m) - h b)) hθ
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (h (a + m) - h a) (h (b + m) - h b)) hψ
    have h3 : min (h (a + m) - h a) (h (b + m) - h b) =
        θ * min (h (a + m) - h a) (h (b + m) - h b) + ψ * min (h (a + m) - h a) (h (b + m) - h b) := by
      rw [← add_mul, e2, one_mul]
    linarith
  linarith

/-- middle piece, strict -/
lemma mid_qc_strict (hcv : StrictConvexOn ℝ (Icc 0 t0) h) (hcc : StrictConcaveOn ℝ (Icc t0 1) h)
    {m a w b : ℝ} (ha0 : 0 ≤ a) (hat : t0 ≤ a + m) (hbt : b ≤ t0) (hb1 : b + m ≤ 1) (haw : a < w)
    (hwb : w < b) :
    min (h (a + m) - h a) (h (b + m) - h b) < h (w + m) - h w := by
  have hab : a < b := lt_trans haw hwb
  obtain ⟨e1, e2⟩ := mid_comb (w := w) hab
  set θ := (b - w) / (b - a)
  set ψ := (w - a) / (b - a)
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  have hψ : 0 < ψ := div_pos (by linarith) (by linarith)
  have k1 := hcv.2 (⟨ha0, by linarith⟩ : a ∈ Icc 0 t0) (⟨by linarith, hbt⟩ : b ∈ Icc 0 t0)
    hab.ne hθ hψ e2
  have k2 := hcc.2 (⟨hat, by linarith⟩ : a + m ∈ Icc t0 1) (⟨by linarith, hb1⟩ : b + m ∈ Icc t0 1)
    (by intro e; linarith) hθ hψ e2
  simp only [smul_eq_mul] at k1 k2
  have e3 : θ * (a + m) + ψ * (b + m) = w + m := by
    have : θ * (a + m) + ψ * (b + m) = (θ * a + ψ * b) + (θ + ψ) * m := by ring
    rw [this, e1, e2]; ring
  rw [e1] at k1; rw [e3] at k2
  have hmin : min (h (a + m) - h a) (h (b + m) - h b) ≤
      θ * (h (a + m) - h a) + ψ * (h (b + m) - h b) := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (h (a + m) - h a) (h (b + m) - h b)) hθ.le
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (h (a + m) - h a) (h (b + m) - h b)) hψ.le
    have h3 : min (h (a + m) - h a) (h (b + m) - h b) =
        θ * min (h (a + m) - h a) (h (b + m) - h b) + ψ * min (h (a + m) - h a) (h (b + m) - h b) := by
      rw [← add_mul, e2, one_mul]
    linarith
  linarith

/-- **Lemma eqP:layer:qc** (non-strict): quasi-concavity of the increments of an S-shaped `h`. -/
theorem qc_incr (ht0 : t0 ∈ Icc (0:ℝ) 1) (hcv : ConvexOn ℝ (Icc 0 t0) h)
    (hcc : ConcaveOn ℝ (Icc t0 1) h) {m l w r : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (hlw : l ≤ w)
    (hwr : w ≤ r) (hr : r + m ≤ 1) :
    min (h (l + m) - h l) (h (r + m) - h r) ≤ h (w + m) - h w := by
  obtain ⟨ht00, ht01⟩ := ht0
  -- increasing below A = max 0 (t0 - m)
  have mono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ max 0 (t0 - m) → h (x + m) - h x ≤ h (y + m) - h y := by
    intro x y hx hxy hy
    by_cases hc : y ≤ t0 - m
    · have := convex_incr hcv (⟨hx, by linarith⟩ : x ∈ Icc 0 t0)
        (⟨by linarith, by linarith⟩ : y + m ∈ Icc 0 t0) hxy hm
      linarith
    · have : y ≤ 0 := by
        rcases le_max_iff.1 hy with h1 | h1
        · exact h1
        · exact absurd h1 hc
      have : x = y := by linarith
      subst this; exact le_rfl
  -- decreasing above B = min t0 (1 - m)
  have anti : ∀ x y, min t0 (1 - m) ≤ x → x ≤ y → y + m ≤ 1 → h (y + m) - h y ≤ h (x + m) - h x := by
    intro x y hx hxy hy
    by_cases hc : t0 ≤ x
    · have := concave_incr hcc (⟨hc, by linarith⟩ : x ∈ Icc t0 1)
        (⟨by linarith, hy⟩ : y + m ∈ Icc t0 1) hxy hm
      linarith
    · have : 1 - m ≤ x := by
        rcases min_cases t0 (1 - m) with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1] at hx; exact absurd hx hc
        · rw [h1] at hx; exact hx
      have : x = y := by linarith
      subst this; exact le_rfl
  by_cases hA : w ≤ max 0 (t0 - m)
  · exact (min_le_left _ _).trans (mono l w hl hlw hA)
  by_cases hB : min t0 (1 - m) ≤ w
  · exact (min_le_right _ _).trans (anti w r hB hwr hr)
  push Not at hA hB
  set a := max l (max 0 (t0 - m))
  set b := min r (min t0 (1 - m))
  have hIa : h (l + m) - h l ≤ h (a + m) - h a := by
    rcases le_total l (max 0 (t0 - m)) with h1 | h1
    · have : a = max 0 (t0 - m) := max_eq_right h1
      rw [this]; exact mono l _ hl h1 le_rfl
    · have : a = l := max_eq_left h1
      rw [this]
  have hIb : h (r + m) - h r ≤ h (b + m) - h b := by
    rcases le_total r (min t0 (1 - m)) with h1 | h1
    · have : b = r := min_eq_left h1
      rw [this]
    · have : b = min t0 (1 - m) := min_eq_right h1
      rw [this]; exact anti _ r le_rfl h1 hr
  have hmid := mid_qc (m := m) (a := a) (w := w) (b := b) hcv hcc
    (le_max_of_le_right (le_max_left _ _)) (by
      have := le_max_right l (max 0 (t0 - m)); have := le_max_right 0 (t0 - m); linarith)
    ((min_le_right _ _).trans (min_le_left _ _))
    (by have := min_le_right r (min t0 (1 - m)); have := min_le_right t0 (1 - m); linarith)
    (max_le hlw hA.le) (le_min hwr hB.le)
  exact (min_le_min hIa hIb).trans hmid

/-- **Lemma eqP:layer:qc** (strict): for strictly S-shaped `h`, `c > 0` and `s1 < s2 < s3`. -/
theorem qc_incr_strict (ht0 : t0 ∈ Icc (0:ℝ) 1) (hcv : StrictConvexOn ℝ (Icc 0 t0) h)
    (hcc : StrictConcaveOn ℝ (Icc t0 1) h) {m l w r : ℝ} (hm : 0 < m) (hl : 0 ≤ l) (hlw : l < w)
    (hwr : w < r) (hr : r + m ≤ 1) :
    min (h (l + m) - h l) (h (r + m) - h r) < h (w + m) - h w := by
  obtain ⟨ht00, ht01⟩ := ht0
  have mono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ max 0 (t0 - m) → h (x + m) - h x ≤ h (y + m) - h y := by
    intro x y hx hxy hy
    by_cases hc : y ≤ t0 - m
    · have := convex_incr hcv.convexOn (⟨hx, by linarith⟩ : x ∈ Icc 0 t0)
        (⟨by linarith, by linarith⟩ : y + m ∈ Icc 0 t0) hxy hm.le
      linarith
    · have : y ≤ 0 := by
        rcases le_max_iff.1 hy with h1 | h1
        · exact h1
        · exact absurd h1 hc
      have : x = y := by linarith
      subst this; exact le_rfl
  have smono : ∀ x y, 0 ≤ x → x < y → y ≤ max 0 (t0 - m) → h (x + m) - h x < h (y + m) - h y := by
    intro x y hx hxy hy
    by_cases hc : y ≤ t0 - m
    · have := strict_convex_incr hcv (⟨hx, by linarith⟩ : x ∈ Icc 0 t0)
        (⟨by linarith, by linarith⟩ : y + m ∈ Icc 0 t0) hxy hm
      linarith
    · exfalso
      have : y ≤ 0 := by
        rcases le_max_iff.1 hy with h1 | h1
        · exact h1
        · exact absurd h1 hc
      linarith
  have anti : ∀ x y, min t0 (1 - m) ≤ x → x ≤ y → y + m ≤ 1 → h (y + m) - h y ≤ h (x + m) - h x := by
    intro x y hx hxy hy
    by_cases hc : t0 ≤ x
    · have := concave_incr hcc.concaveOn (⟨hc, by linarith⟩ : x ∈ Icc t0 1)
        (⟨by linarith, hy⟩ : y + m ∈ Icc t0 1) hxy hm.le
      linarith
    · have : 1 - m ≤ x := by
        rcases min_cases t0 (1 - m) with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1] at hx; exact absurd hx hc
        · rw [h1] at hx; exact hx
      have : x = y := by linarith
      subst this; exact le_rfl
  have santi : ∀ x y, min t0 (1 - m) ≤ x → x < y → y + m ≤ 1 → h (y + m) - h y < h (x + m) - h x := by
    intro x y hx hxy hy
    by_cases hc : t0 ≤ x
    · have := strict_concave_incr hcc (⟨hc, by linarith⟩ : x ∈ Icc t0 1)
        (⟨by linarith, hy⟩ : y + m ∈ Icc t0 1) hxy hm
      linarith
    · exfalso
      have : 1 - m ≤ x := by
        rcases min_cases t0 (1 - m) with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1] at hx; exact absurd hx hc
        · rw [h1] at hx; exact hx
      linarith
  by_cases hA : w ≤ max 0 (t0 - m)
  · exact (min_le_left _ _).trans_lt (smono l w hl hlw hA)
  by_cases hB : min t0 (1 - m) ≤ w
  · exact (min_le_right _ _).trans_lt (santi w r hB hwr hr)
  push Not at hA hB
  set a := max l (max 0 (t0 - m))
  set b := min r (min t0 (1 - m))
  have hIa : h (l + m) - h l ≤ h (a + m) - h a := by
    rcases le_total l (max 0 (t0 - m)) with h1 | h1
    · have : a = max 0 (t0 - m) := max_eq_right h1
      rw [this]; exact mono l _ hl h1 le_rfl
    · have : a = l := max_eq_left h1
      rw [this]
  have hIb : h (r + m) - h r ≤ h (b + m) - h b := by
    rcases le_total r (min t0 (1 - m)) with h1 | h1
    · have : b = r := min_eq_left h1
      rw [this]
    · have : b = min t0 (1 - m) := min_eq_right h1
      rw [this]; exact anti _ r le_rfl h1 hr
  have hmid := mid_qc_strict (m := m) (a := a) (w := w) (b := b) hcv hcc
    (le_max_of_le_right (le_max_left _ _)) (by
      have := le_max_right l (max 0 (t0 - m)); have := le_max_right 0 (t0 - m); linarith)
    ((min_le_right _ _).trans (min_le_left _ _))
    (by have := min_le_right r (min t0 (1 - m)); have := min_le_right t0 (1 - m); linarith)
    (max_lt hlw hA) (lt_min hwr hB)
  exact (min_le_min hIa hIb).trans_lt hmid

end qc

/-! ## Elementary facts on `g = □^2 h` -/

section box
variable {h : ℝ → ℝ}

lemma box_set_eq (h : ℝ → ℝ) (s : ℝ) :
    {v | ∃ x : Fin 2 → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) ∧ ∑ i, x i = s ∧ v = ∑ i, h (x i)} =
    {v | ∃ x y : ℝ, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ x + y = s ∧ v = h x + h y} := by
  ext v
  simp only [mem_ofPred_eq, Fin.sum_univ_two]
  constructor
  · rintro ⟨x, hx, hs, rfl⟩
    exact ⟨x 0, x 1, hx 0, hx 1, hs, rfl⟩
  · rintro ⟨x, y, hx, hy, hs, rfl⟩
    refine ⟨![x, y], fun i => ?_, by simpa using hs, by simp⟩
    fin_cases i
    · simpa using hx
    · simpa using hy

lemma box2_def (h : ℝ → ℝ) (s : ℝ) : boxn 2 h s =
    sInf {v | ∃ x y : ℝ, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ x + y = s ∧ v = h x + h y} := by
  unfold boxn; rw [box_set_eq]

lemma box_bdd (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) (s : ℝ) :
    BddBelow {v | ∃ x y : ℝ, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ x + y = s ∧ v = h x + h y} :=
  ⟨0, by rintro v ⟨x, y, hx, hy, -, rfl⟩; linarith [hnn x hx, hnn y hy]⟩

/-- `g(x+y) ≤ h(x)+h(y)` -/
lemma box2_le (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : boxn 2 h (x + y) ≤ h x + h y := by
  rw [box2_def]
  exact csInf_le (box_bdd hnn _) ⟨x, y, hx, hy, rfl, rfl⟩

/-- a lower bound for every split is a lower bound for `g` -/
lemma le_box2 {s c : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (H : ∀ x y, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → x + y = s → c ≤ h x + h y) :
    c ≤ boxn 2 h s := by
  rw [box2_def]
  refine le_csInf ⟨h s + h 0, s, 0, hs, ⟨le_rfl, zero_le_one⟩, by ring, rfl⟩ ?_
  rintro v ⟨x, y, hx, hy, hxy, rfl⟩
  exact H x y hx hy hxy

lemma box2_nonneg (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ boxn 2 h s :=
  le_box2 hs (fun x y hx hy _ => by linarith [hnn x hx, hnn y hy])

lemma box2_zero (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) (h0 : h 0 = 0) : boxn 2 h 0 = 0 := by
  refine le_antisymm ?_ (box2_nonneg hnn ⟨le_rfl, zero_le_one⟩)
  have := box2_le hnn (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1)
    (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1)
  simpa [h0] using this

lemma box2_le_self (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) (h0 : h 0 = 0) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : boxn 2 h s ≤ h s := by
  have := box2_le hnn hs (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1)
  simpa [h0] using this

lemma box2_mono (hm : MonotoneOn h (Icc 0 1)) (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) :
    MonotoneOn (boxn 2 h) (Icc 0 1) := by
  intro s hs s' hs' hss'
  refine le_box2 hs' (fun x y hx hy hxy => ?_)
  -- lower the coordinates of the split (x,y) of s' to a split of s
  rcases le_total x s with h1 | h1
  · have hy' : s - x ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [hs.2, hx.1]⟩
    have := box2_le hnn hx hy'
    have e : x + (s - x) = s := by ring
    rw [e] at this
    have hyy : h (s - x) ≤ h y := hm hy' hy (by linarith)
    linarith
  · have hs0 : s ∈ Icc (0:ℝ) 1 := hs
    have := box2_le hnn hs0 (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1)
    rw [add_zero] at this
    have hxx : h s ≤ h x := hm hs0 hx h1
    have h00 : h 0 ≤ h y := hm ⟨le_rfl, zero_le_one⟩ hy hy.1
    linarith

end box

end LayerOpus
