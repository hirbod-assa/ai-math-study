/-
rdu wave 2.  CLAIM rdu:p9 (Proposition, carry-over of two further items; "claimed, unrefereed"), CONDITIONAL / PARTIAL.
A double-cautious preference is one represented by Choquet expected utility with affine utility and a capacity W
(monotone, W(empty)=0, W(Omega)=1) that is event-cautious (W(E)>0 => W(E^c)=0) and weight-cautious (W(E) <= 1/2 for
E != Omega).  The proposition: such a preference is AC-convex (a PUBLISHED result), hence T-convex for every T of
rdu:carry; and the known example of a double-cautious preference that is not convex (hence AC-convex and not convex) is
T-convex and not convex.
Lean content.
 (1) `Tconvex_of_ACconvex`: given any preference relation that is AC-convex (the published fact, taken as the
     hypothesis `hAC`), it is T-convex for T = T_min, T_max, T_min ∪ T_max, because T ⊆ AC (rdu:classes (i), reproved
     in three lines here).  This is CONDITIONAL: that double-cautious preferences are AC-convex is not proved here.
 (2) The example, fully checked: Omega = [0,1] with Lebesgue measure `mu`, U(x) = x, g(p) = 0 for p < 1/2,
     sqrt(2p-1)/2 for 1/2 <= p < 1, g(1) = 1, W(E) = g(lambda(E)) except W(E) = 1/2 if lambda(E) = 1 and E != Omega
     (`gfun`, `Wc`), for events E ⊆ Omega: `Wc_empty`, `Wc_univ`, `Wc_mono` (monotone), `Wc_eventCautious`,
     `Wc_weightCautious` (hence the preference is double-cautious), and the Choquet values of the three acts of the
     example: V(X) = V(Y) = 1/5 and V((X+Y)/2) = sqrt(1/50) < 1/5 (`example_X`, `example_Y`, `example_mid`,
     `example_not_convex`).
Definitions against the document: events are the Lebesgue-measurable subsets of Omega = [0,1] (`mu = volume.restrict [0,1]`,
`lam E = (mu E).toReal`); `Wc` as in the document; the Choquet integral of a non-negative simple act with values
0 = x_0 < x_1 < ... < x_n is `chq` = sum_k (x_k - x_{k-1}) W({X >= x_k}) (the layer-cake formula, equal to the integral
of W({X >= t}) dt); acts X, Y of the document: X = 2 on [0,.5), 1 on [.5,.58), 0 on [.58,1]; Y = 2 on [0,.5), 0 on [.5,.58),
1 on [.58,.66), 0 on [.66,1].
NOT formalised: that a double-cautious preference is AC-convex (published), preference-theoretic wrappers around `chq`
(mixture of acts is only used through the explicit act (X+Y)/2).
-/
import Mathlib

open MeasureTheory

namespace P9

/-! ### (1) T-convexity from AC-convexity (conditional on the published fact) -/

variable {Ω : Type*}

def IsArgmin (X : Ω → ℝ) (ω : Ω) : Prop := ∀ ω', X ω ≤ X ω'
def IsArgmax (X : Ω → ℝ) (ω : Ω) : Prop := ∀ ω', X ω' ≤ X ω
def Tmin (X Y : Ω → ℝ) : Prop := ∀ ω, IsArgmin X ω ∨ IsArgmin Y ω
def Tmax (X Y : Ω → ℝ) : Prop := ∀ ω, IsArgmax X ω ∨ IsArgmax Y ω
def AC (X Y : Ω → ℝ) : Prop := ¬ ∃ ω ω', X ω' < X ω ∧ Y ω' < Y ω

theorem Tmin_AC {X Y : Ω → ℝ} (h : Tmin X Y) : AC X Y := by
  rintro ⟨ω, ω', h1, h2⟩
  rcases h ω with h | h
  · exact absurd (h ω') (not_le.2 h1)
  · exact absurd (h ω') (not_le.2 h2)

theorem Tmax_AC {X Y : Ω → ℝ} (h : Tmax X Y) : AC X Y := by
  rintro ⟨ω, ω', h1, h2⟩
  rcases h ω' with h | h
  · exact absurd (h ω) (not_le.2 h1)
  · exact absurd (h ω) (not_le.2 h2)

/-- `convexOn T pref`: for every pair `(X,Y)` in `T` with `X ∼ Y` and every `α ∈ (0,1)`, `αX+(1-α)Y ≽ X`. -/
def TConvex (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) (T : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  ∀ X Y, T X Y → pref X Y → pref Y X → ∀ α : ℝ, 0 < α → α < 1 → pref (fun ω => α * X ω + (1 - α) * Y ω) X

theorem Tconvex_of_ACconvex (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) (hAC : TConvex pref AC) :
    TConvex pref Tmin ∧ TConvex pref Tmax ∧ TConvex pref (fun X Y => Tmin X Y ∨ Tmax X Y) := by
  refine ⟨fun X Y h => hAC X Y (Tmin_AC h), fun X Y h => hAC X Y (Tmax_AC h), fun X Y h => ?_⟩
  exact hAC X Y (h.elim Tmin_AC Tmax_AC)

/-! ### (2) The example -/

noncomputable def mu : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
noncomputable def lam (E : Set ℝ) : ℝ := (mu E).toReal

noncomputable def gfun (p : ℝ) : ℝ := if p < 1/2 then 0 else if p < 1 then Real.sqrt (2 * p - 1) / 2 else 1

noncomputable def Wc (E : Set ℝ) : ℝ :=
  if mu E = 1 ∧ E ≠ Set.Icc 0 1 then 1/2 else gfun (lam E)

lemma mu_le_one (E : Set ℝ) : mu E ≤ 1 := by
  have := measure_mono (μ := mu) (Set.subset_univ E)
  simpa [mu] using this

lemma mu_ne_top (E : Set ℝ) : mu E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mu_le_one E)

lemma lam_nonneg (E : Set ℝ) : 0 ≤ lam E := ENNReal.toReal_nonneg

lemma lam_le_one (E : Set ℝ) : lam E ≤ 1 := by
  have := (ENNReal.toReal_le_toReal (mu_ne_top E) ENNReal.one_ne_top).2 (mu_le_one E)
  simpa [lam] using this

lemma lam_eq_one_iff (E : Set ℝ) : lam E = 1 ↔ mu E = 1 := by
  constructor
  · intro h
    have := (ENNReal.toReal_eq_toReal_iff' (mu_ne_top E) ENNReal.one_ne_top).1 (by simpa [lam] using h)
    exact this
  · intro h; simp [lam, h]

lemma gfun_zero : gfun 0 = 0 := by simp [gfun]
lemma gfun_one : gfun 1 = 1 := by
  unfold gfun; rw [if_neg (by norm_num), if_neg (by norm_num)]

lemma gfun_nonneg (p : ℝ) : 0 ≤ gfun p := by
  unfold gfun
  by_cases h1 : p < 1/2
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : p < 1
    · rw [if_pos h2]; positivity
    · rw [if_neg h2]; exact zero_le_one

lemma gfun_le_half {p : ℝ} (h : p < 1) : gfun p ≤ 1/2 := by
  unfold gfun
  by_cases h1 : p < 1/2
  · rw [if_pos h1]; norm_num
  · rw [if_neg h1, if_pos h]
    have : Real.sqrt (2 * p - 1) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    linarith

lemma gfun_mono {p q : ℝ} (hpq : p ≤ q) : gfun p ≤ gfun q := by
  by_cases h1 : p < 1/2
  · have : gfun p = 0 := by unfold gfun; rw [if_pos h1]
    rw [this]; exact gfun_nonneg q
  by_cases h2 : p < 1
  · by_cases h3 : q < 1
    · have e1 : gfun p = Real.sqrt (2 * p - 1) / 2 := by unfold gfun; rw [if_neg h1, if_pos h2]
      have e2 : gfun q = Real.sqrt (2 * q - 1) / 2 := by
        unfold gfun; rw [if_neg (by intro h; linarith), if_pos h3]
      rw [e1, e2]
      have := Real.sqrt_le_sqrt (show 2 * p - 1 ≤ 2 * q - 1 by linarith)
      linarith
    · have e2 : gfun q = 1 := by
        unfold gfun; rw [if_neg (by intro h; linarith), if_neg h3]
      rw [e2]; exact le_trans (gfun_le_half h2) (by norm_num)
  · have e1 : gfun p = 1 := by unfold gfun; rw [if_neg h1, if_neg h2]
    have e2 : gfun q = 1 := by
      unfold gfun; rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith)]
    rw [e1, e2]

lemma gfun_pos {p : ℝ} (h : 0 < gfun p) : 1/2 < p := by
  by_contra hc
  push Not at hc
  rcases lt_or_eq_of_le hc with h1 | h1
  · have : gfun p = 0 := by unfold gfun; rw [if_pos h1]
    linarith
  · have : gfun p = 0 := by
      unfold gfun
      rw [if_neg (by rw [h1]; norm_num), if_pos (by rw [h1]; norm_num)]
      rw [h1]; norm_num
    linarith

/-- events: measurable subsets of `Ω = [0,1]`. -/
def IsEvent (E : Set ℝ) : Prop := MeasurableSet E ∧ E ⊆ Set.Icc 0 1

lemma mu_compl {E : Set ℝ} (hE : IsEvent E) : mu (Set.Icc 0 1 \ E) = 1 - mu E := by
  have h := measure_diff (μ := mu) hE.2 hE.1.nullMeasurableSet (mu_ne_top E)
  rw [h]
  have : mu (Set.Icc (0:ℝ) 1) = 1 := by simp [mu]
  rw [this]

lemma Wc_empty : Wc ∅ = 0 := by
  unfold Wc
  have : mu ∅ = 0 := measure_empty
  rw [if_neg (by simp [this]), show lam ∅ = 0 by simp [lam, this], gfun_zero]

lemma Wc_univ : Wc (Set.Icc 0 1) = 1 := by
  unfold Wc
  rw [if_neg (by simp)]
  have : lam (Set.Icc 0 1) = 1 := by simp [lam, mu]
  rw [this, gfun_one]

lemma Wc_weightCautious_of_ne {E : Set ℝ} (hne : E ≠ Set.Icc 0 1) : Wc E ≤ 1/2 := by
  unfold Wc
  split_ifs with h
  · exact le_rfl
  · have hlt : lam E < 1 := by
      refine lt_of_le_of_ne (lam_le_one E) (fun e => h ⟨(lam_eq_one_iff E).1 e, hne⟩)
    exact gfun_le_half hlt

lemma Wc_weightCautious {E : Set ℝ} (hE : IsEvent E) (hne : E ≠ Set.Icc 0 1) :
    Wc E ≤ 1/2 :=
  Wc_weightCautious_of_ne hne

lemma Wc_mono_of_subset {E F : Set ℝ} (hF : F ⊆ Set.Icc 0 1) (hEF : E ⊆ F) : Wc E ≤ Wc F := by
  have hm : mu E ≤ mu F := measure_mono hEF
  have hl : lam E ≤ lam F := (ENNReal.toReal_le_toReal (mu_ne_top E) (mu_ne_top F)).2 hm
  by_cases hFu : F = Set.Icc 0 1
  · rw [hFu, Wc_univ]
    unfold Wc
    split_ifs
    · norm_num
    · rw [← gfun_one]; exact gfun_mono (lam_le_one E)
  · by_cases hEx : mu E = 1 ∧ E ≠ Set.Icc 0 1
    · have : mu F = 1 := le_antisymm (mu_le_one F) (hEx.1 ▸ hm)
      unfold Wc
      rw [if_pos hEx, if_pos ⟨this, hFu⟩]
    · by_cases hFx : mu F = 1 ∧ F ≠ Set.Icc 0 1
      · unfold Wc
        rw [if_neg hEx, if_pos hFx]
        have hEu : lam E < 1 := by
          refine lt_of_le_of_ne (lam_le_one E) (fun e => hEx ⟨(lam_eq_one_iff E).1 e, ?_⟩)
          intro hEe
          exact hFu (Set.Subset.antisymm hF (hEe ▸ hEF))
        exact gfun_le_half hEu
      · unfold Wc
        rw [if_neg hEx, if_neg hFx]
        exact gfun_mono hl

lemma Wc_mono {E F : Set ℝ} (hE : IsEvent E) (hF : IsEvent F) (hEF : E ⊆ F) : Wc E ≤ Wc F :=
  Wc_mono_of_subset hF.2 hEF

lemma Wc_eventCautious_of_measure {E : Set ℝ}
    (hmc : mu (Set.Icc 0 1 \ E) = 1 - mu E) (hpos : 0 < Wc E) :
    Wc (Set.Icc 0 1 \ E) = 0 := by
  unfold Wc at hpos ⊢
  by_cases hx : mu E = 1 ∧ E ≠ Set.Icc 0 1
  · have : mu (Set.Icc 0 1 \ E) = 0 := by rw [hmc, hx.1]; simp
    rw [if_neg (by simp [this]), show lam (Set.Icc 0 1 \ E) = 0 by simp [lam, this], gfun_zero]
  · rw [if_neg hx] at hpos
    have hhalf := gfun_pos hpos
    have hlc : lam (Set.Icc 0 1 \ E) = 1 - lam E := by
      simp only [lam, hmc]
      rw [ENNReal.toReal_sub_of_le (mu_le_one E) ENNReal.one_ne_top]; simp
    have hl : lam (Set.Icc 0 1 \ E) < 1 / 2 := by rw [hlc]; linarith
    have hne : ¬ (mu (Set.Icc 0 1 \ E) = 1 ∧ (Set.Icc 0 1 \ E) ≠ Set.Icc 0 1) := by
      intro h
      have := (lam_eq_one_iff _).2 h.1
      linarith
    rw [if_neg hne]
    unfold gfun; rw [if_pos hl]

lemma Wc_eventCautious {E : Set ℝ} (hE : IsEvent E) (hpos : 0 < Wc E) :
    Wc (Set.Icc 0 1 \ E) = 0 :=
  Wc_eventCautious_of_measure (mu_compl hE) hpos

/-! ### The Choquet values of the example -/

lemma mu_Ico {b c : ℝ} (h0 : 0 ≤ b) (h1 : c ≤ 1) : mu (Set.Ico b c) = ENNReal.ofReal (c - b) := by
  unfold mu
  rw [Measure.restrict_apply measurableSet_Ico]
  have : Set.Ico b c ∩ Set.Icc 0 1 = Set.Ico b c := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith [h.1], by linarith [h.2]⟩
  rw [this, Real.volume_Ico]

lemma Wc_Ico {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) : Wc (Set.Ico 0 a) = gfun a := by
  unfold Wc
  have hm' : mu (Set.Ico 0 a) = ENNReal.ofReal a := by
    have := mu_Ico (b := 0) (c := a) le_rfl h1.le
    simpa using this
  have hl : lam (Set.Ico 0 a) = a := by simp [lam, hm', h0]
  have hne : ¬ (mu (Set.Ico 0 a) = 1 ∧ Set.Ico 0 a ≠ Set.Icc 0 1) := by
    rintro ⟨h, _⟩
    rw [hm'] at h
    have := (ENNReal.ofReal_eq_one).1 h
    linarith
  rw [if_neg hne, hl]

lemma Wc_union {a b c : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) (hsum : a + (c - b) < 1) :
    Wc (Set.Ico 0 a ∪ Set.Ico b c) = gfun (a + (c - b)) := by
  unfold Wc
  have hdisj : Disjoint (Set.Ico (0:ℝ) a) (Set.Ico b c) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd (lt_of_lt_of_le hx.2 hab) (not_lt.2 hx'.1)
  have hm : mu (Set.Ico 0 a ∪ Set.Ico b c) = ENNReal.ofReal (a + (c - b)) := by
    have e1 : mu (Set.Ico 0 a) = ENNReal.ofReal a := by
      have := mu_Ico (b := 0) (c := a) le_rfl (by linarith); simpa using this
    rw [measure_union hdisj measurableSet_Ico, e1, mu_Ico (by linarith) hc,
      ← ENNReal.ofReal_add h0 (by linarith)]
  have hl : lam (Set.Ico 0 a ∪ Set.Ico b c) = a + (c - b) := by
    simp only [lam, hm]; exact ENNReal.toReal_ofReal (by linarith)
  have hne : ¬ (mu (Set.Ico 0 a ∪ Set.Ico b c) = 1 ∧ Set.Ico 0 a ∪ Set.Ico b c ≠ Set.Icc 0 1) := by
    rintro ⟨h, _⟩
    rw [hm] at h
    have := (ENNReal.ofReal_eq_one).1 h
    linarith
  rw [if_neg hne, hl]

noncomputable def Xa : ℝ → ℝ := fun ω => if ω < 1/2 then 2 else if ω < 29/50 then 1 else 0
noncomputable def Ya : ℝ → ℝ := fun ω =>
  if ω < 1/2 then 2 else if ω < 29/50 then 0 else if ω < 33/50 then 1 else 0
noncomputable def Ma : ℝ → ℝ := fun ω => (Xa ω + Ya ω) / 2

lemma Xa1 {ω : ℝ} (h : ω < 1/2) : Xa ω = 2 := by unfold Xa; rw [if_pos h]
lemma Xa2 {ω : ℝ} (h1 : 1/2 ≤ ω) (h2 : ω < 29/50) : Xa ω = 1 := by
  unfold Xa; rw [if_neg (not_lt.2 h1), if_pos h2]
lemma Xa3 {ω : ℝ} (h1 : 29/50 ≤ ω) : Xa ω = 0 := by
  unfold Xa; rw [if_neg (by intro h; linarith), if_neg (not_lt.2 h1)]
lemma Ya1 {ω : ℝ} (h : ω < 1/2) : Ya ω = 2 := by unfold Ya; rw [if_pos h]
lemma Ya2 {ω : ℝ} (h1 : 1/2 ≤ ω) (h2 : ω < 29/50) : Ya ω = 0 := by
  unfold Ya; rw [if_neg (not_lt.2 h1), if_pos h2]
lemma Ya3 {ω : ℝ} (h1 : 29/50 ≤ ω) (h2 : ω < 33/50) : Ya ω = 1 := by
  unfold Ya; rw [if_neg (by intro h; linarith), if_neg (not_lt.2 h1), if_pos h2]
lemma Ya4 {ω : ℝ} (h1 : 33/50 ≤ ω) : Ya ω = 0 := by
  unfold Ya; rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (not_lt.2 h1)]

/-- Choquet integral of a non-negative simple act with levels `x_0 < x_1 < ...` (the layer-cake formula). -/
noncomputable def chq (xs : List ℝ) (X : ℝ → ℝ) : ℝ :=
  (List.zipWith (fun a b => (b - a) * Wc {ω | ω ∈ Set.Icc (0:ℝ) 1 ∧ b ≤ X ω}) xs xs.tail).sum

lemma gfun_29 : gfun (29/50) = 1/5 := by
  unfold gfun
  rw [if_neg (by norm_num), if_pos (by norm_num)]
  have : Real.sqrt (2 * (29/50) - 1) = 2/5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  rw [this]; norm_num

lemma gfun_half : gfun (1/2) = 0 := by
  unfold gfun
  rw [if_neg (by norm_num), if_pos (by norm_num)]
  norm_num

lemma gfun_33 : gfun (33/50) = Real.sqrt (8/25) / 2 := by
  unfold gfun
  rw [if_neg (by norm_num), if_pos (by norm_num)]
  norm_num

lemma set_X1 : {ω | ω ∈ Set.Icc (0:ℝ) 1 ∧ 1 ≤ Xa ω} = Set.Ico 0 (29/50) := by
  ext ω; simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨h0, ?_⟩
    by_contra hc; push Not at hc
    rw [Xa3 hc] at h2; norm_num at h2
  · rintro ⟨h0, h1⟩
    refine ⟨⟨h0, by linarith⟩, ?_⟩
    rcases lt_or_ge ω (1/2) with c | c
    · rw [Xa1 c]; norm_num
    · rw [Xa2 c h1]

lemma set_X2 : {ω | ω ∈ Set.Icc (0:ℝ) 1 ∧ 2 ≤ Xa ω} = Set.Ico 0 (1/2) := by
  ext ω; simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨h0, ?_⟩
    by_contra hc; push Not at hc
    rcases lt_or_ge ω (29/50) with c | c
    · rw [Xa2 hc c] at h2; norm_num at h2
    · rw [Xa3 c] at h2; norm_num at h2
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0, by linarith⟩, by rw [Xa1 h1]⟩

lemma set_Y1 : {ω | ω ∈ Set.Icc (0:ℝ) 1 ∧ 1 ≤ Ya ω} = Set.Ico 0 (1/2) ∪ Set.Ico (29/50) (33/50) := by
  ext ω; simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Icc, Set.mem_union]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    rcases lt_or_ge ω (1/2) with c1 | c1
    · exact Or.inl ⟨h0, c1⟩
    rcases lt_or_ge ω (29/50) with c2 | c2
    · rw [Ya2 c1 c2] at h2; norm_num at h2
    rcases lt_or_ge ω (33/50) with c3 | c3
    · exact Or.inr ⟨c2, c3⟩
    · rw [Ya4 c3] at h2; norm_num at h2
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨⟨h0, by linarith⟩, by rw [Ya1 h1]; norm_num⟩
    · exact ⟨⟨by linarith, by linarith⟩, by rw [Ya3 h0 h1]⟩

lemma set_Y2 : {ω | ω ∈ Set.Icc (0:ℝ) 1 ∧ 2 ≤ Ya ω} = Set.Ico 0 (1/2) := by
  ext ω; simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨h0, ?_⟩
    by_contra hc; push Not at hc
    rcases lt_or_ge ω (29/50) with c2 | c2
    · rw [Ya2 hc c2] at h2; norm_num at h2
    rcases lt_or_ge ω (33/50) with c3 | c3
    · rw [Ya3 c2 c3] at h2; norm_num at h2
    · rw [Ya4 c3] at h2; norm_num at h2
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0, by linarith⟩, by rw [Ya1 h1]⟩

lemma set_M1 : {ω | ω ∈ Set.Icc (0:ℝ) 1 ∧ 1/2 ≤ Ma ω} = Set.Ico 0 (33/50) := by
  ext ω; simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨h0, ?_⟩
    by_contra hc; push Not at hc
    unfold Ma at h2
    rw [Xa3 (by linarith), Ya4 hc] at h2; norm_num at h2
  · rintro ⟨h0, h1⟩
    refine ⟨⟨h0, by linarith⟩, ?_⟩
    unfold Ma
    rcases lt_or_ge ω (1/2) with c1 | c1
    · rw [Xa1 c1, Ya1 c1]; norm_num
    rcases lt_or_ge ω (29/50) with c2 | c2
    · rw [Xa2 c1 c2, Ya2 c1 c2]; norm_num
    · rw [Xa3 c2, Ya3 c2 h1]; norm_num

lemma set_M2 : {ω | ω ∈ Set.Icc (0:ℝ) 1 ∧ 2 ≤ Ma ω} = Set.Ico 0 (1/2) := by
  ext ω; simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨h0, ?_⟩
    by_contra hc; push Not at hc
    unfold Ma at h2
    rcases lt_or_ge ω (29/50) with c2 | c2
    · rw [Xa2 hc c2, Ya2 hc c2] at h2; norm_num at h2
    rcases lt_or_ge ω (33/50) with c3 | c3
    · rw [Xa3 c2, Ya3 c2 c3] at h2; norm_num at h2
    · rw [Xa3 c2, Ya4 c3] at h2; norm_num at h2
  · rintro ⟨h0, h1⟩
    refine ⟨⟨h0, by linarith⟩, ?_⟩
    unfold Ma
    rw [Xa1 h1, Ya1 h1]; norm_num

theorem example_X : chq [0, 1, 2] Xa = 1/5 := by
  simp only [chq, List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
    set_X1, set_X2]
  rw [Wc_Ico (by norm_num) (by norm_num), Wc_Ico (by norm_num) (by norm_num), gfun_29, gfun_half]
  norm_num

theorem example_Y : chq [0, 1, 2] Ya = 1/5 := by
  simp only [chq, List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
    set_Y1, set_Y2]
  rw [Wc_union (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Wc_Ico (by norm_num) (by norm_num), show (1/2 : ℝ) + (33/50 - 29/50) = 29/50 by norm_num, gfun_29, gfun_half]
  norm_num

theorem example_mid : chq [0, 1/2, 2] Ma = Real.sqrt (8/25) / 4 := by
  simp only [chq, List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
    set_M1, set_M2]
  rw [Wc_Ico (by norm_num) (by norm_num), Wc_Ico (by norm_num) (by norm_num), gfun_33, gfun_half]
  ring

/-- `X ∼ Y ≻ (X+Y)/2` for the Choquet preference of the example: it is not convex. -/
theorem example_not_convex : chq [0, 1, 2] Xa = chq [0, 1, 2] Ya ∧ chq [0, 1/2, 2] Ma < chq [0, 1, 2] Xa := by
  refine ⟨by rw [example_X, example_Y], ?_⟩
  rw [example_mid, example_X]
  have : Real.sqrt (8/25) < 4/5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end P9

#print axioms P9.Tconvex_of_ACconvex
#print axioms P9.Wc_empty
#print axioms P9.Wc_univ
#print axioms P9.Wc_mono
#print axioms P9.Wc_eventCautious
#print axioms P9.Wc_weightCautious
#print axioms P9.example_X
#print axioms P9.example_Y
#print axioms P9.example_mid
#print axioms P9.example_not_convex
