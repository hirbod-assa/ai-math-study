
namespace LPB1

/-! ## CREDIT Part B, Theorem 2.9 (pB:B): three outcomes under one-sided star shape -/

/-- Merging all values in `[a, c₁]` (the lowest block) under star shape at `1`. -/
lemma reduce_low (a b c₁ : ℝ) (u h : ℝ → ℝ) (hu : IsUtility a b u) (hw : IsWeighting h)
    (hconc : ConcaveOn ℝ (Set.Icc a c₁) u)
    (hSt1 : MonotoneOn (fun s => (1 - h s) / (1 - s)) (Set.Ico 0 1))
    (Y : Lottery) (hY : Y.InI a b) :
    ∃ Y' : Lottery, Y'.InI a b ∧ Y'.mean = Y.mean ∧ gap u h Y ≤ gap u h Y' ∧
      (Y'.supp.filter (fun x => x ∈ Set.Icc a c₁)).card ≤ 1 ∧
      (∀ x, c₁ < x → (x ∈ Y'.supp ↔ x ∈ Y.supp)) := by
  classical
  set F := Y.supp.filter (fun x => x ∈ Set.Icc a c₁) with hF
  by_cases hF1 : F.card ≤ 1
  · exact ⟨Y, hY, rfl, le_rfl, hF1, fun _ _ => Iff.rfl⟩
  push Not at hF1
  have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
  set xj := F.max' hFne with hxj
  have hxjF : xj ∈ F := Finset.max'_mem F hFne
  have hxjs : xj ∈ Y.supp := (Finset.mem_filter.1 hxjF).1
  have hxjc : xj ≤ c₁ := (Finset.mem_filter.1 hxjF).2.2
  set xi := Y.bot with hxi
  have hxis : xi ∈ Y.supp := Y.bot_mem
  have hxiF : xi ∈ F := by
    refine Finset.mem_filter.2 ⟨hxis, (hY xi hxis).1, le_trans (Y.bot_le hxjs) hxjc⟩
  have hij : xi < xj := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.1 hF1
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt (Y.bot_le (Finset.mem_filter.1 hy₁).1)
        (lt_of_lt_of_le h (Finset.le_max' F y₂ hy₂))
    · exact lt_of_le_of_lt (Y.bot_le (Finset.mem_filter.1 hy₂).1)
        (lt_of_lt_of_le h (Finset.le_max' F y₁ hy₁))
  have hconc' : ConcaveOn ℝ (Set.Icc xi xj) u :=
    hconc.subset (fun t ht => ⟨le_trans (hY xi hxis).1 ht.1, le_trans ht.2 hxjc⟩)
      (convex_Icc _ _)
  have hS1 : Y.S xi = 1 := Y.S_eq_one_of_le (fun x hx => Y.bot_le hx)
  have hchord : ∀ x ∈ Y.supp, xi < x → x ≤ xj →
      h (Y.S x) ≤ h (Y.Sgt xj) + (h (Y.S xi) - h (Y.Sgt xj)) / (Y.S xi - Y.Sgt xj) *
        (Y.S x - Y.Sgt xj) := by
    intro x hx hxix hxxj
    rw [hS1, hw.2.2.1]
    set q := Y.Sgt xj
    have hSx_lt : Y.S x < 1 := by
      have h1 := Y.S_le_Sgt_of_lt hxix
      have h2 := Y.S_sub_Sgt hxis
      have h3 := Y.pos xi hxis
      rw [hS1] at h2
      linarith
    have hq_le : q ≤ Y.Sgt x := Y.Sgt_antitone hxxj
    have hq_lt : q < Y.S x := by
      have := Y.S_sub_Sgt hx; have := Y.pos x hx; linarith
    have hq0 : 0 ≤ q := Y.Sgt_nonneg _
    have hmono := hSt1 ⟨hq0, by linarith⟩ ⟨by linarith, hSx_lt⟩ hq_lt.le
    simp only at hmono
    have h1q : 0 < 1 - q := by linarith
    have h1s : 0 < 1 - Y.S x := by linarith
    rw [div_le_div_iff₀ h1q h1s] at hmono
    have e : h q + (1 - h q) / (1 - q) * (Y.S x - q) =
        (h q * (1 - q) + (1 - h q) * (Y.S x - q)) / (1 - q) := by
      field_simp
    rw [e, le_div_iff₀ h1q]
    nlinarith
  obtain ⟨hmean, hgap, hsupp, hnotin, hlow, hupp, hInI⟩ :=
    merge_lemma a b u h hu hw Y hY xi xj hxis hxjs hij hconc' hchord
  refine ⟨Y.merge xi xj, hInI, hmean, hgap, ?_, ?_⟩
  · apply Finset.card_le_one.2
    have : ∀ y ∈ (Y.merge xi xj).supp.filter (fun x => x ∈ Set.Icc a c₁), y = Y.blockMean xi xj := by
      intro y hy
      rw [Finset.mem_filter, hsupp, Finset.mem_insert] at hy
      rcases hy.1 with h | h
      · exact h
      · exfalso
        have hy' := Finset.mem_filter.1 h
        apply hy'.2
        exact ⟨Y.bot_le hy'.1, Finset.le_max' F y (Finset.mem_filter.2 ⟨hy'.1, hy.2⟩)⟩
    intro y₁ h₁ y₂ h₂
    rw [this y₁ h₁, this y₂ h₂]
  · intro x hx
    rw [hsupp, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exfalso; rw [h] at hx; linarith
      · exact h.1
    · intro h
      right
      exact ⟨h, fun hc => by linarith [hc.2]⟩

/-- Merging all values in `[c₂, b] \ [a, c₁]` (the top block) under star shape at `0`. -/
lemma reduce_high (a b c₁ c₂ : ℝ) (u h : ℝ → ℝ) (hu : IsUtility a b u) (hw : IsWeighting h)
    (hconc : ConcaveOn ℝ (Set.Icc c₂ b) u)
    (hSt0 : MonotoneOn (fun s => h s / s) (Set.Ioc 0 1))
    (Y : Lottery) (hY : Y.InI a b) :
    ∃ Y' : Lottery, Y'.InI a b ∧ Y'.mean = Y.mean ∧ gap u h Y ≤ gap u h Y' ∧
      (Y'.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁)).card ≤ 1 ∧
      (∀ x, (x < c₂ ∨ x ≤ c₁) → (x ∈ Y'.supp ↔ x ∈ Y.supp)) := by
  classical
  set F := Y.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁) with hF
  by_cases hF1 : F.card ≤ 1
  · exact ⟨Y, hY, rfl, le_rfl, hF1, fun _ _ => Iff.rfl⟩
  push Not at hF1
  have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
  set xi := F.min' hFne with hxi
  have hxiF : xi ∈ F := Finset.min'_mem F hFne
  have hxis : xi ∈ Y.supp := (Finset.mem_filter.1 hxiF).1
  have hxi2 : c₂ ≤ xi := (Finset.mem_filter.1 hxiF).2.1.1
  have hxi1 : c₁ < xi := by
    have h := (Finset.mem_filter.1 hxiF).2.2
    by_contra hc; push Not at hc
    exact h ⟨(hY xi hxis).1, hc⟩
  set xj := Y.top with hxj
  have hxjs : xj ∈ Y.supp := Y.top_mem
  have hij : xi < xj := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.1 hF1
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt (Finset.min'_le F y₁ hy₁)
        (lt_of_lt_of_le h (Y.le_top (Finset.mem_filter.1 hy₂).1))
    · exact lt_of_le_of_lt (Finset.min'_le F y₂ hy₂)
        (lt_of_lt_of_le h (Y.le_top (Finset.mem_filter.1 hy₁).1))
  have hconc' : ConcaveOn ℝ (Set.Icc xi xj) u :=
    hconc.subset (fun t ht => ⟨le_trans hxi2 ht.1, le_trans ht.2 (hY xj hxjs).2⟩)
      (convex_Icc _ _)
  have hSgt0 : Y.Sgt xj = 0 := Y.Sgt_eq_zero_of_ge (fun x hx => Y.le_top hx)
  have hchord : ∀ x ∈ Y.supp, xi < x → x ≤ xj →
      h (Y.S x) ≤ h (Y.Sgt xj) + (h (Y.S xi) - h (Y.Sgt xj)) / (Y.S xi - Y.Sgt xj) *
        (Y.S x - Y.Sgt xj) := by
    intro x hx hxix _
    rw [hSgt0, hw.2.1, sub_zero, sub_zero, zero_add]
    have hSx_pos : 0 < Y.S x := by
      have := Y.S_sub_Sgt hx; have := Y.pos x hx; have := Y.Sgt_nonneg x; linarith
    have hSx_lt : Y.S x < Y.S xi := by
      have h1 := Y.S_le_Sgt_of_lt hxix
      have h2 := Y.S_sub_Sgt hxis
      have h3 := Y.pos xi hxis
      linarith
    have hmono := hSt0 ⟨hSx_pos, Y.S_le_one x⟩ ⟨by linarith, Y.S_le_one xi⟩ hSx_lt.le
    simp only at hmono
    have hpos2 : 0 < Y.S xi := by linarith
    rw [div_le_div_iff₀ hSx_pos hpos2] at hmono
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos2]
    nlinarith
  obtain ⟨hmean, hgap, hsupp, hnotin, hlow, hupp, hInI⟩ :=
    merge_lemma a b u h hu hw Y hY xi xj hxis hxjs hij hconc' hchord
  refine ⟨Y.merge xi xj, hInI, hmean, hgap, ?_, ?_⟩
  · apply Finset.card_le_one.2
    have : ∀ y ∈ (Y.merge xi xj).supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁),
        y = Y.blockMean xi xj := by
      intro y hy
      rw [Finset.mem_filter, hsupp, Finset.mem_insert] at hy
      rcases hy.1 with h | h
      · exact h
      · exfalso
        have hy' := Finset.mem_filter.1 h
        apply hy'.2
        exact ⟨Finset.min'_le F y (Finset.mem_filter.2 ⟨hy'.1, hy.2⟩), Y.le_top hy'.1⟩
    intro y₁ h₁ y₂ h₂
    rw [this y₁ h₁, this y₂ h₂]
  · intro x hx
    have hxlt : x < xi := by rcases hx with hx | hx <;> linarith
    rw [hsupp, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exfalso; rw [h] at hxlt; linarith
      · exact h.1
    · intro h
      right
      exact ⟨h, fun hc => by linarith [hc.1]⟩

/-- **Theorem 2.9** (CREDIT Part B, pB:B; H8-note Thm thm:B).  Let `a ≤ c₁ ≤ c₂ ≤ b`, `u` a
utility concave on `[a,c₁]`, convex on `[c₁,c₂]`, concave on `[c₂,b]`, and `h` a weighting that
is star-shaped at `1` if `c₁ > a` and star-shaped at `0` if `c₂ < b`.  Then for every lottery
`X` in `I` there is a lottery `Y` in `I` with `E Y = E X`, `gap_h(Y) ≥ gap_h(X)` and at most one
value in each of `G₁ = [a,c₁]`, `G₂ = (c₁,c₂)`, `G₃ = [c₂,b] \ [a,c₁]`. -/
theorem thmB (a b c₁ c₂ : ℝ) (hac : a ≤ c₁) (hc : c₁ ≤ c₂) (hcb : c₂ ≤ b)
    (u h : ℝ → ℝ) (hu : IsUtility a b u) (hw : IsWeighting h)
    (hcv1 : ConcaveOn ℝ (Set.Icc a c₁) u) (hcx : ConvexOn ℝ (Set.Icc c₁ c₂) u)
    (hcv2 : ConcaveOn ℝ (Set.Icc c₂ b) u)
    (hSt1 : a < c₁ → MonotoneOn (fun s => (1 - h s) / (1 - s)) (Set.Ico 0 1))
    (hSt0 : c₂ < b → MonotoneOn (fun s => h s / s) (Set.Ioc 0 1))
    (X : Lottery) (hX : X.InI a b) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      (Y.supp.filter (fun x => x ∈ Set.Icc a c₁)).card ≤ 1 ∧
      (Y.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂)).card ≤ 1 ∧
      (Y.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁)).card ≤ 1 := by
  classical
  -- Step 2 (convex region) first
  obtain ⟨Y₁, hY₁, hm₁, hg₁, hG2₁⟩ : ∃ Y₁ : Lottery, Y₁.InI a b ∧ Y₁.mean = X.mean ∧
      gap u h X ≤ gap u h Y₁ ∧ (Y₁.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂)).card ≤ 1 := by
    rcases eq_or_lt_of_le hc with heq | hlt
    · refine ⟨X, hX, rfl, le_rfl, ?_⟩
      rw [heq, Finset.card_le_one]
      intro x hx; exact absurd (Finset.mem_filter.1 hx).2 (by simp)
    · have hend : ∀ l m : Unit, (fun _ : Unit => c₁) l ∉ Set.Ioo ((fun _ : Unit => c₁) m)
          ((fun _ : Unit => c₂) m) ∧ (fun _ : Unit => c₂) l ∉ Set.Ioo ((fun _ : Unit => c₁) m)
          ((fun _ : Unit => c₂) m) := fun _ _ => ⟨fun h => lt_irrefl _ h.1, fun h => lt_irrefl _ h.2⟩
      obtain ⟨Y, hY, hm, hg, -, hcnt, -⟩ := coreA (fun _ : Unit => c₁) (fun _ : Unit => c₂) a b u h
        hw (fun _ => hcx) hend (fun _ => ⟨hac, hcb⟩) X hX
      refine ⟨Y, hY, hm, hg, ?_⟩
      have : (fun x => x ∈ Ounion (fun _ : Unit => c₁) (fun _ : Unit => c₂)) =
          (fun x => x ∈ Set.Ioo c₁ c₂) := by
        funext x; simp [Ounion]
      convert hcnt using 3
      simp [Ounion]
  -- Step 1a: merge the low block
  obtain ⟨Y₂, hY₂, hm₂, hg₂, hG1₂, hkeep₂⟩ : ∃ Y₂ : Lottery, Y₂.InI a b ∧ Y₂.mean = Y₁.mean ∧
      gap u h Y₁ ≤ gap u h Y₂ ∧ (Y₂.supp.filter (fun x => x ∈ Set.Icc a c₁)).card ≤ 1 ∧
      (∀ x, c₁ < x → (x ∈ Y₂.supp ↔ x ∈ Y₁.supp)) := by
    rcases eq_or_lt_of_le hac with heq | hlt
    · refine ⟨Y₁, hY₁, rfl, le_rfl, ?_, fun _ _ => Iff.rfl⟩
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      rw [← heq] at hx' hy'
      linarith [hx'.1, hx'.2, hy'.1, hy'.2]
    · exact reduce_low a b c₁ u h hu hw hcv1 (hSt1 hlt) Y₁ hY₁
  -- Step 1b: merge the high block
  obtain ⟨Y₃, hY₃, hm₃, hg₃, hG3₃, hkeep₃⟩ : ∃ Y₃ : Lottery, Y₃.InI a b ∧ Y₃.mean = Y₂.mean ∧
      gap u h Y₂ ≤ gap u h Y₃ ∧
      (Y₃.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁)).card ≤ 1 ∧
      (∀ x, (x < c₂ ∨ x ≤ c₁) → (x ∈ Y₃.supp ↔ x ∈ Y₂.supp)) := by
    rcases eq_or_lt_of_le hcb with heq | hlt
    · refine ⟨Y₂, hY₂, rfl, le_rfl, ?_, fun _ _ => Iff.rfl⟩
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := (Finset.mem_filter.1 hx).2.1
      have hy' := (Finset.mem_filter.1 hy).2.1
      rw [heq] at hx' hy'
      linarith [hx'.1, hx'.2, hy'.1, hy'.2]
    · exact reduce_high a b c₁ c₂ u h hu hw hcv2 (hSt0 hlt) Y₂ hY₂
  refine ⟨Y₃, hY₃, by rw [hm₃, hm₂, hm₁], le_trans hg₁ (le_trans hg₂ hg₃), ?_, ?_, hG3₃⟩
  · have : Y₃.supp.filter (fun x => x ∈ Set.Icc a c₁) = Y₂.supp.filter (fun x => x ∈ Set.Icc a c₁) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(hkeep₃ x (Or.inr h2.2)).1 h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(hkeep₃ x (Or.inr h2.2)).2 h1, h2⟩
    rw [this]; exact hG1₂
  · have : Y₃.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂) = Y₁.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hkeep₂ x h2.1).1 ((hkeep₃ x (Or.inl h2.2)).1 h1), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hkeep₃ x (Or.inl h2.2)).2 ((hkeep₂ x h2.1).2 h1), h2⟩
    rw [this]; exact hG2₁

/-- **Theorem 2.9, "in particular"**: under the hypotheses of Theorem 2.9, `3`-WRA implies WRA. -/
theorem thmB_3WRA (a b c₁ c₂ : ℝ) (hac : a ≤ c₁) (hc : c₁ ≤ c₂) (hcb : c₂ ≤ b)
    (u h : ℝ → ℝ) (hu : IsUtility a b u) (hw : IsWeighting h)
    (hcv1 : ConcaveOn ℝ (Set.Icc a c₁) u) (hcx : ConvexOn ℝ (Set.Icc c₁ c₂) u)
    (hcv2 : ConcaveOn ℝ (Set.Icc c₂ b) u)
    (hSt1 : a < c₁ → MonotoneOn (fun s => (1 - h s) / (1 - s)) (Set.Ico 0 1))
    (hSt0 : c₂ < b → MonotoneOn (fun s => h s / s) (Set.Ioc 0 1)) :
    kWRA 3 a b u h → WRA a b u h := by
  classical
  intro h3 X hX
  obtain ⟨Y, hY, -, hg, h1, h2, h3'⟩ :=
    thmB a b c₁ c₂ hac hc hcb u h hu hw hcv1 hcx hcv2 hSt1 hSt0 X hX
  refine le_trans hg (h3 Y hY ?_)
  have hcover : Y.supp ⊆ Y.supp.filter (fun x => x ∈ Set.Icc a c₁) ∪
      Y.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂) ∪
      Y.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁) := by
    intro x hx
    have hxI := hY x hx
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases ha : x ≤ c₁
    · left; left; exact ⟨hx, hxI.1, ha⟩
    push Not at ha
    by_cases hb : x < c₂
    · left; right; exact ⟨hx, ha, hb⟩
    push Not at hb
    right; exact ⟨hx, ⟨hb, hxI.2⟩, fun hc' => by linarith [hc'.2]⟩
  have e1 := Finset.card_le_card hcover
  have e2 := Finset.card_union_le (Y.supp.filter (fun x => x ∈ Set.Icc a c₁) ∪
      Y.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂))
    (Y.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁))
  have e3 := Finset.card_union_le (Y.supp.filter (fun x => x ∈ Set.Icc a c₁))
      (Y.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂))
  omega

end LPB1

namespace LPB1

lemma concaveOn_Icc_self (u : ℝ → ℝ) (c : ℝ) : ConcaveOn ℝ (Set.Icc c c) u := by
  refine ⟨convex_Icc c c, ?_⟩
  intro x hx y hy α β _ _ hab
  have hx' : x = c := le_antisymm hx.2 hx.1
  have hy' : y = c := le_antisymm hy.2 hy.1
  rw [hx', hy']
  simp only [smul_eq_mul]
  rw [← add_mul, hab, one_mul, ← add_mul, hab, one_mul]

/-- **Theorem 2.9, S-shaped case**: `u` convex on `[a,c]`, concave on `[c,b]`, `h` star-shaped
at `0`: `3`-WRA implies WRA. -/
theorem thmB_S (a b c : ℝ) (hac : a ≤ c) (hcb : c ≤ b) (u h : ℝ → ℝ) (hu : IsUtility a b u)
    (hw : IsWeighting h) (hcx : ConvexOn ℝ (Set.Icc a c) u) (hcv : ConcaveOn ℝ (Set.Icc c b) u)
    (hSt0 : MonotoneOn (fun s => h s / s) (Set.Ioc 0 1)) : kWRA 3 a b u h → WRA a b u h :=
  thmB_3WRA a b a c le_rfl hac hcb u h hu hw (concaveOn_Icc_self u a) hcx hcv
    (fun hc => absurd hc (lt_irrefl a)) (fun _ => hSt0)

/-- **Theorem 2.9, reverse-S case**: `u` concave on `[a,c]`, convex on `[c,b]`, `h` star-shaped
at `1`: `3`-WRA implies WRA. -/
theorem thmB_RS (a b c : ℝ) (hac : a ≤ c) (hcb : c ≤ b) (u h : ℝ → ℝ) (hu : IsUtility a b u)
    (hw : IsWeighting h) (hcv : ConcaveOn ℝ (Set.Icc a c) u) (hcx : ConvexOn ℝ (Set.Icc c b) u)
    (hSt1 : MonotoneOn (fun s => (1 - h s) / (1 - s)) (Set.Ico 0 1)) :
    kWRA 3 a b u h → WRA a b u h :=
  thmB_3WRA a b c b hac hcb le_rfl u h hu hw hcv hcx (concaveOn_Icc_self u b)
    (fun _ => hSt1) (fun hc => absurd hc (lt_irrefl b))

end LPB1
