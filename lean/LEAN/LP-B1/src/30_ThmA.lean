
namespace LPB1

/-! ## CREDIT Part B, Theorem 2.7 (pB:A): at most one free value in the convex regions -/

/-- Convexity is kept under an affine change of variable. -/
lemma convexOn_comp_affine {u : ℝ → ℝ} {s D : Set ℝ} (hu : ConvexOn ℝ s u) (hD : Convex ℝ D)
    (c k : ℝ) (hmaps : ∀ t ∈ D, c + k * t ∈ s) : ConvexOn ℝ D (fun t => u (c + k * t)) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have := hu.2 (hmaps x hx) (hmaps y hy) ha hb hab
  simp only [smul_eq_mul] at this ⊢
  have e : c + k * (a * x + b * y) = a * (c + k * x) + b * (c + k * y) := by
    linear_combination (-c) * hab
  rw [e]; exact this

lemma concaveOn_comp_affine {u : ℝ → ℝ} {s D : Set ℝ} (hu : ConcaveOn ℝ s u) (hD : Convex ℝ D)
    (c k : ℝ) (hmaps : ∀ t ∈ D, c + k * t ∈ s) : ConcaveOn ℝ D (fun t => u (c + k * t)) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have := hu.2 (hmaps x hx) (hmaps y hy) ha hb hab
  simp only [smul_eq_mul] at this ⊢
  have e : c + k * (a * x + b * y) = a * (c + k * x) + b * (c + k * y) := by
    linear_combination (-c) * hab
  rw [e]; exact this

lemma convexOn_lincomb {g₁ g₂ : ℝ → ℝ} {D : Set ℝ} (h₁ : ConvexOn ℝ D g₁) (h₂ : ConvexOn ℝ D g₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) : ConvexOn ℝ D (fun t => c₁ * g₁ t + c₂ * g₂ t) := by
  refine ⟨h₁.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have e1 := h₁.2 hx hy ha hb hab
  have e2 := h₂.2 hx hy ha hb hab
  simp only [smul_eq_mul] at e1 e2 ⊢
  have := mul_le_mul_of_nonneg_left e1 hc₁
  have := mul_le_mul_of_nonneg_left e2 hc₂
  nlinarith

/-- A sum in which only the terms at `z₁ ≠ z₂` change. -/
lemma sum_two_change (s : Finset ℝ) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ s) (hz₂ : z₂ ∈ s) (hne : z₁ ≠ z₂)
    (w g f : ℝ → ℝ) (hf : ∀ x ∈ s, x ≠ z₁ → x ≠ z₂ → f x = x) :
    ∑ x ∈ s, w x * g (f x) =
      ∑ x ∈ s, w x * g x + w z₁ * (g (f z₁) - g z₁) + w z₂ * (g (f z₂) - g z₂) := by
  have h : ∑ x ∈ s, (w x * g (f x) - w x * g x) =
      (w z₁ * g (f z₁) - w z₁ * g z₁) + (w z₂ * g (f z₂) - w z₂ * g z₂) := by
    apply Finset.sum_eq_add_of_mem z₁ z₂ hz₁ hz₂ hne
    intro c hc hc'
    rw [hf c hc hc'.1 hc'.2]; ring
  rw [Finset.sum_sub_distrib] at h
  linarith


/-- The map moving `z₁ ↦ c₁`, `z₂ ↦ c₂` and fixing everything else. -/
noncomputable def moveF (z₁ z₂ c₁ c₂ : ℝ) : ℝ → ℝ :=
  fun x => if x = z₁ then c₁ else if x = z₂ then c₂ else x

lemma moveF_z₁ (z₁ z₂ c₁ c₂ : ℝ) : moveF z₁ z₂ c₁ c₂ z₁ = c₁ := by simp [moveF]
lemma moveF_z₂ {z₁ z₂ : ℝ} (h : z₁ ≠ z₂) (c₁ c₂ : ℝ) : moveF z₁ z₂ c₁ c₂ z₂ = c₂ := by
  simp [moveF, Ne.symm h]
lemma moveF_other {z₁ z₂ x : ℝ} (h₁ : x ≠ z₁) (h₂ : x ≠ z₂) (c₁ c₂ : ℝ) :
    moveF z₁ z₂ c₁ c₂ x = x := by simp [moveF, h₁, h₂]

section CoreA

variable {ι : Type*} (α β : ι → ℝ)

/-- Union of the open convex regions. -/
def Ounion : Set ℝ := ⋃ l, Set.Ioo (α l) (β l)

/-- Counting: if `f` fixes the support outside `{z₁, z₂}` (both in `O`), and the image of some
`z ∈ {z₁,z₂}` leaves `O` or coincides with the image of another value, then the number of values
in `O` drops. -/
lemma count_drop (O : Set ℝ) [DecidablePred (· ∈ O)] (s : Finset ℝ) (f : ℝ → ℝ) {z₁ z₂ z : ℝ}
    (hz₁ : z₁ ∈ s) (hz₂ : z₂ ∈ s) (hO₁ : z₁ ∈ O) (hO₂ : z₂ ∈ O) (hz : z = z₁ ∨ z = z₂)
    (hfix : ∀ x ∈ s, x ≠ z₁ → x ≠ z₂ → f x = x)
    (hcase : f z ∉ O ∨ ∃ w ∈ s, w ≠ z ∧ f w = f z) :
    ((s.image f).filter (· ∈ O)).card < (s.filter (· ∈ O)).card := by
  classical
  set A := s.filter (· ∈ O)
  have hzA : z ∈ A := by
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hz₁, hO₁⟩
    · exact Finset.mem_filter.2 ⟨hz₂, hO₂⟩
  have hsub : (s.image f).filter (· ∈ O) ⊆ (A.erase z).image f := by
    intro y hy
    rw [Finset.mem_filter, Finset.mem_image] at hy
    obtain ⟨⟨x, hx, rfl⟩, hyO⟩ := hy
    have hxO : x ∈ O := by
      by_contra hxO
      have h1 : x ≠ z₁ := fun h => hxO (h ▸ hO₁)
      have h2 : x ≠ z₂ := fun h => hxO (h ▸ hO₂)
      rw [hfix x hx h1 h2] at hyO
      exact hxO hyO
    by_cases hxz : x = z
    · subst hxz
      rcases hcase with hc | ⟨w, hw, hwz, hfw⟩
      · exact absurd hyO hc
      · have hwO : w ∈ O := by
          by_contra hwO
          have h1 : w ≠ z₁ := fun h => hwO (h ▸ hO₁)
          have h2 : w ≠ z₂ := fun h => hwO (h ▸ hO₂)
          rw [hfix w hw h1 h2] at hfw
          exact hwO (hfw ▸ hyO)
        exact Finset.mem_image.2 ⟨w, Finset.mem_erase.2 ⟨hwz, Finset.mem_filter.2 ⟨hw, hwO⟩⟩, hfw⟩
    · exact Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hxz, Finset.mem_filter.2 ⟨hx, hxO⟩⟩, rfl⟩
  calc ((s.image f).filter (· ∈ O)).card ≤ ((A.erase z).image f).card := Finset.card_le_card hsub
    _ ≤ (A.erase z).card := Finset.card_image_le
    _ < A.card := Finset.card_erase_lt_of_mem hzA

open Classical in
/-- **Pair move** (the step of the proof of Theorem 2.7(a)): two values `z₁ < z₂` in open convex
regions can be moved, keeping the mean, without lowering the gap, so that the number of values in
`O` drops. -/
lemma pair_move (a b : ℝ) (u h : ℝ → ℝ) (hw : IsWeighting h)
    (hconv : ∀ l, ConvexOn ℝ (Set.Icc (α l) (β l)) u)
    (hend : ∀ l m, α l ∉ Set.Ioo (α m) (β m) ∧ β l ∉ Set.Ioo (α m) (β m))
    (hab : ∀ l, a ≤ α l ∧ β l ≤ b)
    (X : Lottery) (hX : X.InI a b) (z₁ z₂ : ℝ) (hz₁ : z₁ ∈ X.supp) (hz₂ : z₂ ∈ X.supp)
    (h12 : z₁ < z₂) (hO₁ : z₁ ∈ Ounion α β) (hO₂ : z₂ ∈ Ounion α β) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      Y.supp.card ≤ X.supp.card ∧
      (Y.supp.filter (· ∈ Ounion α β)).card < (X.supp.filter (· ∈ Ounion α β)).card ∧
      (∀ y ∈ Y.supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) := by
  classical
  obtain ⟨l₁, hl₁⟩ := Set.mem_iUnion.1 hO₁
  obtain ⟨l₂, hl₂⟩ := Set.mem_iUnion.1 hO₂
  have hne : z₁ ≠ z₂ := h12.ne
  set p₁ := X.p z₁ with hp₁def
  set p₂ := X.p z₂ with hp₂def
  have hp₁ : 0 < p₁ := X.pos z₁ hz₁
  have hp₂ : 0 < p₂ := X.pos z₂ hz₂
  set π : ℝ → ℝ := fun x => h (X.S x) - h (X.Sgt x) with hπ
  have hπ₁ : 0 ≤ π z₁ := sub_nonneg.2 (hw.1 (X.Sgt_mem z₁) (X.S_mem z₁) (X.Sgt_le_S z₁))
  have hπ₂ : 0 ≤ π z₂ := sub_nonneg.2 (hw.1 (X.Sgt_mem z₂) (X.S_mem z₂) (X.Sgt_le_S z₂))
  obtain ⟨R₁, hzR₁, hR₁β, hR₁min, hR₁c⟩ := X.exists_right_nbr z₁ (β l₁) hl₁.2
  obtain ⟨L₁, hL₁z, hL₁α, hL₁max, hL₁c⟩ := X.exists_left_nbr z₁ (α l₁) hl₁.1
  obtain ⟨R₂, hzR₂, hR₂β, hR₂min, hR₂c⟩ := X.exists_right_nbr z₂ (β l₂) hl₂.2
  obtain ⟨L₂, hL₂z, hL₂α, hL₂max, hL₂c⟩ := X.exists_left_nbr z₂ (α l₂) hl₂.1
  -- the feasible interval of the parameter
  set e₁ := (R₁ - z₁) / p₂ with he₁def
  set e₂ := (z₂ - L₂) / p₁ with he₂def
  set e₃ := (z₂ - z₁) / (p₁ + p₂) with he₃def
  set d₁ := (L₁ - z₁) / p₂ with hd₁def
  set d₂ := (z₂ - R₂) / p₁ with hd₂def
  set tp := min (min e₁ e₂) e₃ with htp
  set tm := max d₁ d₂ with htm
  have he₁ : 0 < e₁ := div_pos (by linarith) hp₂
  have he₂ : 0 < e₂ := div_pos (by linarith) hp₁
  have he₃ : 0 < e₃ := div_pos (by linarith) (by linarith)
  have hd₁ : d₁ < 0 := div_neg_of_neg_of_pos (by linarith) hp₂
  have hd₂ : d₂ < 0 := div_neg_of_neg_of_pos (by linarith) hp₁
  have htp_pos : 0 < tp := lt_min (lt_min he₁ he₂) he₃
  have htm_neg : tm < 0 := max_lt hd₁ hd₂
  -- feasibility of every parameter in [tm, tp]
  have feas : ∀ t, tm ≤ t → t ≤ tp →
      L₁ ≤ z₁ + p₂ * t ∧ z₁ + p₂ * t ≤ R₁ ∧ L₂ ≤ z₂ - p₁ * t ∧ z₂ - p₁ * t ≤ R₂ ∧
      z₁ + p₂ * t ≤ z₂ - p₁ * t := by
    intro t h1 h2
    have t1 : t ≤ e₁ := le_trans h2 (le_trans (min_le_left _ _) (min_le_left _ _))
    have t2 : t ≤ e₂ := le_trans h2 (le_trans (min_le_left _ _) (min_le_right _ _))
    have t3 : t ≤ e₃ := le_trans h2 (min_le_right _ _)
    have s1 : d₁ ≤ t := le_trans (le_max_left _ _) h1
    have s2 : d₂ ≤ t := le_trans (le_max_right _ _) h1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := (div_le_iff₀ hp₂).1 s1; linarith
    · have := (le_div_iff₀ hp₂).1 t1; linarith
    · have := (le_div_iff₀ hp₁).1 t2; linarith
    · have := (div_le_iff₀ hp₁).1 s2; linarith
    · have := (le_div_iff₀ (by linarith : (0:ℝ) < p₁ + p₂)).1 t3; nlinarith
  -- the moved lottery for parameter t
  set F : ℝ → ℝ → ℝ := fun t => moveF z₁ z₂ (z₁ + p₂ * t) (z₂ - p₁ * t) with hF
  have hFz₁ : ∀ t, F t z₁ = z₁ + p₂ * t := fun t => moveF_z₁ _ _ _ _
  have hFz₂ : ∀ t, F t z₂ = z₂ - p₁ * t := fun t => moveF_z₂ hne _ _
  have hFo : ∀ t, ∀ x ∈ X.supp, x ≠ z₁ → x ≠ z₂ → F t x = x :=
    fun t x _ h1 h2 => moveF_other h1 h2 _ _
  have hmono : ∀ t, tm ≤ t → t ≤ tp → MonotoneOn (F t) X.supp := by
    intro t h1 h2 x hx y hy hxy
    obtain ⟨f1, f2, f3, f4, f5⟩ := feas t h1 h2
    by_cases hx1 : x = z₁
    · subst hx1
      rw [hFz₁]
      by_cases hy1 : y = x
      · rw [hy1, hFz₁]
      by_cases hy2 : y = z₂
      · rw [hy2, hFz₂]; exact f5
      rw [hFo t y hy hy1 hy2]
      exact le_trans f2 (hR₁min y hy (lt_of_le_of_ne hxy (Ne.symm hy1)))
    by_cases hx2 : x = z₂
    · subst hx2
      rw [hFz₂]
      by_cases hy1 : y = z₁
      · exact absurd (hy1 ▸ hxy) (not_le.2 h12)
      by_cases hy2 : y = x
      · rw [hy2, hFz₂]
      rw [hFo t y hy hy1 hy2]
      exact le_trans f4 (hR₂min y hy (lt_of_le_of_ne hxy (Ne.symm hy2)))
    rw [hFo t x hx hx1 hx2]
    by_cases hy1 : y = z₁
    · subst hy1; rw [hFz₁]
      exact le_trans (hL₁max x hx (lt_of_le_of_ne hxy hx1)) f1
    by_cases hy2 : y = z₂
    · subst hy2; rw [hFz₂]
      exact le_trans (hL₂max x hx (lt_of_le_of_ne hxy hx2)) f3
    rw [hFo t y hy hy1 hy2]; exact hxy
  have hmem₁ : ∀ t, tm ≤ t → t ≤ tp → z₁ + p₂ * t ∈ Set.Icc (α l₁) (β l₁) := by
    intro t h1 h2
    obtain ⟨f1, f2, -, -, -⟩ := feas t h1 h2
    exact ⟨le_trans hL₁α f1, le_trans f2 hR₁β⟩
  have hmem₂ : ∀ t, tm ≤ t → t ≤ tp → z₂ - p₁ * t ∈ Set.Icc (α l₂) (β l₂) := by
    intro t h1 h2
    obtain ⟨-, -, f3, f4, -⟩ := feas t h1 h2
    exact ⟨le_trans hL₂α f3, le_trans f4 hR₂β⟩
  -- φ and its convexity
  set φ : ℝ → ℝ := fun t => π z₁ * u (z₁ + p₂ * t) + π z₂ * u (z₂ + (-p₁) * t) with hφ
  have hφconv : ConvexOn ℝ (Set.Icc tm tp) φ := by
    apply convexOn_lincomb _ _ hπ₁ hπ₂
    · exact convexOn_comp_affine (hconv l₁) (convex_Icc _ _) z₁ p₂ (fun t ht => hmem₁ t ht.1 ht.2)
    · apply convexOn_comp_affine (hconv l₂) (convex_Icc _ _) z₂ (-p₁)
      intro t ht
      have := hmem₂ t ht.1 ht.2
      rwa [show z₂ + -p₁ * t = z₂ - p₁ * t by ring]
  have hφ0 : φ 0 ≤ max (φ tm) (φ tp) := by
    apply hφconv.le_on_segment ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [segment_eq_Icc (by linarith)]
    exact ⟨htm_neg.le, htp_pos.le⟩
  -- the properties of the moved lottery
  have hmove : ∀ t, tm ≤ t → t ≤ tp →
      (X.map (F t)).InI a b ∧ (X.map (F t)).mean = X.mean ∧
      gap u h (X.map (F t)) = gap u h X + (φ t - φ 0) ∧
      (X.map (F t)).supp.card ≤ X.supp.card ∧
      (∀ y ∈ (X.map (F t)).supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) := by
    intro t h1 h2
    have hmean : (X.map (F t)).mean = X.mean := by
      rw [X.map_mean]
      have := sum_two_change X.supp hz₁ hz₂ hne X.p id (F t) (hFo t)
      simp only [id] at this
      rw [this, hFz₁, hFz₂]
      unfold Lottery.mean
      ring
    refine ⟨?_, hmean, ?_, X.map_card_le _, ?_⟩
    · apply X.map_InI
      intro x hx
      by_cases hx1 : x = z₁
      · subst hx1; rw [hFz₁]
        have := hmem₁ t h1 h2
        exact ⟨le_trans (hab l₁).1 this.1, le_trans this.2 (hab l₁).2⟩
      by_cases hx2 : x = z₂
      · subst hx2; rw [hFz₂]
        have := hmem₂ t h1 h2
        exact ⟨le_trans (hab l₂).1 this.1, le_trans this.2 (hab l₂).2⟩
      rw [hFo t x hx hx1 hx2]; exact hX x hx
    · unfold gap
      rw [hmean, X.V_map u h (F t) (hmono t h1 h2)]
      have := sum_two_change X.supp hz₁ hz₂ hne π u (F t) (hFo t)
      simp only [hπ] at this
      rw [this, hFz₁, hFz₂]
      unfold V
      simp only [hφ, hπ]
      ring_nf
    · intro y hy hyO
      rw [Lottery.map_supp, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      by_cases hx1 : x = z₁
      · subst hx1
        right
        rw [hFz₁] at hyO ⊢
        have hm := hmem₁ t h1 h2
        refine ⟨l₁, ?_⟩
        by_contra hc
        push Not at hc
        exact hyO (Set.mem_iUnion.2 ⟨l₁, lt_of_le_of_ne hm.1 (Ne.symm hc.1),
          lt_of_le_of_ne hm.2 hc.2⟩)
      by_cases hx2 : x = z₂
      · subst hx2
        right
        rw [hFz₂] at hyO ⊢
        have hm := hmem₂ t h1 h2
        refine ⟨l₂, ?_⟩
        by_contra hc
        push Not at hc
        exact hyO (Set.mem_iUnion.2 ⟨l₂, lt_of_le_of_ne hm.1 (Ne.symm hc.1),
          lt_of_le_of_ne hm.2 hc.2⟩)
      left; rw [hFo t x hx hx1 hx2]; exact hx
  -- endpoints: no endpoint of a region is in O
  have hαO : ∀ l, α l ∉ Ounion α β := fun l hc => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc; exact (hend l m).1 hm
  have hβO : ∀ l, β l ∉ Ounion α β := fun l hc => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc; exact (hend l m).2 hm
  -- the count drops at both end points
  have hdrop : ∀ t, (t = tp ∨ t = tm) →
      ((X.supp.image (F t)).filter (· ∈ Ounion α β)).card <
        (X.supp.filter (· ∈ Ounion α β)).card := by
    intro t ht
    have h1 : tm ≤ t := by rcases ht with rfl | rfl <;> linarith
    have h2 : t ≤ tp := by rcases ht with rfl | rfl <;> linarith
    obtain ⟨-, -, -, -, f5⟩ := feas t h1 h2
    rcases ht with rfl | rfl
    · -- upper end point
      rcases min_choice (min e₁ e₂) e₃ with hmin | hmin <;> rw [← htp] at hmin
      · rcases min_choice e₁ e₂ with hmin' | hmin' <;> rw [hmin'] at hmin
        · -- z₁ reaches R₁
          have hpos : z₁ + p₂ * tp = R₁ := by
            rw [hmin, he₁def]; field_simp; ring
          apply count_drop _ X.supp (F tp) hz₁ hz₂ hO₁ hO₂ (Or.inl rfl) (hFo tp)
          rw [hFz₁, hpos]
          rcases hR₁c with hc | hc
          · left; rw [hc]; exact hβO l₁
          · right
            have hR₁z₂ : R₁ ≠ z₂ := by
              intro hc'; rw [← hpos] at hc'
              have : z₂ - p₁ * tp < z₂ := by nlinarith
              linarith
            exact ⟨R₁, hc, hzR₁.ne', hFo tp R₁ hc hzR₁.ne' hR₁z₂⟩
        · -- z₂ reaches L₂
          have hpos : z₂ - p₁ * tp = L₂ := by
            rw [hmin, he₂def]; field_simp; ring
          apply count_drop _ X.supp (F tp) hz₁ hz₂ hO₁ hO₂ (Or.inr rfl) (hFo tp)
          rw [hFz₂, hpos]
          rcases hL₂c with hc | hc
          · left; rw [hc]; exact hαO l₂
          · right
            have hL₂z₁ : L₂ ≠ z₁ := by
              intro hc'; rw [← hpos] at hc'
              have : z₁ < z₁ + p₂ * tp := by nlinarith
              linarith
            exact ⟨L₂, hc, hL₂z.ne, hFo tp L₂ hc hL₂z₁ hL₂z.ne⟩
      · -- collision
        have hpos : z₁ + p₂ * tp = z₂ - p₁ * tp := by
          rw [hmin, he₃def]; field_simp; ring
        apply count_drop _ X.supp (F tp) hz₁ hz₂ hO₁ hO₂ (Or.inl rfl) (hFo tp)
        right
        exact ⟨z₂, hz₂, hne.symm, by rw [hFz₂, hFz₁, hpos]⟩
    · -- lower end point
      rcases max_choice d₁ d₂ with hmax | hmax <;> rw [← htm] at hmax
      · have hpos : z₁ + p₂ * tm = L₁ := by
          rw [hmax, hd₁def]; field_simp; ring
        apply count_drop _ X.supp (F tm) hz₁ hz₂ hO₁ hO₂ (Or.inl rfl) (hFo tm)
        rw [hFz₁, hpos]
        rcases hL₁c with hc | hc
        · left; rw [hc]; exact hαO l₁
        · right
          exact ⟨L₁, hc, hL₁z.ne, hFo tm L₁ hc hL₁z.ne (by linarith)⟩
      · have hpos : z₂ - p₁ * tm = R₂ := by
          rw [hmax, hd₂def]; field_simp; ring
        apply count_drop _ X.supp (F tm) hz₁ hz₂ hO₁ hO₂ (Or.inr rfl) (hFo tm)
        rw [hFz₂, hpos]
        rcases hR₂c with hc | hc
        · left; rw [hc]; exact hβO l₂
        · right
          exact ⟨R₂, hc, hzR₂.ne', hFo tm R₂ hc (by linarith) hzR₂.ne'⟩
  -- choose the better end point
  have hfin : ∀ t, (t = tp ∨ t = tm) → φ 0 ≤ φ t →
      ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      Y.supp.card ≤ X.supp.card ∧
      (Y.supp.filter (· ∈ Ounion α β)).card < (X.supp.filter (· ∈ Ounion α β)).card ∧
      (∀ y ∈ Y.supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) := by
    intro t ht hφt
    have h1 : tm ≤ t := by rcases ht with rfl | rfl <;> linarith
    have h2 : t ≤ tp := by rcases ht with rfl | rfl <;> linarith
    obtain ⟨i1, i2, i3, i4, i5⟩ := hmove t h1 h2
    refine ⟨X.map (F t), i1, i2, by rw [i3]; linarith, i4, ?_, i5⟩
    rw [Lottery.map_supp]
    exact hdrop t ht
  rcases le_max_iff.1 hφ0 with hbest | hbest
  · exact hfin tm (Or.inr rfl) hbest
  · exact hfin tp (Or.inl rfl) hbest


open Classical in
/-- **Core of Theorem 2.7(a)** for an arbitrary family of open convex regions
`(α l, β l)` (no endpoint inside a region, all inside `[a,b]`, `u` convex on each closed region):
every lottery in `I` can be replaced by one with the same mean, no smaller gap, no more values,
at most one value in `O`, and whose values outside `O` are values of `X` or region endpoints. -/
theorem coreA (a b : ℝ) (u h : ℝ → ℝ) (hw : IsWeighting h)
    (hconv : ∀ l, ConvexOn ℝ (Set.Icc (α l) (β l)) u)
    (hend : ∀ l m, α l ∉ Set.Ioo (α m) (β m) ∧ β l ∉ Set.Ioo (α m) (β m))
    (hab : ∀ l, a ≤ α l ∧ β l ≤ b)
    (X : Lottery) (hX : X.InI a b) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      Y.supp.card ≤ X.supp.card ∧ (Y.supp.filter (· ∈ Ounion α β)).card ≤ 1 ∧
      (∀ y ∈ Y.supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) := by
  suffices key : ∀ n : ℕ, ∀ X : Lottery, X.InI a b →
      (X.supp.filter (· ∈ Ounion α β)).card = n →
      ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      Y.supp.card ≤ X.supp.card ∧ (Y.supp.filter (· ∈ Ounion α β)).card ≤ 1 ∧
      (∀ y ∈ Y.supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) from
    key _ X hX rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX hn
    by_cases hle : n ≤ 1
    · exact ⟨X, hX, rfl, le_rfl, le_rfl, hn ▸ hle, fun y hy _ => Or.inl hy⟩
    push Not at hle
    rw [← hn] at hle
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.1 hle
    have hy₁' := Finset.mem_filter.1 hy₁
    have hy₂' := Finset.mem_filter.1 hy₂
    have step : ∀ z₁ z₂, z₁ ∈ X.supp → z₂ ∈ X.supp → z₁ < z₂ → z₁ ∈ Ounion α β →
        z₂ ∈ Ounion α β → ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
        Y.supp.card ≤ X.supp.card ∧ (Y.supp.filter (· ∈ Ounion α β)).card ≤ 1 ∧
        (∀ y ∈ Y.supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) := by
      intro z₁ z₂ hz₁ hz₂ h12 hO₁ hO₂
      obtain ⟨X', hX', hm', hg', hc', hcnt', hout'⟩ :=
        pair_move α β a b u h hw hconv hend hab X hX z₁ z₂ hz₁ hz₂ h12 hO₁ hO₂
      obtain ⟨Y, hY, hmY, hgY, hcY, hcntY, houtY⟩ := ih _ (hn ▸ hcnt') X' hX' rfl
      refine ⟨Y, hY, hmY.trans hm', hg'.trans hgY, hcY.trans hc', hcntY, ?_⟩
      intro y hy hyO
      rcases houtY y hy hyO with h1 | h1
      · exact hout' y h1 hyO
      · exact Or.inr h1
    rcases lt_or_gt_of_ne hne with h | h
    · exact step y₁ y₂ hy₁'.1 hy₂'.1 h hy₁'.2 hy₂'.2
    · exact step y₂ y₁ hy₂'.1 hy₁'.1 h hy₂'.2 hy₁'.2

open Classical in
/-- **Core of Theorem 2.7(b)**: if `Y` has exactly the value `z` in the open convex region
`(α l, β l)` and no other value in `O`, and `E Y ∈ [γ, δ]` with `u` concave on `[γ, δ]`, then
moving `z` alone gives `Y'` with no smaller gap, no more values, at most one value in `O`, and
either no value in `O` or `E Y' ∈ {γ, δ}`. -/
theorem coreB (a b : ℝ) (u h : ℝ → ℝ) (hw : IsWeighting h)
    (hconv : ∀ l, ConvexOn ℝ (Set.Icc (α l) (β l)) u)
    (hend : ∀ l m, α l ∉ Set.Ioo (α m) (β m) ∧ β l ∉ Set.Ioo (α m) (β m))
    (hab : ∀ l, a ≤ α l ∧ β l ≤ b)
    (γ δ : ℝ) (hconc : ConcaveOn ℝ (Set.Icc γ δ) u)
    (Y : Lottery) (hY : Y.InI a b) (hone : (Y.supp.filter (· ∈ Ounion α β)).card ≤ 1)
    (z : ℝ) (hz : z ∈ Y.supp) (hzO : z ∈ Ounion α β) (hmean : Y.mean ∈ Set.Icc γ δ) :
    ∃ t : ℝ, let Y' := Y.map (fun x => if x = z then t else x)
      Y'.InI a b ∧ gap u h Y ≤ gap u h Y' ∧ Y'.supp.card ≤ Y.supp.card ∧
      (Y'.supp.filter (· ∈ Ounion α β)).card ≤ 1 ∧
      ((Y'.supp.filter (· ∈ Ounion α β)).card = 0 ∨ Y'.mean = γ ∨ Y'.mean = δ) := by
  obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hzO
  have honly : ∀ w ∈ Y.supp, w ∈ Ounion α β → w = z := by
    intro w hw hwO
    exact Finset.card_le_one.1 hone w (Finset.mem_filter.2 ⟨hw, hwO⟩) z
      (Finset.mem_filter.2 ⟨hz, hzO⟩)
  have hout : ∀ w ∈ Y.supp, w ≠ z → w ∉ Set.Ioo (α l) (β l) := by
    intro w hw hwz hwI
    exact hwz (honly w hw (Set.mem_iUnion.2 ⟨l, hwI⟩))
  set μ := Y.p z with hμ
  have hμpos : 0 < μ := Y.pos z hz
  set M₀ := Y.mean with hM₀
  set Pz := h (Y.S z) - h (Y.Sgt z) with hPz
  have hPznn : 0 ≤ Pz := sub_nonneg.2 (hw.1 (Y.Sgt_mem z) (Y.S_mem z) (Y.Sgt_le_S z))
  set t₁ := max (α l) (z + (γ - M₀) / μ) with ht₁
  set t₂ := min (β l) (z + (δ - M₀) / μ) with ht₂
  have hγM : (γ - M₀) / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hmean.1]) hμpos.le
  have hδM : 0 ≤ (δ - M₀) / μ := div_nonneg (by linarith [hmean.2]) hμpos.le
  have ht₁z : t₁ ≤ z := max_le hl.1.le (by linarith)
  have hzt₂ : z ≤ t₂ := le_min hl.2.le (by linarith)
  have hJ : ∀ t ∈ Set.Icc t₁ t₂, t ∈ Set.Icc (α l) (β l) ∧
      M₀ + μ * (t - z) ∈ Set.Icc γ δ := by
    intro t ht
    have a1 : α l ≤ t := le_trans (le_max_left _ _) ht.1
    have a2 : z + (γ - M₀) / μ ≤ t := le_trans (le_max_right _ _) ht.1
    have b1 : t ≤ β l := le_trans ht.2 (min_le_left _ _)
    have b2 : t ≤ z + (δ - M₀) / μ := le_trans ht.2 (min_le_right _ _)
    refine ⟨⟨a1, b1⟩, ?_, ?_⟩
    · have : (γ - M₀) / μ ≤ t - z := by linarith
      have := (div_le_iff₀ hμpos).1 this
      linarith
    · have : t - z ≤ (δ - M₀) / μ := by linarith
      have := (le_div_iff₀ hμpos).1 this
      linarith
  set f : ℝ → ℝ → ℝ := fun t x => if x = z then t else x with hf
  have hfmono : ∀ t ∈ Set.Icc t₁ t₂, MonotoneOn (f t) Y.supp := by
    intro t ht x hx y hy hxy
    have htI := (hJ t ht).1
    simp only [hf]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · rw [h1] at hxy
      have hyz : z < y := lt_of_le_of_ne hxy (Ne.symm h2)
      have := hout y hy h2
      have : β l ≤ y := by
        by_contra hc; push Not at hc; exact this ⟨lt_trans hl.1 hyz, hc⟩
      linarith [htI.2]
    · rw [h2] at hxy
      have hxz : x < z := lt_of_le_of_ne hxy h1
      have := hout x hx h1
      have : x ≤ α l := by
        by_contra hc; push Not at hc; exact this ⟨hc, lt_trans hxz hl.2⟩
      linarith [htI.1]
    · exact hxy
  have hsum1 : ∀ (w g : ℝ → ℝ) (t : ℝ),
      ∑ x ∈ Y.supp, w x * g (f t x) = ∑ x ∈ Y.supp, w x * g x + w z * (g t - g z) := by
    intro w g t
    have : ∑ x ∈ Y.supp, (w x * g (f t x) - w x * g x) = w z * g t - w z * g z := by
      rw [Finset.sum_eq_single z]
      · simp [hf]
      · intro x _ hxz; simp [hf, hxz]
      · intro hc; exact absurd hz hc
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hmeanf : ∀ t, (Y.map (f t)).mean = M₀ + μ * (t - z) := by
    intro t
    rw [Y.map_mean]
    have := hsum1 Y.p id t
    simp only [id] at this
    rw [this, hM₀]; unfold Lottery.mean; ring
  have hgapf : ∀ t ∈ Set.Icc t₁ t₂, gap u h (Y.map (f t)) =
      (V u h Y - Pz * u z) + (Pz * u t - u (M₀ + μ * (t - z))) := by
    intro t ht
    unfold gap
    rw [hmeanf, Y.V_map u h (f t) (hfmono t ht)]
    have := hsum1 (fun x => h (Y.S x) - h (Y.Sgt x)) u t
    rw [this]
    unfold V
    simp only [hPz]
    ring
  set Γ : ℝ → ℝ := fun t => Pz * u (0 + 1 * t) + 1 * (-u ((M₀ - μ * z) + μ * t)) with hΓ
  have hΓeq : ∀ t, Γ t = Pz * u t - u (M₀ + μ * (t - z)) := by
    intro t; simp only [hΓ]; ring_nf
  have hΓconv : ConvexOn ℝ (Set.Icc t₁ t₂) Γ := by
    apply convexOn_lincomb _ _ hPznn zero_le_one
    · exact convexOn_comp_affine (hconv l) (convex_Icc _ _) 0 1
        (fun t ht => by rw [zero_add, one_mul]; exact (hJ t ht).1)
    · have := (concaveOn_comp_affine hconc (convex_Icc t₁ t₂) (M₀ - μ * z) μ
        (fun t ht => by
          have := (hJ t ht).2
          rwa [show M₀ - μ * z + μ * t = M₀ + μ * (t - z) by ring])).neg
      exact this
  have hΓz : Γ z ≤ max (Γ t₁) (Γ t₂) := by
    apply hΓconv.le_on_segment ⟨le_rfl, le_trans ht₁z hzt₂⟩ ⟨le_trans ht₁z hzt₂, le_rfl⟩
    rw [segment_eq_Icc (le_trans ht₁z hzt₂)]
    exact ⟨ht₁z, hzt₂⟩
  have hαO : ∀ l', α l' ∉ Ounion α β := fun l' hc => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc; exact (hend l' m).1 hm
  have hβO : ∀ l', β l' ∉ Ounion α β := fun l' hc => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc; exact (hend l' m).2 hm
  -- the filter of the moved lottery is inside {t}
  have hfilt : ∀ t, ((Y.map (f t)).supp.filter (· ∈ Ounion α β)) ⊆ {t} := by
    intro t y hy
    rw [Finset.mem_filter, Lottery.map_supp, Finset.mem_image] at hy
    obtain ⟨⟨x, hx, rfl⟩, hyO⟩ := hy
    rw [Finset.mem_singleton]
    simp only [hf] at hyO ⊢
    split_ifs with hxz
    · rfl
    · rw [if_neg hxz] at hyO
      exact absurd (honly x hx hyO) hxz
  have hfin : ∀ t, (t = t₁ ∨ t = t₂) → Γ z ≤ Γ t →
      let Y' := Y.map (f t)
      Y'.InI a b ∧ gap u h Y ≤ gap u h Y' ∧ Y'.supp.card ≤ Y.supp.card ∧
      (Y'.supp.filter (· ∈ Ounion α β)).card ≤ 1 ∧
      ((Y'.supp.filter (· ∈ Ounion α β)).card = 0 ∨ Y'.mean = γ ∨ Y'.mean = δ) := by
    intro t ht hΓt
    have htJ : t ∈ Set.Icc t₁ t₂ := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, le_trans ht₁z hzt₂⟩
      · exact ⟨le_trans ht₁z hzt₂, le_rfl⟩
    have hzJ : z ∈ Set.Icc t₁ t₂ := ⟨ht₁z, hzt₂⟩
    refine ⟨?_, ?_, Y.map_card_le _, ?_, ?_⟩
    · apply Y.map_InI
      intro x hx
      simp only [hf]
      split_ifs
      · have := (hJ t htJ).1
        exact ⟨le_trans (hab l).1 this.1, le_trans this.2 (hab l).2⟩
      · exact hY x hx
    · have e0 : gap u h Y = (V u h Y - Pz * u z) + (Pz * u z - u (M₀ + μ * (z - z))) := by
        unfold gap; rw [sub_self, mul_zero, add_zero]; ring
      rw [e0, hgapf t htJ, ← hΓeq, ← hΓeq]
      linarith
    · exact le_trans (Finset.card_le_card (hfilt t)) (by simp)
    · have hempty : t ∉ Ounion α β →
          ((Y.map (f t)).supp.filter (· ∈ Ounion α β)).card = 0 := by
        intro htO
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have h1 := Finset.mem_singleton.1 (hfilt t hy)
        have h2 := (Finset.mem_filter.1 hy).2
        rw [h1] at h2
        exact htO h2
      rcases ht with rfl | rfl
      · rcases max_choice (α l) (z + (γ - M₀) / μ) with hc | hc <;> rw [← ht₁] at hc
        · left; apply hempty; rw [hc]; exact hαO l
        · right; left
          rw [hmeanf, hc]; field_simp; ring
      · rcases min_choice (β l) (z + (δ - M₀) / μ) with hc | hc <;> rw [← ht₂] at hc
        · left; apply hempty; rw [hc]; exact hβO l
        · right; right
          rw [hmeanf, hc]; field_simp; ring
  rcases le_max_iff.1 hΓz with hc | hc
  · exact ⟨t₁, hfin t₁ (Or.inl rfl) hc⟩
  · exact ⟨t₂, hfin t₂ (Or.inr rfl) hc⟩

end CoreA

/-! ### Theorem 2.7 with breakpoints `a = d_0 < ... < d_{r+1} = b` -/

section ThmA

variable {r : ℕ} (d : Fin (r + 2) → ℝ) (u : ℝ → ℝ)

/-- `O`: the union of the open regions `(d_l, d_{l+1})` on which `u` is convex. -/
def Oconv : Set ℝ :=
  ⋃ (l : Fin (r + 1)) (_ : ConvexOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u),
    Set.Ioo (d l.castSucc) (d l.succ)

/-- The regions on which `u` is convex, as an indexed family. -/
abbrev CvxIdx := {l : Fin (r + 1) // ConvexOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u}

lemma Oconv_eq : Oconv d u =
    Ounion (fun l : CvxIdx d u => d l.1.castSucc) (fun l : CvxIdx d u => d l.1.succ) := by
  ext x
  simp only [Oconv, Ounion, Set.mem_iUnion, Subtype.exists]

lemma breakpoint_not_mem (hd : StrictMono d) (m : Fin (r + 2)) (l : Fin (r + 1)) :
    d m ∉ Set.Ioo (d l.castSucc) (d l.succ) := by
  rintro ⟨h1, h2⟩
  have h1' := hd.lt_iff_lt.1 h1
  have h2' := hd.lt_iff_lt.1 h2
  rw [Fin.lt_iff_val_lt_val, Fin.coe_castSucc] at h1'
  rw [Fin.lt_iff_val_lt_val, Fin.val_succ] at h2'
  omega

open Classical in
/-- **Theorem 2.7 (a)** (CREDIT Part B, pB:A; H8-note Thm thm:A(a)).  Breakpoints
`a = d_0 < ... < d_{r+1} = b`, `u` convex or concave on each region, `O` = union of the open
convex regions.  For any weighting `h` and lottery `X` in `I` there is a lottery `Y` in `I`
with `E Y = E X`, `gap_h(Y) ≥ gap_h(X)`, no more values than `X`, at most one value in `O`,
and whose values outside `O` are values of `X` or breakpoints. -/
theorem thmA_a (a b : ℝ) (hd : StrictMono d) (hd0 : d 0 = a) (hdl : d (Fin.last (r + 1)) = b)
    (_hshape : ∀ l : Fin (r + 1), ConvexOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u ∨
      ConcaveOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u)
    (h : ℝ → ℝ) (hw : IsWeighting h) (X : Lottery) (hX : X.InI a b) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      Y.supp.card ≤ X.supp.card ∧ (Y.supp.filter (· ∈ Oconv d u)).card ≤ 1 ∧
      (∀ y ∈ Y.supp, y ∉ Oconv d u → y ∈ X.supp ∨ ∃ m : Fin (r + 2), y = d m) := by
  have hend : ∀ l m : CvxIdx d u,
      d l.1.castSucc ∉ Set.Ioo (d m.1.castSucc) (d m.1.succ) ∧
      d l.1.succ ∉ Set.Ioo (d m.1.castSucc) (d m.1.succ) :=
    fun l m => ⟨breakpoint_not_mem d hd _ m.1, breakpoint_not_mem d hd _ m.1⟩
  have hab : ∀ l : CvxIdx d u, a ≤ d l.1.castSucc ∧ d l.1.succ ≤ b := fun l =>
    ⟨hd0 ▸ hd.monotone (Fin.zero_le _), hdl ▸ hd.monotone (Fin.le_last _)⟩
  obtain ⟨Y, h1, h2, h3, h4, h5, h6⟩ := coreA (fun l : CvxIdx d u => d l.1.castSucc)
    (fun l : CvxIdx d u => d l.1.succ) a b u h hw (fun l => l.2) hend hab X hX
  refine ⟨Y, h1, h2, h3, h4, ?_, ?_⟩
  · rw [Oconv_eq]; convert h5
  · intro y hy hyO
    rw [Oconv_eq] at hyO
    rcases h6 y hy hyO with h | ⟨l, hl | hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, hl⟩
    · exact Or.inr ⟨_, hl⟩

open Classical in
/-- **Theorem 2.7 (b)** (H8-note Thm thm:A(b)): if `Y` has at most one value in `O`, it has a
value `z ∈ O`, and `E Y` lies in a region `[d_q, d_{q+1}]` on which `u` is concave, then moving
`z` alone gives `Y'` with no smaller gap, no more values, at most one value in `O`, and either no
value in `O` or `E Y' ∈ {d_q, d_{q+1}}`. -/
theorem thmA_b (a b : ℝ) (hd : StrictMono d) (hd0 : d 0 = a) (hdl : d (Fin.last (r + 1)) = b)
    (h : ℝ → ℝ) (hw : IsWeighting h) (Y : Lottery) (hY : Y.InI a b)
    (hone : (Y.supp.filter (· ∈ Oconv d u)).card ≤ 1) (z : ℝ) (hz : z ∈ Y.supp)
    (hzO : z ∈ Oconv d u) (q : Fin (r + 1))
    (hq : ConcaveOn ℝ (Set.Icc (d q.castSucc) (d q.succ)) u)
    (hmean : Y.mean ∈ Set.Icc (d q.castSucc) (d q.succ)) :
    ∃ t : ℝ, let Y' := Y.map (fun x => if x = z then t else x)
      Y'.InI a b ∧ gap u h Y ≤ gap u h Y' ∧ Y'.supp.card ≤ Y.supp.card ∧
      (Y'.supp.filter (· ∈ Oconv d u)).card ≤ 1 ∧
      ((Y'.supp.filter (· ∈ Oconv d u)).card = 0 ∨
        Y'.mean = d q.castSucc ∨ Y'.mean = d q.succ) := by
  have hend : ∀ l m : CvxIdx d u,
      d l.1.castSucc ∉ Set.Ioo (d m.1.castSucc) (d m.1.succ) ∧
      d l.1.succ ∉ Set.Ioo (d m.1.castSucc) (d m.1.succ) :=
    fun l m => ⟨breakpoint_not_mem d hd _ m.1, breakpoint_not_mem d hd _ m.1⟩
  have hab : ∀ l : CvxIdx d u, a ≤ d l.1.castSucc ∧ d l.1.succ ≤ b := fun l =>
    ⟨hd0 ▸ hd.monotone (Fin.zero_le _), hdl ▸ hd.monotone (Fin.le_last _)⟩
  rw [Oconv_eq] at hone hzO ⊢
  convert coreB (fun l : CvxIdx d u => d l.1.castSucc) (fun l : CvxIdx d u => d l.1.succ) a b u h
    hw (fun l => l.2) hend hab _ _ hq Y hY (by convert hone) z hz hzO hmean using 0

open Classical in
/-- **Theorem 2.7, consequence** (CREDIT Part B, pB:A): `(u,h)` is WRA iff `gap_h ≤ 0` on the
lotteries in `I` with at most one value in `O` whose mean, if they have such a value, is not in
the interior of a region on which `u` is concave. -/
theorem thmA_WRA_iff (a b : ℝ) (hd : StrictMono d) (hd0 : d 0 = a)
    (hdl : d (Fin.last (r + 1)) = b)
    (hshape : ∀ l : Fin (r + 1), ConvexOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u ∨
      ConcaveOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u)
    (h : ℝ → ℝ) (hw : IsWeighting h) :
    WRA a b u h ↔ ∀ L : Lottery, L.InI a b → (L.supp.filter (· ∈ Oconv d u)).card ≤ 1 →
      ((L.supp.filter (· ∈ Oconv d u)).card = 1 → ¬ ∃ q : Fin (r + 1),
        ConcaveOn ℝ (Set.Icc (d q.castSucc) (d q.succ)) u ∧
        L.mean ∈ Set.Ioo (d q.castSucc) (d q.succ)) → gap u h L ≤ 0 := by
  constructor
  · intro hW L hL _ _; exact hW L hL
  intro hT X hX
  obtain ⟨Y, hY, -, hgY, -, hcY, -⟩ := thmA_a d u a b hd hd0 hdl hshape h hw X hX
  refine le_trans hgY ?_
  by_cases hq : ∃ q : Fin (r + 1), ConcaveOn ℝ (Set.Icc (d q.castSucc) (d q.succ)) u ∧
      Y.mean ∈ Set.Ioo (d q.castSucc) (d q.succ)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcY with h0 | h1
    · exact hT Y hY hcY (fun h1 => absurd (h0 ▸ h1) (by norm_num))
    obtain ⟨z, hzf⟩ := Finset.card_eq_one.1 h1
    have hzmem : z ∈ Y.supp.filter (· ∈ Oconv d u) := by rw [hzf]; exact Finset.mem_singleton_self z
    obtain ⟨q, hqc, hqm⟩ := hq
    obtain ⟨t, h1', h2', -, h4', h5'⟩ := thmA_b d u a b hd hd0 hdl h hw Y hY hcY z
      (Finset.mem_filter.1 hzmem).1 (Finset.mem_filter.1 hzmem).2 q hqc ⟨hqm.1.le, hqm.2.le⟩
    refine le_trans h2' (hT _ h1' h4' ?_)
    intro hc1
    rcases h5' with h0 | hm | hm
    · rw [h0] at hc1; exact absurd hc1 (by norm_num)
    · rintro ⟨q', -, hq'⟩; rw [hm] at hq'; exact breakpoint_not_mem d hd _ q' hq'
    · rintro ⟨q', -, hq'⟩; rw [hm] at hq'; exact breakpoint_not_mem d hd _ q' hq'
  · exact hT Y hY hcY (fun _ => hq)

end ThmA

end LPB1
