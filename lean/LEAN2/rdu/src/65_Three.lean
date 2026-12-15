namespace LPB1

lemma gap_point (u H : ℝ → ℝ) (h0 : H 0 = 0) (h1 : H 1 = 1) (X : Lottery) (z : ℝ)
    (hz : ∀ v ∈ X.supp, v = z) : gap u H X = 0 := by
  have hs : X.supp = {z} := by
    apply Finset.Subset.antisymm
    · intro v hv; rw [Finset.mem_singleton]; exact hz v hv
    · intro v hv
      rw [Finset.mem_singleton] at hv
      obtain ⟨w, hw⟩ := X.supp_nonempty
      rw [hv, ← hz w hw]; exact hw
  have hpz : X.p z = 1 := by have := X.total; rwa [hs, Finset.sum_singleton] at this
  have e1 : X.S z = 1 := X.S_eq_one_of_le (fun t ht => by rw [hz t ht])
  have e2 : X.Sgt z = 0 := X.Sgt_eq_zero_of_ge (fun t ht => by rw [hz t ht])
  unfold gap V Lottery.mean
  rw [hs, Finset.sum_singleton, Finset.sum_singleton, e1, e2, h0, h1, hpz]
  simp

lemma card_le_of_values3 {X : Lottery} {a z b : ℝ} (h : ∀ v ∈ X.supp, v = a ∨ v = z ∨ v = b) :
    X.supp.card ≤ 3 := by
  have : X.supp ⊆ {a, z, b} := fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact h v hv
  exact le_trans (Finset.card_le_card this) Finset.card_le_three

/-- **rdu:wthree (a)**: for convex `u`, WRA iff 3-WRA. -/
theorem wthree_a (I : Set ℝ) (hI : I.OrdConnected) (u H : ℝ → ℝ) (hu : ContinuousOn u I)
    (hc : ConvexOn ℝ I u) (hw : IsWeighting H) : WRAon I u H ↔ kWRAon 3 I u H := by
  refine ⟨fun h => h.kWRAon 3, fun h X hX => ?_⟩
  have hsub : Set.Icc X.bot X.top ⊆ I := hI.out (hX _ X.bot_mem) (hX _ X.top_mem)
  obtain ⟨Y, _, hg, z, hz, hv⟩ := three_dom (X.bot_le X.top_mem) (hu.mono hsub)
    (hc.subset hsub (convex_Icc _ _)) hw X (fun v hv => ⟨X.bot_le hv, X.le_top hv⟩)
  refine le_trans hg (h Y (fun v hvY => hsub ?_) (card_le_of_values3 hv))
  rcases hv v hvY with rfl | rfl | rfl
  · exact ⟨le_rfl, X.bot_le X.top_mem⟩
  · exact hz
  · exact ⟨X.bot_le X.top_mem, le_rfl⟩

/-- **rdu:wthree (a)**, compact interval: it suffices to check values in `{a, z, b}`. -/
theorem wthree_a_compact (a b : ℝ) (hab : a ≤ b) (u H : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc a b))
    (hc : ConvexOn ℝ (Set.Icc a b) u) (hw : IsWeighting H) :
    WRA a b u H ↔ ∀ z ∈ Set.Icc a b, ∀ X : Lottery,
      (∀ v ∈ X.supp, v = a ∨ v = z ∨ v = b) → gap u H X ≤ 0 := by
  constructor
  · intro h z hz X hv
    refine h X (fun v hvX => ?_)
    rcases hv v hvX with rfl | rfl | rfl
    · exact ⟨le_rfl, hab⟩
    · exact hz
    · exact ⟨hab, le_rfl⟩
  · intro h X hX
    obtain ⟨Y, _, hg, z, hz, hv⟩ := three_dom hab hu hc hw X hX
    exact le_trans hg (h z hz Y hv)

/-- On `[a,∞)` every lottery is dominated (same mean, larger gap) by one with at most two values,
containing `a`, or by one of gap `0`. -/
lemma ici_dom (a : ℝ) (u H : ℝ → ℝ) (hu : ContinuousOn u (Set.Ici a))
    (hc : ConvexOn ℝ (Set.Ici a) u) (hw : IsWeighting H) (X : Lottery)
    (hX : ∀ v ∈ X.supp, v ∈ Set.Ici a) :
    ∃ Y : Lottery, Y.mean = X.mean ∧ gap u H X ≤ gap u H Y ∧ (∀ v ∈ Y.supp, v ∈ Set.Ici a) ∧
      Y.supp.card ≤ 2 ∧ (a ∈ Y.supp ∨ gap u H Y = 0) := by
  obtain ⟨n, x0, p, hp, h1, hm, hmem, hmean, hV⟩ := exists_vecF X
  have hx0a : ∀ i, a ≤ x0 i := fun i => hX _ (hmem i)
  have hma : a ≤ X.mean := by
    rw [hmean]
    calc a = ∑ i, p i * a := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ i, p i * x0 i :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx0a i) (hp i).le)
  set B := ∑ i, (X.mean - a) / p i with hB
  have hB0 : ∀ i, 0 ≤ (X.mean - a) / p i := fun i => div_nonneg (sub_nonneg.2 hma) (hp i).le
  set b := max X.top (a + B) + 1 with hb
  have hab : a ≤ b := by
    have := le_max_right X.top (a + B)
    have : 0 ≤ B := Finset.sum_nonneg (fun i _ => hB0 i)
    linarith
  have hsub : Set.Icc a b ⊆ Set.Ici a := fun t ht => ht.1
  have hx0 : x0 ∈ MonoBox n a b := ⟨hm, fun i => ⟨hx0a i, by
    have := X.le_top (hmem i)
    have := le_max_left X.top (a + B)
    linarith⟩⟩
  obtain ⟨x, hx, hxm, hle, z, hz, hval⟩ := three_vec hab p (rw_ p H) x0 hp h1
    (rw_nonneg (fun i => (hp i).le) h1 hw) u (hu.mono hsub)
    (hc.subset hsub (convex_Icc _ _)) hx0
  have hlt : ∀ i, x i < b := by
    intro i
    have key : p i * (x i - a) ≤ X.mean - a := by
      have e : ∑ j, p j * (x j - a) = X.mean - a := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hxm, ← hmean, ← Finset.sum_mul, h1, one_mul]
      rw [← e]
      exact Finset.single_le_sum (f := fun j => p j * (x j - a))
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.2 (hx.2 j).1)) (Finset.mem_univ i)
    have h2 : x i - a ≤ (X.mean - a) / p i := by
      rw [le_div_iff₀ (hp i)]; linarith
    have h3 : (X.mean - a) / p i ≤ B :=
      Finset.single_le_sum (f := fun j => (X.mean - a) / p j) (fun j _ => hB0 j) (Finset.mem_univ i)
    have := le_max_right X.top (a + B)
    linarith
  obtain ⟨Y, hY, _, hYm, hYV⟩ := lot_of x p hp h1 hx.1
  have em : Y.mean = X.mean := by rw [hYm, hxm, hmean]
  have hg : gap u H X ≤ gap u H Y := by
    unfold gap; rw [em, hV, hYV]; linarith
  have hv : ∀ v ∈ Y.supp, v = a ∨ v = z := by
    intro v hv
    obtain ⟨i, rfl⟩ := hY v hv
    rcases hval i with c | c | c
    · exact Or.inl c
    · exact Or.inr c
    · exact absurd c (hlt i).ne
  have hYa : ∀ v ∈ Y.supp, v ∈ Set.Ici a := by
    intro v hvY
    obtain ⟨i, rfl⟩ := hY v hvY
    exact (hx.2 i).1
  refine ⟨Y, em, hg, hYa, ?_, ?_⟩
  · have : Y.supp ⊆ {a, z} := fun v hv' => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv v hv'
    exact le_trans (Finset.card_le_card this) Finset.card_le_two
  · by_cases ha : a ∈ Y.supp
    · exact Or.inl ha
    · refine Or.inr (gap_point u H hw.2.1 hw.2.2.1 Y z (fun v hv' => ?_))
      rcases hv v hv' with c | c
      · exact absurd (c ▸ hv') ha
      · exact c

/-- **rdu:wthree (b)**: on `[a, ∞)` it suffices to check lotteries with at most two values whose
lower value is `a`. -/
theorem wthree_b (a : ℝ) (u H : ℝ → ℝ) (hu : ContinuousOn u (Set.Ici a))
    (hc : ConvexOn ℝ (Set.Ici a) u) (hw : IsWeighting H) :
    WRAon (Set.Ici a) u H ↔ ∀ X : Lottery, (∀ v ∈ X.supp, v ∈ Set.Ici a) → X.supp.card ≤ 2 →
      a ∈ X.supp → gap u H X ≤ 0 := by
  refine ⟨fun h X hX _ _ => h X hX, fun h X hX => ?_⟩
  obtain ⟨Y, hm, hg, hYa, hcard, hor⟩ := ici_dom a u H hu hc hw X hX
  refine le_trans hg ?_
  rcases hor with ha | h0
  · exact h Y hYa hcard ha
  · exact le_of_eq h0

end LPB1
