namespace LPB1

lemma mean_le_Iic (X : Lottery) {b : ℝ} (hX : ∀ v ∈ X.supp, v ≤ b) : X.mean ≤ b := by
  calc X.mean ≤ ∑ x ∈ X.supp, X.p x * b :=
      Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hX x hx) (X.p_nonneg hx))
  _ = b := by rw [← Finset.sum_mul, X.total, one_mul]

/-- On `(-∞,b]` every lottery is dominated by one with at most two values, containing `b`, or of
gap `0`. -/
lemma iic_dom (b : ℝ) (u H : ℝ → ℝ) (hu : ContinuousOn u (Set.Iic b))
    (hc : ConvexOn ℝ (Set.Iic b) u) (hw : IsWeighting H) (X : Lottery)
    (hX : ∀ v ∈ X.supp, v ∈ Set.Iic b) :
    ∃ Y : Lottery, Y.mean = X.mean ∧ gap u H X ≤ gap u H Y ∧ (∀ v ∈ Y.supp, v ∈ Set.Iic b) ∧
      Y.supp.card ≤ 2 ∧ (b ∈ Y.supp ∨ gap u H Y = 0) := by
  obtain ⟨n, x0, p, hp, h1, hm, hmem, hmean, hV⟩ := exists_vecF X
  have hx0b : ∀ i, x0 i ≤ b := fun i => hX _ (hmem i)
  have hmb : X.mean ≤ b := mean_le_Iic X hX
  set B := ∑ i, (b - X.mean) / p i with hB
  have hB0 : ∀ i, 0 ≤ (b - X.mean) / p i := fun i => div_nonneg (sub_nonneg.2 hmb) (hp i).le
  have hBnn : 0 ≤ B := Finset.sum_nonneg (fun i _ => hB0 i)
  set A := b - B - 1 with hA
  have hAb : A < b := by linarith
  -- every ordered vector below `b` with mean `m` has all coordinates above `A`
  have low : ∀ y : Fin n → ℝ, (∀ i, y i ≤ b) → ∑ i, p i * y i = X.mean → ∀ i, A < y i := by
    intro y hyb hym i
    have key : p i * (b - y i) ≤ b - X.mean := by
      have e : ∑ j, p j * (b - y j) = b - X.mean := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hym, ← Finset.sum_mul, h1, one_mul]
      rw [← e]
      exact Finset.single_le_sum (f := fun j => p j * (b - y j))
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.2 (hyb j))) (Finset.mem_univ i)
    have h2 : b - y i ≤ (b - X.mean) / p i := by
      rw [le_div_iff₀ (hp i)]; linarith
    have h3 : (b - X.mean) / p i ≤ B :=
      Finset.single_le_sum (f := fun j => (b - X.mean) / p j) (fun j _ => hB0 j) (Finset.mem_univ i)
    linarith
  have hx0 : x0 ∈ MonoBox n A b := ⟨hm, fun i => ⟨(low x0 hx0b hmean.symm i).le, hx0b i⟩⟩
  have hsub : Set.Icc A b ⊆ Set.Iic b := fun t ht => ht.2
  obtain ⟨x, hx, hxm, hle, hext⟩ := block_max p (rw_ p H) x0 hp h1
    (rw_nonneg (fun i => (hp i).le) h1 hw) u (hu.mono hsub) hx0
  have hxm' : ∑ i, p i * x i = X.mean := by rw [hxm, hmean]
  have hlow := low x (fun i => (hx.2 i).2) hxm'
  have interior : ∀ i, x i ≠ b → x i ∈ Set.Ioo A b := fun i hb =>
    ⟨hlow i, lt_of_le_of_ne (hx.2 i).2 hb⟩
  have hcv : ∀ i, x i ≠ b → MidCvx u (x i) := fun i hb =>
    midCvx_of_convexOn (hc.subset hsub (convex_Icc _ _)) (interior i hb)
  obtain ⟨z, hval⟩ : ∃ z, ∀ i, x i = z ∨ x i = b := by
    by_cases h : ∃ i, x i ≠ b
    · obtain ⟨i, hi⟩ := h
      refine ⟨x i, fun j => ?_⟩
      by_cases jb : x j = b
      · exact Or.inr jb
      refine Or.inl (by_contra (fun ne => ?_))
      exact hext (x j) (x i) ne ⟨j, rfl⟩ ⟨i, rfl⟩ (interior j jb) (interior i hi) (hcv j jb) (hcv i hi)
    · push Not at h
      exact ⟨b, fun j => Or.inr (h j)⟩
  obtain ⟨Y, hY, _, hYm, hYV⟩ := lot_of x p hp h1 hx.1
  have em : Y.mean = X.mean := by rw [hYm, hxm', ]
  have hg : gap u H X ≤ gap u H Y := by
    unfold gap; rw [em, hV, hYV]; linarith
  have hv : ∀ v ∈ Y.supp, v = z ∨ v = b := by
    intro v hv
    obtain ⟨i, rfl⟩ := hY v hv
    exact hval i
  refine ⟨Y, em, hg, fun v hv' => ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hY v hv'
    exact (hx.2 i).2
  · have : Y.supp ⊆ {z, b} := fun v hv' => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv v hv'
    exact le_trans (Finset.card_le_card this) Finset.card_le_two
  · by_cases hb : b ∈ Y.supp
    · exact Or.inl hb
    · refine Or.inr (gap_point u H hw.2.1 hw.2.2.1 Y z (fun v hv' => ?_))
      rcases hv v hv' with c | c
      · exact c
      · exact absurd (c ▸ hv') hb

/-! ## Convex utilities on unbounded intervals -/

def UnboundedAbove (I : Set ℝ) : Prop := ∀ M : ℝ, ∃ x ∈ I, M < x
def UnboundedBelow (I : Set ℝ) : Prop := ∀ M : ℝ, ∃ x ∈ I, x < M

/-- **rdu:wunb**, unbounded above: the strong form holds. -/
theorem wunb_above {I : Set ℝ} (hI : IsInterval I) (hun : UnboundedAbove I) {u : ℝ → ℝ}
    (hu : StrictMonoOn u I) (hcont : ContinuousOn u I) (hc : ConvexOn ℝ I u) : StrongForm I u := by
  intro H hw
  constructor
  · intro G; exact (two_WRA_iff hI hu hw).1 (G.kWRAon 2)
  · intro hle X hX
    have h2 := (two_WRA_iff hI hu hw).2 hle
    have hcI : X.bot ∈ I := hX _ X.bot_mem
    have hsub : Set.Ici X.bot ⊆ I := by
      intro t ht
      obtain ⟨x, hxI, hx⟩ := hun t
      exact hI.1.out hcI hxI ⟨ht, hx.le⟩
    have := (wthree_b X.bot u H (hcont.mono hsub) (hc.subset hsub (convex_Ici _)) hw).2
      (fun Y hY hcard _ => h2 Y (fun v hv => hsub (hY v hv)) hcard) X
      (fun v hv => X.bot_le hv)
    exact this

/-- **rdu:wunb**, unbounded below: the strong form holds. -/
theorem wunb_below {I : Set ℝ} (hI : IsInterval I) (hun : UnboundedBelow I) {u : ℝ → ℝ}
    (hu : StrictMonoOn u I) (hcont : ContinuousOn u I) (hc : ConvexOn ℝ I u) : StrongForm I u := by
  intro H hw
  constructor
  · intro G; exact (two_WRA_iff hI hu hw).1 (G.kWRAon 2)
  · intro hle X hX
    have h2 := (two_WRA_iff hI hu hw).2 hle
    have hcI : X.top ∈ I := hX _ X.top_mem
    have hsub : Set.Iic X.top ⊆ I := by
      intro t ht
      obtain ⟨x, hxI, hx⟩ := hun t
      exact hI.1.out hxI hcI ⟨hx.le, ht⟩
    obtain ⟨Y, _, hg, hYb, hcard, hor⟩ := iic_dom X.top u H (hcont.mono hsub)
      (hc.subset hsub (convex_Iic _)) hw X (fun v hv => X.le_top hv)
    refine le_trans hg ?_
    rcases hor with _ | h0
    · exact h2 Y (fun v hv => hsub (hYb v hv)) hcard
    · exact le_of_eq h0

/-! ### The formula for `φ_u` on a half-line -/

/-- `ρ` for a set of pairs. -/
noncomputable def rhoP (Pr : Set (ℝ × ℝ)) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else sInf {r | ∃ q ∈ Pr, r = Rr u q.1 q.2 s}

section rho
variable {I : Set ℝ} {u : ℝ → ℝ} {Pr : Set (ℝ × ℝ)}

lemma rhoP_inner (s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
    rhoP Pr u s = sInf {r | ∃ q ∈ Pr, r = Rr u q.1 q.2 s} := by
  unfold rhoP; rw [if_neg (not_le.2 h0), if_neg (not_le.2 h1)]

lemma rhoP_weighting (hI : I.OrdConnected) (hu : StrictMonoOn u I)
    (hPr : ∀ q ∈ Pr, q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 < q.2) (hne : Pr.Nonempty) :
    IsWeighting (rhoP Pr u) := by
  have bdd : ∀ s, 0 ≤ s → s ≤ 1 → BddBelow {r | ∃ q ∈ Pr, r = Rr u q.1 q.2 s} := by
    intro s s0 s1
    refine ⟨0, ?_⟩
    rintro r ⟨q, hq, rfl⟩
    obtain ⟨a1, a2, a3⟩ := hPr q hq
    exact Rr_nonneg hI hu a1 a2 a3 s0 s1
  have nonneg : ∀ s, 0 < s → s < 1 → 0 ≤ rhoP Pr u s := by
    intro s s0 s1
    rw [rhoP_inner s s0 s1]
    obtain ⟨q, hq⟩ := hne
    refine le_csInf ⟨_, q, hq, rfl⟩ ?_
    rintro r ⟨q', hq', rfl⟩
    obtain ⟨a1, a2, a3⟩ := hPr q' hq'
    exact Rr_nonneg hI hu a1 a2 a3 s0.le s1.le
  have le1 : ∀ s, 0 < s → s < 1 → rhoP Pr u s ≤ 1 := by
    intro s s0 s1
    rw [rhoP_inner s s0 s1]
    obtain ⟨q, hq⟩ := hne
    obtain ⟨a1, a2, a3⟩ := hPr q hq
    exact le_trans (csInf_le (bdd s s0.le s1.le) ⟨q, hq, rfl⟩) (Rr_le_one hI hu a1 a2 a3 s0.le s1.le)
  have mono : ∀ s t, 0 < s → s ≤ t → t < 1 → rhoP Pr u s ≤ rhoP Pr u t := by
    intro s t s0 hst t1
    rw [rhoP_inner s s0 (lt_of_le_of_lt hst t1), rhoP_inner t (lt_of_lt_of_le s0 hst) t1]
    obtain ⟨q, hq⟩ := hne
    refine le_csInf ⟨_, q, hq, rfl⟩ ?_
    rintro r ⟨q', hq', rfl⟩
    obtain ⟨a1, a2, a3⟩ := hPr q' hq'
    exact le_trans (csInf_le (bdd s s0.le (by linarith)) ⟨q', hq', rfl⟩)
      (Rr_mono hI hu a1 a2 a3 s0.le hst t1.le)
  have r0 : ∀ s, s ≤ 0 → rhoP Pr u s = 0 := fun s h => by simp [rhoP, h]
  have r1 : ∀ s, 1 ≤ s → rhoP Pr u s = 1 := fun s h => by
    unfold rhoP; rw [if_neg (by linarith), if_pos h]
  have inI : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ rhoP Pr u s ∧ rhoP Pr u s ≤ 1 := by
    intro s s0 s1
    rcases eq_or_lt_of_le s0 with e | s0'
    · rw [← e, r0 0 le_rfl]; exact ⟨le_rfl, zero_le_one⟩
    rcases eq_or_lt_of_le s1 with e | s1'
    · rw [e, r1 1 le_rfl]; exact ⟨zero_le_one, le_rfl⟩
    exact ⟨nonneg s s0' s1', le1 s s0' s1'⟩
  refine ⟨fun s hs t ht hst => ?_, r0 0 le_rfl, r1 1 le_rfl, fun s hs => inI s hs.1 hs.2⟩
  rcases eq_or_lt_of_le hs.1 with e | s0
  · rw [← e, r0 0 le_rfl]; exact (inI t ht.1 ht.2).1
  rcases eq_or_lt_of_le ht.2 with e | t1
  · rw [e, r1 1 le_rfl]; exact (inI s hs.1 hs.2).2
  exact mono s t s0 hst t1

lemma rhoP_le_Rr {s : ℝ} (hI : I.OrdConnected) (hu : StrictMonoOn u I)
    (hPr : ∀ q ∈ Pr, q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 < q.2) {q : ℝ × ℝ} (hq : q ∈ Pr) (s0 : 0 < s) (s1 : s < 1) :
    rhoP Pr u s ≤ Rr u q.1 q.2 s := by
  rw [rhoP_inner s s0 s1]
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
  rintro r ⟨q', hq', rfl⟩
  obtain ⟨a1, a2, a3⟩ := hPr q' hq'
  exact Rr_nonneg hI hu a1 a2 a3 s0.le s1.le

end rho

lemma two_gap_le {u H : ℝ → ℝ} (hw : IsWeighting H) {y x p : ℝ} (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1)
    (hu : u y < u x) (hH : H p ≤ Rr u y x p) :
    gap u H (two y x p hyx hp0 hp1) ≤ 0 := by
  unfold gap
  rw [two_V y x p hyx hp0 hp1 u H hw.2.1 hw.2.2.1, two_mean]
  unfold Rr at hH
  rw [le_div_iff₀ (sub_pos.2 hu)] at hH
  linarith

/-- Two distinct values and `a` in the support, with at most two values, forces `y = a`. -/
lemma card_two_bot {Y : Lottery} (hc : Y.supp.card ≤ 2) {a y x : ℝ} (ha : a ∈ Y.supp)
    (hy : y ∈ Y.supp) (hx : x ∈ Y.supp) (hyx : y < x) (hmin : ∀ v ∈ Y.supp, a ≤ v) : y = a := by
  by_contra hne
  have hay : a < y := lt_of_le_of_ne (hmin y hy) (Ne.symm hne)
  have h3 : ({a, y, x} : Finset ℝ) ⊆ Y.supp := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card h3
  rw [Finset.card_insert_of_notMem (by simp; constructor <;> linarith),
    Finset.card_pair hyx.ne] at this
  omega

lemma card_two_top {Y : Lottery} (hc : Y.supp.card ≤ 2) {b y x : ℝ} (hb : b ∈ Y.supp)
    (hy : y ∈ Y.supp) (hx : x ∈ Y.supp) (hyx : y < x) (hmax : ∀ v ∈ Y.supp, v ≤ b) : x = b := by
  by_contra hne
  have hxb : x < b := lt_of_le_of_ne (hmax x hx) hne
  have h3 : ({y, x, b} : Finset ℝ) ⊆ Y.supp := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card h3
  rw [Finset.card_insert_of_notMem (by simp; constructor <;> linarith), Finset.card_pair hxb.ne] at this
  omega

/-- **rdu:wunb**, formula on `[a,∞)`. -/
theorem wunb_formula_above (a : ℝ) {u : ℝ → ℝ} (hu : StrictMonoOn u (Set.Ici a))
    (hcont : ContinuousOn u (Set.Ici a)) (hc : ConvexOn ℝ (Set.Ici a) u) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    phi (Set.Ici a) u p = sInf {r | ∃ x, a < x ∧ r = Rr u a x p} := by
  have hI : IsInterval (Set.Ici a) := ⟨Set.ordConnected_Ici, a, Set.mem_Ici.2 le_rfl, a + 1, Set.mem_Ici.2 (by linarith), by linarith⟩
  set Pr : Set (ℝ × ℝ) := {q | q.1 = a ∧ a < q.2} with hPr
  have hPrI : ∀ q ∈ Pr, q.1 ∈ Set.Ici a ∧ q.2 ∈ Set.Ici a ∧ q.1 < q.2 := by
    rintro q ⟨h1, h2⟩
    exact ⟨h1.ge, h2.le, by rw [h1]; exact h2⟩
  have hne : Pr.Nonempty := ⟨(a, a+1), rfl, by simp⟩
  have hset : {r | ∃ x, a < x ∧ r = Rr u a x p} = {r | ∃ q ∈ Pr, r = Rr u q.1 q.2 p} := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨(a, x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨q.2, h2, by rw [← h1]⟩
  rw [hset, ← rhoP_inner p hp0 hp1]
  have hw := rhoP_weighting hI.1 hu hPrI hne
  apply le_antisymm
  · rw [rhoP_inner p hp0 hp1, ← hset]
    refine le_csInf ⟨_, a+1, by linarith, rfl⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    exact phi_le_Rr hI.1 hu (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx hp0 hp1
  · refine le_phi hI hp0 hp1 (fun y hy x hx hyx => ?_)
    have hlow : ∀ v ∈ (two y x p hyx hp0 hp1).supp, v ∈ Set.Ici a := by
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hy
      · rw [Finset.mem_singleton.1 hv]; exact hx
    obtain ⟨Y, hm, hg, hYa, hcard, hor⟩ := ici_dom a u (rhoP Pr u) hcont hc hw _ hlow
    have hY0 : gap u (rhoP Pr u) Y ≤ 0 := by
      rcases hor with ha | h0
      · rcases card_le_two Y hcard u _ hw.2.1 hw.2.2.1 with h0 | ⟨y', hy', x', hx', p', hyx', hp0', hp1', e⟩
        · exact le_of_eq h0
        · have hya : y' = a := card_two_bot hcard ha hy' hx' hyx' (fun v hv => hYa v hv)
          rw [e]
          subst hya
          refine two_gap_le hw hyx' hp0' hp1' (hu (Set.mem_Ici.2 le_rfl) (hYa _ hx') hyx') ?_
          exact rhoP_le_Rr hI.1 hu hPrI (q := (y', x')) ⟨rfl, hyx'⟩ hp0' hp1'
      · exact le_of_eq h0
    have hZ : gap u (rhoP Pr u) (two y x p hyx hp0 hp1) ≤ 0 := le_trans hg hY0
    unfold gap at hZ
    rw [two_V y x p hyx hp0 hp1 u _ hw.2.1 hw.2.2.1, two_mean] at hZ
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (hu hy hx hyx))]
    linarith

/-- **rdu:wunb**, formula on `(-∞,b]`. -/
theorem wunb_formula_below (b : ℝ) {u : ℝ → ℝ} (hu : StrictMonoOn u (Set.Iic b))
    (hcont : ContinuousOn u (Set.Iic b)) (hc : ConvexOn ℝ (Set.Iic b) u) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    phi (Set.Iic b) u p = sInf {r | ∃ y, y < b ∧ r = Rr u y b p} := by
  have hI : IsInterval (Set.Iic b) := ⟨Set.ordConnected_Iic, b - 1, Set.mem_Iic.2 (by linarith), b, Set.mem_Iic.2 le_rfl, by linarith⟩
  set Pr : Set (ℝ × ℝ) := {q | q.2 = b ∧ q.1 < b} with hPr
  have hPrI : ∀ q ∈ Pr, q.1 ∈ Set.Iic b ∧ q.2 ∈ Set.Iic b ∧ q.1 < q.2 := by
    rintro q ⟨h1, h2⟩
    exact ⟨h2.le, h1.le, by rw [h1]; exact h2⟩
  have hne : Pr.Nonempty := ⟨(b-1, b), rfl, by simp⟩
  have hset : {r | ∃ y, y < b ∧ r = Rr u y b p} = {r | ∃ q ∈ Pr, r = Rr u q.1 q.2 p} := by
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨(y, b), ⟨rfl, hy⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨q.1, h2, by rw [← h1]⟩
  rw [hset, ← rhoP_inner p hp0 hp1]
  have hw := rhoP_weighting hI.1 hu hPrI hne
  apply le_antisymm
  · rw [rhoP_inner p hp0 hp1, ← hset]
    refine le_csInf ⟨_, b-1, by linarith, rfl⟩ ?_
    rintro r ⟨y, hy, rfl⟩
    exact phi_le_Rr hI.1 hu (Set.mem_Iic.2 hy.le) (Set.mem_Iic.2 le_rfl) hy hp0 hp1
  · refine le_phi hI hp0 hp1 (fun y hy x hx hyx => ?_)
    have hup : ∀ v ∈ (two y x p hyx hp0 hp1).supp, v ∈ Set.Iic b := by
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hy
      · rw [Finset.mem_singleton.1 hv]; exact hx
    obtain ⟨Y, hm, hg, hYa, hcard, hor⟩ := iic_dom b u (rhoP Pr u) hcont hc hw _ hup
    have hY0 : gap u (rhoP Pr u) Y ≤ 0 := by
      rcases hor with ha | h0
      · rcases card_le_two Y hcard u _ hw.2.1 hw.2.2.1 with h0 | ⟨y', hy', x', hx', p', hyx', hp0', hp1', e⟩
        · exact le_of_eq h0
        · have hxb : x' = b := card_two_top hcard ha hy' hx' hyx' (fun v hv => hYa v hv)
          rw [e]
          subst hxb
          refine two_gap_le hw hyx' hp0' hp1' (hu (hYa _ hy') (Set.mem_Iic.2 le_rfl) hyx') ?_
          exact rhoP_le_Rr hI.1 hu hPrI (q := (y', x')) ⟨rfl, hyx'⟩ hp0' hp1'
      · exact le_of_eq h0
    have hZ : gap u (rhoP Pr u) (two y x p hyx hp0 hp1) ≤ 0 := le_trans hg hY0
    unfold gap at hZ
    rw [two_V y x p hyx hp0 hp1 u _ hw.2.1 hw.2.2.1, two_mean] at hZ
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (hu hy hx hyx))]
    linarith

end LPB1
