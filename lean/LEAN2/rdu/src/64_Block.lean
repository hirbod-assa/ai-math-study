namespace LPB1

lemma mean_mem_Icc (X : Lottery) {a b : ℝ} (hX : X.InI a b) : X.mean ∈ Set.Icc a b := by
  constructor
  · calc a = ∑ x ∈ X.supp, X.p x * a := by rw [← Finset.sum_mul, X.total, one_mul]
    _ ≤ X.mean := Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hX x hx).1 (X.p_nonneg hx))
  · calc X.mean ≤ ∑ x ∈ X.supp, X.p x * b :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hX x hx).2 (X.p_nonneg hx))
    _ = b := by rw [← Finset.sum_mul, X.total, one_mul]


lemma S_lt_one_of_bot_lt (X : Lottery) {w : ℝ} (hw : X.bot < w) : X.S w < 1 := by
  have h1 : X.S w ≤ X.Sgt X.bot := X.S_le_Sgt_of_lt hw
  have h2 := X.S_sub_Sgt X.bot_mem
  rw [X.S_eq_one_of_le (fun x hx => X.bot_le hx)] at h2
  linarith [X.pos _ X.bot_mem]


/-! ## Lotteries as vectors with fixed positive masses, and the block-moving argument -/

/-- Level of the `i`-th point (0-indexed): `Σ_{j ≥ i} p j`. -/
noncomputable def lv {n : ℕ} (p : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j.val), p j

lemma lv_antitone {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) : Antitone (lv p) := by
  intro i j hij
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hp k)
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, le_trans hij hk.2⟩

lemma lv_mem {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (i : ℕ) :
    lv p i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun k _ => hp k), ?_⟩
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hp k)

/-- Rank weights. -/
noncomputable def rw_ {n : ℕ} (p : Fin n → ℝ) (H : ℝ → ℝ) (i : Fin n) : ℝ :=
  H (lv p i.val) - H (lv p (i.val + 1))

lemma rw_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) {H : ℝ → ℝ}
    (hw : IsWeighting H) (i : Fin n) : 0 ≤ rw_ p H i :=
  sub_nonneg.2 (hw.1 (lv_mem hp h1 _) (lv_mem hp h1 _) (lv_antitone hp (Nat.le_succ _)))

lemma exists_vecF (X : Lottery) : ∃ (n : ℕ) (x p : Fin n → ℝ), (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
    Monotone x ∧ (∀ i, x i ∈ X.supp) ∧ X.mean = ∑ i, p i * x i ∧
    ∀ u H : ℝ → ℝ, V u H X = ∑ i, rw_ p H i * u (x i) := by
  obtain ⟨n, e, he, himg⟩ := exists_enum X
  have hmem : ∀ i, e i ∈ X.supp := fun i => by
    rw [← himg]; exact Finset.mem_image_of_mem e (Finset.mem_univ i)
  refine ⟨n, e, fun i => X.p (e i), fun i => X.pos _ (hmem i), ?_, he.monotone, hmem,
    (V_eq_credit id id X e he himg).2.1, fun u H => (V_eq_credit u H X e he himg).1⟩
  rw [← X.total, ← himg, Finset.sum_image (fun i _ j _ h => he.injective h)]

/-- The lottery of a weakly increasing vector with positive masses. -/
lemma lot_of {n : ℕ} (x p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hx : Monotone x) :
    ∃ Y : Lottery, (∀ v ∈ Y.supp, ∃ i, x i = v) ∧ (∀ i, x i ∈ Y.supp) ∧
      Y.mean = ∑ i, p i * x i ∧ ∀ u H : ℝ → ℝ, V u H Y = ∑ i, rw_ p H i * u (x i) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h1
    · exact h
  set x' : ℕ → ℝ := fun i => x ⟨min i (n-1), by omega⟩ with hx'
  set p' : ℕ → ℝ := fun i => if h : i < n then p ⟨i, h⟩ else 0 with hp'
  have ex : ∀ i : Fin n, x' i.val = x i := by
    intro i
    simp only [hx']
    congr 1
    apply Fin.ext
    show min i.val (n-1) = i.val
    omega
  have ep : ∀ i : Fin n, p' i.val = p i := by
    intro i
    simp only [hp', dif_pos i.isLt, Fin.eta]
  have esum : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.range n, g i = ∑ i : Fin n, g i.val :=
    fun g => (Fin.sum_univ_eq_sum_range g n).symm
  have hvec : IsVec n x' p' := by
    refine ⟨fun i j hij _ => hx ?_, fun i hi => ?_, ?_⟩
    · show min i (n-1) ≤ min j (n-1)
      omega
    · simp only [hp', dif_pos hi]; exact (hp _).le
    · rw [esum, ← h1]; exact Finset.sum_congr rfl (fun i _ => ep i)
  have esig : ∀ k, sig p' n k = lv p k := by
    intro k
    unfold sig lv
    have e1 : Finset.Ico k n = (Finset.range n).filter (fun j => k ≤ j) := by
      ext j; simp [and_comm]
    rw [e1, Finset.sum_filter, esum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ep]
  refine ⟨ofVec n x' p' hvec, fun v hv => ?_, fun i => ?_, ?_, fun u H => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := ofVec_supp_mem hvec hv
    exact ⟨⟨i, hi⟩, (ex ⟨i, hi⟩).symm⟩
  · refine Finset.mem_image.2 ⟨i.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 i.isLt, ?_⟩, ex i⟩
    rw [ep]; exact hp i
  · rw [ofVec_mean, esum]
    exact Finset.sum_congr rfl (fun i _ => by rw [ep, ex])
  · rw [ofVec_V, esum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [esig, esig, ex]
    rfl

/-- `u` lies below the average of its values at `v ± t` for small `t`. -/
def MidCvx (u : ℝ → ℝ) (v : ℝ) : Prop := ∃ δ > 0, ∀ t, |t| < δ → 2 * u v ≤ u (v + t) + u (v - t)

/-- `u` lies above the average of its values at `v ± t` for small `t`. -/
def MidCcv (u : ℝ → ℝ) (v : ℝ) : Prop := ∃ δ > 0, ∀ t, |t| < δ → u (v + t) + u (v - t) ≤ 2 * u v

lemma midCvx_of_convexOn {u : ℝ → ℝ} {a b v : ℝ} (hu : ConvexOn ℝ (Set.Icc a b) u)
    (hv : v ∈ Set.Ioo a b) : MidCvx u v := by
  refine ⟨min (v - a) (b - v), lt_min (by linarith [hv.1]) (by linarith [hv.2]), fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 ht
  have a1 := abs_lt.1 h1
  have a2 := abs_lt.1 h2
  have m1 : v + t ∈ Set.Icc a b := ⟨by linarith [a1.1], by linarith [a2.2]⟩
  have m2 : v - t ∈ Set.Icc a b := ⟨by linarith [a1.2], by linarith [a2.1]⟩
  have := hu.2 m1 m2 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show (1/2:ℝ) * (v + t) + 1/2 * (v - t) = v by ring] at this
  linarith

/-- Mass of the block of coordinates equal to `v`. -/
noncomputable def bm {n : ℕ} (p x : Fin n → ℝ) (v : ℝ) : ℝ :=
  ∑ i, if x i = v then p i else 0

lemma bm_pos {n : ℕ} {p x : Fin n → ℝ} (hp : ∀ i, 0 < p i) {v : ℝ} (hv : ∃ i, x i = v) :
    0 < bm p x v := by
  obtain ⟨i, hi⟩ := hv
  refine lt_of_lt_of_le (hp i) ?_
  have : p i = (if x i = v then p i else 0) := by rw [if_pos hi]
  rw [this]
  exact Finset.single_le_sum (f := fun j => if x j = v then p j else 0)
    (fun j _ => by split; exacts [(hp j).le, le_rfl]) (Finset.mem_univ i)

lemma bm_le_one {n : ℕ} {p x : Fin n → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (v : ℝ) :
    bm p x v ≤ 1 := by
  rw [← h1]
  exact Finset.sum_le_sum (fun i _ => by split; exacts [le_rfl, (hp i).le])

lemma sum_move {n : ℕ} (p x : Fin n → ℝ) (v1 v2 t1 t2 : ℝ) (h : v1 ≠ v2) :
    ∑ i, p i * (if x i = v1 then t1 else if x i = v2 then t2 else 0)
      = t1 * bm p x v1 + t2 * bm p x v2 := by
  unfold bm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases a : x i = v1
  · have b : x i ≠ v2 := fun c => h (a.symm.trans c)
    rw [if_pos a, if_pos a, if_neg b]; ring
  · by_cases b : x i = v2
    · rw [if_neg a, if_pos b, if_neg a, if_pos b]; ring
    · rw [if_neg a, if_neg b, if_neg a, if_neg b]; ring

lemma second_diff_nonneg {n : ℕ} (ω x τ : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (u : ℝ → ℝ)
    (h : ∀ i, 2 * u (x i) ≤ u (x i + τ i) + u (x i - τ i)) :
    2 * ∑ i, ω i * u (x i) ≤ ∑ i, ω i * u (x i + τ i) + ∑ i, ω i * u (x i - τ i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have := mul_le_mul_of_nonneg_left (h i) (hω i)
  linarith

/-- Two blocks of equal coordinates at interior values where `u` is locally mid-convex can be
moved in opposite directions: the vector stays in the box, the mean is unchanged and
`Σ ω u` has non-negative second difference. -/
lemma two_blocks {n : ℕ} {a b : ℝ} (p ω x : Fin n → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hω : ∀ i, 0 ≤ ω i) (u : ℝ → ℝ) (hx : x ∈ MonoBox n a b) (v1 v2 : ℝ) (h12 : v1 ≠ v2)
    (m1 : ∃ i, x i = v1) (m2 : ∃ i, x i = v2) (i1 : v1 ∈ Set.Ioo a b) (i2 : v2 ∈ Set.Ioo a b)
    (c1 : MidCvx u v1) (c2 : MidCvx u v2) :
    ∃ d : Fin n → ℝ, x + d ∈ MonoBox n a b ∧ x - d ∈ MonoBox n a b ∧ d ≠ 0 ∧
      ∑ i, p i * (x + d) i = ∑ i, p i * x i ∧ ∑ i, p i * (x - d) i = ∑ i, p i * x i ∧
      2 * ∑ i, ω i * u (x i) ≤ ∑ i, ω i * u ((x + d) i) + ∑ i, ω i * u ((x - d) i) := by
  obtain ⟨δ, hδ, hbox⟩ := blocks_move hx {v1, v2} (fun z hz => by
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact i1
    · rw [Finset.mem_singleton.1 hz]; exact i2)
  obtain ⟨δ1, hδ1, g1⟩ := c1
  obtain ⟨δ2, hδ2, g2⟩ := c2
  set ε := min δ (min δ1 δ2) / 2 with hε
  have hε0 : 0 < ε := by have := lt_min hδ (lt_min hδ1 hδ2); positivity
  have hεδ : ε < δ := by
    have := min_le_left δ (min δ1 δ2)
    have := lt_min hδ (lt_min hδ1 hδ2); linarith [hε]
  have hε1 : ε < δ1 := by
    have := le_trans (min_le_right δ (min δ1 δ2)) (min_le_left _ _)
    have := lt_min hδ (lt_min hδ1 hδ2); linarith [hε]
  have hε2 : ε < δ2 := by
    have := le_trans (min_le_right δ (min δ1 δ2)) (min_le_right _ _)
    have := lt_min hδ (lt_min hδ1 hδ2); linarith [hε]
  have μ1 := bm_pos hp m1
  have μ2 := bm_pos hp m2
  have ν1 := bm_le_one (x := x) hp h1 v1
  have ν2 := bm_le_one (x := x) hp h1 v2
  set t1 := ε * bm p x v2 with ht1
  set t2 := -(ε * bm p x v1) with ht2
  have a1 : |t1| ≤ ε := by
    rw [abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right hε0.le ν2
  have a2 : |t2| ≤ ε := by
    rw [abs_neg, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right hε0.le ν1
  set τ : ℝ → ℝ := fun y => if y = v1 then t1 else if y = v2 then t2 else 0 with hτ
  have τ0 : ∀ y, y ∉ ({v1, v2} : Finset ℝ) → τ y = 0 := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp only [hτ, if_neg hy.1, if_neg hy.2]
  have τs : ∀ y, |τ y| < δ := by
    intro y
    simp only [hτ]
    split_ifs
    · exact lt_of_le_of_lt a1 hεδ
    · exact lt_of_le_of_lt a2 hεδ
    · simpa using hδ
  have P := hbox τ τ0 τs
  have M := hbox (fun y => -τ y) (fun y hy => by rw [τ0 y hy, neg_zero])
    (fun y => by rw [abs_neg]; exact τs y)
  have hsum : ∑ i, p i * τ (x i) = 0 := by
    have := sum_move p x v1 v2 t1 t2 h12
    simp only [hτ]
    rw [this, ht1, ht2]; ring
  have eP : x + (fun i => τ (x i)) = fun i => x i + τ (x i) := rfl
  have eM : x - (fun i => τ (x i)) = fun i => x i + -τ (x i) := by
    funext i; simp [sub_eq_add_neg]
  refine ⟨fun i => τ (x i), eP ▸ P, eM ▸ M, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := m1
    have := congrFun h i
    simp only [hτ, if_pos hi, Pi.zero_apply] at this
    have : 0 < t1 := by positivity
    linarith
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hsum, add_zero]
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum, sub_zero]
  · simp only [Pi.add_apply, Pi.sub_apply]
    refine second_diff_nonneg ω x (fun i => τ (x i)) hω u (fun i => ?_)
    simp only [hτ]
    split_ifs with e1 e2
    · rw [e1]; exact g1 t1 (lt_of_le_of_lt a1 hε1)
    · rw [e2]; exact g2 t2 (lt_of_le_of_lt a2 hε2)
    · rw [add_zero, sub_zero]; linarith

lemma continuousOn_sum_u {n : ℕ} {a b : ℝ} (ω : Fin n → ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) :
    ContinuousOn (fun y : Fin n → ℝ => ∑ i, ω i * u (y i)) (MonoBox n a b) := by
  refine continuousOn_finset_sum _ (fun i _ => ContinuousOn.mul continuousOn_const ?_)
  exact hu.comp (continuous_apply i).continuousOn (fun y hy => hy.2 i)

/-- Maximum of `Σ ω u(y_i)` at fixed mean: there is a maximiser without two distinct interior
values at which `u` is locally mid-convex. -/
lemma block_max {n : ℕ} {a b : ℝ} (p ω x0 : Fin n → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hω : ∀ i, 0 ≤ ω i) (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc a b))
    (hx0 : x0 ∈ MonoBox n a b) :
    ∃ x ∈ MonoBox n a b, ∑ i, p i * x i = ∑ i, p i * x0 i ∧
      ∑ i, ω i * u (x0 i) ≤ ∑ i, ω i * u (x i) ∧
      ∀ v1 v2, v1 ≠ v2 → (∃ i, x i = v1) → (∃ i, x i = v2) → v1 ∈ Set.Ioo a b → v2 ∈ Set.Ioo a b →
        MidCvx u v1 → MidCvx u v2 → False := by
  set K : Set (Fin n → ℝ) := MonoBox n a b ∩ {y | ∑ i, p i * y i = ∑ i, p i * x0 i} with hK
  have hKc : IsCompact K :=
    (isCompact_monoBox n a b).inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨x, hx, hmax, hext⟩ := exists_extremal_max K hKc ⟨x0, hx0, rfl⟩ _
    ((continuousOn_sum_u ω hu).mono Set.inter_subset_left)
  refine ⟨x, hx.1, hx.2, hmax x0 ⟨hx0, rfl⟩, fun v1 v2 h12 m1 m2 i1 i2 c1 c2 => ?_⟩
  obtain ⟨d, P, M, hd, eP, eM, hs⟩ :=
    two_blocks p ω x hp h1 hω u hx.1 v1 v2 h12 m1 m2 i1 i2 c1 c2
  exact hd (hext d ⟨P, eP.trans hx.2⟩ ⟨M, eM.trans hx.2⟩ hs)

/-- Convex `u` on `[a,b]`: every lottery in `[a,b]` is dominated by one with the same mean and
values in `{a, z, b}`. -/
lemma three_vec {n : ℕ} {a b : ℝ} (hab : a ≤ b) (p ω x0 : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (h1 : ∑ i, p i = 1) (hω : ∀ i, 0 ≤ ω i) (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc a b))
    (hc : ConvexOn ℝ (Set.Icc a b) u) (hx0 : x0 ∈ MonoBox n a b) :
    ∃ x ∈ MonoBox n a b, ∑ i, p i * x i = ∑ i, p i * x0 i ∧
      ∑ i, ω i * u (x0 i) ≤ ∑ i, ω i * u (x i) ∧
      ∃ z ∈ Set.Icc a b, ∀ i, x i = a ∨ x i = z ∨ x i = b := by
  obtain ⟨x, hx, hm, hle, hext⟩ := block_max p ω x0 hp h1 hω u hu hx0
  refine ⟨x, hx, hm, hle, ?_⟩
  have interior : ∀ i, x i ≠ a → x i ≠ b → x i ∈ Set.Ioo a b := fun i ha hb =>
    ⟨lt_of_le_of_ne (hx.2 i).1 (Ne.symm ha), lt_of_le_of_ne (hx.2 i).2 hb⟩
  by_cases h : ∃ i, x i ≠ a ∧ x i ≠ b
  · obtain ⟨i, ha, hb⟩ := h
    refine ⟨x i, hx.2 i, fun j => ?_⟩
    by_cases ja : x j = a
    · exact Or.inl ja
    by_cases jb : x j = b
    · exact Or.inr (Or.inr jb)
    refine Or.inr (Or.inl (by_contra (fun ne => ?_)))
    exact hext (x j) (x i) ne ⟨j, rfl⟩ ⟨i, rfl⟩ (interior j ja jb) (interior i ha hb)
      (midCvx_of_convexOn hc (interior j ja jb)) (midCvx_of_convexOn hc (interior i ha hb))
  · refine ⟨a, ⟨le_rfl, hab⟩, fun j => ?_⟩
    by_cases ja : x j = a
    · exact Or.inl ja
    by_cases jb : x j = b
    · exact Or.inr (Or.inr jb)
    exact absurd ⟨j, ja, jb⟩ h

lemma three_dom {a b : ℝ} (hab : a ≤ b) {u H : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hc : ConvexOn ℝ (Set.Icc a b) u) (hw : IsWeighting H) (X : Lottery) (hX : X.InI a b) :
    ∃ Y : Lottery, Y.mean = X.mean ∧ gap u H X ≤ gap u H Y ∧
      ∃ z ∈ Set.Icc a b, ∀ v ∈ Y.supp, v = a ∨ v = z ∨ v = b := by
  obtain ⟨n, x0, p, hp, h1, hm, hmem, hmean, hV⟩ := exists_vecF X
  have hx0 : x0 ∈ MonoBox n a b := ⟨hm, fun i => hX _ (hmem i)⟩
  obtain ⟨x, hx, hxm, hle, z, hz, hval⟩ := three_vec hab p (rw_ p H) x0 hp h1
    (rw_nonneg (fun i => (hp i).le) h1 hw) u hu hc hx0
  obtain ⟨Y, hY, _, hYm, hYV⟩ := lot_of x p hp h1 hx.1
  have em : Y.mean = X.mean := by rw [hYm, hxm, hmean]
  refine ⟨Y, em, ?_, z, hz, fun v hv => ?_⟩
  · unfold gap
    rw [em, hV, hYV]
    linarith
  · obtain ⟨i, rfl⟩ := hY v hv
    exact hval i

end LPB1
