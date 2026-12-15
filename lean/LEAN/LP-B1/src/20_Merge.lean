
namespace LPB1

/-! ## CREDIT Part B, Lemma 2.8 (pB:merge), part (i) -/

namespace Lottery

variable (X : Lottery)

/-- Splitting the tail `x ≥ xi` into the block `[xi,xj]` and the tail `x > xj`. -/
lemma sum_tail_split (F : ℝ → ℝ) {xi xj : ℝ} (hij : xi ≤ xj) :
    ∑ x ∈ X.supp.filter (fun x => xi ≤ x), F x =
      ∑ x ∈ X.supp.filter (fun x => xi ≤ x ∧ x ≤ xj), F x +
        ∑ x ∈ X.supp.filter (fun x => xj < x), F x := by
  rw [← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, h⟩
      rcases le_or_gt x xj with h' | h'
      · left; exact ⟨hx, h, h'⟩
      · right; exact ⟨hx, h'⟩
    · rintro (⟨hx, h, _⟩ | ⟨hx, h⟩)
      · exact ⟨hx, h⟩
      · exact ⟨hx, le_trans hij h.le⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    exact absurd hx.2.2 (not_le.2 hx'.2)

/-- Conditional mean of the block of values in `[xi, xj]`. -/
noncomputable def blockMean (xi xj : ℝ) : ℝ :=
  (∑ x ∈ X.supp.filter (fun x => xi ≤ x ∧ x ≤ xj), X.p x * x) /
    (∑ x ∈ X.supp.filter (fun x => xi ≤ x ∧ x ≤ xj), X.p x)

/-- `X` with the values in `[xi, xj]` replaced by their conditional mean (same total mass). -/
noncomputable def merge (xi xj : ℝ) : Lottery :=
  X.map (fun x => if xi ≤ x ∧ x ≤ xj then X.blockMean xi xj else x)

end Lottery

lemma rank_nonneg {h : ℝ → ℝ} (hw : IsWeighting h) (X : Lottery) (x : ℝ) :
    0 ≤ h (X.S x) - h (X.Sgt x) :=
  sub_nonneg.2 (hw.1 (X.Sgt_mem x) (X.S_mem x) (X.Sgt_le_S x))

/-- **Lemma 2.8 (i) (merging).**  Let `xi < xj` be values of `X`, `u` a utility on `I` that is
concave on `[xi, xj]`, `h` a weighting, and suppose that for every value `x` with
`xi < x ≤ xj` the level `h(S x)` lies weakly below the chord of `h` on `[S_{j+1}, S_i]`
(`S_i = P(X ≥ xi)`, `S_{j+1} = P(X > xj)`).  Then the lottery `X'` obtained by replacing the
values in `[xi, xj]` by their conditional mean `ȳ` (with their total mass) has the same mean,
its values are `ȳ` together with the values of `X` outside `[xi,xj]`, with `xi < ȳ < xj`
(so it has `#(values outside) + 1` values), it lies in `I`, and `gap_h(X') ≥ gap_h(X)`. -/
theorem merge_lemma (a b : ℝ) (u h : ℝ → ℝ) (hu : IsUtility a b u) (hw : IsWeighting h)
    (X : Lottery) (hX : X.InI a b) (xi xj : ℝ) (hxi : xi ∈ X.supp) (hxj : xj ∈ X.supp)
    (hij : xi < xj) (hconc : ConcaveOn ℝ (Set.Icc xi xj) u)
    (hchord : ∀ x ∈ X.supp, xi < x → x ≤ xj →
      h (X.S x) ≤ h (X.Sgt xj) + (h (X.S xi) - h (X.Sgt xj)) / (X.S xi - X.Sgt xj) *
        (X.S x - X.Sgt xj)) :
    (X.merge xi xj).mean = X.mean ∧ gap u h X ≤ gap u h (X.merge xi xj) ∧
    (X.merge xi xj).supp = insert (X.blockMean xi xj) (X.supp.filter (fun x => ¬ (xi ≤ x ∧ x ≤ xj))) ∧
    X.blockMean xi xj ∉ X.supp.filter (fun x => ¬ (xi ≤ x ∧ x ≤ xj)) ∧
    xi < X.blockMean xi xj ∧ X.blockMean xi xj < xj ∧ (X.merge xi xj).InI a b := by
  classical
  set B := X.supp.filter (fun x => xi ≤ x ∧ x ≤ xj) with hB
  set PB := ∑ x ∈ B, X.p x with hPB
  set PBx := ∑ x ∈ B, X.p x * x with hPBx
  set ybar := X.blockMean xi xj with hybar
  have hybar' : ybar = PBx / PB := rfl
  have hxiB : xi ∈ B := Finset.mem_filter.2 ⟨hxi, le_rfl, hij.le⟩
  have hxjB : xj ∈ B := Finset.mem_filter.2 ⟨hxj, hij.le, le_rfl⟩
  have hBsupp : ∀ x ∈ B, x ∈ X.supp ∧ xi ≤ x ∧ x ≤ xj := fun x hx => Finset.mem_filter.1 hx
  have hPBpos : 0 < PB := Finset.sum_pos' (fun x hx => X.p_nonneg (hBsupp x hx).1)
    ⟨xi, hxiB, X.pos xi hxi⟩
  -- xi < ybar < xj
  have hlow : xi < ybar := by
    rw [hybar', lt_div_iff₀ hPBpos, hPB, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro x hx
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hBsupp x hx).2.1 (X.p_nonneg (hBsupp x hx).1)
    · exact ⟨xj, hxjB, by rw [mul_comm]; exact mul_lt_mul_of_pos_left hij (X.pos xj hxj)⟩
  have hupp : ybar < xj := by
    rw [hybar', div_lt_iff₀ hPBpos, hPB, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro x hx
      rw [mul_comm xj]
      exact mul_le_mul_of_nonneg_left (hBsupp x hx).2.2 (X.p_nonneg (hBsupp x hx).1)
    · exact ⟨xi, hxiB, by rw [mul_comm xj]; exact mul_lt_mul_of_pos_left hij (X.pos xi hxi)⟩
  set f : ℝ → ℝ := fun x => if xi ≤ x ∧ x ≤ xj then ybar else x with hf
  have hmerge : X.merge xi xj = X.map f := rfl
  have hfmono : MonotoneOn f X.supp := by
    intro x _ y _ hxy
    simp only [hf]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · -- x in block, y not: y > xj
      have : xj < y := by
        by_contra hc; push Not at hc; exact h2 ⟨le_trans h1.1 hxy, hc⟩
      linarith
    · have : x < xi := by
        by_contra hc; push Not at hc; exact h1 ⟨hc, le_trans hxy h2.2⟩
      linarith
    · exact hxy
  have hIab : Set.Icc xi xj ⊆ Set.Icc a b := by
    intro t ht
    exact ⟨le_trans (hX xi hxi).1 ht.1, le_trans ht.2 (hX xj hxj).2⟩
  -- the mean
  have hmean : (X.merge xi xj).mean = X.mean := by
    rw [hmerge, X.map_mean]
    unfold Lottery.mean
    rw [← Finset.sum_filter_add_sum_filter_not X.supp (fun x => xi ≤ x ∧ x ≤ xj),
      ← Finset.sum_filter_add_sum_filter_not X.supp (fun x => xi ≤ x ∧ x ≤ xj) (fun x => X.p x * x)]
    congr 1
    · rw [← hB]
      have : ∀ x ∈ B, X.p x * f x = X.p x * ybar := by
        intro x hx; simp only [hf, if_pos (hBsupp x hx).2]
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← hPB, hybar', mul_div_cancel₀ _ hPBpos.ne']
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [hf, if_neg (Finset.mem_filter.1 hx).2]
  refine ⟨hmean, ?_, ?_, ?_, hlow, hupp, ?_⟩
  rotate_left
  · -- support description
    rw [hmerge, Lottery.map_supp]
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hb : xi ≤ x ∧ x ≤ xj
      · left; simp only [hf, if_pos hb]
      · right; simp only [hf, if_neg hb]; exact ⟨hx, hb⟩
    · rintro (rfl | ⟨hy, hb⟩)
      · exact ⟨xi, hxi, by simp only [hf, if_pos (⟨le_rfl, hij.le⟩ : xi ≤ xi ∧ xi ≤ xj)]⟩
      · exact ⟨y, hy, by simp only [hf, if_neg hb]⟩
  · intro hmem
    exact (Finset.mem_filter.1 hmem).2 ⟨hlow.le, hupp.le⟩
  · rw [hmerge]
    apply X.map_InI
    intro x hx
    simp only [hf]
    split_ifs
    · exact hIab ⟨hlow.le, hupp.le⟩
    · exact hX x hx
  -- the gap
  unfold gap
  rw [hmean]
  apply sub_le_sub_right
  rw [hmerge, X.V_map u h f hfmono]
  unfold V
  rw [← Finset.sum_filter_add_sum_filter_not X.supp (fun x => xi ≤ x ∧ x ≤ xj),
    ← Finset.sum_filter_add_sum_filter_not X.supp (fun x => xi ≤ x ∧ x ≤ xj)
      (fun x => (h (X.S x) - h (X.Sgt x)) * u (f x))]
  have hnot : ∑ x ∈ X.supp.filter (fun x => ¬ (xi ≤ x ∧ x ≤ xj)), (h (X.S x) - h (X.Sgt x)) * u (f x)
      = ∑ x ∈ X.supp.filter (fun x => ¬ (xi ≤ x ∧ x ≤ xj)), (h (X.S x) - h (X.Sgt x)) * u x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [hf, if_neg (Finset.mem_filter.1 hx).2]
  rw [hnot]
  apply add_le_add_left
  rw [← hB]
  have hin : ∑ x ∈ B, (h (X.S x) - h (X.Sgt x)) * u (f x) =
      (∑ x ∈ B, (h (X.S x) - h (X.Sgt x))) * u ybar := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [hf, if_pos (hBsupp x hx).2]
  rw [hin]
  -- notation
  set s0 := X.S xi with hs0
  set q := X.Sgt xj with hq
  set π : ℝ → ℝ := fun x => h (X.S x) - h (X.Sgt x) with hπ
  have hπnn : ∀ x, 0 ≤ π x := fun x => rank_nonneg hw X x
  set Pi0 := ∑ x ∈ B, π x with hPi0
  have hPi0eq : Pi0 = h s0 - h q := by
    have h1 := X.sum_tail_split π hij.le
    rw [X.tail_ge h xi, X.tail_gt h xj] at h1
    rw [hPi0, hB]
    linarith
  have hPBeq : PB = s0 - q := by
    have h1 := X.sum_tail_split X.p hij.le
    have e1 : ∑ x ∈ X.supp.filter (fun x => xi ≤ x), X.p x = s0 := rfl
    have e2 : ∑ x ∈ X.supp.filter (fun x => xj < x), X.p x = q := rfl
    rw [e1, e2] at h1
    rw [hPB, hB]; linarith
  -- Jensen
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun x _ => hπnn x) : 0 ≤ Pi0) with hPi00 | hPi0pos
  · have hz : ∀ x ∈ B, π x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hπnn x)).1 hPi00.symm
    have hP0 : Pi0 = 0 := by rw [hPi0]; exact hPi00.symm
    rw [hP0, zero_mul]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x hx
    have := hz x hx
    simp only [hπ] at this
    rw [this, zero_mul]
  set yhat := ∑ x ∈ B, (π x / Pi0) * x with hyhat
  have hw1 : ∑ x ∈ B, π x / Pi0 = 1 := by
    rw [← Finset.sum_div, div_self hPi0pos.ne']
  have hwnn : ∀ x ∈ B, 0 ≤ π x / Pi0 := fun x _ => div_nonneg (hπnn x) hPi0pos.le
  have hmemB : ∀ x ∈ B, x ∈ Set.Icc xi xj := fun x hx => ⟨(hBsupp x hx).2.1, (hBsupp x hx).2.2⟩
  have hJ := hconc.le_map_sum hwnn hw1 hmemB
  simp only [smul_eq_mul] at hJ
  have hyhat_mem : yhat ∈ Set.Icc xi xj := by
    constructor
    · calc xi = ∑ x ∈ B, (π x / Pi0) * xi := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ yhat := Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (hBsupp x hx).2.1 (hwnn x hx))
    · calc yhat ≤ ∑ x ∈ B, (π x / Pi0) * xj := Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (hBsupp x hx).2.2 (hwnn x hx))
        _ = xj := by rw [← Finset.sum_mul, hw1, one_mul]
  have hsumeq : ∑ x ∈ B, π x * u x = Pi0 * ∑ x ∈ B, (π x / Pi0) * u x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hne := hPi0pos.ne'
    calc π x * u x = (Pi0 / Pi0) * (π x * u x) := by rw [div_self hne, one_mul]
      _ = Pi0 * (π x / Pi0 * u x) := by ring
  -- key inequality yhat ≤ ybar
  have hkey : yhat ≤ ybar := by
    set κ := (h s0 - h q) / (s0 - q) with hκ
    have hsq : 0 < s0 - q := by rw [← hPBeq]; exact hPBpos
    set G : ℝ → ℝ := fun s => h s - (h q + κ * (s - q)) with hG
    set Gt : ℝ → ℝ := fun s => if q < s ∧ s < s0 then G s else 0 with hGt
    have hGq : G q = 0 := by simp only [hG]; ring
    have hGs0 : G s0 = 0 := by
      simp only [hG, hκ]; field_simp; ring
    have hS_le_s0 : ∀ x ∈ X.supp, xi ≤ x → X.S x ≤ s0 := fun x _ h => X.S_antitone h
    have hSgt_ge_q : ∀ x ∈ X.supp, x ≤ xj → q ≤ X.Sgt x := fun x _ h => X.Sgt_antitone h
    -- Claim A
    have hA : ∀ x ∈ B, π x = (Gt (X.S x) - Gt (X.Sgt x)) + κ * X.p x := by
      intro x hx
      obtain ⟨hxs, hx1, hx2⟩ := hBsupp x hx
      have hSx1 : X.S x ≤ s0 := hS_le_s0 x hxs hx1
      have hSgtx : q ≤ X.Sgt x := hSgt_ge_q x hxs hx2
      have hp := X.S_sub_Sgt hxs
      have hpx := X.pos x hxs
      have e1 : Gt (X.S x) = G (X.S x) := by
        simp only [hGt]
        split_ifs with hc
        · rfl
        · have : X.S x = s0 := by
            by_contra hne
            exact hc ⟨by linarith, lt_of_le_of_ne hSx1 hne⟩
          rw [this, hGs0]
      have e2 : Gt (X.Sgt x) = G (X.Sgt x) := by
        simp only [hGt]
        split_ifs with hc
        · rfl
        · have : X.Sgt x = q := by
            by_contra hne
            exact hc ⟨lt_of_le_of_ne hSgtx (Ne.symm hne), by linarith⟩
          rw [this, hGq]
      rw [e1, e2]
      simp only [hπ, hG]
      rw [← hp]; ring
    -- Claim B
    have hBc : ∀ x ∈ X.supp, x ∉ B → Gt (X.S x) - Gt (X.Sgt x) = 0 := by
      intro x hxs hxB
      have : ¬ (xi ≤ x ∧ x ≤ xj) := fun hc => hxB (Finset.mem_filter.2 ⟨hxs, hc⟩)
      rcases not_and_or.1 this with h1 | h1
      · push Not at h1
        have hge : s0 ≤ X.Sgt x := X.S_le_Sgt_of_lt h1
        have hge' : s0 ≤ X.S x := le_trans hge (X.Sgt_le_S x)
        simp only [hGt]
        rw [if_neg (fun hc => absurd hc.2 (not_lt.2 hge')),
          if_neg (fun hc => absurd hc.2 (not_lt.2 hge))]
        ring
      · push Not at h1
        have hle : X.S x ≤ q := X.S_le_Sgt_of_lt h1
        have hle' : X.Sgt x ≤ q := le_trans (X.Sgt_le_S x) hle
        simp only [hGt]
        rw [if_neg (fun hc => absurd hc.1 (not_lt.2 hle)),
          if_neg (fun hc => absurd hc.1 (not_lt.2 hle'))]
        ring
    -- Claim C
    have hC : ∑ x ∈ X.supp, (Gt (X.S x) - Gt (X.Sgt x)) * x ≤ 0 := by
      have hl := X.layer Gt id
      simp only [id] at hl
      rw [hl]
      have hG1 : Gt 1 = 0 := by
        simp only [hGt]; rw [if_neg]; intro hc; linarith [X.S_le_one xi, hc.2]
      have hG0 : Gt 0 = 0 := by
        simp only [hGt]; rw [if_neg]; intro hc; linarith [X.Sgt_nonneg xj, hc.1]
      rw [hG1, hG0, zero_mul, zero_mul, sub_zero, zero_add]
      apply Finset.sum_nonpos
      intro x hx
      have hxs := (Finset.mem_filter.1 hx).1
      apply mul_nonpos_of_nonpos_of_nonneg
      · simp only [hGt]
        split_ifs with hc
        · have hx1 : xi < x := by
            by_contra hc'; push Not at hc'
            have := X.S_antitone hc'
            linarith [hc.2]
          have hx2 : x ≤ xj := by
            by_contra hc'; push Not at hc'
            have := X.S_le_Sgt_of_lt hc'
            linarith [hc.1]
          have := hchord x hxs hx1 hx2
          simp only [hG]
          linarith
        · exact le_rfl
      · linarith [X.prev_le x]
    -- assemble
    have hsplit : ∑ x ∈ X.supp, (Gt (X.S x) - Gt (X.Sgt x)) * x =
        ∑ x ∈ B, (Gt (X.S x) - Gt (X.Sgt x)) * x := by
      rw [← Finset.sum_filter_add_sum_filter_not X.supp (fun x => xi ≤ x ∧ x ≤ xj), ← hB]
      have : ∑ x ∈ X.supp.filter (fun x => ¬ (xi ≤ x ∧ x ≤ xj)), (Gt (X.S x) - Gt (X.Sgt x)) * x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hx' := Finset.mem_filter.1 hx
        rw [hBc x hx'.1 (fun hc => hx'.2 (Finset.mem_filter.1 hc).2), zero_mul]
      rw [this, add_zero]
    have hPi0κ : Pi0 = κ * PB := by
      rw [hPi0eq, hPBeq, hκ]; field_simp
    have hmain : ∑ x ∈ B, π x * x ≤ κ * PBx := by
      have : ∑ x ∈ B, π x * x = ∑ x ∈ B, (Gt (X.S x) - Gt (X.Sgt x)) * x + κ * PBx := by
        rw [hPBx, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        rw [hA x hx]; ring
      rw [this, ← hsplit]
      linarith
    -- yhat = (Σ π x)/Pi0 ≤ κ PBx / Pi0 = PBx / PB
    have hyhat2 : yhat = (∑ x ∈ B, π x * x) / Pi0 := by
      rw [hyhat, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _; ring
    rw [hyhat2, hybar', div_le_div_iff₀ hPi0pos hPBpos]
    rw [← hPi0, hPi0κ]
    nlinarith [hmain, hPBpos]
  -- conclude
  have hu_mono : MonotoneOn u (Set.Icc a b) := hu.2.monotoneOn
  have h1 : u yhat ≤ u ybar :=
    hu_mono (hIab hyhat_mem) (hIab ⟨hlow.le, hupp.le⟩) hkey
  calc ∑ x ∈ B, (h (X.S x) - h (X.Sgt x)) * u x = ∑ x ∈ B, π x * u x := rfl
    _ = Pi0 * ∑ x ∈ B, (π x / Pi0) * u x := hsumeq
    _ ≤ Pi0 * u yhat := mul_le_mul_of_nonneg_left hJ hPi0pos.le
    _ ≤ Pi0 * u ybar := mul_le_mul_of_nonneg_left h1 hPi0pos.le
    _ = (∑ x ∈ B, (h (X.S x) - h (X.Sgt x))) * u ybar := rfl

end LPB1
