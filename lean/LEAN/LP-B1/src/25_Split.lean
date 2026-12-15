
namespace LPB1

/-! ## CREDIT Part B, Lemma 2.8 (pB:merge), part (ii): splitting -/

namespace Lottery
variable (X : Lottery)

/-- `X` with the value `x` split into `xm` (mass `wm`) and `xp` (mass `wp`), `wm + wp = p x`. -/
noncomputable def splitL (x xm xp wm wp : ℝ) (hx : x ∈ X.supp) (hm : xm ∉ X.supp.erase x)
    (hp : xp ∉ X.supp.erase x) (hne : xm ≠ xp) (hwm : 0 < wm) (hwp : 0 < wp)
    (hsum : wm + wp = X.p x) : Lottery where
  supp := insert xm (insert xp (X.supp.erase x))
  p := fun y => if y = xm then wm else if y = xp then wp else X.p y
  pos := by
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · rw [if_pos h]; exact hwm
    rcases Finset.mem_insert.1 h with h' | h'
    · rw [if_neg (fun hc => hne (hc.symm.trans h')), if_pos h']; exact hwp
    · have h1 : y ≠ xm := fun (hc : y = xm) => hm (hc ▸ h')
      have h2 : y ≠ xp := fun (hc : y = xp) => hp (hc ▸ h')
      rw [if_neg h1, if_neg h2]; exact X.pos y (Finset.mem_of_mem_erase h')
  total := by
    have hm' : xm ∉ insert xp (X.supp.erase x) := by
      rw [Finset.mem_insert, not_or]; exact ⟨hne, hm⟩
    rw [Finset.sum_insert hm', Finset.sum_insert hp, if_pos rfl, if_neg (Ne.symm hne), if_pos rfl]
    have : ∑ y ∈ X.supp.erase x, (if y = xm then wm else if y = xp then wp else X.p y) =
        ∑ y ∈ X.supp.erase x, X.p y := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [if_neg (fun (hc : y = xm) => hm (hc ▸ hy)), if_neg (fun (hc : y = xp) => hp (hc ▸ hy))]
    rw [this, ← add_assoc, hsum, Finset.add_sum_erase _ _ hx, X.total]

lemma splitL_sum (x xm xp wm wp : ℝ) (hx : x ∈ X.supp) (hm : xm ∉ X.supp.erase x)
    (hp : xp ∉ X.supp.erase x) (hne : xm ≠ xp) (hwm : 0 < wm) (hwp : 0 < wp)
    (hsum : wm + wp = X.p x) (g : ℝ → ℝ) :
    ∑ y ∈ (X.splitL x xm xp wm wp hx hm hp hne hwm hwp hsum).supp,
        (X.splitL x xm xp wm wp hx hm hp hne hwm hwp hsum).p y * g y =
      ∑ y ∈ X.supp, X.p y * g y - X.p x * g x + wm * g xm + wp * g xp := by
  show ∑ y ∈ insert xm (insert xp (X.supp.erase x)),
      (if y = xm then wm else if y = xp then wp else X.p y) * g y = _
  have hm' : xm ∉ insert xp (X.supp.erase x) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hne, hm⟩
  rw [Finset.sum_insert hm', Finset.sum_insert hp, if_pos rfl, if_neg (Ne.symm hne), if_pos rfl]
  have : ∑ y ∈ X.supp.erase x, (if y = xm then wm else if y = xp then wp else X.p y) * g y =
      ∑ y ∈ X.supp.erase x, X.p y * g y := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [if_neg (fun (hc : y = xm) => hm (hc ▸ hy)), if_neg (fun (hc : y = xp) => hp (hc ▸ hy))]
  rw [this, ← Finset.add_sum_erase _ _ hx]
  ring

lemma splitL_sum_filter (x xm xp wm wp : ℝ) (hx : x ∈ X.supp) (hm : xm ∉ X.supp.erase x)
    (hp : xp ∉ X.supp.erase x) (hne : xm ≠ xp) (hwm : 0 < wm) (hwp : 0 < wp)
    (hsum : wm + wp = X.p x) (P : ℝ → Prop) [DecidablePred P] :
    ∑ y ∈ (X.splitL x xm xp wm wp hx hm hp hne hwm hwp hsum).supp.filter P,
        (X.splitL x xm xp wm wp hx hm hp hne hwm hwp hsum).p y =
      ∑ y ∈ X.supp.filter P, X.p y - (if P x then X.p x else 0) + (if P xm then wm else 0) +
        (if P xp then wp else 0) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have := X.splitL_sum x xm xp wm wp hx hm hp hne hwm hwp hsum (fun y => if P y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]

end Lottery

/-- First-order step of Lemma 2.8(ii): with `u'(x) = d > 0` and `B(1-ϑ) - Aϑ > 0`, the change
`A(u(x - ϑδ) - u(x)) + B(u(x + (1-ϑ)δ) - u(x))` is positive for all small `δ > 0`. -/
lemma first_order_pos (u : ℝ → ℝ) (x d A B ϑ : ℝ) (hd : HasDerivAt u d x) (hd0 : 0 < d)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hc : 0 < B * (1 - ϑ) - A * ϑ) :
    ∃ ρ > 0, ∀ δ, 0 < δ → δ < ρ →
      0 < A * (u (x - ϑ * δ) - u x) + B * (u (x + (1 - ϑ) * δ) - u x) := by
  set c := B * (1 - ϑ) - A * ϑ with hcdef
  set ε := d * c / (2 * (|A| + |B| + 1)) with hε
  have hε0 : 0 < ε := div_pos (mul_pos hd0 hc) (by positivity)
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.1 hd).def hε0
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.eventually_nhds_iff.1 hlo
  refine ⟨ρ, hρ0, ?_⟩
  intro δ hδ0 hδρ
  have hb1 := hρ (show dist (-(ϑ * δ)) 0 < ρ by
    rw [dist_zero_right, norm_neg, Real.norm_eq_abs, abs_of_pos (mul_pos hϑ0 hδ0)]; nlinarith)
  have hb2 := hρ (show dist ((1 - ϑ) * δ) 0 < ρ by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) hδ0)]; nlinarith)
  simp only [Real.norm_eq_abs, smul_eq_mul] at hb1 hb2
  rw [show x + -(ϑ * δ) = x - ϑ * δ by ring] at hb1
  rw [abs_neg, abs_of_pos (mul_pos hϑ0 hδ0)] at hb1
  rw [abs_of_pos (mul_pos (by linarith : (0:ℝ) < 1 - ϑ) hδ0)] at hb2
  set r₁ := u (x - ϑ * δ) - u x - -(ϑ * δ) * d
  set r₂ := u (x + (1 - ϑ) * δ) - u x - (1 - ϑ) * δ * d
  have e1 : A * (u (x - ϑ * δ) - u x) + B * (u (x + (1 - ϑ) * δ) - u x) =
      δ * d * c + (A * r₁ + B * r₂) := by
    simp only [r₁, r₂, hcdef]; ring
  have hAr : |A * r₁| ≤ |A| * (ε * (ϑ * δ)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
  have hBr : |B * r₂| ≤ |B| * (ε * ((1 - ϑ) * δ)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)
  have hsmall : |A| * (ε * (ϑ * δ)) + |B| * (ε * ((1 - ϑ) * δ)) ≤ ε * δ * (|A| + |B|) := by
    have h1 : |A| * (ε * (ϑ * δ)) ≤ |A| * (ε * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hδ0.le hϑ1.le) hε0.le) (abs_nonneg _)
    have h2 : |B| * (ε * ((1 - ϑ) * δ)) ≤ |B| * (ε * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hδ0.le (by linarith)) hε0.le) (abs_nonneg _)
    linarith
  have hεbound : ε * (|A| + |B|) < d * c := by
    rw [hε]
    have hpos : 0 < 2 * (|A| + |B| + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    have := mul_pos hd0 hc
    nlinarith [abs_nonneg A, abs_nonneg B]
  have hr : -(A * r₁ + B * r₂) ≤ ε * δ * (|A| + |B|) := by
    have := neg_abs_le (A * r₁); have := neg_abs_le (B * r₂); linarith
  rw [e1]
  have : ε * δ * (|A| + |B|) < δ * d * c := by
    have := mul_lt_mul_of_pos_left hεbound hδ0; linarith
  linarith

/-- Lottery part of Lemma 2.8(ii): the split lottery and its gap change. -/
lemma split_construct (a b : ℝ) (u h : ℝ → ℝ) (X : Lottery) (hX : X.InI a b) (x : ℝ)
    (hx : x ∈ X.supp) (ϑ δ L R : ℝ) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hδ0 : 0 < δ)
    (haL : a ≤ L) (hRb : R ≤ b) (hLmax : ∀ w ∈ X.supp, w < x → w ≤ L)
    (hRmin : ∀ w ∈ X.supp, x < w → R ≤ w) (hLxm : L < x - ϑ * δ) (hxpR : x + (1 - ϑ) * δ < R) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ Y.supp.card = X.supp.card + 1 ∧
      V u h Y - V u h X =
        (h (X.S x) - h (X.Sgt x + ϑ * X.p x)) * (u (x - ϑ * δ) - u x) +
        (h (X.Sgt x + ϑ * X.p x) - h (X.Sgt x)) * (u (x + (1 - ϑ) * δ) - u x) := by
  classical
  set p := X.p x with hpdef
  have hp0 : 0 < p := X.pos x hx
  set xm := x - ϑ * δ with hxm
  set xp := x + (1 - ϑ) * δ with hxp
  have hxmx : xm < x := by rw [hxm]; nlinarith
  have hxxp : x < xp := by rw [hxp]; nlinarith
  have hgapw : ∀ w ∈ X.supp, w ≠ x → w < xm ∨ xp < w := by
    intro w hw hwx
    rcases lt_or_gt_of_ne hwx with h1 | h1
    · left; exact lt_of_le_of_lt (hLmax w hw h1) hLxm
    · right; exact lt_of_lt_of_le hxpR (hRmin w hw h1)
  have hm : xm ∉ X.supp.erase x := by
    intro hc'
    rcases hgapw xm (Finset.mem_of_mem_erase hc') (Finset.ne_of_mem_erase hc') with h1 | h1
    · exact lt_irrefl _ h1
    · linarith
  have hpn : xp ∉ X.supp.erase x := by
    intro hc'
    rcases hgapw xp (Finset.mem_of_mem_erase hc') (Finset.ne_of_mem_erase hc') with h1 | h1
    · linarith
    · exact lt_irrefl _ h1
  have hne : xm ≠ xp := by linarith
  have hwm : 0 < (1 - ϑ) * p := mul_pos (by linarith) hp0
  have hwp : 0 < ϑ * p := mul_pos hϑ0 hp0
  have hsum : (1 - ϑ) * p + ϑ * p = X.p x := by ring
  set Y := X.splitL x xm xp ((1 - ϑ) * p) (ϑ * p) hx hm hpn hne hwm hwp hsum with hYdef
  have hYsupp : Y.supp = insert xm (insert xp (X.supp.erase x)) := rfl
  have hSY : ∀ t, Y.S t = X.S t - (if t ≤ x then p else 0) + (if t ≤ xm then (1 - ϑ) * p else 0) +
      (if t ≤ xp then ϑ * p else 0) := fun t =>
    X.splitL_sum_filter x xm xp _ _ hx hm hpn hne hwm hwp hsum (fun y => t ≤ y)
  have hSgtY : ∀ t, Y.Sgt t = X.Sgt t - (if t < x then p else 0) +
      (if t < xm then (1 - ϑ) * p else 0) + (if t < xp then ϑ * p else 0) := fun t =>
    X.splitL_sum_filter x xm xp _ _ hx hm hpn hne hwm hwp hsum (fun y => t < y)
  have hpS : X.S x - X.Sgt x = p := X.S_sub_Sgt hx
  have hgapS : X.S xm = X.S x := by
    unfold Lottery.S; congr 1; ext w; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h1⟩
      refine ⟨hw, ?_⟩
      by_contra h2; push Not at h2
      rcases hgapw w hw h2.ne with h3 | h3 <;> linarith
    · rintro ⟨hw, h1⟩; exact ⟨hw, by linarith⟩
  have hgapSgt : X.Sgt xm = X.S x := by
    unfold Lottery.S Lottery.Sgt; congr 1; ext w; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h1⟩
      refine ⟨hw, ?_⟩
      by_contra h2; push Not at h2
      rcases hgapw w hw h2.ne with h3 | h3 <;> linarith
    · rintro ⟨hw, h1⟩; exact ⟨hw, by linarith⟩
  have hgapS' : X.S xp = X.Sgt x := by
    unfold Lottery.S Lottery.Sgt; congr 1; ext w; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h1⟩; exact ⟨hw, by linarith⟩
    · rintro ⟨hw, h1⟩
      refine ⟨hw, ?_⟩
      rcases hgapw w hw h1.ne' with h3 | h3 <;> linarith
  have hgapSgt' : X.Sgt xp = X.Sgt x := by
    unfold Lottery.Sgt; congr 1; ext w; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h1⟩; exact ⟨hw, by linarith⟩
    · rintro ⟨hw, h1⟩
      refine ⟨hw, ?_⟩
      rcases hgapw w hw h1.ne' with h3 | h3 <;> linarith
  have hY1 : Y.S xm = X.S x := by
    rw [hSY, if_pos hxmx.le, if_pos le_rfl, if_pos (by linarith), hgapS]; ring
  have hY2 : Y.Sgt xm = X.Sgt x + ϑ * p := by
    rw [hSgtY, if_pos hxmx, if_neg (lt_irrefl _), if_pos (by linarith), hgapSgt]
    linarith
  have hY3 : Y.S xp = X.Sgt x + ϑ * p := by
    rw [hSY, if_neg (not_le.2 hxxp), if_neg (by linarith), if_pos le_rfl, hgapS']; ring
  have hY4 : Y.Sgt xp = X.Sgt x := by
    rw [hSgtY, if_neg (by linarith), if_neg (by linarith), if_neg (lt_irrefl _), hgapSgt']; ring
  have hYo : ∀ w ∈ X.supp.erase x, Y.S w = X.S w ∧ Y.Sgt w = X.Sgt w := by
    intro w hw
    have hw' := Finset.mem_of_mem_erase hw
    rcases hgapw w hw' (Finset.ne_of_mem_erase hw) with h1 | h1
    · rw [hSY, hSgtY, if_pos (by linarith), if_pos (by linarith), if_pos (by linarith),
        if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]
      constructor <;> ring
    · rw [hSY, hSgtY, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      constructor <;> ring
  have hm' : xm ∉ insert xp (X.supp.erase x) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hne, hm⟩
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hYsupp] at hy
    have hLa := haL; have hRb' := hRb
    rcases Finset.mem_insert.1 hy with h1 | h1
    · rw [h1]; exact ⟨by linarith, by linarith⟩
    rcases Finset.mem_insert.1 h1 with h2 | h2
    · rw [h2]; exact ⟨by linarith, by linarith⟩
    · exact hX y (Finset.mem_of_mem_erase h2)
  · unfold Lottery.mean
    have hs := X.splitL_sum x xm xp _ _ hx hm hpn hne hwm hwp hsum id
    simp only [id] at hs
    refine hs.trans ?_
    simp only [hxm, hxp]
    ring
  · rw [hYsupp, Finset.card_insert_of_notMem hm', Finset.card_insert_of_notMem hpn,
      Finset.card_erase_of_mem hx]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega
  · unfold V
    rw [hYsupp, Finset.sum_insert hm', Finset.sum_insert hpn, ← Finset.add_sum_erase _ _ hx]
    have : ∑ w ∈ X.supp.erase x, (h (Y.S w) - h (Y.Sgt w)) * u w =
        ∑ w ∈ X.supp.erase x, (h (X.S w) - h (X.Sgt w)) * u w := by
      apply Finset.sum_congr rfl
      intro w hw; rw [(hYo w hw).1, (hYo w hw).2]
    rw [this, hY1, hY2, hY3, hY4]
    ring

/-- **Lemma 2.8 (ii) (splitting).**  If `a < x < b` is a value of `X`, `u` has a derivative
`u'(x) > 0`, and `h` is strictly above its chord on `[S_{i+1}, S_i] = [P(X>x), P(X≥x)]` at some
`s' ∈ (S_{i+1}, S_i)`, then splitting `x` into two values gives a lottery in `I` with the same
mean, one more value, and strictly larger gap. -/
theorem split_lemma (a b : ℝ) (u h : ℝ → ℝ) (X : Lottery) (hX : X.InI a b) (x : ℝ)
    (hx : x ∈ X.supp) (hax : a < x) (hxb : x < b) (d : ℝ) (hd : HasDerivAt u d x) (hd0 : 0 < d)
    (s' : ℝ) (hs1 : X.Sgt x < s') (hs2 : s' < X.S x)
    (habove : h (X.Sgt x) + (h (X.S x) - h (X.Sgt x)) / (X.S x - X.Sgt x) * (s' - X.Sgt x) < h s') :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ Y.supp.card = X.supp.card + 1 ∧
      gap u h X < gap u h Y := by
  set p := X.p x with hpdef
  have hp0 : 0 < p := X.pos x hx
  have hpS : X.S x - X.Sgt x = p := X.S_sub_Sgt hx
  set ϑ := (s' - X.Sgt x) / p with hϑ
  have hϑ0 : 0 < ϑ := div_pos (by linarith) hp0
  have hϑ1 : ϑ < 1 := by rw [hϑ, div_lt_one hp0]; linarith
  have hs'eq : X.Sgt x + ϑ * p = s' := by rw [hϑ]; field_simp; ring
  have hcpos : 0 < (h s' - h (X.Sgt x)) * (1 - ϑ) - (h (X.S x) - h s') * ϑ := by
    have e : (h (X.S x) - h (X.Sgt x)) / (X.S x - X.Sgt x) * (s' - X.Sgt x) =
        (h (X.S x) - h (X.Sgt x)) * ϑ := by
      rw [hpS, hϑ]; ring
    rw [e] at habove
    nlinarith
  obtain ⟨ρ, hρ0, hρ⟩ := first_order_pos u x d (h (X.S x) - h s') (h s' - h (X.Sgt x)) ϑ hd hd0
    hϑ0 hϑ1 hcpos
  obtain ⟨L, hLx, haL, hLmax, -⟩ := X.exists_left_nbr x a hax
  obtain ⟨R, hxR, hRb, hRmin, -⟩ := X.exists_right_nbr x b hxb
  set δ := min (ρ / 2) (min ((x - L) / 2) ((R - x) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδL : δ ≤ (x - L) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδR : δ ≤ (R - x) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hLxm : L < x - ϑ * δ := by
    have : ϑ * δ < δ := by nlinarith
    linarith
  have hxpR : x + (1 - ϑ) * δ < R := by
    have : (1 - ϑ) * δ < δ := by nlinarith
    linarith
  obtain ⟨Y, hY, hmY, hcY, hVY⟩ := split_construct a b u h X hX x hx ϑ δ L R hϑ0 hϑ1 hδ0 haL hRb
    hLmax hRmin hLxm hxpR
  refine ⟨Y, hY, hmY, hcY, ?_⟩
  have := hρ δ hδ0 hδρ
  rw [hs'eq] at hVY
  unfold gap
  rw [hmY]
  linarith

end LPB1
