namespace LPB1

/-- The clamp of `s` to `[a,b]`, shifted to start at `0`. -/
noncomputable def seg (a b s : ℝ) : ℝ := min (max s a) b - a

lemma seg_mono (a b : ℝ) : Monotone (seg a b) := fun s t hst => by
  unfold seg
  have := min_le_min_right b (max_le_max_right a hst)
  linarith

lemma seg_nonneg {a b s : ℝ} (hab : a ≤ b) : 0 ≤ seg a b s := by
  unfold seg
  have : a ≤ min (max s a) b := le_min (le_max_right _ _) hab
  linarith

/-- Continuous piecewise linear function through `(x_i, y_i)`, `i = 0..4`. -/
noncomputable def plh (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℝ) (s : ℝ) : ℝ :=
  (y1 - y0) / (x1 - x0) * seg x0 x1 s + (y2 - y1) / (x2 - x1) * seg x1 x2 s +
    (y3 - y2) / (x3 - x2) * seg x2 x3 s + (y4 - y3) / (x4 - x3) * seg x3 x4 s

lemma seg_sum {x0 x1 x2 x3 x4 : ℝ} (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) (h34 : x3 ≤ x4)
    {s : ℝ} (hs0 : x0 ≤ s) (hs4 : s ≤ x4) :
    seg x0 x1 s + seg x1 x2 s + seg x2 x3 s + seg x3 x4 s = s - x0 := by
  unfold seg
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma plh_props {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 c : ℝ} (hx0 : x0 = 0) (hx4 : x4 = 1)
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (hy0 : y0 = 0) (hy4 : y4 = 1)
    (hc : 0 < c) (c1 : c ≤ (y1 - y0) / (x1 - x0)) (c2 : c ≤ (y2 - y1) / (x2 - x1))
    (c3 : c ≤ (y3 - y2) / (x3 - x2)) (c4 : c ≤ (y4 - y3) / (x4 - x3)) :
    IsWeighting (plh x0 x1 x2 x3 x4 y0 y1 y2 y3 y4) ∧
    ContinuousOn (plh x0 x1 x2 x3 x4 y0 y1 y2 y3 y4) (Set.Icc 0 1) ∧
    StrictMonoOn (plh x0 x1 x2 x3 x4 y0 y1 y2 y3 y4) (Set.Icc 0 1) := by
  set h := plh x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 with hh
  have hmono : ∀ s t, s ≤ t → h t - h s ≥ c * (seg x0 x1 t - seg x0 x1 s + (seg x1 x2 t - seg x1 x2 s)
      + (seg x2 x3 t - seg x2 x3 s) + (seg x3 x4 t - seg x3 x4 s)) := by
    intro s t hst
    have d1 : 0 ≤ seg x0 x1 t - seg x0 x1 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d2 : 0 ≤ seg x1 x2 t - seg x1 x2 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d3 : 0 ≤ seg x2 x3 t - seg x2 x3 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d4 : 0 ≤ seg x3 x4 t - seg x3 x4 s := sub_nonneg.2 (seg_mono _ _ hst)
    simp only [hh, plh]
    nlinarith [mul_le_mul_of_nonneg_right c1 d1, mul_le_mul_of_nonneg_right c2 d2,
      mul_le_mul_of_nonneg_right c3 d3, mul_le_mul_of_nonneg_right c4 d4]
  have hmono' : Monotone h := by
    intro s t hst
    have := hmono s t hst
    have d1 : 0 ≤ seg x0 x1 t - seg x0 x1 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d2 : 0 ≤ seg x1 x2 t - seg x1 x2 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d3 : 0 ≤ seg x2 x3 t - seg x2 x3 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d4 : 0 ≤ seg x3 x4 t - seg x3 x4 s := sub_nonneg.2 (seg_mono _ _ hst)
    nlinarith
  have hcont : Continuous h := by
    have cs : ∀ a b : ℝ, Continuous (seg a b) := fun a b =>
      ((continuous_id.max continuous_const).min continuous_const).sub continuous_const
    simp only [hh, plh]
    exact (((continuous_const.mul (cs _ _)).add (continuous_const.mul (cs _ _))).add
      (continuous_const.mul (cs _ _))).add (continuous_const.mul (cs _ _))
  have h0 : h 0 = 0 := by
    have sz : ∀ a b : ℝ, 0 ≤ a → a ≤ b → seg a b 0 = 0 := fun a b ha hab => by
      unfold seg; rw [max_eq_right ha, min_eq_left hab]; ring
    simp only [hh, plh]
    rw [sz x0 x1 (by rw [hx0]) h01.le, sz x1 x2 (by linarith) h12.le, sz x2 x3 (by linarith) h23.le,
      sz x3 x4 (by linarith) h34.le]
    ring
  have h1 : h 1 = 1 := by
    have hsum : (y1 - y0) / (x1 - x0) * (x1 - x0) + (y2 - y1) / (x2 - x1) * (x2 - x1) +
        (y3 - y2) / (x3 - x2) * (x3 - x2) + (y4 - y3) / (x4 - x3) * (x4 - x3) = y4 - y0 := by
      field_simp; ring
    have e : ∀ a b : ℝ, a ≤ b → b ≤ 1 → seg a b 1 = b - a := fun a b hab hb => by
      unfold seg; rw [max_eq_left (by linarith [hb]), min_eq_right hb]
    simp only [hh, plh]
    rw [e x0 x1 h01.le (by linarith), e x1 x2 h12.le (by linarith), e x2 x3 h23.le (by linarith),
      e x3 x4 h34.le (by linarith)]
    rw [hsum, hy4, hy0]; ring
  refine ⟨⟨hmono'.monotoneOn _, h0, h1, fun s hs => ⟨?_, ?_⟩⟩, hcont.continuousOn, ?_⟩
  · have := hmono' hs.1; rwa [h0] at this
  · have := hmono' hs.2; rwa [h1] at this
  · intro s hs t ht hst
    have := hmono s t hst.le
    have hsum := seg_sum h01.le h12.le h23.le h34.le (s := t) (by rw [hx0]; exact ht.1) (by rw [hx4]; exact ht.2)
    have hsum' := seg_sum h01.le h12.le h23.le h34.le (s := s) (by rw [hx0]; exact hs.1) (by rw [hx4]; exact hs.2)
    nlinarith

end LPB1
