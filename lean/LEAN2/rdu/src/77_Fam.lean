namespace LPB1

lemma affine_convexOn {s : Set ℝ} (hs : Convex ℝ s) (α β : ℝ) :
    ConvexOn ℝ s (fun t : ℝ => α + β * t) := by
  refine ⟨hs, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  have : b = 1 - a := by linarith
  subst this
  simp only [smul_eq_mul]; ring

namespace PLdata
variable {u : ℝ → ℝ} {c σ : ℕ → ℝ}

lemma convex3 (P : PLdata u 3 c σ) (h01 : σ 0 ≤ σ 1) (h12 : σ 1 ≤ σ 2) :
    ConvexOn ℝ (Set.Icc (c 0) (c 3)) u := by
  have a0 := P.aff 0 (by omega)
  have a1 := P.aff 1 (by omega)
  have a2 := P.aff 2 (by omega)
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have e1 : u (c 1) = u (c 0) + σ 0 * (c 1 - c 0) := a0 (c 1) ⟨c01.le, le_rfl⟩
  have e2 : u (c 2) = u (c 1) + σ 1 * (c 2 - c 1) := a1 (c 2) ⟨c12.le, le_rfl⟩
  have key : ∀ t ∈ Set.Icc (c 0) (c 3), u t = max (u (c 0) + σ 0 * (t - c 0))
      (max (u (c 1) + σ 1 * (t - c 1)) (u (c 2) + σ 2 * (t - c 2))) := by
    intro t ht
    rcases le_total t (c 1) with h | h
    · rw [a0 t ⟨ht.1, h⟩]
      have i1 : u (c 1) + σ 1 * (t - c 1) ≤ u (c 0) + σ 0 * (t - c 0) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 h)]
      have i2 : u (c 2) + σ 2 * (t - c 2) ≤ u (c 0) + σ 0 * (t - c 0) := by
        nlinarith [mul_nonneg (sub_nonneg.2 (le_trans h01 h12)) (sub_nonneg.2 h),
          mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 c12.le)]
      rw [max_eq_left (max_le i1 i2)]
    rcases le_total t (c 2) with h' | h'
    · rw [a1 t ⟨h, h'⟩]
      have i0 : u (c 0) + σ 0 * (t - c 0) ≤ u (c 1) + σ 1 * (t - c 1) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 h)]
      have i2 : u (c 2) + σ 2 * (t - c 2) ≤ u (c 1) + σ 1 * (t - c 1) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 h')]
      rw [max_eq_left i2, max_eq_right i0]
    · rw [a2 t ⟨h', ht.2⟩]
      have i1 : u (c 1) + σ 1 * (t - c 1) ≤ u (c 2) + σ 2 * (t - c 2) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 h')]
      have i0 : u (c 0) + σ 0 * (t - c 0) ≤ u (c 1) + σ 1 * (t - c 1) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 h)]
      rw [max_eq_right i1, max_eq_right (le_trans i0 i1)]
  have hs : Convex ℝ (Set.Icc (c 0) (c 3)) := convex_Icc _ _
  have hF : ConvexOn ℝ (Set.Icc (c 0) (c 3)) (fun t => max (u (c 0) + σ 0 * (t - c 0))
      (max (u (c 1) + σ 1 * (t - c 1)) (u (c 2) + σ 2 * (t - c 2)))) := by
    have f0 : ConvexOn ℝ (Set.Icc (c 0) (c 3)) (fun t => u (c 0) + σ 0 * (t - c 0)) := by
      have := affine_convexOn hs (u (c 0) - σ 0 * c 0) (σ 0)
      refine this.congr (fun t _ => ?_); ring
    have f1 : ConvexOn ℝ (Set.Icc (c 0) (c 3)) (fun t => u (c 1) + σ 1 * (t - c 1)) := by
      have := affine_convexOn hs (u (c 1) - σ 1 * c 1) (σ 1)
      refine this.congr (fun t _ => ?_); ring
    have f2 : ConvexOn ℝ (Set.Icc (c 0) (c 3)) (fun t => u (c 2) + σ 2 * (t - c 2)) := by
      have := affine_convexOn hs (u (c 2) - σ 2 * c 2) (σ 2)
      refine this.congr (fun t _ => ?_); ring
    exact f0.sup (f1.sup f2)
  exact hF.congr (fun t ht => (key t ht).symm)

end PLdata

/-- Chord slope bound for a convex function: `ch(y,x) ≤ ch(a,b)` for `y ≤ a`, `x ≤ b`. -/
lemma chord_le {u : ℝ → ℝ} {s : Set ℝ} (hc : ConvexOn ℝ s u) {y x a b : ℝ} (hy : y ∈ s) (hx : x ∈ s)
    (ha : a ∈ s) (hb : b ∈ s) (hyx : y < x) (hya : y ≤ a) (hxb : x ≤ b) (hab : a < b) :
    (u x - u y) / (x - y) ≤ (u b - u a) / (b - a) := by
  have h1 := hc.secant_mono hy hx hb (ne_of_gt hyx) (ne_of_gt (lt_of_lt_of_le hyx hxb)) hxb
  have h2 := hc.secant_mono hb hy ha (ne_of_lt (lt_of_lt_of_le hyx hxb)) (ne_of_lt hab) hya
  have e : ∀ f g p q : ℝ, (f - g) / (p - q) = (g - f) / (q - p) := fun f g p q => by
    rw [← neg_sub g f, ← neg_sub q p, neg_div_neg_eq]
  have h3 : (u b - u y) / (b - y) = (u y - u b) / (y - b) := e _ _ _ _
  have h4 : (u a - u b) / (a - b) = (u b - u a) / (b - a) := e _ _ _ _
  linarith [h1, h2, h3, h4]


/-- The linear lower bound `φ_u(t) ≥ t L` of rdu:wfam(a). -/
lemma fam_phi_lower {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2)
    {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    t * min (σ 0 * (c 3 - c 1) / (u (c 3) - u (c 1))) (σ 1 / σ 2) ≤ phi (Set.Icc (c 0) (c 3)) u t := by
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  have hu := P.strictMonoOn
  have hconv := P.convex3 h01.le h12.le
  have m1 : c 1 ∈ Set.Icc (c 0) (c 3) := ⟨c01.le, by linarith⟩
  have m3 : c 3 ∈ Set.Icc (c 0) (c 3) := ⟨by linarith, le_rfl⟩
  have d31 : 0 < u (c 3) - u (c 1) := sub_pos.2 (hu m1 m3 (by linarith))
  set L1 := σ 0 * (c 3 - c 1) / (u (c 3) - u (c 1)) with hL1def
  set L := min L1 (σ 1 / σ 2) with hLdef
  have hL1pos : 0 < L1 := div_pos (mul_pos s0 (by linarith)) d31
  have hL0 : 0 < L := lt_min hL1pos (div_pos s1 s2)
  have hLle1 : L ≤ σ 1 / σ 2 := min_le_right _ _
  have hLle2 : L ≤ L1 := min_le_left _ _
  have hL1 : L ≤ 1 := le_trans hLle1 (by rw [div_le_one s2]; linarith)
  refine le_phi hI t0 t1 (fun y hy x hx hyx => ?_)
  obtain ⟨hmy, hmx⟩ := mid_bounds hyx t0 t1
  set m := y + t * (x - y) with hm
  have hD : 0 < x - y := sub_pos.2 hyx
  have hden : 0 < u x - u y := sub_pos.2 (hu hy hx hyx)
  have em : m - y = t * (x - y) := by rw [hm]; ring
  unfold Rr
  rw [← hm, le_div_iff₀ hden]
  rcases lt_or_ge y (c 1) with hy1 | hy1
  · have A := P.slope_range 0 (σ 0) (σ 2) 3 (by omega) (by omega) (fun j _ _ => by
      interval_cases j <;> constructor <;> linarith) y m hy.1 hmy (le_trans hmx hx.2)
    have hch := chord_le hconv hy hx m1 m3 hyx hy1.le hx.2 (by linarith)
    have h4 : u x - u y ≤ (u (c 3) - u (c 1)) / (c 3 - c 1) * (x - y) := by
      have := (div_le_iff₀ hD).1 hch; linarith
    have h5 : L1 * (u x - u y) ≤ σ 0 * (x - y) := by
      calc L1 * (u x - u y) ≤ L1 * ((u (c 3) - u (c 1)) / (c 3 - c 1) * (x - y)) :=
            mul_le_mul_of_nonneg_left h4 hL1pos.le
      _ = σ 0 * (x - y) := by
            rw [hL1def]
            have : c 3 - c 1 ≠ 0 := by linarith
            field_simp
    calc t * L * (u x - u y) ≤ t * L1 * (u x - u y) := by
          apply mul_le_mul_of_nonneg_right _ hden.le
          exact mul_le_mul_of_nonneg_left hLle2 t0.le
    _ = t * (L1 * (u x - u y)) := by ring
    _ ≤ t * (σ 0 * (x - y)) := mul_le_mul_of_nonneg_left h5 t0.le
    _ = σ 0 * (m - y) := by rw [em]; ring
    _ ≤ u m - u y := A.1
  · rcases lt_or_ge y (c 2) with hy2 | hy2
    · have A := P.slope_range 1 (σ 1) (σ 2) 3 (by omega) (by omega) (fun j _ _ => by
        interval_cases j <;> constructor <;> linarith) y m hy1 hmy (le_trans hmx hx.2)
      have B := P.slope_range 0 0 (σ 2) 3 (by omega) (by omega) (fun j _ _ => by
        interval_cases j <;> constructor <;> linarith) y x hy.1 hyx.le hx.2
      calc t * L * (u x - u y) ≤ t * (σ 1 / σ 2) * (u x - u y) := by
            apply mul_le_mul_of_nonneg_right _ hden.le
            exact mul_le_mul_of_nonneg_left hLle1 t0.le
      _ ≤ t * (σ 1 / σ 2) * (σ 2 * (x - y)) :=
            mul_le_mul_of_nonneg_left B.2 (by positivity)
      _ = σ 1 * (t * (x - y)) := by field_simp
      _ = σ 1 * (m - y) := by rw [em]
      _ ≤ u m - u y := A.1
    · have A := P.slope_range 2 (σ 2) (σ 2) 3 (by omega) (by omega) (fun j _ b => by
        have : j = 2 := by omega
        subst this; exact ⟨le_rfl, le_rfl⟩) y m hy2 hmy (le_trans hmx hx.2)
      have B := P.slope_range 2 (σ 2) (σ 2) 3 (by omega) (by omega) (fun j _ b => by
        have : j = 2 := by omega
        subst this; exact ⟨le_rfl, le_rfl⟩) y x hy2 hyx.le hx.2
      calc t * L * (u x - u y) ≤ t * 1 * (u x - u y) := by
            apply mul_le_mul_of_nonneg_right _ hden.le
            exact mul_le_mul_of_nonneg_left hL1 t0.le
      _ ≤ t * (σ 2 * (x - y)) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left B.2 t0.le
      _ = σ 2 * (m - y) := by rw [em]; ring
      _ ≤ u m - u y := A.1

end LPB1
