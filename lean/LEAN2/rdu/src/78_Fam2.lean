namespace LPB1

set_option maxHeartbeats 2000000 in
theorem wfam_a {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2)
    (hφ : phi (Set.Icc (c 0) (c 3)) u (c 1 / c 2) = u (c 1) / u (c 2))
    (hmain : σ 1 * c 2 * (u (c 3) - u (c 1)) < σ 2 * u (c 2) * (c 3 - c 1)) :
    ∃ t0 : ℝ, 0 < t0 ∧ t0 < c 1 / c 2 ∧ ∀ t : ℝ, 0 < t → t < t0 →
      ∃ hv : IsVec 3 (v3 0 ((c 1 - t * c 3) / (c 1 / c 2 - t)) (c 3))
          (v3 (1 - c 1 / c 2) (c 1 / c 2 - t) t),
        c 1 < (c 1 - t * c 3) / (c 1 / c 2 - t) ∧ (c 1 - t * c 3) / (c 1 / c 2 - t) < c 2 ∧
        (ofVec 3 _ _ hv).mean = c 1 ∧
        u (c 1) < V u (phi (Set.Icc (c 0) (c 3)) u) (ofVec 3 _ _ hv) := by
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  have hu := P.strictMonoOn
  set x1 := c 1 with hx1
  set x2 := c 2 with hx2
  set x3 := c 3 with hx3
  have x1pos : 0 < x1 := by linarith
  have x2pos : 0 < x2 := by linarith
  have e1 : u x1 = σ 0 * x1 := by
    have := P.aff 0 (by omega) x1 ⟨c01.le, le_rfl⟩
    have h0 : u (c 0) = 0 := by rw [hc0]; exact hu0
    rw [this, h0, hc0]; ring
  have e2 : u x2 = u x1 + σ 1 * (x2 - x1) := P.aff 1 (by omega) x2 ⟨c12.le, le_rfl⟩
  have e3 : u x3 = u x2 + σ 2 * (x3 - x2) := P.aff 2 (by omega) x3 ⟨c23.le, le_rfl⟩
  have u1pos : 0 < u x1 := by rw [e1]; positivity
  have u2pos : 0 < u x2 := by rw [e2]; nlinarith
  have u21 : u x2 - σ 0 * x2 = (σ 1 - σ 0) * (x2 - x1) := by rw [e2, e1]; ring
  set κ := x1 / x2 with hκ
  have κpos : 0 < κ := div_pos x1pos x2pos
  have κ1 : κ < 1 := by rw [hκ, div_lt_one x2pos]; exact c12
  have κx : κ * x2 = x1 := by rw [hκ]; field_simp
  -- the bound L
  set L1 := σ 0 * (x3 - x1) / (u x3 - u x1) with hL1
  set L := min L1 (σ 1 / σ 2) with hL
  have d31 : 0 < u x3 - u x1 := by rw [e3, e2]; nlinarith
  have hL1pos : 0 < L1 := div_pos (mul_pos s0 (by linarith)) d31
  have hL0 : 0 < L := lt_min hL1pos (div_pos s1 s2)
  -- f at 0 is positive
  have hC0 : u x1 * σ 1 / (u x2 * κ) = σ 0 * σ 1 * x2 / u x2 := by
    rw [e1, hκ]; field_simp
  have hAC : σ 0 * σ 1 * x2 / u x2 < σ 2 * L1 := by
    rw [hL1, mul_div_assoc', div_lt_div_iff₀ u2pos d31]
    nlinarith [mul_lt_mul_of_pos_left hmain s0]
  have hBC : σ 0 * σ 1 * x2 / u x2 < σ 1 := by
    rw [div_lt_iff₀ u2pos]
    nlinarith [mul_pos s1 (mul_pos (sub_pos.2 h01) (sub_pos.2 c12)), u21]
  have hσL : σ 0 * σ 1 * x2 / u x2 < σ 2 * L := by
    rcases min_cases L1 (σ 1 / σ 2) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [hL, e]; exact hAC
    · rw [hL, e, mul_div_cancel₀ _ s2.ne']; exact hBC
  set f : ℝ → ℝ := fun t => σ 2 * L - u x1 * σ 1 / (u x2 * (κ - t)) with hf
  have hf0 : 0 < f 0 := by
    simp only [hf, sub_zero]; rw [hC0]; linarith
  have hfc : ContinuousAt f 0 := by
    refine continuousAt_const.sub (ContinuousAt.div continuousAt_const
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) ?_)
    simp only [sub_zero]; exact (mul_pos u2pos κpos).ne'
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.1 (hfc.eventually (lt_mem_nhds hf0))
  have hx31 : 0 < x3 - x1 := by linarith
  set t0 := min (min (κ / 2) (x1 * (1 - κ) / (2 * (x3 - x1)))) ε with ht0
  have t0pos : 0 < t0 := lt_min (lt_min (by positivity) (div_pos (mul_pos x1pos (by linarith)) (by positivity))) hε
  have t0κ : t0 < κ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  refine ⟨t0, t0pos, t0κ, fun t ht0 ht1 => ?_⟩
  have htκ2 : t < κ / 2 := lt_of_lt_of_le ht1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have htx : t < x1 * (1 - κ) / (2 * (x3 - x1)) :=
    lt_of_lt_of_le ht1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have htε : t < ε := lt_of_lt_of_le ht1 (min_le_right _ _)
  have d0 : 0 < κ - t := by linarith
  set d := κ - t with hd
  set z := (x1 - t * x3) / d with hz
  have hzd : z * d = x1 - t * x3 := by rw [hz]; field_simp
  have htx' : t * (x3 - x1) < x1 * (1 - κ) / 2 := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * (x3 - x1))] at htx; nlinarith
  have hz1 : x1 < z := by
    rw [hz, lt_div_iff₀ d0]
    nlinarith [mul_pos x1pos (sub_pos.2 κ1)]
  have hz2 : z < x2 := by
    rw [hz, div_lt_iff₀ d0]
    have : x2 * d = x1 - x2 * t := by rw [hd]; nlinarith [κx]
    nlinarith
  have hw : x2 - z = t * (x3 - x2) / d := by
    rw [eq_div_iff d0.ne']
    nlinarith [κx]
  have hsum : (1 - κ) + (κ - t) + t = 1 := by ring
  have hv : IsVec 3 (v3 0 z x3) (v3 (1 - κ) (κ - t) t) :=
    v3_isVec (by linarith) (by linarith) (by linarith) (by linarith) ht0.le hsum
  refine ⟨hv, hz1, hz2, ?_, ?_⟩
  · rw [v3_mean]
    nlinarith [hzd]
  · rw [v3_V hv u _ hsum]
    have hφ1 : phi (Set.Icc (c 0) (c 3)) u 1 = 1 := phi_one _ _
    have hφ0 : phi (Set.Icc (c 0) (c 3)) u 0 = 0 := phi_zero _ _
    rw [show (κ - t) + t = κ by ring, hφ1, hφ0, hu0, hφ]
    have ht1' : t < 1 := by linarith
    have hlow := fam_phi_lower P h01 h12 ht0 ht1'
    have hΦ0 : 0 ≤ phi (Set.Icc (c 0) (c 3)) u t := phi_nonneg hI hu ht0.le ht1'.le
    set Φ := phi (Set.Icc (c 0) (c 3)) u t with hΦ
    have hLeq : t * L ≤ Φ := hlow
    have uz : u z = u x2 - σ 1 * (x2 - z) := by
      have := P.aff 1 (by omega) z ⟨hz1.le, hz2.le⟩
      rw [this, e2]; ring
    have hwpos : 0 ≤ x2 - z := by linarith
    have hf_t : 0 < f t := hεf (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε)
    have e_w : u x1 / u x2 * σ 1 * (x2 - z) = u x1 * σ 1 / (u x2 * d) * (t * (x3 - x2)) := by
      rw [hw]; field_simp
    have hu3z : σ 2 * (x3 - x2) ≤ u x3 - u z := by
      rw [uz, e3]; nlinarith [mul_nonneg s1.le hwpos]
    have hprod : t * L * (σ 2 * (x3 - x2)) ≤ Φ * (u x3 - u z) :=
      mul_le_mul hLeq hu3z (by positivity) hΦ0
    have key : u x1 < u x1 / u x2 * u z - Φ * u z + Φ * u x3 := by
      have h1 : u x1 / u x2 * u z = u x1 - u x1 / u x2 * σ 1 * (x2 - z) := by
        rw [uz]; field_simp
      have hft : 0 < t * (x3 - x2) * (σ 2 * L - u x1 * σ 1 / (u x2 * d)) :=
        mul_pos (mul_pos ht0 (by linarith)) hf_t
      nlinarith [hprod, e_w, h1, hft]
    nlinarith [key]

/-- `rdu:wfam (a)`, last sentence: the strong form fails. -/
theorem wfam_a_not_strong {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2)
    (hφ : phi (Set.Icc (c 0) (c 3)) u (c 1 / c 2) = u (c 1) / u (c 2))
    (hmain : σ 1 * c 2 * (u (c 3) - u (c 1)) < σ 2 * u (c 2) * (c 3 - c 1)) :
    ¬ StrongForm (Set.Icc (c 0) (c 3)) u := by
  intro hsf
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  obtain ⟨t0, ht0, ht0κ, H⟩ := wfam_a P hc0 hu0 h01 h12 hφ hmain
  obtain ⟨hv, hz1, hz2, hmean, hV⟩ := H (t0 / 2) (by linarith) (by linarith)
  have hW := ((strongForm_iff hI P.strictMonoOn).1 hsf)
  have hc03 : c 0 < c 3 := lt_trans (lt_trans c01 c12) c23
  have hin : (ofVec 3 _ _ hv).InI (c 0) (c 3) :=
    v3_in hv ⟨by rw [hc0], by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
  have := hW _ hin
  unfold gap at this
  rw [hmean] at this
  linarith

end LPB1
