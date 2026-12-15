namespace LPB1

/-- The bound `1 - φ_u(1-t) ≤ t D` of rdu:wfam(b), `D = max(σ_2/σ_1, σ_3 x_2/u_2)` (0-indexed). -/
lemma fam_phi_upper {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    1 - t * max (σ 1 / σ 0) (σ 2 * c 2 / u (c 2)) ≤ phi (Set.Icc (c 0) (c 3)) u (1 - t) := by
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  have hu := P.strictMonoOn
  have hconv := P.convex3 h01.le h12.le
  have x1pos : 0 < c 1 := by linarith
  have e1 : u (c 1) = σ 0 * c 1 := by
    have := P.aff 0 (by omega) (c 1) ⟨c01.le, le_rfl⟩
    have h0 : u (c 0) = 0 := by rw [hc0]; exact hu0
    rw [this, h0, hc0]; ring
  have e2 : u (c 2) = u (c 1) + σ 1 * (c 2 - c 1) := P.aff 1 (by omega) (c 2) ⟨c12.le, le_rfl⟩
  have u2pos : 0 < u (c 2) := by rw [e2, e1]; nlinarith
  have u2le : u (c 2) ≤ σ 2 * c 2 := by rw [e2, e1]; nlinarith
  set D := max (σ 1 / σ 0) (σ 2 * c 2 / u (c 2)) with hD
  have hD1 : σ 1 / σ 0 ≤ D := le_max_left _ _
  have hD2 : σ 2 * c 2 / u (c 2) ≤ D := le_max_right _ _
  have hDpos : 0 < D := lt_of_lt_of_le (div_pos s1 s0) hD1
  have hc0m : c 0 ∈ Set.Icc (c 0) (c 3) := ⟨le_rfl, by linarith⟩
  have hp : 0 < 1 - t := by linarith
  have hlt : 1 - t < 1 := by linarith
  refine le_phi hI hp hlt (fun y hy x hx hyx => ?_)
  obtain ⟨hmy, hmx⟩ := mid_bounds hyx hp hlt
  set m := y + (1 - t) * (x - y) with hm
  have hD' : 0 < x - y := sub_pos.2 hyx
  have hden : 0 < u x - u y := sub_pos.2 (hu hy hx hyx)
  have em : x - m = t * (x - y) := by rw [hm]; ring
  have x0 : 0 < x := by linarith [hy.1]
  have hxI : x ∈ Set.Icc (c 0) (c 3) := hx
  have hch := chord_le hconv hc0m hx hy hx (by linarith [hy.1]) hy.1 le_rfl hyx
  have hu0' : u (c 0) = 0 := by rw [hc0]; exact hu0
  rw [hu0', hc0, sub_zero, sub_zero] at hch
  have hden_ge : u x / x * (x - y) ≤ u x - u y := (le_div_iff₀ hD').1 hch
  have hux0 : 0 ≤ u x := by
    have := hu.monotoneOn hc0m hx (by linarith [hy.1] : c 0 ≤ x); rwa [hu0'] at this
  have comb : ∀ σj : ℝ, σj ≤ D * (u x / x) → σj * (t * (x - y)) ≤ t * D * (u x - u y) := by
    intro σj hq
    have h1 : t * D * (u x / x * (x - y)) ≤ t * D * (u x - u y) :=
      mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have h2 : t * σj * (x - y) ≤ t * (D * (u x / x)) * (x - y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq t0.le) hD'.le
    calc σj * (t * (x - y)) = t * σj * (x - y) := by ring
      _ ≤ t * (D * (u x / x)) * (x - y) := h2
      _ = t * D * (u x / x * (x - y)) := by ring
      _ ≤ t * D * (u x - u y) := h1
  have hq_of : ∀ σj : ℝ, σj * x ≤ D * u x → σj ≤ D * (u x / x) := by
    intro σj h
    rw [← mul_div_assoc, le_div_iff₀ x0]; exact h
  unfold Rr
  rw [← hm, le_div_iff₀ hden]
  have finish : ∀ σj : ℝ, u x - u m ≤ σj * (x - m) → σj * x ≤ D * u x →
      (1 - t * D) * (u x - u y) ≤ u m - u y := by
    intro σj hb hpc
    have := comb σj (hq_of σj hpc)
    rw [em] at hb
    have e : (1 - t * D) * (u x - u y) = (u x - u y) - t * D * (u x - u y) := by ring
    rw [e]
    linarith
  have hmI : c 0 ≤ m := le_trans hy.1 hmy
  rcases le_or_gt x (c 1) with hx1 | hx1
  · have B := P.slope_range 0 0 (σ 0) 1 (by omega) (by omega) (fun j _ b => by
      have : j = 0 := by omega
      subst this; exact ⟨s0.le, le_rfl⟩) m x hmI hmx hx1
    have ux : u x = σ 0 * x := by
      have := P.aff 0 (by omega) x ⟨hx.1, hx1⟩
      rw [this, hu0', hc0]; ring
    refine finish (σ 0) B.2 ?_
    rw [ux]
    have h1 : 1 ≤ D := by
      have : 1 ≤ σ 1 / σ 0 := by rw [le_div_iff₀ s0]; linarith
      linarith
    nlinarith [mul_nonneg s0.le x0.le]
  · rcases le_or_gt x (c 2) with hx2 | hx2
    · have B := P.slope_range 0 0 (σ 1) 2 (by omega) (by omega) (fun j _ b => by
        interval_cases j
        · exact ⟨s0.le, h01.le⟩
        · exact ⟨s1.le, le_rfl⟩) m x hmI hmx hx2
      have ux : u x = u (c 1) + σ 1 * (x - c 1) := P.aff 1 (by omega) x ⟨hx1.le, hx2⟩
      refine finish (σ 1) B.2 ?_
      have h1 : σ 0 * x ≤ u x := by
        rw [ux, e1]; nlinarith [mul_nonneg (sub_nonneg.2 h01.le) (sub_nonneg.2 hx1.le)]
      calc σ 1 * x = (σ 1 / σ 0) * (σ 0 * x) := by field_simp
        _ ≤ (σ 1 / σ 0) * u x := mul_le_mul_of_nonneg_left h1 (div_pos s1 s0).le
        _ ≤ D * u x := mul_le_mul_of_nonneg_right hD1 hux0
    · have B := P.slope_range 0 0 (σ 2) 3 (by omega) (by omega) (fun j _ b => by
        interval_cases j
        · exact ⟨s0.le, by linarith⟩
        · exact ⟨s1.le, h12.le⟩
        · exact ⟨s2.le, le_rfl⟩) m x hmI hmx hx.2
      have ux : u x = u (c 2) + σ 2 * (x - c 2) := P.aff 2 (by omega) x ⟨hx2.le, hx.2⟩
      refine finish (σ 2) B.2 ?_
      have h1 : σ 2 * x * u (c 2) ≤ σ 2 * c 2 * u x := by
        rw [ux]
        nlinarith [mul_nonneg (mul_nonneg s2.le (sub_nonneg.2 hx2.le)) (sub_nonneg.2 u2le)]
      calc σ 2 * x ≤ (σ 2 * c 2 / u (c 2)) * u x := by
            rw [div_mul_eq_mul_div, le_div_iff₀ u2pos]; exact h1
        _ ≤ D * u x := mul_le_mul_of_nonneg_right hD2 hux0


set_option maxHeartbeats 2000000 in
theorem wfam_b {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2)
    (hφ : phi (Set.Icc (c 0) (c 3)) u ((c 2 - c 1) / (c 3 - c 1)) =
      (u (c 2) - u (c 1)) / (u (c 3) - u (c 1)))
    (hmain : σ 0 * c 2 * (u (c 3) - u (c 1)) < σ 1 * u (c 2) * (c 3 - c 1)) :
    ∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t < t0 →
      ∃ hv : IsVec 3 (v3 0 (c 1 * (1 - (c 2 - c 1) / (c 3 - c 1)) / (1 - (c 2 - c 1) / (c 3 - c 1) - t)) (c 3))
          (v3 t (1 - (c 2 - c 1) / (c 3 - c 1) - t) ((c 2 - c 1) / (c 3 - c 1))),
        c 1 < c 1 * (1 - (c 2 - c 1) / (c 3 - c 1)) / (1 - (c 2 - c 1) / (c 3 - c 1) - t) ∧
        c 1 * (1 - (c 2 - c 1) / (c 3 - c 1)) / (1 - (c 2 - c 1) / (c 3 - c 1) - t) < c 2 ∧
        (ofVec 3 _ _ hv).mean = c 2 ∧
        u (c 2) < V u (phi (Set.Icc (c 0) (c 3)) u) (ofVec 3 _ _ hv) := by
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
  have x31 : 0 < x3 - x1 := by linarith
  have e1 : u x1 = σ 0 * x1 := by
    have := P.aff 0 (by omega) x1 ⟨c01.le, le_rfl⟩
    have h0 : u (c 0) = 0 := by rw [hc0]; exact hu0
    rw [this, h0, hc0]; ring
  have e2 : u x2 = u x1 + σ 1 * (x2 - x1) := P.aff 1 (by omega) x2 ⟨c12.le, le_rfl⟩
  have e3 : u x3 = u x2 + σ 2 * (x3 - x2) := P.aff 2 (by omega) x3 ⟨c23.le, le_rfl⟩
  have u1pos : 0 < u x1 := by rw [e1]; positivity
  have u2pos : 0 < u x2 := by rw [e2]; nlinarith
  have d31 : 0 < u x3 - u x1 := by rw [e3, e2]; nlinarith
  set π := (x2 - x1) / (x3 - x1) with hπ
  have hπ0 : 0 < π := div_pos (by linarith) x31
  have h1π : 1 - π = (x3 - x2) / (x3 - x1) := by rw [hπ]; field_simp; ring
  have h1πpos : 0 < 1 - π := by rw [h1π]; exact div_pos (by linarith) x31
  set D := max (σ 1 / σ 0) (σ 2 * x2 / u x2) with hD
  set ψ := (u x3 - u x2) / (u x3 - u x1) with hψ
  have hψ' : ψ = σ 2 * (x3 - x2) / (u x3 - u x1) := by rw [hψ, e3]; ring_nf
  -- f(0) > 0
  set A := σ 1 * σ 2 * (x3 - x1) / (u x3 - u x1) with hA
  have hA1 : σ 1 < A := by
    rw [hA, lt_div_iff₀ d31]
    rw [e3, e2]; nlinarith [mul_pos s1 (mul_pos (sub_pos.2 h12) (sub_pos.2 c12))]
  have hA2 : σ 0 * σ 2 * x2 / u x2 < A := by
    rw [hA, div_lt_div_iff₀ u2pos d31]
    nlinarith [mul_lt_mul_of_pos_left hmain s2]
  have hDσ : D * σ 0 < A := by
    rcases max_cases (σ 1 / σ 0) (σ 2 * x2 / u x2) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [hD, e, div_mul_cancel₀ _ s0.ne']; exact hA1
    · rw [hD, e, mul_comm, ← mul_div_assoc]
      calc σ 0 * (σ 2 * x2) / u x2 = σ 0 * σ 2 * x2 / u x2 := by ring
        _ < A := hA2
  have hψπ : ψ / (1 - π) = σ 2 * (x3 - x1) / (u x3 - u x1) := by
    rw [hψ', h1π]; field_simp
  set f : ℝ → ℝ := fun t => ψ * σ 1 * x1 / (1 - π - t) - D * (u x1 + σ 1 * x1 * t / (1 - π - t)) with hf
  have hf0 : 0 < f 0 := by
    simp only [hf, sub_zero, mul_zero, zero_div, add_zero]
    have : ψ * σ 1 * x1 / (1 - π) = σ 1 * x1 * (ψ / (1 - π)) := by ring
    have h5 : σ 1 * x1 * (σ 2 * (x3 - x1) / (u x3 - u x1)) = x1 * A := by rw [hA]; ring
    rw [this, hψπ, h5, e1]
    nlinarith [mul_pos x1pos (sub_pos.2 hDσ)]
  have hfc : ContinuousAt f 0 := by
    have hd : ContinuousAt (fun t : ℝ => 1 - π - t) 0 := continuousAt_const.sub continuousAt_id
    have hne : (1 - π - 0 : ℝ) ≠ 0 := by simpa using h1πpos.ne'
    exact (continuousAt_const.div hd hne).sub (continuousAt_const.mul
      (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div hd hne)))
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.1 (hfc.eventually (lt_mem_nhds hf0))
  set t0 := min (min ((1 - π) / 2) ((x2 - x1) * (1 - π) / (2 * x2))) ε with ht0
  have x2pos : 0 < x2 := by linarith
  have t0pos : 0 < t0 := lt_min (lt_min (by positivity)
    (div_pos (mul_pos (by linarith) h1πpos) (by positivity))) hε
  refine ⟨t0, t0pos, fun t ht0' ht1 => ?_⟩
  have htπ : t < (1 - π) / 2 := lt_of_lt_of_le ht1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have htz : t < (x2 - x1) * (1 - π) / (2 * x2) :=
    lt_of_lt_of_le ht1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have htε : t < ε := lt_of_lt_of_le ht1 (min_le_right _ _)
  have e0 : 0 < 1 - π - t := by linarith
  set e := 1 - π - t with he
  set z := x1 * (1 - π) / e with hz
  have hze : z * e = x1 * (1 - π) := by rw [hz]; field_simp
  have hw : z - x1 = x1 * t / e := by
    rw [eq_div_iff e0.ne']
    nlinarith [hze]
  have hz1 : x1 < z := by
    have : 0 < x1 * t / e := by positivity
    linarith
  have hz2 : z < x2 := by
    rw [hz, div_lt_iff₀ e0]
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * x2)] at htz
    nlinarith
  have hsum : t + e + π = 1 := by rw [he]; ring
  have hv : IsVec 3 (v3 0 z x3) (v3 t e π) :=
    v3_isVec (by linarith) (by linarith) ht0'.le e0.le hπ0.le hsum
  refine ⟨hv, hz1, hz2, ?_, ?_⟩
  · rw [v3_mean]
    have : π * x3 = x2 - x1 + π * x1 := by
      rw [hπ]; field_simp; ring
    nlinarith [hze]
  · rw [v3_V hv u _ hsum]
    have hφ1 : phi (Set.Icc (c 0) (c 3)) u 1 = 1 := phi_one _ _
    have hφ0 : phi (Set.Icc (c 0) (c 3)) u 0 = 0 := phi_zero _ _
    rw [show e + π = 1 - t by rw [he]; ring, hφ1, hφ0, hu0, hφ]
    have ht1' : t < 1 := by linarith
    have hup := fam_phi_upper P hc0 hu0 h01 h12 ht0' ht1'
    set Ψ := phi (Set.Icc (c 0) (c 3)) u (1 - t) with hΨ
    have uz : u z = u x1 + σ 1 * (z - x1) := P.aff 1 (by omega) z ⟨hz1.le, hz2.le⟩
    have uzpos : 0 ≤ u z := by rw [uz]; nlinarith [mul_nonneg s1.le (sub_nonneg.2 hz1.le)]
    have hf_t : 0 < f t := hεf (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0']; exact htε)
    -- G ≥ ψ σ1 (z - x1) - t D u z
    have hΦπ : (u x2 - u x1) / (u x3 - u x1) = 1 - ψ := by
      have : (u x2 - u x1) / (u x3 - u x1) + ψ = 1 := by
        rw [hψ, ← add_div, div_eq_one_iff_eq d31.ne']; ring
      linarith
    rw [hΦπ]
    have hlow : t * D * u z ≥ (1 - Ψ) * u z := mul_le_mul_of_nonneg_right (by linarith) uzpos
    have e5 : u x3 - u x2 = ψ * (u x3 - u x1) := by rw [hψ]; field_simp
    have key : ψ * σ 1 * (z - x1) - t * D * u z = t * f t := by
      simp only [hf]
      rw [uz, hw]
      ring
    have hft : 0 < t * f t := mul_pos ht0' hf_t
    nlinarith [hlow, hft, key, e5]

/-- `rdu:wfam (b)`, last sentence: the strong form fails. -/
theorem wfam_b_not_strong {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2)
    (hφ : phi (Set.Icc (c 0) (c 3)) u ((c 2 - c 1) / (c 3 - c 1)) =
      (u (c 2) - u (c 1)) / (u (c 3) - u (c 1)))
    (hmain : σ 0 * c 2 * (u (c 3) - u (c 1)) < σ 1 * u (c 2) * (c 3 - c 1)) :
    ¬ StrongForm (Set.Icc (c 0) (c 3)) u := by
  intro hsf
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  obtain ⟨t0, ht0, H⟩ := wfam_b P hc0 hu0 h01 h12 hφ hmain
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
