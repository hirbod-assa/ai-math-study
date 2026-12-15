namespace LPB1

/-- Global slope bounds of `max3 2 1 4 15`: slopes lie in `[1,4]`. -/
lemma u2_slope {s t : ℝ} (hst : s ≤ t) : (t - s) ≤ u2 t - u2 s ∧ u2 t - u2 s ≤ 4 * (t - s) := by
  have Gt := max3_ge 2 1 4 15 t
  have Gs := max3_ge 2 1 4 15 s
  unfold u2
  constructor
  · rcases max3_cases 2 1 4 15 s with e | e | e <;> rw [e] <;> linarith [Gt.1, Gt.2.1, Gt.2.2]
  · rcases max3_cases 2 1 4 15 t with e | e | e <;> rw [e] <;> linarith [Gs.1, Gs.2.1, Gs.2.2]

lemma u2_id {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : u2 t = t := by
  have G := max3_ge 2 1 4 15 t
  rcases max3_cases 2 1 4 15 t with e | e | e <;> unfold u2 <;> rw [e] <;> linarith [G.1, G.2.1, G.2.2]

lemma u2_eight : u2 8 = 17 := by unfold u2 max3; norm_num [max_def]
lemma u2_zero : u2 0 = 0 := by unfold u2 max3; norm_num [max_def]

/-- `u_ε`: `u2` up to `8`, slope `ε` afterwards. -/
noncomputable def uE (ε : ℝ) : ℝ → ℝ := fun t => u2 (min t 8) + ε * max (t - 8) 0

lemma uE_le {ε t : ℝ} (h : t ≤ 8) : uE ε t = u2 t := by
  unfold uE; rw [min_eq_left h, max_eq_right (by linarith)]; ring

lemma uE_ge {ε t : ℝ} (h : 8 ≤ t) : uE ε t = 17 + ε * (t - 8) := by
  unfold uE; rw [min_eq_right h, max_eq_left (by linarith), u2_eight]

lemma uE_continuous (ε : ℝ) : Continuous (uE ε) := by
  unfold uE
  have : Continuous u2 := by unfold u2; exact max3_continuous _ _ _ _
  exact (this.comp (continuous_id.min continuous_const)).add
    (continuous_const.mul (continuous_id.sub continuous_const |>.max continuous_const))

/-- Slope bound from below by `ε` (for `ε ≤ 1`). -/
lemma uE_slope {ε : ℝ} (hε : ε ≤ 1) (h0 : 0 < ε) {s t : ℝ} (hst : s ≤ t) :
    ε * (t - s) ≤ uE ε t - uE ε s := by
  rcases le_total t 8 with ht | ht
  · rw [uE_le ht, uE_le (le_trans hst ht)]
    have := (u2_slope hst).1
    nlinarith
  · rcases le_total s 8 with hs | hs
    · rw [uE_ge ht, uE_le hs]
      have := (u2_slope hs).1
      rw [u2_eight] at this
      nlinarith
    · rw [uE_ge ht, uE_ge hs]; nlinarith

theorem whalf_aux1 : ∀ p ∈ Set.Ioo (0:ℝ) 1, phi (Set.Icc 0 8) u2 p ≤ p := by
  intro p hp
  have hI : IsInterval (Set.Icc (0:ℝ) 8) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u2 (Set.Icc (0:ℝ) 8) := u2_mono.strictMonoOn _
  have := phi_le_Rr hI.1 hu (y := 0) (x := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) hp.1 hp.2
  refine le_trans this (le_of_eq ?_)
  unfold Rr
  rw [u2_zero, show (0:ℝ) + p * (1 - 0) = p by ring, u2_id hp.1.le hp.2.le, u2_id (by norm_num) le_rfl]
  simp

theorem whalf_aux2 {p p' : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hpp : p < p') (hp' : p' < 1) :
    phi (Set.Icc 0 8) u2 p + (p' - p) / 4 ≤ phi (Set.Icc 0 8) u2 p' := by
  have hI : IsInterval (Set.Icc (0:ℝ) 8) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u2 (Set.Icc (0:ℝ) 8) := u2_mono.strictMonoOn _
  refine le_phi hI (lt_trans hp.1 hpp) hp' (fun y hy x hx hyx => ?_)
  have h1 := phi_le_Rr hI.1 hu hy hx hyx hp.1 hp.2
  have hD : 0 < x - y := sub_pos.2 hyx
  have hux : 0 < u2 x - u2 y := sub_pos.2 (u2_mono hyx)
  have hm : y + p * (x - y) ≤ y + p' * (x - y) := by nlinarith
  have sl := (u2_slope hm).1
  have sl2 := (u2_slope hyx.le).2
  have e : (y + p' * (x - y)) - (y + p * (x - y)) = (p' - p) * (x - y) := by ring
  rw [e] at sl
  have key : Rr u2 y x p + (p' - p) / 4 ≤ Rr u2 y x p' := by
    have hdiff : Rr u2 y x p' - Rr u2 y x p
        = (u2 (y + p' * (x - y)) - u2 (y + p * (x - y))) / (u2 x - u2 y) := by
      unfold Rr; ring
    have : (p' - p) / 4 ≤ (u2 (y + p' * (x - y)) - u2 (y + p * (x - y))) / (u2 x - u2 y) := by
      rw [div_le_div_iff₀ (by norm_num) hux]
      nlinarith [mul_pos (sub_pos.2 hpp) hD]
    linarith
  linarith

theorem whalf_phi {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1/4) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    phi (Set.Ici 0) (uE ε) p = phi (Set.Icc 0 8) u2 p := by
  have hI8 : IsInterval (Set.Icc (0:ℝ) 8) := IsInterval.Icc (by norm_num)
  have hIi : IsInterval (Set.Ici (0:ℝ)) :=
    ⟨Set.ordConnected_Ici, 0, Set.mem_Ici.2 le_rfl, 1, Set.mem_Ici.2 zero_le_one, by norm_num⟩
  have hu8 : StrictMonoOn u2 (Set.Icc (0:ℝ) 8) := u2_mono.strictMonoOn _
  have huE : StrictMonoOn (uE ε) (Set.Ici 0) := fun s hs t ht hst => by
    have := uE_slope (by linarith) h0 hst.le
    nlinarith
  have hp8 := whalf_aux1 p ⟨hp0, hp1⟩
  apply le_antisymm
  · refine le_phi hI8 hp0 hp1 (fun y hy x hx hyx => ?_)
    have := phi_le_Rr hIi.1 huE (y := y) (x := x) (Set.mem_Ici.2 hy.1) (Set.mem_Ici.2 (by linarith [hy.1, hyx])) hyx hp0 hp1
    refine le_trans this (le_of_eq ?_)
    have hm : y + p * (x - y) ≤ 8 := by nlinarith [hx.2, hy.1]
    unfold Rr
    rw [uE_le hm, uE_le hx.2, uE_le hy.2]
  · refine le_phi hIi hp0 hp1 (fun y hy x hx hyx => ?_)
    have hy0 : 0 ≤ y := hy
    have hD : 0 < x - y := sub_pos.2 hyx
    set m := y + p * (x - y) with hm
    have hmy : y < m := by nlinarith
    have hmx : m < x := by nlinarith
    have hdenpos : 0 < uE ε x - uE ε y := sub_pos.2 (huE hy hx hyx)
    by_cases hx8 : x ≤ 8
    · have := phi_le_Rr hI8.1 hu8 (y := y) (x := x) ⟨hy0, by linarith⟩ ⟨by linarith, hx8⟩ hyx hp0 hp1
      refine le_trans this (le_of_eq ?_)
      unfold Rr
      rw [← hm, uE_le (by linarith : m ≤ 8), uE_le hx8, uE_le (by linarith : y ≤ 8)]
    push Not at hx8
    by_cases hy8 : 8 ≤ y
    · -- linear with slope ε
      have : Rr (uE ε) y x p = p := by
        unfold Rr
        rw [← hm, uE_ge (by linarith : 8 ≤ m), uE_ge hy8, uE_ge hx8.le]
        have e1 : 17 + ε * (m - 8) - (17 + ε * (y - 8)) = ε * (p * (x - y)) := by rw [hm]; ring
        have e2 : 17 + ε * (x - 8) - (17 + ε * (y - 8)) = ε * (x - y) := by ring
        rw [e1, e2, mul_div_mul_left _ _ h0.ne', mul_div_cancel_right₀ _ hD.ne']
      rw [this]; exact hp8
    push Not at hy8
    by_cases hm8 : 8 ≤ m
    · -- R ≥ p
      have hs := uE_slope (by linarith) h0 hmy.le
      have hb : uE ε x - uE ε m = ε * (x - m) := by
        rw [uE_ge hx8.le, uE_ge hm8]; ring
      have hchi : chi 1 p ≤ Rr (uE ε) y x p := by
        refine chi_le_Rr (sub_pos.1 hdenpos) one_pos hp0 hp1 ?_
        rw [← hm, hb]
        have e1 : x - m = (1 - p) * (x - y) := by rw [hm]; ring
        have e2 : m - y = p * (x - y) := by rw [hm]; ring
        have := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 - p by linarith)
        rw [e2] at this
        rw [e1]
        nlinarith
      rw [chi_one] at hchi
      exact le_trans hp8 hchi
    push Not at hm8
    -- y < m < 8 < x
    set p' := (m - y) / (8 - y) with hp'
    have h8y : 0 < 8 - y := by linarith
    have hpp' : p < p' := by
      rw [hp', lt_div_iff₀ h8y]
      have : m - y = p * (x - y) := by rw [hm]; ring
      rw [this]; nlinarith
    have hp'1 : p' < 1 := by rw [hp', div_lt_one h8y]; linarith
    have hmeq : y + p' * (8 - y) = m := by rw [hp']; field_simp; ring
    have hphi' := phi_le_Rr hI8.1 hu8 (y := y) (x := 8) ⟨hy0, by linarith⟩ ⟨by norm_num, le_rfl⟩ hy8
      (lt_trans hp0 hpp') hp'1
    have hD8 : 0 < u2 8 - u2 y := sub_pos.2 (u2_mono hy8)
    have a_ge : phi (Set.Icc 0 8) u2 p' * (u2 8 - u2 y) ≤ u2 m - u2 y := by
      unfold Rr at hphi'
      rw [hmeq, le_div_iff₀ hD8] at hphi'
      exact hphi'
    have hD8y : (8 - y) ≤ u2 8 - u2 y := (u2_slope hy8.le).1
    have h2 := whalf_aux2 ⟨hp0, hp1⟩ hpp' hp'1
    have φnn : 0 ≤ phi (Set.Icc 0 8) u2 p := phi_nonneg hI8 hu8 hp0.le hp1.le
    have hxe : x - 8 = (8 - y) * (p' / p - 1) := by
      rw [hp']
      have : m - y = p * (x - y) := by rw [hm]; ring
      rw [this]; field_simp; ring
    have hpp1 : 0 < p' / p - 1 := by rw [sub_pos, one_lt_div hp0]; exact hpp'
    -- φ(p') ≥ φ(p) (1 + ε (p'/p - 1))
    have hfp : phi (Set.Icc 0 8) u2 p * (1 + ε * (p' / p - 1)) ≤ phi (Set.Icc 0 8) u2 p' := by
      have : ε * (p' / p - 1) * phi (Set.Icc 0 8) u2 p ≤ (p' - p) / 4 := by
        have e : (p' / p - 1) = (p' - p) / p := by field_simp
        rw [e]
        have : ε * phi (Set.Icc 0 8) u2 p ≤ p / 4 := by nlinarith
        calc ε * ((p' - p) / p) * phi (Set.Icc 0 8) u2 p = (ε * phi (Set.Icc 0 8) u2 p) * (p' - p) / p := by ring
        _ ≤ (p / 4) * (p' - p) / p := by
            apply div_le_div_of_nonneg_right _ hp0.le
            exact mul_le_mul_of_nonneg_right this (by linarith)
        _ = (p' - p) / 4 := by field_simp
      nlinarith
    -- the value
    have hux : uE ε x = 17 + ε * (x - 8) := uE_ge hx8.le
    have huy : uE ε y = u2 y := uE_le hy8.le
    have hum : uE ε m = u2 m := uE_le hm8.le
    have hden : uE ε x - uE ε y = (u2 8 - u2 y) + ε * (x - 8) := by rw [hux, huy, u2_eight]; ring
    have hnum : uE ε m - uE ε y = u2 m - u2 y := by rw [hum, huy]
    unfold Rr
    rw [← hm, hnum, hden, le_div_iff₀ (by rw [← hden]; exact hdenpos)]
    have hmul : (8 - y) * (p' / p - 1) ≤ (u2 8 - u2 y) * (p' / p - 1) :=
      mul_le_mul_of_nonneg_right hD8y hpp1.le
    rw [hxe]
    set φ := phi (Set.Icc 0 8) u2 p
    set D8 := u2 8 - u2 y
    have h3 : φ * (D8 + ε * ((8 - y) * (p' / p - 1))) ≤ φ * (D8 * (1 + ε * (p' / p - 1))) := by
      apply mul_le_mul_of_nonneg_left _ φnn
      nlinarith [mul_le_mul_of_nonneg_left hmul h0.le]
    calc φ * (D8 + ε * ((8 - y) * (p' / p - 1))) ≤ φ * (D8 * (1 + ε * (p' / p - 1))) := h3
    _ = (φ * (1 + ε * (p' / p - 1))) * D8 := by ring
    _ ≤ phi (Set.Icc 0 8) u2 p' * D8 := mul_le_mul_of_nonneg_right hfp hD8.le
    _ ≤ u2 m - u2 y := a_ge


lemma gap_congr_u (u u' h : ℝ → ℝ) (X : Lottery) (hsupp : ∀ x ∈ X.supp, u x = u' x)
    (hm : u X.mean = u' X.mean) : gap u h X = gap u' h X := by
  unfold gap V
  rw [hm]
  congr 1
  exact Finset.sum_congr rfl (fun x hx => by rw [hsupp x hx])

/-- **rdu:whalf**. -/
theorem whalf {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1/4) :
    StrictMonoOn (uE ε) (Set.Ici 0) ∧ ContinuousOn (uE ε) (Set.Ici 0) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 8, uE ε t = u2 t) ∧ (∀ t, 8 ≤ t → uE ε t = 17 + ε * (t - 8)) ∧
    ¬ ConvexOn ℝ (Set.Ici 0) (uE ε) ∧
    (∀ p ∈ Set.Ioo (0:ℝ) 1, phi (Set.Ici 0) (uE ε) p = phi (Set.Icc 0 8) u2 p) ∧
    ¬ StrongForm (Set.Ici 0) (uE ε) := by
  have hIi : IsInterval (Set.Ici (0:ℝ)) :=
    ⟨Set.ordConnected_Ici, 0, Set.mem_Ici.2 le_rfl, 1, Set.mem_Ici.2 zero_le_one, by norm_num⟩
  have huE : StrictMonoOn (uE ε) (Set.Ici 0) := fun s hs t ht hst => by
    have := uE_slope (by linarith) h0 hst.le
    nlinarith
  refine ⟨huE, (uE_continuous ε).continuousOn, fun t ht => uE_le ht.2, fun t ht => uE_ge ht, ?_,
    fun p hp => whalf_phi h0 h1 hp.1 hp.2, ?_⟩
  · intro hc
    have := hc.2 (x := 7) (y := 9) (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by norm_num))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show (1/2:ℝ) * 7 + 1/2 * 9 = 8 by norm_num, uE_le (by norm_num : (7:ℝ) ≤ 8),
      uE_ge (by norm_num : (9:ℝ) ≥ 8), uE_le (by norm_num : (8:ℝ) ≤ 8), u2_eight] at this
    have h7 : u2 7 = 13 := by unfold u2 max3; norm_num [max_def]
    rw [h7] at this
    nlinarith
  · intro hsf
    obtain ⟨_, _, _, _, _, _, hw, _, _, _, hle, _, hin, _, _, _, _, _, hpos, _, _⟩ := wcex2
    have hphi : ∀ p ∈ Set.Icc (0:ℝ) 1, h2 p ≤ phi (Set.Ici 0) (uE ε) p := by
      intro p hp
      rcases eq_or_lt_of_le hp.1 with e | p0
      · rw [← e, phi_zero, hw.2.1]
      rcases eq_or_lt_of_le hp.2 with e | p1
      · rw [e, phi_one, hw.2.2.1]
      rw [whalf_phi h0 h1 p0 p1]; exact hle p hp
    have := (hsf h2 hw).2 hphi X2 (fun v hv => Set.mem_Ici.2 (hin v hv).1)
    have hmean := mean_mem_Icc X2 hin
    have : gap (uE ε) h2 X2 = gap u2 h2 X2 :=
      gap_congr_u _ _ _ _ (fun x hx => uE_le (hin x hx).2) (uE_le hmean.2)
    linarith

end LPB1
