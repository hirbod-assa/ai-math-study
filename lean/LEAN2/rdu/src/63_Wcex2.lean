namespace LPB1

noncomputable def u2 : ℝ → ℝ := max3 2 1 4 15
noncomputable def h2 : ℝ → ℝ := step3 (6/7) (23/25) (89/119) (299/355)

lemma u2_mono : StrictMono u2 := max3_strictMono (by norm_num) (by norm_num)

lemma u2_pieces : (∀ t ∈ Set.Icc (0:ℝ) 1, u2 t = t) ∧
    (∀ t ∈ Set.Icc (1:ℝ) 7, u2 t = 2 * t - 1) ∧
    (∀ t ∈ Set.Icc (7:ℝ) 8, u2 t = 4 * t - 15) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;> obtain ⟨a, b⟩ := ht <;>
    have G := max3_ge 2 1 4 15 t <;>
    rcases max3_cases 2 1 4 15 t with e | e | e <;> unfold u2 <;>
    linarith [G.1, G.2.1, G.2.2]

lemma u2_bound_a (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 8) :
    u2 y + (89/119) * (u2 x - u2 y) ≤ u2 (y + (6/7) * (x - y)) := by
  unfold u2
  have Z := max3_ge 2 1 4 15 (y + (6/7) * (x - y))
  have Y := max3_ge 2 1 4 15 y
  have X := max3_ge 2 1 4 15 x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases 2 1 4 15 y with ey | ey | ey <;>
  rcases max3_cases 2 1 4 15 x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma u2_phi_a : phi (Set.Icc 0 8) u2 (6/7) = (89/119) := by
  have hI : IsInterval (Set.Icc 0 8) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u2 (Set.Icc 0 8) := u2_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := 0) (x := 8)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr u2 max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (u2_mono hyx))]
    have := u2_bound_a y x hy.1 hyx hx.2
    linarith

lemma u2_bound_b (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 8) :
    u2 y + (299/355) * (u2 x - u2 y) ≤ u2 (y + (23/25) * (x - y)) := by
  unfold u2
  have Z := max3_ge 2 1 4 15 (y + (23/25) * (x - y))
  have Y := max3_ge 2 1 4 15 y
  have X := max3_ge 2 1 4 15 x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases 2 1 4 15 y with ey | ey | ey <;>
  rcases max3_cases 2 1 4 15 x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma u2_phi_b : phi (Set.Icc 0 8) u2 (23/25) = (299/355) := by
  have hI : IsInterval (Set.Icc 0 8) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u2 (Set.Icc 0 8) := u2_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := 0) (x := (175/23))
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr u2 max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (u2_mono hyx))]
    have := u2_bound_b y x hy.1 hyx hx.2
    linarith

lemma X2_vec : IsVec 3 (v3 0 (8/3) 8) (v3 (2/25) (11/175) (6/7)) :=
  v3_isVec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The lottery of the statement: values `0, (8/3), 8` with probabilities `(2/25), (11/175), (6/7)`. -/
noncomputable def X2 : Lottery := ofVec 3 (v3 0 (8/3) 8) (v3 (2/25) (11/175) (6/7)) X2_vec

theorem wcex2 :
    -- the utility: continuous, strictly increasing, convex, piecewise linear with the stated knots
    IsUtility 0 8 u2 ∧ ConvexOn ℝ Set.univ u2 ∧
    (u2 0 = 0 ∧ u2 1 = 1 ∧ u2 7 = 13 ∧ u2 8 = 17) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, u2 t = t) ∧
    (∀ t ∈ Set.Icc (1:ℝ) 7, u2 t = 2 * t - 1) ∧
    (∀ t ∈ Set.Icc (7:ℝ) 8, u2 t = 4 * t - 15) ∧
    -- the weighting
    IsWeighting h2 ∧ (∀ s, ContinuousWithinAt h2 (Set.Ici s) s) ∧
    -- the binary bound
    phi (Set.Icc 0 8) u2 (6/7) = (89/119) ∧ phi (Set.Icc 0 8) u2 (23/25) = (299/355) ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, h2 p ≤ phi (Set.Icc 0 8) u2 p) ∧ kWRA 2 0 8 u2 h2 ∧
    -- the lottery
    X2.InI 0 8 ∧ X2.supp.card ≤ 3 ∧ X2.mean = (3688/525) ∧ V u2 h2 X2 = (1663163/126735) ∧
    gap u2 h2 X2 = (5092/211225) ∧ gap u2 (phi (Set.Icc 0 8) u2) X2 = (5092/211225) ∧ 0 < gap u2 h2 X2 ∧
    -- conclusions
    ¬ WRA 0 8 u2 h2 ∧ ¬ StrongForm (Set.Icc 0 8) u2 := by
  have hI : IsInterval (Set.Icc 0 8) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u2 (Set.Icc 0 8) := u2_mono.strictMonoOn _
  have hw : IsWeighting h2 :=
    step3_isWeighting (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ea := u2_phi_a
  have eb := u2_phi_b
  have hle : ∀ p ∈ Set.Icc (0:ℝ) 1, h2 p ≤ phi (Set.Icc 0 8) u2 p :=
    step3_le_phi hI hu (by norm_num) (by norm_num) (by norm_num) ea eb
  have hbin : kWRA 2 0 8 u2 h2 := (two_WRA_iff hI hu hw).2 hle
  have hin : X2.InI 0 8 := v3_in X2_vec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hmean : X2.mean = (3688/525) := by
    unfold X2; rw [v3_mean]; norm_num
  have hVg : ∀ g : ℝ → ℝ, g 0 = 0 → g 1 = 1 → g (6/7) = (89/119) → g (23/25) = (299/355) →
      V u2 g X2 = (1663163/126735) := by
    intro g g0 g1 ga gb
    unfold X2
    rw [v3_V X2_vec _ _ (by norm_num)]
    have e1 : ((11/175):ℝ) + (6/7) = (23/25) := by norm_num
    have e2 : ((6/7):ℝ) = (6/7) := by norm_num
    rw [e1, show g (6/7) = (89/119) by rw [e2]; exact ga, g0, g1, gb]
    unfold u2 max3
    norm_num [max_def]
  have ha : h2 (6/7) = (89/119) := by unfold h2 step3; norm_num
  have hb : h2 (23/25) = (299/355) := by unfold h2 step3; norm_num
  have hV : V u2 h2 X2 = (1663163/126735) := hVg _ hw.2.1 hw.2.2.1 ha hb
  have hum : u2 (3688/525) = (6877/525) := by unfold u2 max3; norm_num [max_def]
  have hgap : gap u2 h2 X2 = (5092/211225) := by
    unfold gap; rw [hV, hmean, hum]; norm_num
  have hgphi : gap u2 (phi (Set.Icc 0 8) u2) X2 = (5092/211225) := by
    unfold gap
    rw [hVg _ (phi_zero _ _) (phi_one _ _) ea eb, hmean, hum]; norm_num
  have hpos : 0 < gap u2 h2 X2 := by rw [hgap]; norm_num
  have hnot : ¬ WRA 0 8 u2 h2 := fun H => absurd (H X2 hin) (not_le.2 hpos)
  refine ⟨⟨(max3_continuous _ _ _ _).continuousOn, hu⟩, max3_convex _ _ _ _, ?_,
    u2_pieces.1, u2_pieces.2.1, u2_pieces.2.2, hw, step3_rightCont, ea, eb, hle, hbin, hin,
    v3_card X2_vec, hmean, hV, hgap, hgphi, hpos, hnot, fun H => ?_⟩
  · unfold u2 max3
    norm_num [max_def]
  · exact hnot ((H _ hw).2 hle)

noncomputable def u3 : ℝ → ℝ := max3 3 36 11 460
noncomputable def h3 : ℝ → ℝ := step3 (33/40) (19/20) (9/16) (2337/2920)

lemma u3_mono : StrictMono u3 := max3_strictMono (by norm_num) (by norm_num)

lemma u3_pieces : (∀ t ∈ Set.Icc (0:ℝ) 18, u3 t = t) ∧
    (∀ t ∈ Set.Icc (18:ℝ) 53, u3 t = 3 * t - 36) ∧
    (∀ t ∈ Set.Icc (53:ℝ) 60, u3 t = 11 * t - 460) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;> obtain ⟨a, b⟩ := ht <;>
    have G := max3_ge 3 36 11 460 t <;>
    rcases max3_cases 3 36 11 460 t with e | e | e <;> unfold u3 <;>
    linarith [G.1, G.2.1, G.2.2]

lemma u3_bound_a (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 60) :
    u3 y + (9/16) * (u3 x - u3 y) ≤ u3 (y + (33/40) * (x - y)) := by
  unfold u3
  have Z := max3_ge 3 36 11 460 (y + (33/40) * (x - y))
  have Y := max3_ge 3 36 11 460 y
  have X := max3_ge 3 36 11 460 x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases 3 36 11 460 y with ey | ey | ey <;>
  rcases max3_cases 3 36 11 460 x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma u3_phi_a : phi (Set.Icc 0 60) u3 (33/40) = (9/16) := by
  have hI : IsInterval (Set.Icc 0 60) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u3 (Set.Icc 0 60) := u3_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := 0) (x := 60)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr u3 max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (u3_mono hyx))]
    have := u3_bound_a y x hy.1 hyx hx.2
    linarith

lemma u3_bound_b (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 60) :
    u3 y + (2337/2920) * (u3 x - u3 y) ≤ u3 (y + (19/20) * (x - y)) := by
  unfold u3
  have Z := max3_ge 3 36 11 460 (y + (19/20) * (x - y))
  have Y := max3_ge 3 36 11 460 y
  have X := max3_ge 3 36 11 460 x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases 3 36 11 460 y with ey | ey | ey <;>
  rcases max3_cases 3 36 11 460 x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma u3_phi_b : phi (Set.Icc 0 60) u3 (19/20) = (2337/2920) := by
  have hI : IsInterval (Set.Icc 0 60) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u3 (Set.Icc 0 60) := u3_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := 0) (x := (1060/19))
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr u3 max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (u3_mono hyx))]
    have := u3_bound_b y x hy.1 hyx hx.2
    linarith

lemma X3_vec : IsVec 3 (v3 0 28 60) (v3 (1/20) (1/8) (33/40)) :=
  v3_isVec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The lottery of the statement: values `0, 28, 60` with probabilities `(1/20), (1/8), (33/40)`. -/
noncomputable def X3 : Lottery := ofVec 3 (v3 0 28 60) (v3 (1/20) (1/8) (33/40)) X3_vec

theorem wcex3 :
    -- the utility: continuous, strictly increasing, convex, piecewise linear with the stated knots
    IsUtility 0 60 u3 ∧ ConvexOn ℝ Set.univ u3 ∧
    (u3 0 = 0 ∧ u3 18 = 18 ∧ u3 53 = 123 ∧ u3 60 = 200) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 18, u3 t = t) ∧
    (∀ t ∈ Set.Icc (18:ℝ) 53, u3 t = 3 * t - 36) ∧
    (∀ t ∈ Set.Icc (53:ℝ) 60, u3 t = 11 * t - 460) ∧
    -- the weighting
    IsWeighting h3 ∧ (∀ s, ContinuousWithinAt h3 (Set.Ici s) s) ∧
    -- the binary bound
    phi (Set.Icc 0 60) u3 (33/40) = (9/16) ∧ phi (Set.Icc 0 60) u3 (19/20) = (2337/2920) ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, h3 p ≤ phi (Set.Icc 0 60) u3 p) ∧ kWRA 2 0 60 u3 h3 ∧
    -- the lottery
    X3.InI 0 60 ∧ X3.supp.card ≤ 3 ∧ X3.mean = 53 ∧ V u3 h3 X3 = (90459/730) ∧
    gap u3 h3 X3 = (669/730) ∧ gap u3 (phi (Set.Icc 0 60) u3) X3 = (669/730) ∧ 0 < gap u3 h3 X3 ∧
    -- conclusions
    ¬ WRA 0 60 u3 h3 ∧ ¬ StrongForm (Set.Icc 0 60) u3 := by
  have hI : IsInterval (Set.Icc 0 60) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u3 (Set.Icc 0 60) := u3_mono.strictMonoOn _
  have hw : IsWeighting h3 :=
    step3_isWeighting (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ea := u3_phi_a
  have eb := u3_phi_b
  have hle : ∀ p ∈ Set.Icc (0:ℝ) 1, h3 p ≤ phi (Set.Icc 0 60) u3 p :=
    step3_le_phi hI hu (by norm_num) (by norm_num) (by norm_num) ea eb
  have hbin : kWRA 2 0 60 u3 h3 := (two_WRA_iff hI hu hw).2 hle
  have hin : X3.InI 0 60 := v3_in X3_vec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hmean : X3.mean = 53 := by
    unfold X3; rw [v3_mean]; norm_num
  have hVg : ∀ g : ℝ → ℝ, g 0 = 0 → g 1 = 1 → g (33/40) = (9/16) → g (19/20) = (2337/2920) →
      V u3 g X3 = (90459/730) := by
    intro g g0 g1 ga gb
    unfold X3
    rw [v3_V X3_vec _ _ (by norm_num)]
    have e1 : ((1/8):ℝ) + (33/40) = (19/20) := by norm_num
    have e2 : ((33/40):ℝ) = (33/40) := by norm_num
    rw [e1, show g (33/40) = (9/16) by rw [e2]; exact ga, g0, g1, gb]
    unfold u3 max3
    norm_num [max_def]
  have ha : h3 (33/40) = (9/16) := by unfold h3 step3; norm_num
  have hb : h3 (19/20) = (2337/2920) := by unfold h3 step3; norm_num
  have hV : V u3 h3 X3 = (90459/730) := hVg _ hw.2.1 hw.2.2.1 ha hb
  have hum : u3 53 = 123 := by unfold u3 max3; norm_num [max_def]
  have hgap : gap u3 h3 X3 = (669/730) := by
    unfold gap; rw [hV, hmean, hum]; norm_num
  have hgphi : gap u3 (phi (Set.Icc 0 60) u3) X3 = (669/730) := by
    unfold gap
    rw [hVg _ (phi_zero _ _) (phi_one _ _) ea eb, hmean, hum]; norm_num
  have hpos : 0 < gap u3 h3 X3 := by rw [hgap]; norm_num
  have hnot : ¬ WRA 0 60 u3 h3 := fun H => absurd (H X3 hin) (not_le.2 hpos)
  refine ⟨⟨(max3_continuous _ _ _ _).continuousOn, hu⟩, max3_convex _ _ _ _, ?_,
    u3_pieces.1, u3_pieces.2.1, u3_pieces.2.2, hw, step3_rightCont, ea, eb, hle, hbin, hin,
    v3_card X3_vec, hmean, hV, hgap, hgphi, hpos, hnot, fun H => ?_⟩
  · unfold u3 max3
    norm_num [max_def]
  · exact hnot ((H _ hw).2 hle)

end LPB1
