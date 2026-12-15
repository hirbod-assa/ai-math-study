namespace LPB1

noncomputable def u1 : ℝ → ℝ := max3 3 2 6 17
noncomputable def h1 : ℝ → ℝ := step3 (1/10) (1/5) (5/167) (1/13)

lemma u1_mono : StrictMono u1 := max3_strictMono (by norm_num) (by norm_num)

lemma u1_pieces : (∀ t ∈ Set.Icc (0:ℝ) 1, u1 t = t) ∧
    (∀ t ∈ Set.Icc (1:ℝ) 5, u1 t = 3 * t - 2) ∧
    (∀ t ∈ Set.Icc (5:ℝ) 6, u1 t = 6 * t - 17) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;> obtain ⟨a, b⟩ := ht <;>
    have G := max3_ge 3 2 6 17 t <;>
    rcases max3_cases 3 2 6 17 t with e | e | e <;> unfold u1 <;>
    linarith [G.1, G.2.1, G.2.2]

lemma u1_bound_a (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 6) :
    u1 y + (5/167) * (u1 x - u1 y) ≤ u1 (y + (1/10) * (x - y)) := by
  unfold u1
  have Z := max3_ge 3 2 6 17 (y + (1/10) * (x - y))
  have Y := max3_ge 3 2 6 17 y
  have X := max3_ge 3 2 6 17 x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases 3 2 6 17 y with ey | ey | ey <;>
  rcases max3_cases 3 2 6 17 x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma u1_phi_a : phi (Set.Icc 0 6) u1 (1/10) = (5/167) := by
  have hI : IsInterval (Set.Icc 0 6) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u1 (Set.Icc 0 6) := u1_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := (4/9)) (x := 6)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr u1 max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (u1_mono hyx))]
    have := u1_bound_a y x hy.1 hyx hx.2
    linarith

lemma u1_bound_b (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 6) :
    u1 y + (1/13) * (u1 x - u1 y) ≤ u1 (y + (1/5) * (x - y)) := by
  unfold u1
  have Z := max3_ge 3 2 6 17 (y + (1/5) * (x - y))
  have Y := max3_ge 3 2 6 17 y
  have X := max3_ge 3 2 6 17 x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases 3 2 6 17 y with ey | ey | ey <;>
  rcases max3_cases 3 2 6 17 x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma u1_phi_b : phi (Set.Icc 0 6) u1 (1/5) = (1/13) := by
  have hI : IsInterval (Set.Icc 0 6) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u1 (Set.Icc 0 6) := u1_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := 0) (x := 5)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr u1 max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (u1_mono hyx))]
    have := u1_bound_b y x hy.1 hyx hx.2
    linarith

lemma X1_vec : IsVec 3 (v3 0 4 6) (v3 (4/5) (1/10) (1/10)) :=
  v3_isVec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The lottery of the statement: values `0, 4, 6` with probabilities `(4/5), (1/10), (1/10)`. -/
noncomputable def X1 : Lottery := ofVec 3 (v3 0 4 6) (v3 (4/5) (1/10) (1/10)) X1_vec

theorem wcex1 :
    -- the utility: continuous, strictly increasing, convex, piecewise linear with the stated knots
    IsUtility 0 6 u1 ∧ ConvexOn ℝ Set.univ u1 ∧
    (u1 0 = 0 ∧ u1 1 = 1 ∧ u1 5 = 13 ∧ u1 6 = 19) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, u1 t = t) ∧
    (∀ t ∈ Set.Icc (1:ℝ) 5, u1 t = 3 * t - 2) ∧
    (∀ t ∈ Set.Icc (5:ℝ) 6, u1 t = 6 * t - 17) ∧
    -- the weighting
    IsWeighting h1 ∧ (∀ s, ContinuousWithinAt h1 (Set.Ici s) s) ∧
    -- the binary bound
    phi (Set.Icc 0 6) u1 (1/10) = (5/167) ∧ phi (Set.Icc 0 6) u1 (1/5) = (1/13) ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, h1 p ≤ phi (Set.Icc 0 6) u1 p) ∧ kWRA 2 0 6 u1 h1 ∧
    -- the lottery
    X1.InI 0 6 ∧ X1.supp.card ≤ 3 ∧ X1.mean = 1 ∧ V u1 h1 X1 = (2255/2171) ∧
    gap u1 h1 X1 = (84/2171) ∧ gap u1 (phi (Set.Icc 0 6) u1) X1 = (84/2171) ∧ 0 < gap u1 h1 X1 ∧
    -- conclusions
    ¬ WRA 0 6 u1 h1 ∧ ¬ StrongForm (Set.Icc 0 6) u1 := by
  have hI : IsInterval (Set.Icc 0 6) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u1 (Set.Icc 0 6) := u1_mono.strictMonoOn _
  have hw : IsWeighting h1 :=
    step3_isWeighting (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ea := u1_phi_a
  have eb := u1_phi_b
  have hle : ∀ p ∈ Set.Icc (0:ℝ) 1, h1 p ≤ phi (Set.Icc 0 6) u1 p :=
    step3_le_phi hI hu (by norm_num) (by norm_num) (by norm_num) ea eb
  have hbin : kWRA 2 0 6 u1 h1 := (two_WRA_iff hI hu hw).2 hle
  have hin : X1.InI 0 6 := v3_in X1_vec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hmean : X1.mean = 1 := by
    unfold X1; rw [v3_mean]; norm_num
  have hVg : ∀ g : ℝ → ℝ, g 0 = 0 → g 1 = 1 → g (1/10) = (5/167) → g (1/5) = (1/13) →
      V u1 g X1 = (2255/2171) := by
    intro g g0 g1 ga gb
    unfold X1
    rw [v3_V X1_vec _ _ (by norm_num)]
    have e1 : ((1/10):ℝ) + (1/10) = (1/5) := by norm_num
    have e2 : ((1/10):ℝ) = (1/10) := by norm_num
    rw [e1, show g (1/10) = (5/167) by rw [e2]; exact ga, g0, g1, gb]
    unfold u1 max3
    norm_num [max_def]
  have ha : h1 (1/10) = (5/167) := by unfold h1 step3; norm_num
  have hb : h1 (1/5) = (1/13) := by unfold h1 step3; norm_num
  have hV : V u1 h1 X1 = (2255/2171) := hVg _ hw.2.1 hw.2.2.1 ha hb
  have hum : u1 1 = 1 := by unfold u1 max3; norm_num [max_def]
  have hgap : gap u1 h1 X1 = (84/2171) := by
    unfold gap; rw [hV, hmean, hum]; norm_num
  have hgphi : gap u1 (phi (Set.Icc 0 6) u1) X1 = (84/2171) := by
    unfold gap
    rw [hVg _ (phi_zero _ _) (phi_one _ _) ea eb, hmean, hum]; norm_num
  have hpos : 0 < gap u1 h1 X1 := by rw [hgap]; norm_num
  have hnot : ¬ WRA 0 6 u1 h1 := fun H => absurd (H X1 hin) (not_le.2 hpos)
  refine ⟨⟨(max3_continuous _ _ _ _).continuousOn, hu⟩, max3_convex _ _ _ _, ?_,
    u1_pieces.1, u1_pieces.2.1, u1_pieces.2.2, hw, step3_rightCont, ea, eb, hle, hbin, hin,
    v3_card X1_vec, hmean, hV, hgap, hgphi, hpos, hnot, fun H => ?_⟩
  · unfold u1 max3
    norm_num [max_def]
  · exact hnot ((H _ hw).2 hle)

end LPB1
