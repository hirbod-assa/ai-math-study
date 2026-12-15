namespace LPB1

/-- `smoothing_general` with the piecewise-linearity clause for step weightings. -/
theorem smoothing_general_PL (a b m M : ℝ) (u : ℝ → ℝ) (hB : BiLip a b m M u)
    (h : ℝ → ℝ) (hw : IsWeighting h) (τ : ℝ) (hτ : τ ∈ Set.Ico (0:ℝ) 1)
    (hconst : ∀ s ∈ Set.Ico τ 1, h s = h τ) (k : ℕ) (hk : kWRA k a b u h)
    (hnot : ¬ WRA a b u h)
    (J : ℕ) (τs γs : ℕ → ℝ) (hτs : ∀ j < J, 0 < τs j ∧ τs j ≤ 1)
    (hstep : ∀ s ∈ Set.Icc (0:ℝ) 1, h s = ∑ j ∈ Finset.range J, if τs j ≤ s then γs j else 0) :
    ∃ h' : ℝ → ℝ, ContinuousOn h' (Set.Icc 0 1) ∧ StrictMonoOn h' (Set.Icc 0 1) ∧
      IsWeighting h' ∧ kWRA k a b u h' ∧ ¬ WRA a b u h' ∧ PLon01 h' := by
  classical
  -- the violating lottery
  unfold WRA at hnot
  push Not at hnot
  obtain ⟨X₀, hX₀, hgap₀⟩ := hnot
  set Δ := gap u h X₀ with hΔ
  set D := X₀.top - X₀.bot with hD
  have hD0 : 0 ≤ D := by have := X₀.bot_le X₀.top_mem; linarith
  set S₂ := X₀.Sgt X₀.bot with hS₂
  have hpb : X₀.p X₀.bot = 1 - S₂ := by
    have := X₀.S_sub_Sgt X₀.bot_mem
    rw [X₀.S_eq_one_of_le (fun x hx => X₀.bot_le hx)] at this
    linarith
  have hpb0 : 0 < X₀.p X₀.bot := X₀.pos _ X₀.bot_mem
  -- constants
  have hm := hB.1
  have hM : 0 < M := lt_of_lt_of_le hB.1 hB.2.1
  set lam := m / M with hlam
  have hl0 : 0 < lam := div_pos hm hM
  set c₀ := h τ with hc₀
  have hc₀mem : c₀ ∈ Set.Icc (0:ℝ) 1 := hw.2.2.2 ⟨hτ.1, hτ.2.le⟩
  set γ := 1 - c₀ with hγ
  have hγ0 : 0 ≤ γ := by linarith [hc₀mem.2]
  set η₁ := if γ = 0 then (1 - τ) / 2 else min (lam * γ) ((1 - τ) / 2) with hη₁
  have hτ1 : 0 < 1 - τ := by linarith [hτ.2]
  have hη₁pos : 0 < η₁ := by
    simp only [hη₁]; split_ifs with hg
    · linarith
    · exact lt_min (mul_pos hl0 (lt_of_le_of_ne hγ0 (Ne.symm hg))) (by linarith)
  have hη₁le : η₁ ≤ (1 - τ) / 2 := by
    simp only [hη₁]; split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  set θ := 1 - η₁ with hθ
  have hθτ : τ < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hθ0 : 0 ≤ θ := by linarith [hτ.1]
  set L := γ / η₁ with hL
  have hL0 : 0 ≤ L := div_nonneg hγ0 hη₁pos.le
  have hLη : L * η₁ = γ := by rw [hL]; field_simp
  have hhθ : h θ = c₀ := hconst θ ⟨hθτ.le, hθ1⟩
  -- parameters η, δ
  set ε := Δ / (4 * M * (D + 1)) with hε
  have hε0 : 0 < ε := div_pos hgap₀ (by positivity)
  set η := min (θ - τ) (min ((1 - S₂) / 2) ε) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) hε0)
  have hηθ : η ≤ θ - τ := min_le_left _ _
  have hηS : η ≤ (1 - S₂) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hηε : η ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _)
  set δ := min (1 / 2) ε with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) hε0
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδε : δ ≤ ε := min_le_right _ _
  -- the weightings
  set R : ℝ → ℝ := fun s => 1 - L * (1 - s) with hR
  set A : ℝ → ℝ := avg (ext01 h) η with hA
  set hη : ℝ → ℝ := fun s => A (min s θ) + (R (max s θ) - c₀) with hηfun
  set ht : ℝ → ℝ := fun s => if s ≤ θ then h s else 1 - L * (1 - s) with hht
  set h' : ℝ → ℝ := fun s => (1 - δ) * hη s + δ * hc lam s with hh'
  have hEmono := ext01_mono hw
  have hRθ : R θ = c₀ := by simp only [hR, hθ]; rw [show 1 - (1 - η₁) = η₁ by ring, hLη, hγ]; ring
  have hR1 : R 1 = 1 := by simp only [hR]; ring
  have hRmono : Monotone R := fun x y hxy => by simp only [hR]; nlinarith
  have hAθ : A θ = c₀ := by
    apply le_antisymm
    · calc A θ ≤ ext01 h θ := avg_le _ hEmono hη0 θ
        _ = c₀ := by rw [ext01_eq ⟨hθ0, hθ1.le⟩, hhθ]
    · calc c₀ = ext01 h (θ - η) := by
            rw [ext01_eq ⟨by linarith [hτ.1], by linarith⟩, hconst _ ⟨by linarith, by linarith⟩]
        _ ≤ A θ := le_avg _ hEmono hη0 θ
  have hηlow : ∀ s, s ≤ θ → hη s = A s := by
    intro s hs; simp only [hηfun]; rw [min_eq_left hs, max_eq_right hs, hRθ]; ring
  have hηhigh : ∀ s, θ ≤ s → hη s = R s := by
    intro s hs; simp only [hηfun]; rw [min_eq_right hs, max_eq_left hs, hAθ]; ring
  have hηcont : Continuous hη := by
    have hAc : Continuous A := avg_continuous _ hEmono η
    have hRc : Continuous R := by simp only [hR]; fun_prop
    exact (hAc.comp (continuous_id.min continuous_const)).add
      ((hRc.comp (continuous_id.max continuous_const)).sub continuous_const)
  have hηmono : Monotone hη := by
    intro x y hxy
    simp only [hηfun]
    have h1 := avg_mono _ hEmono hη0 (min_le_min_right θ hxy)
    have h2 := hRmono (max_le_max_right θ hxy)
    linarith
  have hη0' : hη 0 = 0 := by
    rw [hηlow 0 hθ0]
    apply le_antisymm
    · calc A 0 ≤ ext01 h 0 := avg_le _ hEmono hη0 0
        _ = 0 := by rw [ext01_eq ⟨le_rfl, zero_le_one⟩, hw.2.1]
    · calc (0:ℝ) = ext01 h (0 - η) := by simp only [ext01]; rw [if_pos (by linarith)]
        _ ≤ A 0 := le_avg _ hEmono hη0 0
  have hη1' : hη 1 = 1 := by rw [hηhigh 1 hθ1.le, hR1]
  -- h_η ≤ h̃ on [0,1]
  have hηle : ∀ s ∈ Set.Icc (0:ℝ) 1, hη s ≤ ht s := by
    intro s hs
    by_cases hsθ : s ≤ θ
    · rw [hηlow s hsθ]; simp only [hht]; rw [if_pos hsθ]
      calc A s ≤ ext01 h s := avg_le _ hEmono hη0 s
        _ = h s := ext01_eq hs
    · push Not at hsθ
      rw [hηhigh s hsθ.le]; simp only [hht]; rw [if_neg (not_le.2 hsθ)]
  -- shift property
  have hshift : ∀ s ∈ Set.Icc (0:ℝ) (1 - η), h s ≤ hη (s + η) := by
    intro s hs
    by_cases hsη : s + η ≤ θ
    · rw [hηlow _ hsη]
      calc h s = ext01 h (s + η - η) := by rw [add_sub_cancel_right, ext01_eq ⟨hs.1, by linarith [hs.2]⟩]
        _ ≤ A (s + η) := le_avg _ hEmono hη0 _
    · push Not at hsη
      rw [hηhigh _ hsη.le]
      have : h s ≤ c₀ := by
        by_cases hsθ : s ≤ θ
        · rw [← hhθ]; exact hw.1 ⟨hs.1, by linarith [hs.2]⟩ ⟨hθ0, hθ1.le⟩ hsθ
        · push Not at hsθ
          rw [hconst s ⟨by linarith, by linarith [hs.2]⟩]
      linarith [hRmono hsη.le, hRθ]
  -- k-WRA of h̃
  have hktilde : kWRA k a b u ht := by
    by_cases hg : γ = 0
    · have hL0' : L = 0 := by rw [hL, hg, zero_div]
      have hc1 : c₀ = 1 := by linarith
      intro X hX hcard
      have := hk X hX hcard
      have hV : V u ht X = V u h X := by
        apply V_congr_levels
        have key : ∀ s ∈ Set.Icc (0:ℝ) 1, ht s = h s := by
          intro s hs
          simp only [hht]
          split_ifs with h1
          · rfl
          · push Not at h1
            rw [hL0']
            rcases eq_or_lt_of_le hs.2 with h2 | h2
            · rw [h2, hw.2.2.1]; ring
            · rw [hconst s ⟨by linarith, h2⟩, hc1]; ring
        intro y _
        exact ⟨key _ (X.S_mem y), key _ (X.Sgt_mem y)⟩
      unfold gap at this ⊢
      rw [hV]; exact this
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hg)
      have hη₁' : η₁ ≤ lam * γ := by simp only [hη₁, if_neg hg]; exact min_le_left _ _
      apply ramp_kWRA a b m M u h hB hw k hk θ L hθ0 hθ1 hL0
      rw [hL, div_mul_eq_mul_div, le_div_iff₀ hη₁pos]
      calc M * η₁ ≤ M * (lam * γ) := mul_le_mul_of_nonneg_left hη₁' hM.le
        _ = γ * m := by rw [hlam]; field_simp
  -- basic facts on h_c
  have hl1 : lam ≤ 1 := (div_le_one hM).2 hB.2.1
  have hcmono : StrictMono (hc lam) := by
    intro x y hxy
    unfold hc
    apply max_lt
    · exact lt_max_of_lt_left (by nlinarith)
    · apply lt_max_of_lt_right
      have : (1 - y) / lam < (1 - x) / lam := div_lt_div_of_pos_right (by linarith) hl0
      linarith
  have hccont : Continuous (hc lam) := by unfold hc; fun_prop
  have hc0 : hc lam 0 = 0 := by
    rw [hc_eq_low hl0 hl1 (by positivity)]; ring
  have hc1 : hc lam 1 = 1 := by
    rw [hc_eq_high hl0 hl1 (by rw [div_le_one (by linarith)]; linarith)]; ring
  have hcnn : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ hc lam s := fun s hs =>
    le_trans (mul_nonneg hl0.le hs.1) (le_max_left _ _)
  -- h'
  have hh'0 : h' 0 = 0 := by simp only [hh']; rw [hη0', hc0]; ring
  have hh'1 : h' 1 = 1 := by simp only [hh']; rw [hη1', hc1]; ring
  have hh'strict : StrictMono h' := by
    intro x y hxy
    simp only [hh']
    have h1 := mul_le_mul_of_nonneg_left (hηmono hxy.le) (by linarith : (0:ℝ) ≤ 1 - δ)
    have h2 := mul_lt_mul_of_pos_left (hcmono hxy) hδ0
    linarith
  have hh'w : IsWeighting h' := by
    refine ⟨hh'strict.monotone.monotoneOn _, hh'0, hh'1, ?_⟩
    intro s hs
    exact ⟨hh'0 ▸ hh'strict.monotone hs.1, hh'1 ▸ hh'strict.monotone hs.2⟩
  refine ⟨h', ?_, hh'strict.strictMonoOn _, hh'w, ?_, ?_, ?_⟩
  · exact ((continuous_const.mul hηcont).add (continuous_const.mul hccont)).continuousOn
  · -- k-WRA of h'
    intro X hX hcard
    have hht0 : ht 0 = 0 := by simp only [hht]; rw [if_pos hθ0, hw.2.1]
    have hht1 : ht 1 = 1 := by simp only [hht]; rw [if_neg (not_le.2 hθ1)]; ring
    have h1 : gap u hη X ≤ 0 := by
      have hV := V_mono_h a b u hη ht X hX hB.mono hη0' hη1' hht0 hht1 hηle
      have := hktilde X hX hcard
      unfold gap at this ⊢; linarith
    have h2 : gap u (hc lam) X ≤ 0 := hc_WRA a b m M u hB X hX
    have := gap_affine u hη (hc lam) X δ
    rw [show (fun s => (1 - δ) * hη s + δ * hc lam s) = h' from rfl] at this
    rw [this]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) h1)
      (mul_nonpos_of_nonneg_of_nonpos hδ0.le h2)
  · -- not WRA
    intro hW
    have hηp : η < X₀.p X₀.bot := by rw [hpb]; linarith [X₀.Sgt_le_one X₀.bot]
    set Xη := shiftMass X₀ η hη0.le hηp with hXη
    have hXηI : Xη.InI a b := hX₀
    have hg := hW Xη hXηI
    -- V_{hη}(Xη) ≥ V_h(X₀)
    have hbot : Xη.bot = X₀.bot := rfl
    have hV1 : V u h X₀ ≤ V u hη Xη := by
      rw [V_layer u h X₀ hw.2.1 hw.2.2.1, V_layer u hη Xη hη0' hη1']
      show u X₀.bot + _ ≤ u X₀.bot + ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x),
        hη (Xη.S x) * (u x - u (X₀.prev x))
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      rw [shiftMass_S X₀ η hη0.le hηp hx'.2 hx'.1]
      have hpm := X₀.prev_mem_of_bot_lt hx'.2
      have hinc : 0 ≤ u x - u (X₀.prev x) :=
        sub_nonneg.2 (hB.mono (hX₀ _ hpm) (hX₀ _ hx'.1) (X₀.prev_le x))
      have hSx : X₀.S x ≤ S₂ := X₀.S_le_Sgt_of_lt hx'.2
      apply mul_le_mul_of_nonneg_right _ hinc
      exact hshift _ ⟨X₀.S_nonneg x, by linarith⟩
    have hV2 : u X₀.bot ≤ V u (hc lam) Xη := by
      rw [V_layer u (hc lam) Xη hc0 hc1]
      apply le_add_of_nonneg_right
      apply Finset.sum_nonneg
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      have hpm := Xη.prev_mem_of_bot_lt hx'.2
      exact mul_nonneg (hcnn _ (Xη.S_mem x))
        (sub_nonneg.2 (hB.mono (hXηI _ hpm) (hXηI _ hx'.1) (Xη.prev_le x)))
    have hV3 : V u h X₀ ≤ u X₀.top := by
      rw [V_layer u h X₀ hw.2.1 hw.2.2.1]
      have := X₀.sum_increments u
      have hle : ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x), h (X₀.S x) * (u x - u (X₀.prev x)) ≤
          ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x), (u x - u (X₀.prev x)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := Finset.mem_filter.1 hx
        have hpm := X₀.prev_mem_of_bot_lt hx'.2
        have hinc : 0 ≤ u x - u (X₀.prev x) :=
          sub_nonneg.2 (hB.mono (hX₀ _ hpm) (hX₀ _ hx'.1) (X₀.prev_le x))
        have := (hw.2.2.2 (X₀.S_mem x)).2
        exact mul_le_of_le_one_left hinc this
      linarith
    have hmeanη : Xη.mean = X₀.mean + η * D := shiftMass_mean X₀ η hη0.le hηp
    have hu1 := (hB.le_of_le (Xη.mean_mem hXηI) (X₀.mean_mem hX₀)
      (by rw [hmeanη]; linarith [mul_nonneg hη0.le hD0])).2
    have hu2 := (hB.le_of_le (hX₀ _ X₀.top_mem) (hX₀ _ X₀.bot_mem) (X₀.bot_le X₀.top_mem)).2
    have hVh' := V_affine u hη (hc lam) Xη δ
    rw [show (fun s => (1 - δ) * hη s + δ * hc lam s) = h' from rfl] at hVh'
    unfold gap at hg hΔ
    rw [hVh', hmeanη] at hg
    rw [hmeanη] at hu1
    -- final estimate
    have hMD : M * D * (δ + η) ≤ M * D * (2 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM.le hD0)
    have hεD : M * D * (2 * ε) < Δ := by
      rw [hε]
      have : M * D * (2 * (Δ / (4 * M * (D + 1)))) = Δ * (D / (2 * (D + 1))) := by
        field_simp; ring
      rw [this]
      have : D / (2 * (D + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      exact mul_lt_of_lt_one_right hgap₀ this
    have k1 : (1 - δ) * V u h X₀ ≤ (1 - δ) * V u hη Xη :=
      mul_le_mul_of_nonneg_left hV1 (by linarith)
    have k2 : δ * u X₀.bot ≤ δ * V u (hc lam) Xη := mul_le_mul_of_nonneg_left hV2 hδ0.le
    have k3 : δ * (V u h X₀ - u X₀.bot) ≤ δ * (M * D) :=
      mul_le_mul_of_nonneg_left (by rw [hD]; linarith) hδ0.le
    linarith
  · -- piecewise linearity
    have hAPL : PLon01 A := by
      refine PLon01.of_B ((Finset.range J).image τs ∪ (Finset.range J).image (fun j => τs j + η))
        (fun a' b' ha' hab' hb' hB => ?_)
      refine avg_step_affine h hw J τs γs hτs hstep hη0 a' b' hab' (fun j hj => ⟨?_, ?_⟩)
      · exact hB _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)))
      · exact hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)))
    have hηPL : PLon01 hη := by
      obtain ⟨BA, hBA⟩ := hAPL
      refine PLon01.of_B (insert θ BA) (fun a' b' ha' hab' hb' hB => ?_)
      have hθn : θ ∉ Set.Ioo a' b' := hB θ (Finset.mem_insert_self _ _)
      rcases le_or_gt b' θ with hb | ha
      · obtain ⟨α, β, e⟩ := hBA a' b' ha' hab' hb' (fun x hx => hB x (Finset.mem_insert_of_mem hx))
        exact ⟨α, β, fun t ht => by rw [hηlow t (le_trans ht.2 hb), e t ht]⟩
      · have hθa : θ ≤ a' := by
          by_contra hc
          exact hθn ⟨not_le.1 hc, ha⟩
        exact ⟨1 - L, L, fun t ht => by rw [hηhigh t (le_trans hθa ht.1)]; simp only [hR]; ring⟩
    have hcPL : PLon01 (hc lam) := by
      refine PLon01.of_B {1 / (1 + lam)} (fun a' b' ha' hab' hb' hB => ?_)
      have hn : 1 / (1 + lam) ∉ Set.Ioo a' b' := hB _ (Finset.mem_singleton_self _)
      rcases le_or_gt b' (1 / (1 + lam)) with hb | ha
      · exact ⟨0, lam, fun t ht => by rw [hc_eq_low hl0 hl1 (le_trans ht.2 hb)]; ring⟩
      · have hsa : 1 / (1 + lam) ≤ a' := by
          by_contra hc
          exact hn ⟨not_le.1 hc, ha⟩
        exact ⟨1 - 1 / lam, 1 / lam, fun t ht => by
          rw [hc_eq_high hl0 hl1 (le_trans hsa ht.1)]; field_simp; ring⟩
    exact hηPL.combo hcPL (1 - δ) δ

end LPB1
