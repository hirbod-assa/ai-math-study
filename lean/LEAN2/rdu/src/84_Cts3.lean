namespace LPB1

lemma u2_utility : IsUtility 0 8 u2 :=
  ⟨(by unfold u2; exact (max3_continuous _ _ _ _).continuousOn), u2_mono.strictMonoOn _⟩

lemma u2_convex : ConvexOn ℝ (Set.Icc (0:ℝ) 8) u2 := by
  unfold u2
  exact (max3_convex 2 1 4 15).subset (Set.subset_univ _) (convex_Icc _ _)

lemma nu_u2 (s : ℝ) : nu u2 0 8 s = u2 (8 * s) / 17 := by
  have h0 : u2 0 = 0 := by unfold u2 max3; norm_num [max_def]
  have h8 : u2 8 = 17 := by unfold u2 max3; norm_num [max_def]
  have : (0:ℝ) + (8 - 0) * s = 8 * s := by ring
  unfold nu; rw [this, h0, h8]; ring

lemma u2_knots : KnotsIn u2 0 8 ({1/8, 7/8} : Finset ℝ) := by
  refine ⟨fun g hg => ?_, fun t ht hnot => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> constructor <;> norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨n1, n2⟩ := hnot
    rcases lt_trichotomy t (1/8) with h | h | h
    · refine ⟨min t (1/8 - t), lt_min ht.1 (by linarith), 8/17, fun s hs => ?_⟩
      have h1 := abs_lt.1 hs
      have d1 : min t (1/8 - t) ≤ t := min_le_left _ _
      have d2 : min t (1/8 - t) ≤ 1/8 - t := min_le_right _ _
      rw [nu_u2, nu_u2, u2_pieces.1 (8 * s) ⟨by linarith, by linarith⟩, u2_pieces.1 (8 * t) ⟨by linarith [ht.1], by linarith⟩]
      ring
    · exact absurd h n1
    rcases lt_trichotomy t (7/8) with h' | h' | h'
    · refine ⟨min (t - 1/8) (7/8 - t), lt_min (by linarith) (by linarith), 16/17, fun s hs => ?_⟩
      have h1 := abs_lt.1 hs
      have d1 : min (t - 1/8) (7/8 - t) ≤ t - 1/8 := min_le_left _ _
      have d2 : min (t - 1/8) (7/8 - t) ≤ 7/8 - t := min_le_right _ _
      rw [nu_u2, nu_u2, u2_pieces.2.1 (8 * s) ⟨by linarith, by linarith⟩, u2_pieces.2.1 (8 * t) ⟨by linarith, by linarith⟩]
      ring
    · exact absurd h' n2
    · refine ⟨min (t - 7/8) (1 - t), lt_min (by linarith) (by linarith [ht.2]), 32/17, fun s hs => ?_⟩
      have h1 := abs_lt.1 hs
      have d1 : min (t - 7/8) (1 - t) ≤ t - 7/8 := min_le_left _ _
      have d2 : min (t - 7/8) (1 - t) ≤ 1 - t := min_le_right _ _
      rw [nu_u2, nu_u2, u2_pieces.2.2 (8 * s) ⟨by linarith, by linarith⟩, u2_pieces.2.2 (8 * t) ⟨by linarith, by linarith [ht.2]⟩]
      ring

lemma phi_of_Mset {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hmem : c ∈ Mset u2 0 8 ({1/8, 7/8} : Finset ℝ) p)
    (hlow : ∀ r ∈ Mset u2 0 8 ({1/8, 7/8} : Finset ℝ) p, c ≤ r) :
    phi (Set.Icc 0 8) u2 p = c := by
  have hL := wcompact_c 0 8 (by norm_num) u2 u2_utility u2_convex _ u2_knots p hp0 hp1
  exact le_antisymm (hL.2 hmem) (hlow _ hL.1)

lemma phi_2125 : phi (Set.Icc 0 8) u2 (21/25) = 21/29 := by
  refine phi_of_Mset (by norm_num) (by norm_num) ?_ ?_
  · unfold Mset
    refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2 ⟨1/8,
      Finset.mem_filter.2 ⟨by simp, by norm_num⟩, ?_⟩))
    rw [nu_u2, nu_u2]
    unfold u2 max3; norm_num [max_def]
  · intro r hr
    unfold Mset at hr
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_singleton] at hr
    rcases hr with rfl | ⟨g, ⟨hg, hgp⟩, rfl⟩ | ⟨g, ⟨hg, hgp⟩, rfl⟩
    · rw [nu_u2]; unfold u2 max3; norm_num [max_def]
    · rcases hg with rfl | rfl
      · rw [nu_u2, nu_u2]; unfold u2 max3; norm_num [max_def]
      · norm_num at hgp
    · rcases hg with rfl | rfl
      · norm_num at hgp
      · rw [nu_u2, nu_u2]; unfold u2 max3; norm_num [max_def]

lemma phi_2225 : phi (Set.Icc 0 8) u2 (22/25) = 143/185 := by
  refine phi_of_Mset (by norm_num) (by norm_num) ?_ ?_
  · unfold Mset
    refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2 ⟨7/8,
      Finset.mem_filter.2 ⟨by simp, by norm_num⟩, ?_⟩))
    rw [nu_u2, nu_u2]
    unfold u2 max3; norm_num [max_def]
  · intro r hr
    unfold Mset at hr
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_singleton] at hr
    rcases hr with rfl | ⟨g, ⟨hg, hgp⟩, rfl⟩ | ⟨g, ⟨hg, hgp⟩, rfl⟩
    · rw [nu_u2]; unfold u2 max3; norm_num [max_def]
    · rcases hg with rfl | rfl
      · rw [nu_u2, nu_u2]; unfold u2 max3; norm_num [max_def]
      · rw [nu_u2, nu_u2]; unfold u2 max3; norm_num [max_def]
    · rcases hg with rfl | rfl
      · norm_num at hgp
      · norm_num at hgp

/-- (iii) every convex minorant `ψ` of `φ_u` on `[0,1]` satisfies `ψ(6/7) ≤ 27981/37555 < h_1(6/7)`. -/
theorem wcts_iii (ψ : ℝ → ℝ) (hψ : ConvexOn ℝ (Set.Icc (0:ℝ) 1) ψ)
    (hle : ∀ p ∈ Set.Icc (0:ℝ) 1, ψ p ≤ phi (Set.Icc 0 8) u2 p) :
    ψ (6/7) ≤ 27981/37555 ∧ 27981/37555 < H1 (6/7) := by
  refine ⟨?_, by rw [H1_67]; norm_num⟩
  have h := hψ.2 (x := 21/25) (y := 22/25) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (show (0:ℝ) ≤ 4/7 by norm_num) (show (0:ℝ) ≤ 3/7 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (4/7:ℝ) * (21/25) + 3/7 * (22/25) = 6/7 by norm_num] at h
  have a := hle (21/25) ⟨by norm_num, by norm_num⟩
  have b := hle (22/25) ⟨by norm_num, by norm_num⟩
  rw [phi_2125] at a
  rw [phi_2225] at b
  nlinarith


lemma X2_InI : X2.InI 0 8 :=
  v3_in X2_vec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- (ii): `max(h_1,h_2)` is not WRA (unconditional). -/
theorem wcts_not_WRA : ¬ WRA 0 8 u2 Hm := fun H => by
  have := H X2 X2_InI
  rw [gap_Hm] at this
  norm_num at this

/-- (ii), the bound `max(h_1,h_2) ≤ φ_u`, under the hypothesis (i). -/
theorem wcts_ii_le (hW1 : H1 ∈ Wu (Set.Icc 0 8) u2) (hW2 : H2 ∈ Wu (Set.Icc 0 8) u2) :
    ∀ p ∈ Set.Icc (0:ℝ) 1, Hm p ≤ phi (Set.Icc 0 8) u2 p := by
  have hI : IsInterval (Set.Icc (0:ℝ) 8) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u2 (Set.Icc (0:ℝ) 8) := u2_mono.strictMonoOn _
  intro p hp
  exact max_le (Wu_le_phi hI hu hW1 p hp) (Wu_le_phi hI hu hW2 p hp)

/-- (iii), under (i): `h_1 ∈ W_u` and `h_1` is not below any convex minorant of `φ_u`. -/
theorem wcts_iii_cond (hW1 : H1 ∈ Wu (Set.Icc 0 8) u2) (ψ : ℝ → ℝ) (hψ : ConvexOn ℝ (Set.Icc (0:ℝ) 1) ψ)
    (hle : ∀ p ∈ Set.Icc (0:ℝ) 1, ψ p ≤ phi (Set.Icc 0 8) u2 p) :
    ¬ ∀ p ∈ Set.Icc (0:ℝ) 1, H1 p ≤ ψ p := by
  intro h
  have := wcts_iii ψ hψ hle
  have h67 := h (6/7) ⟨by norm_num, by norm_num⟩
  linarith [this.1, this.2]

end LPB1
