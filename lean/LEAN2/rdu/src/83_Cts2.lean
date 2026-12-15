namespace LPB1

noncomputable def H1 : ℝ → ℝ :=
  plh 0 (11993/14000) (6/7) (999/1000) 1 0 (1/20) (654/875) (52327/70000) 1
noncomputable def H2 : ℝ → ℝ :=
  plh 0 (1839/2000) (23/25) (999/1000) 1 0 (1/20) (23907/28415) (47819683/56830000) 1

lemma H1_props : IsWeighting H1 ∧ ContinuousOn H1 (Set.Icc 0 1) ∧ StrictMonoOn H1 (Set.Icc 0 1) :=
  plh_props (c := 1/2000) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma H2_props : IsWeighting H2 ∧ ContinuousOn H2 (Set.Icc 0 1) ∧ StrictMonoOn H2 (Set.Icc 0 1) :=
  plh_props (c := 1/2000) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def Hm : ℝ → ℝ := fun s => max (H1 s) (H2 s)

lemma H1_67 : H1 (6/7) = 654/875 := by
  unfold H1 plh seg; norm_num [min_def, max_def]
lemma H2_67_le : H2 (6/7) ≤ 654/875 := by
  unfold H2 plh seg; norm_num [min_def, max_def]
lemma H2_2325 : H2 (23/25) = 23907/28415 := by
  unfold H2 plh seg; norm_num [min_def, max_def]
lemma H1_2325_le : H1 (23/25) ≤ 23907/28415 := by
  unfold H1 plh seg; norm_num [min_def, max_def]

lemma Hm_67 : Hm (6/7) = 654/875 := by
  unfold Hm; rw [H1_67]; exact max_eq_left H2_67_le
lemma Hm_2325 : Hm (23/25) = 23907/28415 := by
  unfold Hm; rw [H2_2325]; exact max_eq_right H1_2325_le

lemma Hm_props : IsWeighting Hm ∧ ContinuousOn Hm (Set.Icc 0 1) ∧ StrictMonoOn Hm (Set.Icc 0 1) := by
  obtain ⟨w1, c1, s1⟩ := H1_props
  obtain ⟨w2, c2, s2⟩ := H2_props
  refine ⟨max_isWeighting w1 w2, ContinuousOn.sup c1 c2, fun s hs t ht hst => ?_⟩
  exact max_lt (lt_of_lt_of_le (s1 hs ht hst) (le_max_left _ _)) (lt_of_lt_of_le (s2 hs ht hst) (le_max_right _ _))

lemma gap_Hm : gap u2 Hm X2 = 212386 / 14917875 := by
  have hw := Hm_props.1
  unfold gap
  have e1 : V u2 Hm X2 = (Hm 1 - Hm (11/175 + 6/7)) * u2 0 + (Hm (11/175 + 6/7) - Hm (6/7)) * u2 (8/3)
      + (Hm (6/7) - Hm 0) * u2 8 := by
    unfold X2; exact v3_V X2_vec u2 Hm (by norm_num)
  have hmean : X2.mean = 3688/525 := by unfold X2; rw [v3_mean]; norm_num
  have hu0 : u2 0 = 0 := by unfold u2 max3; norm_num [max_def]
  have hu83 : u2 (8/3) = 13/3 := by unfold u2 max3; norm_num [max_def]
  have hu8 : u2 8 = 17 := by unfold u2 max3; norm_num [max_def]
  have hum : u2 (3688/525) = 6877/525 := by unfold u2 max3; norm_num [max_def]
  rw [e1, hmean, hum, hu0, hu83, hu8, hw.2.1, show (11/175 + 6/7 : ℝ) = 23/25 by norm_num, Hm_2325, Hm_67]
  norm_num

end LPB1
