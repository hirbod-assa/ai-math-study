import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 3, triple 0 (seed 11): Lambda* = 1214400/719243 -/
def R3_0p : List ℚ := [(0 : ℚ), (97 / 3700 : ℚ), (251 / 9250 : ℚ), (182 / 925 : ℚ), (23 / 925 : ℚ), (189 / 925 : ℚ), (1687 / 9250 : ℚ), (1 : ℚ)]
def R3_0m : List ℚ := [(0 : ℚ), (7103 / 13750 : ℚ), (19439 / 41250 : ℚ), (15526 / 20625 : ℚ), (29347 / 55000 : ℚ), (5388 / 6875 : ℚ), (16043 / 20625 : ℚ), (1 : ℚ)]
theorem R3_0_F : Fgap (castQ (tabQ 3 R3_0p)) (castQ (tabQ 3 R3_0m)) (((1214400 / 719243 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [5] [0] [0] [2] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_0p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_0p) 5 (189 / 925 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_0p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_0m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_0m) 2 (19439 / 41250 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_0 : RandOK 3 (castQ (tabQ 3 R3_0p)) (castQ (tabQ 3 R3_0m)) (((1214400 / 719243 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (1214400 / 719243 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, -1, 0, 1, 1, 1] (by decide) R3_0_F)

/-- R2 random test n = 3, triple 1 (seed 11): Lambda* = 3548041/1350000 -/
def R3_1p : List ℚ := [(0 : ℚ), (62 / 1125 : ℚ), (1679 / 30000 : ℚ), (95893 / 270000 : ℚ), (2507 / 45000 : ℚ), (94639 / 270000 : ℚ), (47557 / 135000 : ℚ), (1 : ℚ)]
def R3_1m : List ℚ := [(0 : ℚ), (32 / 37 : ℚ), (32 / 37 : ℚ), (36 / 37 : ℚ), (32 / 37 : ℚ), (36 / 37 : ℚ), (36 / 37 : ℚ), (1 : ℚ)]
theorem R3_1_F : Fgap (castQ (tabQ 3 R3_1p)) (castQ (tabQ 3 R3_1m)) (((3548041 / 1350000 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 1, 0] 1 (by decide) (by decide) [0] [4] [0] [7] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_1p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_1p) 3 (95893 / 270000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_1m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_1m) 4 (32 / 37 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_1m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_1 : RandOK 3 (castQ (tabQ 3 R3_1p)) (castQ (tabQ 3 R3_1m)) (((3548041 / 1350000 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (3548041 / 1350000 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 3, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 1, 0] (by decide) R3_1_F)

/-- R2 random test n = 3, triple 2 (seed 11): Lambda* = 2543/1450 -/
def R3_2p : List ℚ := [(0 : ℚ), (43231 / 200000 : ℚ), (10557 / 50000 : ℚ), (11367 / 20000 : ℚ), (10489 / 50000 : ℚ), (22599 / 40000 : ℚ), (22167 / 40000 : ℚ), (1 : ℚ)]
def R3_2m : List ℚ := [(0 : ℚ), (14741 / 32000 : ℚ), (3809 / 8000 : ℚ), (701 / 800 : ℚ), (587 / 1280 : ℚ), (351 / 400 : ℚ), (3507 / 4000 : ℚ), (1 : ℚ)]
theorem R3_2_F : Fgap (castQ (tabQ 3 R3_2p)) (castQ (tabQ 3 R3_2m)) (((2543 / 1450 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_2p) 1 (43231 / 200000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_2m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_2m) 6 (3507 / 4000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_2m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_2 : RandOK 3 (castQ (tabQ 3 R3_2p)) (castQ (tabQ 3 R3_2m)) (((2543 / 1450 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (2543 / 1450 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_2_F)

/-- R2 random test n = 3, triple 3 (seed 11): Lambda* = 99528/85307 -/
def R3_3p : List ℚ := [(0 : ℚ), (334 / 4375 : ℚ), (293 / 4375 : ℚ), (11356 / 21875 : ℚ), (667 / 8750 : ℚ), (11339 / 21875 : ℚ), (306 / 625 : ℚ), (1 : ℚ)]
def R3_3m : List ℚ := [(0 : ℚ), (85307 / 195000 : ℚ), (2123 / 4875 : ℚ), (12509 / 15000 : ℚ), (34613 / 78000 : ℚ), (25033 / 30000 : ℚ), (4997 / 6000 : ℚ), (1 : ℚ)]
theorem R3_3_F : Fgap (castQ (tabQ 3 R3_3p)) (castQ (tabQ 3 R3_3m)) (((99528 / 85307 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, 0, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 1, 1, 1] 1 (by decide) (by decide) [6] [0] [0] [1] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_3p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_3p) 6 (306 / 625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_3p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_3m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_3m) 1 (85307 / 195000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_3 : RandOK 3 (castQ (tabQ 3 R3_3p)) (castQ (tabQ 3 R3_3m)) (((99528 / 85307 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (99528 / 85307 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, 0, 0, 1, 1, 1] (by decide) R3_3_F)

/-- R2 random test n = 3, triple 4 (seed 11): Lambda* = 676141/231242 -/
def R3_4p : List ℚ := [(0 : ℚ), (10829 / 57500 : ℚ), (2703 / 14375 : ℚ), (32859 / 57500 : ℚ), (21811 / 115000 : ℚ), (33669 / 57500 : ℚ), (16389 / 28750 : ℚ), (1 : ℚ)]
def R3_4m : List ℚ := [(0 : ℚ), (20799 / 38750 : ℚ), (169089 / 310000 : ℚ), (72473 / 77500 : ℚ), (20103 / 38750 : ℚ), (36241 / 38750 : ℚ), (18101 / 19375 : ℚ), (1 : ℚ)]
theorem R3_4_F : Fgap (castQ (tabQ 3 R3_4p)) (castQ (tabQ 3 R3_4m)) (((676141 / 231242 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1] 1 (by decide) (by decide) [0] [3] [0] [7] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_4p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_4p) 4 (21811 / 115000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_4m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_4m) 3 (72473 / 77500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_4m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_4 : RandOK 3 (castQ (tabQ 3 R3_4p)) (castQ (tabQ 3 R3_4m)) (((676141 / 231242 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (676141 / 231242 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 0, 1] (by decide) R3_4_F)

/-- R2 random test n = 3, triple 5 (seed 11): Lambda* = 2054715/1446031 -/
def R3_5p : List ℚ := [(0 : ℚ), (4916 / 36875 : ℚ), (5021 / 36875 : ℚ), (4727 / 14750 : ℚ), (4832 / 36875 : ℚ), (2619 / 7375 : ℚ), (2493 / 7375 : ℚ), (1 : ℚ)]
def R3_5m : List ℚ := [(0 : ℚ), (24443 / 51250 : ℚ), (11908 / 25625 : ℚ), (17581 / 20500 : ℚ), (24509 / 51250 : ℚ), (21803 / 25625 : ℚ), (43687 / 51250 : ℚ), (1 : ℚ)]
theorem R3_5_F : Fgap (castQ (tabQ 3 R3_5p)) (castQ (tabQ 3 R3_5m)) (((2054715 / 1446031 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, 0, -1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, -1, 1, 1, 1] 1 (by decide) (by decide) [3] [0] [0] [4] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_5p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_5p) 3 (4727 / 14750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_5p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_5m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_5m) 4 (24509 / 51250 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_5 : RandOK 3 (castQ (tabQ 3 R3_5p)) (castQ (tabQ 3 R3_5m)) (((2054715 / 1446031 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (2054715 / 1446031 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, 0, -1, 1, 1, 1] (by decide) R3_5_F)

/-- R2 random test n = 3, triple 6 (seed 11): Lambda* = 34020/27863 -/
def R3_6p : List ℚ := [(0 : ℚ), (1917 / 6875 : ℚ), (3609 / 13750 : ℚ), (34101 / 55000 : ℚ), (378 / 1375 : ℚ), (34209 / 55000 : ℚ), (1323 / 2200 : ℚ), (1 : ℚ)]
def R3_6m : List ℚ := [(0 : ℚ), (33403 / 67500 : ℚ), (7936 / 16875 : ℚ), (8717 / 11250 : ℚ), (16019 / 33750 : ℚ), (17497 / 22500 : ℚ), (17353 / 22500 : ℚ), (1 : ℚ)]
theorem R3_6_F : Fgap (castQ (tabQ 3 R3_6p)) (castQ (tabQ 3 R3_6m)) (((34020 / 27863 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_6p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_6p) 1 (1917 / 6875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_6m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_6m) 6 (17353 / 22500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_6m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_6 : RandOK 3 (castQ (tabQ 3 R3_6p)) (castQ (tabQ 3 R3_6m)) (((34020 / 27863 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (34020 / 27863 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_6_F)

/-- R2 random test n = 3, triple 7 (seed 11): Lambda* = 148470/74059 -/
def R3_7p : List ℚ := [(0 : ℚ), (2503 / 38750 : ℚ), (4949 / 77500 : ℚ), (1708 / 3875 : ℚ), (5093 / 77500 : ℚ), (34223 / 77500 : ℚ), (7189 / 15500 : ℚ), (1 : ℚ)]
def R3_7m : List ℚ := [(0 : ℚ), (2473 / 5000 : ℚ), (1217 / 2500 : ℚ), (72359 / 75000 : ℚ), (1319 / 2500 : ℚ), (72611 / 75000 : ℚ), (72581 / 75000 : ℚ), (1 : ℚ)]
theorem R3_7_F : Fgap (castQ (tabQ 3 R3_7p)) (castQ (tabQ 3 R3_7m)) (((148470 / 74059 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_7p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_7p) 1 (2503 / 38750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_7m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_7m) 6 (72581 / 75000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_7m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_7 : RandOK 3 (castQ (tabQ 3 R3_7p)) (castQ (tabQ 3 R3_7m)) (((148470 / 74059 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (148470 / 74059 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_7_F)

/-- R2 random test n = 3, triple 8 (seed 11): Lambda* = 398559/339485 -/
def R3_8p : List ℚ := [(0 : ℚ), (121 / 1075 : ℚ), (126 / 1075 : ℚ), (7896 / 26875 : ℚ), (627 / 5375 : ℚ), (7596 / 26875 : ℚ), (1608 / 5375 : ℚ), (1 : ℚ)]
def R3_8m : List ℚ := [(0 : ℚ), (238 / 375 : ℚ), (1612 / 2625 : ℚ), (744 / 875 : ℚ), (1579 / 2625 : ℚ), (853 / 1000 : ℚ), (3011 / 3500 : ℚ), (1 : ℚ)]
theorem R3_8_F : Fgap (castQ (tabQ 3 R3_8p)) (castQ (tabQ 3 R3_8m)) (((398559 / 339485 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [5] [0] [0] [2] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_8p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_8p) 5 (7596 / 26875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_8p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_8m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_8m) 2 (1612 / 2625 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_8 : RandOK 3 (castQ (tabQ 3 R3_8p)) (castQ (tabQ 3 R3_8m)) (((398559 / 339485 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (398559 / 339485 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, -1, 0, 1, 1, 1] (by decide) R3_8_F)

/-- R2 random test n = 3, triple 9 (seed 11): Lambda* = 4870415/3407688 -/
def R3_9p : List ℚ := [(0 : ℚ), (88553 / 380000 : ℚ), (38947 / 190000 : ℚ), (122337 / 190000 : ℚ), (20689 / 95000 : ℚ), (105133 / 190000 : ℚ), (52187 / 95000 : ℚ), (1 : ℚ)]
def R3_9m : List ℚ := [(0 : ℚ), (16679 / 34375 : ℚ), (17001 / 34375 : ℚ), (419 / 500 : ℚ), (16651 / 34375 : ℚ), (1043 / 1250 : ℚ), (115081 / 137500 : ℚ), (1 : ℚ)]
theorem R3_9_F : Fgap (castQ (tabQ 3 R3_9p)) (castQ (tabQ 3 R3_9m)) (((4870415 / 3407688 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_9p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_9p) 1 (88553 / 380000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_9m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_9m) 6 (115081 / 137500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_9m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_9 : RandOK 3 (castQ (tabQ 3 R3_9p)) (castQ (tabQ 3 R3_9m)) (((4870415 / 3407688 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (4870415 / 3407688 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_9_F)

end FanO
