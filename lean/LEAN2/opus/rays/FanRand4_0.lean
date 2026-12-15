import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 4, triple 0 (seed 12): Lambda* = 20515/16891 -/
def R4_0p : List ℚ := [(0 : ℚ), (1617 / 38000 : ℚ), (759 / 19000 : ℚ), (567 / 1900 : ℚ), (1431 / 38000 : ℚ), (11403 / 38000 : ℚ), (5103 / 19000 : ℚ), (5547 / 9500 : ℚ), (723 / 19000 : ℚ), (9513 / 38000 : ℚ), (11277 / 38000 : ℚ), (387 / 760 : ℚ), (5649 / 19000 : ℚ), (19479 / 38000 : ℚ), (10019 / 19000 : ℚ), (1 : ℚ)]
def R4_0m : List ℚ := [(0 : ℚ), (2933 / 6600 : ℚ), (23289 / 55000 : ℚ), (8473 / 13200 : ℚ), (889 / 2200 : ℚ), (1633 / 2640 : ℚ), (8179 / 13200 : ℚ), (19189 / 22000 : ℚ), (63749 / 165000 : ℚ), (2773 / 4400 : ℚ), (3953 / 6600 : ℚ), (8581 / 10000 : ℚ), (1341 / 2200 : ℚ), (94559 / 110000 : ℚ), (95903 / 110000 : ℚ), (1 : ℚ)]
theorem R4_0_F : Fgap (castQ (tabQ 4 R4_0p)) (castQ (tabQ 4 R4_0m)) (((20515 / 16891 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, -1, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, -1, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [9] [0] [0] [6] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_0p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_0p) 9 (9513 / 38000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_0p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_0m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_0m) 6 (8179 / 13200 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_0 : RandOK 4 (castQ (tabQ 4 R4_0p)) (castQ (tabQ 4 R4_0m)) (((20515 / 16891 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (20515 / 16891 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, -1, 0, 1, 1, 1, 1] (by decide) R4_0_F)

/-- R2 random test n = 4, triple 1 (seed 12): Lambda* = 682773/496375 -/
def R4_1p : List ℚ := [(0 : ℚ), (5009 / 82500 : ℚ), (4957 / 82500 : ℚ), (8687 / 27500 : ℚ), (1677 / 27500 : ℚ), (8743 / 27500 : ℚ), (17591 / 55000 : ℚ), (106511 / 165000 : ℚ), (419 / 6875 : ℚ), (35049 / 110000 : ℚ), (34671 / 110000 : ℚ), (35561 / 55000 : ℚ), (17507 / 55000 : ℚ), (213667 / 330000 : ℚ), (107113 / 165000 : ℚ), (1 : ℚ)]
def R4_1m : List ℚ := [(0 : ℚ), (15563 / 39000 : ℚ), (17081 / 39000 : ℚ), (1199 / 1560 : ℚ), (8161 / 19500 : ℚ), (9751 / 13000 : ℚ), (59741 / 78000 : ℚ), (1199 / 1300 : ℚ), (29 / 75 : ℚ), (29519 / 39000 : ℚ), (29519 / 39000 : ℚ), (11991 / 13000 : ℚ), (4923 / 6500 : ℚ), (5983 / 6500 : ℚ), (37 / 40 : ℚ), (1 : ℚ)]
theorem R4_1_F : Fgap (castQ (tabQ 4 R4_1p)) (castQ (tabQ 4 R4_1m)) (((682773 / 496375 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 1, 1] 1 (by decide) (by decide) [0] [3] [0] [15] [12] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_1p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_1p) 12 (17507 / 55000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_1m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_1m) 3 (1199 / 1560 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_1m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_1 : RandOK 4 (castQ (tabQ 4 R4_1p)) (castQ (tabQ 4 R4_1m)) (((682773 / 496375 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (682773 / 496375 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 12, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 1, 1] (by decide) R4_1_F)

/-- R2 random test n = 4, triple 2 (seed 12): Lambda* = 9129/5063 -/
def R4_2p : List ℚ := [(0 : ℚ), (261 / 4150 : ℚ), (127 / 2075 : ℚ), (3961 / 10375 : ℚ), (11 / 166 : ℚ), (9129 / 20750 : ℚ), (1717 / 4150 : ℚ), (5929 / 10375 : ℚ), (511 / 8300 : ℚ), (799 / 2075 : ℚ), (8211 / 20750 : ℚ), (5786 / 10375 : ℚ), (4454 / 10375 : ℚ), (5236 / 10375 : ℚ), (6039 / 10375 : ℚ), (1 : ℚ)]
def R4_2m : List ℚ := [(0 : ℚ), (24914 / 51875 : ℚ), (9211 / 20750 : ℚ), (1554 / 2075 : ℚ), (47133 / 103750 : ℚ), (15953 / 20750 : ℚ), (15617 / 20750 : ℚ), (49487 / 51875 : ℚ), (23451 / 51875 : ℚ), (7938 / 10375 : ℚ), (189 / 250 : ℚ), (1982 / 2075 : ℚ), (15911 / 20750 : ℚ), (49368 / 51875 : ℚ), (98477 / 103750 : ℚ), (1 : ℚ)]
theorem R4_2_F : Fgap (castQ (tabQ 4 R4_2p)) (castQ (tabQ 4 R4_2m)) (((9129 / 5063 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 1, 0] 1 (by decide) (by decide) [0] [10] [0] [15] [5] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_2p) 5 (9129 / 20750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_2m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_2m) 10 (189 / 250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_2m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_2 : RandOK 4 (castQ (tabQ 4 R4_2p)) (castQ (tabQ 4 R4_2m)) (((9129 / 5063 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (9129 / 5063 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 5, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 1, 0] (by decide) R4_2_F)

/-- R2 random test n = 4, triple 3 (seed 12): Lambda* = 192125/101574 -/
def R4_3p : List ℚ := [(0 : ℚ), (2551 / 13500 : ℚ), (53 / 270 : ℚ), (29051 / 67500 : ℚ), (1247 / 6750 : ℚ), (12991 / 33750 : ℚ), (13717 / 33750 : ℚ), (2461 / 3750 : ℚ), (2557 / 13500 : ℚ), (6842 / 16875 : ℚ), (27137 / 67500 : ℚ), (503 / 750 : ℚ), (27137 / 67500 : ℚ), (1301 / 1875 : ℚ), (1277 / 1875 : ℚ), (1 : ℚ)]
def R4_3m : List ℚ := [(0 : ℚ), (18869 / 36250 : ℚ), (18827 / 36250 : ℚ), (194867 / 290000 : ℚ), (37521 / 72500 : ℚ), (195741 / 290000 : ℚ), (194981 / 290000 : ℚ), (130099 / 145000 : ℚ), (18827 / 36250 : ℚ), (19481 / 29000 : ℚ), (97481 / 145000 : ℚ), (25979 / 29000 : ℚ), (97823 / 145000 : ℚ), (16244 / 18125 : ℚ), (25997 / 29000 : ℚ), (1 : ℚ)]
theorem R4_3_F : Fgap (castQ (tabQ 4 R4_3p)) (castQ (tabQ 4 R4_3m)) (((192125 / 101574 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_3p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_3p) 2 (53 / 270 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_3m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_3m) 13 (16244 / 18125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_3m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_3 : RandOK 4 (castQ (tabQ 4 R4_3p)) (castQ (tabQ 4 R4_3m)) (((192125 / 101574 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (192125 / 101574 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_3_F)

/-- R2 random test n = 4, triple 4 (seed 12): Lambda* = 942120/807823 -/
def R4_4p : List ℚ := [(0 : ℚ), (1229 / 106250 : ℚ), (479 / 42500 : ℚ), (1271 / 4250 : ℚ), (2569 / 212500 : ℚ), (619 / 2125 : ℚ), (2617 / 8500 : ℚ), (159 / 250 : ℚ), (1301 / 106250 : ℚ), (2401 / 8500 : ℚ), (592 / 2125 : ℚ), (3741 / 6250 : ℚ), (628 / 2125 : ℚ), (3561 / 6250 : ℚ), (1956 / 3125 : ℚ), (1 : ℚ)]
def R4_4m : List ℚ := [(0 : ℚ), (1327 / 3000 : ℚ), (3967 / 9000 : ℚ), (1661 / 2250 : ℚ), (4013 / 9000 : ℚ), (53057 / 72000 : ℚ), (264221 / 360000 : ℚ), (3401 / 3600 : ℚ), (791 / 1800 : ℚ), (132481 / 180000 : ℚ), (33049 / 45000 : ℚ), (14173 / 15000 : ℚ), (264829 / 360000 : ℚ), (85007 / 90000 : ℚ), (42491 / 45000 : ℚ), (1 : ℚ)]
theorem R4_4_F : Fgap (castQ (tabQ 4 R4_4p)) (castQ (tabQ 4 R4_4m)) (((942120 / 807823 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 1, 0] 1 (by decide) (by decide) [0] [9] [0] [15] [6] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_4p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_4p) 6 (2617 / 8500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_4m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_4m) 9 (132481 / 180000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_4m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_4 : RandOK 4 (castQ (tabQ 4 R4_4p)) (castQ (tabQ 4 R4_4m)) (((942120 / 807823 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (942120 / 807823 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 6, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 1, 0] (by decide) R4_4_F)

/-- R2 random test n = 4, triple 5 (seed 12): Lambda* = 211040/168091 -/
def R4_5p : List ℚ := [(0 : ℚ), (203 / 1875 : ℚ), (593 / 5625 : ℚ), (5 / 21 : ℚ), (658 / 5625 : ℚ), (614 / 2625 : ℚ), (91 / 375 : ℚ), (1264 / 2625 : ℚ), (614 / 5625 : ℚ), (674 / 2625 : ℚ), (671 / 2625 : ℚ), (436 / 875 : ℚ), (204 / 875 : ℚ), (1282 / 2625 : ℚ), (1306 / 2625 : ℚ), (1 : ℚ)]
def R4_5m : List ℚ := [(0 : ℚ), (24013 / 60000 : ℚ), (12983 / 30000 : ℚ), (1336 / 1875 : ℚ), (797 / 1875 : ℚ), (84727 / 120000 : ℚ), (42227 / 60000 : ℚ), (17509 / 20000 : ℚ), (12437 / 30000 : ℚ), (1679 / 2400 : ℚ), (85693 / 120000 : ℚ), (35027 / 40000 : ℚ), (42731 / 60000 : ℚ), (34997 / 40000 : ℚ), (17479 / 20000 : ℚ), (1 : ℚ)]
theorem R4_5_F : Fgap (castQ (tabQ 4 R4_5p)) (castQ (tabQ 4 R4_5m)) (((211040 / 168091 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_5p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_5p) 14 (1306 / 2625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_5p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_5m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_5m) 1 (24013 / 60000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_5 : RandOK 4 (castQ (tabQ 4 R4_5p)) (castQ (tabQ 4 R4_5m)) (((211040 / 168091 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (211040 / 168091 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_5_F)

/-- R2 random test n = 4, triple 6 (seed 12): Lambda* = 7111720/6187921 -/
def R4_6p : List ℚ := [(0 : ℚ), (497 / 24250 : ℚ), (4877 / 242500 : ℚ), (44811 / 121250 : ℚ), (4949 / 242500 : ℚ), (1827 / 4850 : ℚ), (21852 / 60625 : ℚ), (72761 / 121250 : ℚ), (2431 / 121250 : ℚ), (45513 / 121250 : ℚ), (21987 / 60625 : ℚ), (146479 / 242500 : ℚ), (43947 / 121250 : ℚ), (145087 / 242500 : ℚ), (37294 / 60625 : ℚ), (1 : ℚ)]
def R4_6m : List ℚ := [(0 : ℚ), (187119 / 550000 : ℚ), (201603 / 550000 : ℚ), (168803 / 275000 : ℚ), (97287 / 275000 : ℚ), (33811 / 55000 : ℚ), (168803 / 275000 : ℚ), (240777 / 275000 : ℚ), (191379 / 550000 : ℚ), (33559 / 55000 : ℚ), (34189 / 55000 : ℚ), (119811 / 137500 : ℚ), (83551 / 137500 : ℚ), (120399 / 137500 : ℚ), (24021 / 27500 : ℚ), (1 : ℚ)]
theorem R4_6_F : Fgap (castQ (tabQ 4 R4_6p)) (castQ (tabQ 4 R4_6m)) (((7111720 / 6187921 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, 0, 0, -1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, 0, -1, 1, 1, 1, 1] 1 (by decide) (by decide) [7] [0] [0] [8] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_6p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_6p) 7 (72761 / 121250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_6p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_6m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_6m) 8 (191379 / 550000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_6 : RandOK 4 (castQ (tabQ 4 R4_6p)) (castQ (tabQ 4 R4_6m)) (((7111720 / 6187921 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (7111720 / 6187921 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, 0, 0, -1, 1, 1, 1, 1] (by decide) R4_6_F)

/-- R2 random test n = 4, triple 7 (seed 12): Lambda* = 101871/36616 -/
def R4_7p : List ℚ := [(0 : ℚ), (1617 / 40000 : ℚ), (681 / 20000 : ℚ), (529 / 2000 : ℚ), (1581 / 40000 : ℚ), (523 / 2000 : ℚ), (101 / 400 : ℚ), (11421 / 20000 : ℚ), (99 / 2500 : ℚ), (91 / 400 : ℚ), (469 / 2000 : ℚ), (4277 / 8000 : ℚ), (249 / 1000 : ℚ), (141 / 250 : ℚ), (11233 / 20000 : ℚ), (1 : ℚ)]
def R4_7m : List ℚ := [(0 : ℚ), (51881 / 105000 : ℚ), (808 / 1875 : ℚ), (16423 / 21000 : ℚ), (51683 / 105000 : ℚ), (47 / 60 : ℚ), (1573 / 2100 : ℚ), (309937 / 315000 : ℚ), (52079 / 105000 : ℚ), (16207 / 21000 : ℚ), (8117 / 10500 : ℚ), (154919 / 157500 : ℚ), (8171 / 10500 : ℚ), (309973 / 315000 : ℚ), (310423 / 315000 : ℚ), (1 : ℚ)]
theorem R4_7_F : Fgap (castQ (tabQ 4 R4_7p)) (castQ (tabQ 4 R4_7m)) (((101871 / 36616 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_7p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_7p) 1 (1617 / 40000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_7m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_7m) 14 (310423 / 315000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_7m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_7 : RandOK 4 (castQ (tabQ 4 R4_7p)) (castQ (tabQ 4 R4_7m)) (((101871 / 36616 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (101871 / 36616 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 0] (by decide) R4_7_F)

/-- R2 random test n = 4, triple 8 (seed 12): Lambda* = 3128000/2416251 -/
def R4_8p : List ℚ := [(0 : ℚ), (7857 / 72500 : ℚ), (279 / 2900 : ℚ), (93 / 290 : ℚ), (1917 / 18125 : ℚ), (4979 / 14500 : ℚ), (5301 / 14500 : ℚ), (419 / 725 : ℚ), (3021 / 29000 : ℚ), (5231 / 14500 : ℚ), (5021 / 14500 : ℚ), (2437 / 4350 : ℚ), (207 / 580 : ℚ), (81 / 145 : ℚ), (479 / 870 : ℚ), (1 : ℚ)]
def R4_8m : List ℚ := [(0 : ℚ), (27773 / 80000 : ℚ), (883 / 2500 : ℚ), (6079 / 9600 : ℚ), (28109 / 80000 : ℚ), (10267 / 16000 : ℚ), (15397 / 24000 : ℚ), (13469 / 16000 : ℚ), (28193 / 80000 : ℚ), (30563 / 48000 : ℚ), (3823 / 6000 : ℚ), (6749 / 8000 : ℚ), (30353 / 48000 : ℚ), (13521 / 16000 : ℚ), (6763 / 8000 : ℚ), (1 : ℚ)]
theorem R4_8_F : Fgap (castQ (tabQ 4 R4_8p)) (castQ (tabQ 4 R4_8m)) (((3128000 / 2416251 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_8p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_8p) 14 (479 / 870 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_8p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_8m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_8m) 1 (27773 / 80000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_8 : RandOK 4 (castQ (tabQ 4 R4_8p)) (castQ (tabQ 4 R4_8m)) (((3128000 / 2416251 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (3128000 / 2416251 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_8_F)

/-- R2 random test n = 4, triple 9 (seed 12): Lambda* = 800952/560885 -/
def R4_9p : List ℚ := [(0 : ℚ), (1259 / 32500 : ℚ), (2311 / 65000 : ℚ), (951 / 8125 : ℚ), (991 / 26000 : ℚ), (924 / 8125 : ℚ), (15783 / 130000 : ℚ), (7959 / 16250 : ℚ), (1151 / 32500 : ℚ), (2919 / 26000 : ℚ), (1473 / 13000 : ℚ), (14973 / 32500 : ℚ), (174 / 1625 : ℚ), (15297 / 32500 : ℚ), (6933 / 16250 : ℚ), (1 : ℚ)]
def R4_9m : List ℚ := [(0 : ℚ), (24181 / 57500 : ℚ), (46373 / 115000 : ℚ), (8629 / 13800 : ℚ), (54797 / 115000 : ℚ), (8611 / 13800 : ℚ), (1091 / 1725 : ℚ), (33563 / 34500 : ℚ), (4649 / 11500 : ℚ), (2263 / 3450 : ℚ), (8989 / 13800 : ℚ), (33437 / 34500 : ℚ), (1091 / 1725 : ℚ), (41956 / 43125 : ℚ), (167401 / 172500 : ℚ), (1 : ℚ)]
theorem R4_9_F : Fgap (castQ (tabQ 4 R4_9p)) (castQ (tabQ 4 R4_9m)) (((800952 / 560885 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [12] [0] [0] [3] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_9p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_9p) 12 (174 / 1625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_9p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_9m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_9m) 3 (8629 / 13800 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_9 : RandOK 4 (castQ (tabQ 4 R4_9p)) (castQ (tabQ 4 R4_9m)) (((800952 / 560885 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (800952 / 560885 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 3, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, 0, 0, 1, 1, 1, 1] (by decide) R4_9_F)

end FanO
