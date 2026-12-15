import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 3, triple 40 (seed 11): Lambda* = 4839197/4498200 -/
def R3_40p : List ℚ := [(0 : ℚ), (28127 / 157500 : ℚ), (6908 / 39375 : ℚ), (5093 / 9000 : ℚ), (54373 / 315000 : ℚ), (1271 / 2250 : ℚ), (4937 / 9000 : ℚ), (1 : ℚ)]
def R3_40m : List ℚ := [(0 : ℚ), (102191 / 222500 : ℚ), (24056 / 55625 : ℚ), (1868 / 2225 : ℚ), (49489 / 111250 : ℚ), (7409 / 8900 : ℚ), (18509 / 22250 : ℚ), (1 : ℚ)]
theorem R3_40_F : Fgap (castQ (tabQ 3 R3_40p)) (castQ (tabQ 3 R3_40m)) (((4839197 / 4498200 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1] 1 (by decide) (by decide) [0] [3] [0] [7] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_40p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_40p) 4 (54373 / 315000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_40m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_40m) 3 (1868 / 2225 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_40m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_40 : RandOK 3 (castQ (tabQ 3 R3_40p)) (castQ (tabQ 3 R3_40m)) (((4839197 / 4498200 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (4839197 / 4498200 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 0, 1] (by decide) R3_40_F)

/-- R2 random test n = 3, triple 41 (seed 11): Lambda* = 180765/135296 -/
def R3_41p : List ℚ := [(0 : ℚ), (417 / 2500 : ℚ), (423 / 2500 : ℚ), (20397 / 35000 : ℚ), (291 / 1750 : ℚ), (19773 / 35000 : ℚ), (4017 / 7000 : ℚ), (1 : ℚ)]
def R3_41m : List ℚ := [(0 : ℚ), (3209 / 5625 : ℚ), (3049 / 5625 : ℚ), (47 / 54 : ℚ), (1039 / 1875 : ℚ), (3239 / 3750 : ℚ), (5833 / 6750 : ℚ), (1 : ℚ)]
theorem R3_41_F : Fgap (castQ (tabQ 3 R3_41p)) (castQ (tabQ 3 R3_41m)) (((180765 / 135296 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 1, 1] 1 (by decide) (by decide) [0] [1] [0] [7] [6] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_41p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_41p) 6 (4017 / 7000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_41m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_41m) 1 (3209 / 5625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_41m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_41 : RandOK 3 (castQ (tabQ 3 R3_41p)) (castQ (tabQ 3 R3_41m)) (((180765 / 135296 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (180765 / 135296 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 6, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 1, 1] (by decide) R3_41_F)

/-- R2 random test n = 3, triple 42 (seed 11): Lambda* = 1236960/970753 -/
def R3_42p : List ℚ := [(0 : ℚ), (1361 / 21875 : ℚ), (262 / 4375 : ℚ), (12463 / 43750 : ℚ), (1166 / 21875 : ℚ), (6413 / 21875 : ℚ), (14971 / 43750 : ℚ), (1 : ℚ)]
def R3_42m : List ℚ := [(0 : ℚ), (72647 / 125000 : ℚ), (138679 / 250000 : ℚ), (12844 / 15625 : ℚ), (72059 / 125000 : ℚ), (20437 / 25000 : ℚ), (12844 / 15625 : ℚ), (1 : ℚ)]
theorem R3_42_F : Fgap (castQ (tabQ 3 R3_42p)) (castQ (tabQ 3 R3_42m)) (((1236960 / 970753 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [5] [0] [0] [2] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_42p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_42p) 5 (6413 / 21875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_42p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_42m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_42m) 2 (138679 / 250000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_42 : RandOK 3 (castQ (tabQ 3 R3_42p)) (castQ (tabQ 3 R3_42m)) (((1236960 / 970753 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (1236960 / 970753 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, -1, 0, 1, 1, 1] (by decide) R3_42_F)

/-- R2 random test n = 3, triple 43 (seed 11): Lambda* = 34916/24849 -/
def R3_43p : List ℚ := [(0 : ℚ), (1211 / 4500 : ℚ), (613 / 2250 : ℚ), (1181 / 2000 : ℚ), (1247 / 4500 : ℚ), (1151 / 2000 : ℚ), (571 / 1000 : ℚ), (1 : ℚ)]
def R3_43m : List ℚ := [(0 : ℚ), (539 / 1250 : ℚ), (149 / 350 : ℚ), (11239 / 14000 : ℚ), (1866 / 4375 : ℚ), (4511 / 5600 : ℚ), (224659 / 280000 : ℚ), (1 : ℚ)]
theorem R3_43_F : Fgap (castQ (tabQ 3 R3_43p)) (castQ (tabQ 3 R3_43m)) (((34916 / 24849 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 1, 0] 1 (by decide) (by decide) [0] [5] [0] [7] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_43p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_43p) 2 (613 / 2250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_43m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_43m) 5 (4511 / 5600 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_43m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_43 : RandOK 3 (castQ (tabQ 3 R3_43p)) (castQ (tabQ 3 R3_43m)) (((34916 / 24849 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (34916 / 24849 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 1, 0] (by decide) R3_43_F)

/-- R2 random test n = 3, triple 44 (seed 11): Lambda* = 347472/128975 -/
def R3_44p : List ℚ := [(0 : ℚ), (14172 / 48125 : ℚ), (14478 / 48125 : ℚ), (2353 / 3850 : ℚ), (408 / 1375 : ℚ), (343 / 550 : ℚ), (2407 / 3850 : ℚ), (1 : ℚ)]
def R3_44m : List ℚ := [(0 : ℚ), (8119 / 13125 : ℚ), (388 / 625 : ℚ), (39953 / 45000 : ℚ), (8122 / 13125 : ℚ), (533 / 600 : ℚ), (9991 / 11250 : ℚ), (1 : ℚ)]
theorem R3_44_F : Fgap (castQ (tabQ 3 R3_44p)) (castQ (tabQ 3 R3_44m)) (((347472 / 128975 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 1, 0] 1 (by decide) (by decide) [0] [5] [0] [7] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_44p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_44p) 2 (14478 / 48125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_44m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_44m) 5 (533 / 600 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_44m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_44 : RandOK 3 (castQ (tabQ 3 R3_44p)) (castQ (tabQ 3 R3_44m)) (((347472 / 128975 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (347472 / 128975 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 1, 0] (by decide) R3_44_F)

/-- R2 random test n = 3, triple 45 (seed 11): Lambda* = 6167456/4523623 -/
def R3_45p : List ℚ := [(0 : ℚ), (6996 / 44375 : ℚ), (52701 / 355000 : ℚ), (192733 / 355000 : ℚ), (54637 / 355000 : ℚ), (7807 / 14200 : ℚ), (186221 / 355000 : ℚ), (1 : ℚ)]
def R3_45m : List ℚ := [(0 : ℚ), (93557 / 160000 : ℚ), (95351 / 160000 : ℚ), (1683 / 2000 : ℚ), (96287 / 160000 : ℚ), (3369 / 4000 : ℚ), (13431 / 16000 : ℚ), (1 : ℚ)]
theorem R3_45_F : Fgap (castQ (tabQ 3 R3_45p)) (castQ (tabQ 3 R3_45m)) (((6167456 / 4523623 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 1, 0] 1 (by decide) (by decide) [0] [4] [0] [7] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_45p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_45p) 3 (192733 / 355000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_45m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_45m) 4 (96287 / 160000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_45m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_45 : RandOK 3 (castQ (tabQ 3 R3_45p)) (castQ (tabQ 3 R3_45m)) (((6167456 / 4523623 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (6167456 / 4523623 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 3, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 1, 0] (by decide) R3_45_F)

/-- R2 random test n = 3, triple 46 (seed 11): Lambda* = 9958/7491 -/
def R3_46p : List ℚ := [(0 : ℚ), (5147 / 195000 : ℚ), (1767 / 65000 : ℚ), (5147 / 15000 : ℚ), (873 / 32500 : ℚ), (2521 / 7500 : ℚ), (632 / 1875 : ℚ), (1 : ℚ)]
def R3_46m : List ℚ := [(0 : ℚ), (2557 / 5000 : ℚ), (2497 / 5000 : ℚ), (12919 / 15500 : ℚ), (2479 / 5000 : ℚ), (3241 / 3875 : ℚ), (12901 / 15500 : ℚ), (1 : ℚ)]
theorem R3_46_F : Fgap (castQ (tabQ 3 R3_46p)) (castQ (tabQ 3 R3_46m)) (((9958 / 7491 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [5] [0] [0] [2] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_46p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_46p) 5 (2521 / 7500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_46p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_46m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_46m) 2 (2497 / 5000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_46 : RandOK 3 (castQ (tabQ 3 R3_46p)) (castQ (tabQ 3 R3_46m)) (((9958 / 7491 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (9958 / 7491 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, -1, 0, 1, 1, 1] (by decide) R3_46_F)

/-- R2 random test n = 3, triple 47 (seed 11): Lambda* = 539/512 -/
def R3_47p : List ℚ := [(0 : ℚ), (1 / 32 : ℚ), (1 / 32 : ℚ), (33 / 64 : ℚ), (1 / 32 : ℚ), (33 / 64 : ℚ), (33 / 64 : ℚ), (1 : ℚ)]
def R3_47m : List ℚ := [(0 : ℚ), (25 / 49 : ℚ), (25 / 49 : ℚ), (47 / 49 : ℚ), (25 / 49 : ℚ), (47 / 49 : ℚ), (47 / 49 : ℚ), (1 : ℚ)]
theorem R3_47_F : Fgap (castQ (tabQ 3 R3_47p)) (castQ (tabQ 3 R3_47m)) (((539 / 512 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 1, 0] 1 (by decide) (by decide) [0] [4] [0] [7] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_47p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_47p) 3 (33 / 64 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_47m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_47m) 4 (25 / 49 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_47m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_47 : RandOK 3 (castQ (tabQ 3 R3_47p)) (castQ (tabQ 3 R3_47m)) (((539 / 512 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (539 / 512 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 3, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 1, 0] (by decide) R3_47_F)

/-- R2 random test n = 3, triple 48 (seed 11): Lambda* = 4182700/3734199 -/
def R3_48p : List ℚ := [(0 : ℚ), (10673 / 52500 : ℚ), (32227 / 157500 : ℚ), (4477 / 7500 : ℚ), (32539 / 157500 : ℚ), (23236 / 39375 : ℚ), (31043 / 52500 : ℚ), (1 : ℚ)]
def R3_48m : List ℚ := [(0 : ℚ), (96463 / 250000 : ℚ), (195793 / 500000 : ℚ), (44317 / 62500 : ℚ), (3839 / 10000 : ℚ), (71029 / 100000 : ℚ), (177819 / 250000 : ℚ), (1 : ℚ)]
theorem R3_48_F : Fgap (castQ (tabQ 3 R3_48p)) (castQ (tabQ 3 R3_48m)) (((4182700 / 3734199 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [4] [0] [0] [3] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_48p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_48p) 4 (32539 / 157500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_48p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_48m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_48m) 3 (44317 / 62500 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_48 : RandOK 3 (castQ (tabQ 3 R3_48p)) (castQ (tabQ 3 R3_48m)) (((4182700 / 3734199 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (4182700 / 3734199 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 6, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, 0, 1, 1, 1] (by decide) R3_48_F)

/-- R2 random test n = 3, triple 49 (seed 11): Lambda* = 1137100/941013 -/
def R3_49p : List ℚ := [(0 : ℚ), (996 / 11875 : ℚ), (1773 / 23750 : ℚ), (1008 / 2375 : ℚ), (1743 / 23750 : ℚ), (966 / 2375 : ℚ), (201 / 475 : ℚ), (1 : ℚ)]
def R3_49m : List ℚ := [(0 : ℚ), (49527 / 103750 : ℚ), (208041 / 415000 : ℚ), (374653 / 415000 : ℚ), (25946 / 51875 : ℚ), (368911 / 415000 : ℚ), (185099 / 207500 : ℚ), (1 : ℚ)]
theorem R3_49_F : Fgap (castQ (tabQ 3 R3_49p)) (castQ (tabQ 3 R3_49m)) (((1137100 / 941013 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, 0, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 1, 1, 1] 1 (by decide) (by decide) [6] [0] [0] [1] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_49p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_49p) 6 (201 / 475 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_49p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_49m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_49m) 1 (49527 / 103750 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_49 : RandOK 3 (castQ (tabQ 3 R3_49p)) (castQ (tabQ 3 R3_49m)) (((1137100 / 941013 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (1137100 / 941013 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, 0, 0, 1, 1, 1] (by decide) R3_49_F)

end FanO
