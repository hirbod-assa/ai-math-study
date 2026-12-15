import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 3, triple 50 (seed 11): Lambda* = 89404/11875 -/
def R3_50p : List ℚ := [(0 : ℚ), (2884 / 11875 : ℚ), (2884 / 11875 : ℚ), (28039 / 47500 : ℚ), (3353 / 14250 : ℚ), (57079 / 95000 : ℚ), (13981 / 23750 : ℚ), (1 : ℚ)]
def R3_50m : List ℚ := [(0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (30 / 31 : ℚ), (1 / 2 : ℚ), (30 / 31 : ℚ), (30 / 31 : ℚ), (1 : ℚ)]
theorem R3_50_F : Fgap (castQ (tabQ 3 R3_50p)) (castQ (tabQ 3 R3_50m)) (((89404 / 11875 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_50p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_50p) 1 (2884 / 11875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_50m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_50m) 6 (30 / 31 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_50m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_50 : RandOK 3 (castQ (tabQ 3 R3_50p)) (castQ (tabQ 3 R3_50m)) (((89404 / 11875 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (89404 / 11875 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_50_F)

/-- R2 random test n = 3, triple 51 (seed 11): Lambda* = 135567/130000 -/
def R3_51p : List ℚ := [(0 : ℚ), (291 / 5000 : ℚ), (15099 / 250000 : ℚ), (247 / 500 : ℚ), (759 / 12500 : ℚ), (5021 / 10000 : ℚ), (4961 / 10000 : ℚ), (1 : ℚ)]
def R3_51m : List ℚ := [(0 : ℚ), (14 / 27 : ℚ), (14 / 27 : ℚ), (25 / 27 : ℚ), (14 / 27 : ℚ), (25 / 27 : ℚ), (25 / 27 : ℚ), (1 : ℚ)]
theorem R3_51_F : Fgap (castQ (tabQ 3 R3_51p)) (castQ (tabQ 3 R3_51m)) (((135567 / 130000 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 1] 1 (by decide) (by decide) [0] [2] [0] [7] [5] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_51p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_51p) 5 (5021 / 10000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_51m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_51m) 2 (14 / 27 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_51m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_51 : RandOK 3 (castQ (tabQ 3 R3_51p)) (castQ (tabQ 3 R3_51m)) (((135567 / 130000 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (135567 / 130000 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 5, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 1] (by decide) R3_51_F)

/-- R2 random test n = 3, triple 52 (seed 11): Lambda* = 2321472/1945777 -/
def R3_52p : List ℚ := [(0 : ℚ), (209 / 6200 : ℚ), (634 / 19375 : ℚ), (7203 / 19375 : ℚ), (937 / 31000 : ℚ), (7284 / 19375 : ℚ), (14703 / 38750 : ℚ), (1 : ℚ)]
def R3_52m : List ℚ := [(0 : ℚ), (10551 / 20000 : ℚ), (62767 / 120000 : ℚ), (3007 / 3200 : ℚ), (63691 / 120000 : ℚ), (14979 / 16000 : ℚ), (18687 / 20000 : ℚ), (1 : ℚ)]
theorem R3_52_F : Fgap (castQ (tabQ 3 R3_52p)) (castQ (tabQ 3 R3_52m)) (((2321472 / 1945777 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [5] [0] [0] [2] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_52p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_52p) 5 (7284 / 19375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_52p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_52m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_52m) 2 (62767 / 120000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_52 : RandOK 3 (castQ (tabQ 3 R3_52p)) (castQ (tabQ 3 R3_52m)) (((2321472 / 1945777 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (2321472 / 1945777 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, -1, 0, 1, 1, 1] (by decide) R3_52_F)

/-- R2 random test n = 3, triple 53 (seed 11): Lambda* = 109375/79827 -/
def R3_53p : List ℚ := [(0 : ℚ), (5 / 22 : ℚ), (5 / 22 : ℚ), (1 / 2 : ℚ), (5 / 22 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ)]
def R3_53m : List ℚ := [(0 : ℚ), (85719 / 175000 : ℚ), (84831 / 175000 : ℚ), (3589 / 4375 : ℚ), (9813 / 21875 : ℚ), (36493 / 43750 : ℚ), (36457 / 43750 : ℚ), (1 : ℚ)]
theorem R3_53_F : Fgap (castQ (tabQ 3 R3_53p)) (castQ (tabQ 3 R3_53m)) (((109375 / 79827 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_53p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_53p) 1 (5 / 22 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_53m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_53m) 6 (36457 / 43750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_53m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_53 : RandOK 3 (castQ (tabQ 3 R3_53p)) (castQ (tabQ 3 R3_53m)) (((109375 / 79827 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (109375 / 79827 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_53_F)

/-- R2 random test n = 3, triple 54 (seed 11): Lambda* = 10630/1247 -/
def R3_54p : List ℚ := [(0 : ℚ), (2612 / 11875 : ℚ), (493 / 2375 : ℚ), (4937 / 9500 : ℚ), (1063 / 4750 : ℚ), (2577 / 4750 : ℚ), (129 / 250 : ℚ), (1 : ℚ)]
def R3_54m : List ℚ := [(0 : ℚ), (21207 / 23750 : ℚ), (21297 / 23750 : ℚ), (46253 / 47500 : ℚ), (10606 / 11875 : ℚ), (92517 / 95000 : ℚ), (92483 / 95000 : ℚ), (1 : ℚ)]
theorem R3_54_F : Fgap (castQ (tabQ 3 R3_54p)) (castQ (tabQ 3 R3_54m)) (((10630 / 1247 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1] 1 (by decide) (by decide) [0] [3] [0] [7] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_54p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_54p) 4 (1063 / 4750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_54m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_54m) 3 (46253 / 47500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_54m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_54 : RandOK 3 (castQ (tabQ 3 R3_54p)) (castQ (tabQ 3 R3_54m)) (((10630 / 1247 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (10630 / 1247 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 0, 1] (by decide) R3_54_F)

/-- R2 random test n = 3, triple 55 (seed 11): Lambda* = 2380417/2244000 -/
def R3_55p : List ℚ := [(0 : ℚ), (473 / 34000 : ℚ), (649 / 42500 : ℚ), (4553 / 10625 : ℚ), (149 / 10000 : ℚ), (35641 / 85000 : ℚ), (72239 / 170000 : ℚ), (1 : ℚ)]
def R3_55m : List ℚ := [(0 : ℚ), (40 / 71 : ℚ), (40 / 71 : ℚ), (66 / 71 : ℚ), (40 / 71 : ℚ), (66 / 71 : ℚ), (66 / 71 : ℚ), (1 : ℚ)]
theorem R3_55_F : Fgap (castQ (tabQ 3 R3_55p)) (castQ (tabQ 3 R3_55m)) (((2380417 / 2244000 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [4] [0] [0] [3] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_55p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_55p) 4 (149 / 10000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_55p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_55m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_55m) 3 (66 / 71 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_55 : RandOK 3 (castQ (tabQ 3 R3_55p)) (castQ (tabQ 3 R3_55m)) (((2380417 / 2244000 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (2380417 / 2244000 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 6, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, 0, 1, 1, 1] (by decide) R3_55_F)

/-- R2 random test n = 3, triple 56 (seed 11): Lambda* = 20736/2515 -/
def R3_56p : List ℚ := [(0 : ℚ), (5184 / 45625 : ℚ), (4904 / 45625 : ℚ), (21351 / 45625 : ℚ), (5136 / 45625 : ℚ), (8349 / 18250 : ℚ), (42273 / 91250 : ℚ), (1 : ℚ)]
def R3_56m : List ℚ := [(0 : ℚ), (50231 / 91250 : ℚ), (49637 / 91250 : ℚ), (359991 / 365000 : ℚ), (200561 / 365000 : ℚ), (45003 / 45625 : ℚ), (35997 / 36500 : ℚ), (1 : ℚ)]
theorem R3_56_F : Fgap (castQ (tabQ 3 R3_56p)) (castQ (tabQ 3 R3_56m)) (((20736 / 2515 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_56p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_56p) 1 (5184 / 45625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_56m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_56m) 6 (35997 / 36500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_56m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_56 : RandOK 3 (castQ (tabQ 3 R3_56p)) (castQ (tabQ 3 R3_56m)) (((20736 / 2515 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (20736 / 2515 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_56_F)

/-- R2 random test n = 3, triple 57 (seed 11): Lambda* = 10312/5577 -/
def R3_57p : List ℚ := [(0 : ℚ), (1839 / 8125 : ℚ), (3723 / 16250 : ℚ), (7511 / 13000 : ℚ), (3867 / 16250 : ℚ), (37497 / 65000 : ℚ), (35931 / 65000 : ℚ), (1 : ℚ)]
def R3_57m : List ℚ := [(0 : ℚ), (5113 / 10000 : ℚ), (36439 / 70000 : ℚ), (8713 / 10000 : ℚ), (8941 / 17500 : ℚ), (4367 / 5000 : ℚ), (1753 / 2000 : ℚ), (1 : ℚ)]
theorem R3_57_F : Fgap (castQ (tabQ 3 R3_57p)) (castQ (tabQ 3 R3_57m)) (((10312 / 5577 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1] 1 (by decide) (by decide) [0] [3] [0] [7] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_57p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_57p) 4 (3867 / 16250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_57m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_57m) 3 (8713 / 10000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_57m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_57 : RandOK 3 (castQ (tabQ 3 R3_57p)) (castQ (tabQ 3 R3_57m)) (((10312 / 5577 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (10312 / 5577 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 0, 1] (by decide) R3_57_F)

/-- R2 random test n = 3, triple 58 (seed 11): Lambda* = 122139/87172 -/
def R3_58p : List ℚ := [(0 : ℚ), (5958 / 23125 : ℚ), (5949 / 23125 : ℚ), (12259 / 23125 : ℚ), (5508 / 23125 : ℚ), (13612 / 23125 : ℚ), (26199 / 46250 : ℚ), (1 : ℚ)]
def R3_58m : List ℚ := [(0 : ℚ), (2956 / 5125 : ℚ), (14132 / 25625 : ℚ), (4113 / 5125 : ℚ), (14051 / 25625 : ℚ), (20613 / 25625 : ℚ), (20913 / 25625 : ℚ), (1 : ℚ)]
theorem R3_58_F : Fgap (castQ (tabQ 3 R3_58p)) (castQ (tabQ 3 R3_58m)) (((122139 / 87172 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_58p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_58p) 1 (5958 / 23125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_58m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_58m) 6 (20913 / 25625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_58m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_58 : RandOK 3 (castQ (tabQ 3 R3_58p)) (castQ (tabQ 3 R3_58m)) (((122139 / 87172 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (122139 / 87172 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_58_F)

/-- R2 random test n = 3, triple 59 (seed 11): Lambda* = 128093/97500 -/
def R3_59p : List ℚ := [(0 : ℚ), (2507 / 32500 : ℚ), (1251 / 16250 : ℚ), (8834 / 24375 : ℚ), (5037 / 65000 : ℚ), (17437 / 48750 : ℚ), (5873 / 16250 : ℚ), (1 : ℚ)]
def R3_59m : List ℚ := [(0 : ℚ), (21 / 29 : ℚ), (21 / 29 : ℚ), (25 / 29 : ℚ), (21 / 29 : ℚ), (25 / 29 : ℚ), (25 / 29 : ℚ), (1 : ℚ)]
theorem R3_59_F : Fgap (castQ (tabQ 3 R3_59p)) (castQ (tabQ 3 R3_59m)) (((128093 / 97500 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 1, 0] 1 (by decide) (by decide) [0] [4] [0] [7] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_59p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_59p) 3 (8834 / 24375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_59m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_59m) 4 (21 / 29 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_59m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_59 : RandOK 3 (castQ (tabQ 3 R3_59p)) (castQ (tabQ 3 R3_59m)) (((128093 / 97500 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (128093 / 97500 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 3, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 1, 0] (by decide) R3_59_F)

end FanO
