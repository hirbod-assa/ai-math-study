import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 3, triple 20 (seed 11): Lambda* = 60114/50759 -/
def R3_20p : List ℚ := [(0 : ℚ), (5598 / 40625 : ℚ), (9 / 65 : ℚ), (551 / 1250 : ℚ), (4473 / 32500 : ℚ), (19169 / 40625 : ℚ), (551 / 1250 : ℚ), (1 : ℚ)]
def R3_20m : List ℚ := [(0 : ℚ), (50759 / 107500 : ℚ), (49103 / 107500 : ℚ), (17301 / 21500 : ℚ), (12776 / 26875 : ℚ), (34449 / 43000 : ℚ), (17199 / 21500 : ℚ), (1 : ℚ)]
theorem R3_20_F : Fgap (castQ (tabQ 3 R3_20p)) (castQ (tabQ 3 R3_20m)) (((60114 / 50759 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, 0, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 1, 1, 1] 1 (by decide) (by decide) [6] [0] [0] [1] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_20p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_20p) 6 (551 / 1250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_20p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_20m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_20m) 1 (50759 / 107500 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_20 : RandOK 3 (castQ (tabQ 3 R3_20p)) (castQ (tabQ 3 R3_20m)) (((60114 / 50759 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (60114 / 50759 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, 0, 0, 1, 1, 1] (by decide) R3_20_F)

/-- R2 random test n = 3, triple 21 (seed 11): Lambda* = 191325/134839 -/
def R3_21p : List ℚ := [(0 : ℚ), (1223 / 16250 : ℚ), (2419 / 32500 : ℚ), (2347 / 10000 : ℚ), (1009 / 13000 : ℚ), (1223 / 5000 : ℚ), (509 / 2000 : ℚ), (1 : ℚ)]
def R3_21m : List ℚ := [(0 : ℚ), (135483 / 250000 : ℚ), (27483 / 50000 : ℚ), (110651 / 125000 : ℚ), (134839 / 250000 : ℚ), (22063 / 25000 : ℚ), (21853 / 25000 : ℚ), (1 : ℚ)]
theorem R3_21_F : Fgap (castQ (tabQ 3 R3_21p)) (castQ (tabQ 3 R3_21m)) (((191325 / 134839 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, 0, -1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, -1, 1, 1, 1] 1 (by decide) (by decide) [3] [0] [0] [4] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_21p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_21p) 3 (2347 / 10000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_21p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_21m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_21m) 4 (134839 / 250000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_21 : RandOK 3 (castQ (tabQ 3 R3_21p)) (castQ (tabQ 3 R3_21m)) (((191325 / 134839 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (191325 / 134839 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, 0, -1, 1, 1, 1] (by decide) R3_21_F)

/-- R2 random test n = 3, triple 22 (seed 11): Lambda* = 4972520/4129731 -/
def R3_22p : List ℚ := [(0 : ℚ), (5123 / 67500 : ℚ), (2533 / 33750 : ℚ), (979 / 2700 : ℚ), (1232 / 16875 : ℚ), (5123 / 13500 : ℚ), (1268 / 3375 : ℚ), (1 : ℚ)]
def R3_22m : List ℚ := [(0 : ℚ), (152953 / 295000 : ℚ), (16243 / 29500 : ℚ), (54261 / 59000 : ℚ), (31757 / 59000 : ℚ), (54387 / 59000 : ℚ), (53847 / 59000 : ℚ), (1 : ℚ)]
theorem R3_22_F : Fgap (castQ (tabQ 3 R3_22p)) (castQ (tabQ 3 R3_22m)) (((4972520 / 4129731 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, 0, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 1, 1, 1] 1 (by decide) (by decide) [6] [0] [0] [1] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_22p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_22p) 6 (1268 / 3375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_22p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_22m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_22m) 1 (152953 / 295000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_22 : RandOK 3 (castQ (tabQ 3 R3_22p)) (castQ (tabQ 3 R3_22m)) (((4972520 / 4129731 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (4972520 / 4129731 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, 0, 0, 1, 1, 1] (by decide) R3_22_F)

/-- R2 random test n = 3, triple 23 (seed 11): Lambda* = 237463/154900 -/
def R3_23p : List ℚ := [(0 : ℚ), (2416 / 15625 : ℚ), (5329 / 31250 : ℚ), (14053 / 31250 : ℚ), (2507 / 15625 : ℚ), (2139 / 5000 : ℚ), (24127 / 50000 : ℚ), (1 : ℚ)]
def R3_23m : List ℚ := [(0 : ℚ), (8357 / 20750 : ℚ), (1549 / 4150 : ℚ), (31189 / 41500 : ℚ), (33479 / 83000 : ℚ), (62483 / 83000 : ℚ), (61979 / 83000 : ℚ), (1 : ℚ)]
theorem R3_23_F : Fgap (castQ (tabQ 3 R3_23p)) (castQ (tabQ 3 R3_23m)) (((237463 / 154900 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [5] [0] [0] [2] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_23p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_23p) 5 (2139 / 5000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_23p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_23m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_23m) 2 (1549 / 4150 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_23 : RandOK 3 (castQ (tabQ 3 R3_23p)) (castQ (tabQ 3 R3_23m)) (((237463 / 154900 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (237463 / 154900 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, -1, 0, 1, 1, 1] (by decide) R3_23_F)

/-- R2 random test n = 3, triple 24 (seed 11): Lambda* = 112216/81071 -/
def R3_24p : List ℚ := [(0 : ℚ), (199 / 1250 : ℚ), (62 / 375 : ℚ), (1477 / 3125 : ℚ), (108 / 625 : ℚ), (4592 / 9375 : ℚ), (287 / 625 : ℚ), (1 : ℚ)]
def R3_24m : List ℚ := [(0 : ℚ), (81071 / 207500 : ℚ), (166783 / 415000 : ℚ), (3213 / 4150 : ℚ), (43927 / 103750 : ℚ), (308 / 415 : ℚ), (7763 / 10375 : ℚ), (1 : ℚ)]
theorem R3_24_F : Fgap (castQ (tabQ 3 R3_24p)) (castQ (tabQ 3 R3_24m)) (((112216 / 81071 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, 0, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 1, 1, 1] 1 (by decide) (by decide) [6] [0] [0] [1] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_24p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_24p) 6 (287 / 625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_24p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_24m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_24m) 1 (81071 / 207500 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_24 : RandOK 3 (castQ (tabQ 3 R3_24p)) (castQ (tabQ 3 R3_24m)) (((112216 / 81071 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (112216 / 81071 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, 0, 0, 1, 1, 1] (by decide) R3_24_F)

/-- R2 random test n = 3, triple 25 (seed 11): Lambda* = 1597579/1419056 -/
def R3_25p : List ℚ := [(0 : ℚ), (14571 / 77500 : ℚ), (7467 / 38750 : ℚ), (4599 / 7750 : ℚ), (13977 / 77500 : ℚ), (40347 / 77500 : ℚ), (10062 / 19375 : ℚ), (1 : ℚ)]
def R3_25m : List ℚ := [(0 : ℚ), (11522 / 26875 : ℚ), (11444 / 26875 : ℚ), (39241 / 53750 : ℚ), (11288 / 26875 : ℚ), (40561 / 53750 : ℚ), (1633 / 2150 : ℚ), (1 : ℚ)]
theorem R3_25_F : Fgap (castQ (tabQ 3 R3_25p)) (castQ (tabQ 3 R3_25m)) (((1597579 / 1419056 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [4] [0] [0] [3] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_25p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_25p) 4 (13977 / 77500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_25p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_25m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_25m) 3 (39241 / 53750 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_25 : RandOK 3 (castQ (tabQ 3 R3_25p)) (castQ (tabQ 3 R3_25m)) (((1597579 / 1419056 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (1597579 / 1419056 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, 0, 1, 1, 1] (by decide) R3_25_F)

/-- R2 random test n = 3, triple 26 (seed 11): Lambda* = 180625/45838 -/
def R3_26p : List ℚ := [(0 : ℚ), (17 / 82 : ℚ), (17 / 82 : ℚ), (22 / 41 : ℚ), (17 / 82 : ℚ), (22 / 41 : ℚ), (22 / 41 : ℚ), (1 : ℚ)]
def R3_26m : List ℚ := [(0 : ℚ), (6033 / 8500 : ℚ), (12077 / 17000 : ℚ), (10066 / 10625 : ℚ), (11923 / 17000 : ℚ), (80363 / 85000 : ℚ), (40253 / 42500 : ℚ), (1 : ℚ)]
theorem R3_26_F : Fgap (castQ (tabQ 3 R3_26p)) (castQ (tabQ 3 R3_26m)) (((180625 / 45838 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1] 1 (by decide) (by decide) [0] [3] [0] [7] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_26p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_26p) 4 (17 / 82 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_26m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_26m) 3 (10066 / 10625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_26m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_26 : RandOK 3 (castQ (tabQ 3 R3_26p)) (castQ (tabQ 3 R3_26m)) (((180625 / 45838 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (180625 / 45838 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 0, 1] (by decide) R3_26_F)

/-- R2 random test n = 3, triple 27 (seed 11): Lambda* = 467509/366510 -/
def R3_27p : List ℚ := [(0 : ℚ), (2423 / 12500 : ℚ), (1011 / 5000 : ℚ), (147233 / 300000 : ℚ), (989 / 5000 : ℚ), (72181 / 150000 : ℚ), (9541 / 18750 : ℚ), (1 : ℚ)]
def R3_27m : List ℚ := [(0 : ℚ), (18408 / 30625 : ℚ), (18978 / 30625 : ℚ), (1019 / 1225 : ℚ), (74373 / 122500 : ℚ), (25628 / 30625 : ℚ), (25601 / 30625 : ℚ), (1 : ℚ)]
theorem R3_27_F : Fgap (castQ (tabQ 3 R3_27p)) (castQ (tabQ 3 R3_27m)) (((467509 / 366510 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 1, 1] 1 (by decide) (by decide) [0] [1] [0] [7] [6] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_27p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_27p) 6 (9541 / 18750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_27m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_27m) 1 (18408 / 30625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_27m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_27 : RandOK 3 (castQ (tabQ 3 R3_27p)) (castQ (tabQ 3 R3_27m)) (((467509 / 366510 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (467509 / 366510 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 6, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 1, 1] (by decide) R3_27_F)

/-- R2 random test n = 3, triple 28 (seed 11): Lambda* = 76787/40040 -/
def R3_28p : List ℚ := [(0 : ℚ), (7431 / 45500 : ℚ), (3021 / 18200 : ℚ), (2518 / 4375 : ℚ), (7431 / 45500 : ℚ), (709 / 1250 : ℚ), (5043 / 8750 : ℚ), (1 : ℚ)]
def R3_28m : List ℚ := [(0 : ℚ), (10314 / 19375 : ℚ), (2211 / 3875 : ℚ), (709 / 775 : ℚ), (411 / 775 : ℚ), (17599 / 19375 : ℚ), (17446 / 19375 : ℚ), (1 : ℚ)]
theorem R3_28_F : Fgap (castQ (tabQ 3 R3_28p)) (castQ (tabQ 3 R3_28m)) (((76787 / 40040 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1] 1 (by decide) (by decide) [0] [3] [0] [7] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_28p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_28p) 4 (7431 / 45500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_28m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_28m) 3 (709 / 775 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_28m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_28 : RandOK 3 (castQ (tabQ 3 R3_28p)) (castQ (tabQ 3 R3_28m)) (((76787 / 40040 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (76787 / 40040 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 0, 1] (by decide) R3_28_F)

/-- R2 random test n = 3, triple 29 (seed 11): Lambda* = 6837607/5715600 -/
def R3_29p : List ℚ := [(0 : ℚ), (17381 / 82500 : ℚ), (17507 / 82500 : ℚ), (184519 / 330000 : ℚ), (11739 / 55000 : ℚ), (184297 / 330000 : ℚ), (183631 / 330000 : ℚ), (1 : ℚ)]
def R3_29m : List ℚ := [(0 : ℚ), (12694 / 29375 : ℚ), (12694 / 29375 : ℚ), (21497 / 29375 : ℚ), (433 / 1175 : ℚ), (22199 / 29375 : ℚ), (4384 / 5875 : ℚ), (1 : ℚ)]
theorem R3_29_F : Fgap (castQ (tabQ 3 R3_29p)) (castQ (tabQ 3 R3_29m)) (((6837607 / 5715600 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, 0, -1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, -1, 1, 1, 1] 1 (by decide) (by decide) [3] [0] [0] [4] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_29p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_29p) 3 (184519 / 330000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_29p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_29m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_29m) 4 (433 / 1175 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_29 : RandOK 3 (castQ (tabQ 3 R3_29p)) (castQ (tabQ 3 R3_29m)) (((6837607 / 5715600 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (6837607 / 5715600 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, 0, -1, 1, 1, 1] (by decide) R3_29_F)

end FanO
