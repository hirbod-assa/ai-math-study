import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 4, triple 90 (seed 12): Lambda* = 193460/147823 -/
def R4_90p : List ℚ := [(0 : ℚ), (1017 / 14600 : ℚ), (121 / 1825 : ℚ), (5319 / 14600 : ℚ), (1023 / 14600 : ℚ), (28323 / 73000 : ℚ), (1107 / 2920 : ℚ), (8577 / 18250 : ℚ), (1041 / 14600 : ℚ), (6723 / 18250 : ℚ), (2619 / 7300 : ℚ), (1737 / 3650 : ℚ), (13581 / 36500 : ℚ), (4626 / 9125 : ℚ), (918 / 1825 : ℚ), (1 : ℚ)]
def R4_90m : List ℚ := [(0 : ℚ), (85863 / 182500 : ℚ), (33353 / 73000 : ℚ), (29437 / 45625 : ℚ), (74137 / 182500 : ℚ), (32209 / 45625 : ℚ), (5828 / 9125 : ℚ), (67967 / 73000 : ℚ), (147823 / 365000 : ℚ), (31087 / 45625 : ℚ), (31681 / 45625 : ℚ), (33967 / 36500 : ℚ), (30691 / 45625 : ℚ), (33989 / 36500 : ℚ), (67923 / 73000 : ℚ), (1 : ℚ)]
theorem R4_90_F : Fgap (castQ (tabQ 4 R4_90p)) (castQ (tabQ 4 R4_90m)) (((193460 / 147823 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, 0, 0, -1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, 0, -1, 1, 1, 1, 1] 1 (by decide) (by decide) [7] [0] [0] [8] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_90p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_90p) 7 (8577 / 18250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_90p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_90m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_90m) 8 (147823 / 365000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_90 : RandOK 4 (castQ (tabQ 4 R4_90p)) (castQ (tabQ 4 R4_90m)) (((193460 / 147823 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (193460 / 147823 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, 0, 0, -1, 1, 1, 1, 1] (by decide) R4_90_F)

/-- R2 random test n = 4, triple 91 (seed 12): Lambda* = 12151/9200 -/
def R4_91p : List ℚ := [(0 : ℚ), (6941 / 56250 : ℚ), (6171 / 50000 : ℚ), (12151 / 37500 : ℚ), (27511 / 225000 : ℚ), (9019 / 28125 : ℚ), (72529 / 225000 : ℚ), (2489 / 4500 : ℚ), (6149 / 50000 : ℚ), (18299 / 56250 : ℚ), (2929 / 9000 : ℚ), (4999 / 9000 : ℚ), (2001 / 6250 : ℚ), (69 / 125 : ℚ), (4987 / 9000 : ℚ), (1 : ℚ)]
def R4_91m : List ℚ := [(0 : ℚ), (6109 / 12500 : ℚ), (3049 / 6250 : ℚ), (283 / 375 : ℚ), (1354 / 3125 : ℚ), (6899 / 9375 : ℚ), (6707 / 9375 : ℚ), (5667 / 6250 : ℚ), (2829 / 6250 : ℚ), (1387 / 1875 : ℚ), (6779 / 9375 : ℚ), (563 / 625 : ℚ), (283 / 375 : ℚ), (5599 / 6250 : ℚ), (5653 / 6250 : ℚ), (1 : ℚ)]
theorem R4_91_F : Fgap (castQ (tabQ 4 R4_91p)) (castQ (tabQ 4 R4_91m)) (((12151 / 9200 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 0, 1] 1 (by decide) (by decide) [0] [7] [0] [15] [8] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_91p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_91p) 8 (6149 / 50000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_91m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_91m) 7 (5667 / 6250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_91m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_91 : RandOK 4 (castQ (tabQ 4 R4_91p)) (castQ (tabQ 4 R4_91m)) (((12151 / 9200 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (12151 / 9200 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 3, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 0, 1] (by decide) R4_91_F)

/-- R2 random test n = 4, triple 92 (seed 12): Lambda* = 49552/14885 -/
def R4_92p : List ℚ := [(0 : ℚ), (4753 / 32500 : ℚ), (1771 / 13000 : ℚ), (652 / 1625 : ℚ), (9317 / 65000 : ℚ), (1121 / 3250 : ℚ), (113 / 325 : ℚ), (3849 / 6500 : ℚ), (1813 / 13000 : ℚ), (229 / 650 : ℚ), (116 / 325 : ℚ), (978 / 1625 : ℚ), (5 / 13 : ℚ), (3921 / 6500 : ℚ), (4011 / 6500 : ℚ), (1 : ℚ)]
def R4_92m : List ℚ := [(0 : ℚ), (119 / 250 : ℚ), (1121 / 2500 : ℚ), (1671 / 1900 : ℚ), (1301 / 2500 : ℚ), (2043 / 2375 : ℚ), (8397 / 9500 : ℚ), (2262 / 2375 : ℚ), (1181 / 2500 : ℚ), (1623 / 1900 : ℚ), (1659 / 1900 : ℚ), (2256 / 2375 : ℚ), (1671 / 1900 : ℚ), (11283 / 11875 : ℚ), (4509 / 4750 : ℚ), (1 : ℚ)]
theorem R4_92_F : Fgap (castQ (tabQ 4 R4_92p)) (castQ (tabQ 4 R4_92m)) (((49552 / 14885 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 1, 0, 0] 1 (by decide) (by decide) [0] [12] [0] [15] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_92p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_92p) 3 (652 / 1625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_92m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_92m) 12 (1671 / 1900 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_92m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_92 : RandOK 4 (castQ (tabQ 4 R4_92p)) (castQ (tabQ 4 R4_92m)) (((49552 / 14885 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (49552 / 14885 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 3, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 1, 0, 0] (by decide) R4_92_F)

/-- R2 random test n = 4, triple 93 (seed 12): Lambda* = 12515/9063 -/
def R4_93p : List ℚ := [(0 : ℚ), (2563 / 23750 : ℚ), (257 / 2500 : ℚ), (32227 / 118750 : ℚ), (2503 / 23750 : ℚ), (12649 / 47500 : ℚ), (3419 / 12500 : ℚ), (34013 / 59375 : ℚ), (991 / 9500 : ℚ), (13117 / 47500 : ℚ), (64727 / 237500 : ℚ), (35357 / 59375 : ℚ), (12883 / 47500 : ℚ), (36029 / 59375 : ℚ), (34853 / 59375 : ℚ), (1 : ℚ)]
def R4_93m : List ℚ := [(0 : ℚ), (8737 / 18750 : ℚ), (1662 / 3125 : ℚ), (6437 / 9375 : ℚ), (2811 / 6250 : ℚ), (5969 / 9375 : ℚ), (6034 / 9375 : ℚ), (5707 / 6250 : ℚ), (3153 / 6250 : ℚ), (1277 / 1875 : ℚ), (3949 / 6250 : ℚ), (5773 / 6250 : ℚ), (12679 / 18750 : ℚ), (576 / 625 : ℚ), (2878 / 3125 : ℚ), (1 : ℚ)]
theorem R4_93_F : Fgap (castQ (tabQ 4 R4_93p)) (castQ (tabQ 4 R4_93m)) (((12515 / 9063 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 1, 0] 1 (by decide) (by decide) [0] [11] [0] [15] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_93p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_93p) 4 (2503 / 23750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_93m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_93m) 11 (5773 / 6250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_93m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_93 : RandOK 4 (castQ (tabQ 4 R4_93p)) (castQ (tabQ 4 R4_93m)) (((12515 / 9063 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (12515 / 9063 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 1, 0] (by decide) R4_93_F)

/-- R2 random test n = 4, triple 94 (seed 12): Lambda* = 90000/42527 -/
def R4_94p : List ℚ := [(0 : ℚ), (11 / 86 : ℚ), (11 / 86 : ℚ), (21 / 43 : ℚ), (11 / 86 : ℚ), (21 / 43 : ℚ), (21 / 43 : ℚ), (55 / 86 : ℚ), (11 / 86 : ℚ), (21 / 43 : ℚ), (21 / 43 : ℚ), (55 / 86 : ℚ), (21 / 43 : ℚ), (55 / 86 : ℚ), (55 / 86 : ℚ), (1 : ℚ)]
def R4_94m : List ℚ := [(0 : ℚ), (9071 / 22500 : ℚ), (911 / 2250 : ℚ), (5701 / 7500 : ℚ), (3041 / 7500 : ℚ), (949 / 1250 : ℚ), (23077 / 30000 : ℚ), (2333 / 2500 : ℚ), (4633 / 11250 : ℚ), (284 / 375 : ℚ), (1517 / 2000 : ℚ), (2807 / 3000 : ℚ), (22769 / 30000 : ℚ), (1169 / 1250 : ℚ), (1754 / 1875 : ℚ), (1 : ℚ)]
theorem R4_94_F : Fgap (castQ (tabQ 4 R4_94p)) (castQ (tabQ 4 R4_94m)) (((90000 / 42527 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 1] 1 (by decide) (by decide) [0] [6] [0] [15] [9] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_94p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_94p) 9 (21 / 43 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_94m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_94m) 6 (23077 / 30000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_94m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_94 : RandOK 4 (castQ (tabQ 4 R4_94p)) (castQ (tabQ 4 R4_94m)) (((90000 / 42527 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (90000 / 42527 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 9, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 1] (by decide) R4_94_F)

/-- R2 random test n = 4, triple 95 (seed 12): Lambda* = 379080/156713 -/
def R4_95p : List ℚ := [(0 : ℚ), (1437 / 16750 : ℚ), (681 / 8375 : ℚ), (492 / 1675 : ℚ), (57 / 670 : ℚ), (462 / 1675 : ℚ), (519 / 1675 : ℚ), (1036 / 1675 : ℚ), (702 / 8375 : ℚ), (101 / 335 : ℚ), (101 / 335 : ℚ), (1074 / 1675 : ℚ), (501 / 1675 : ℚ), (206 / 335 : ℚ), (1096 / 1675 : ℚ), (1 : ℚ)]
def R4_95m : List ℚ := [(0 : ℚ), (31471 / 67500 : ℚ), (8272 / 16875 : ℚ), (12767 / 16875 : ℚ), (8174 / 16875 : ℚ), (51523 / 67500 : ℚ), (41273 / 54000 : ℚ), (65161 / 67500 : ℚ), (1909 / 3750 : ℚ), (2608 / 3375 : ℚ), (7751 / 10000 : ℚ), (130021 / 135000 : ℚ), (12676 / 16875 : ℚ), (14453 / 15000 : ℚ), (577 / 600 : ℚ), (1 : ℚ)]
theorem R4_95_F : Fgap (castQ (tabQ 4 R4_95p)) (castQ (tabQ 4 R4_95m)) (((379080 / 156713 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 0, 1] 1 (by decide) (by decide) [0] [7] [0] [15] [8] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_95p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_95p) 8 (702 / 8375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_95m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_95m) 7 (65161 / 67500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_95m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_95 : RandOK 4 (castQ (tabQ 4 R4_95p)) (castQ (tabQ 4 R4_95m)) (((379080 / 156713 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (379080 / 156713 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 0, 1] (by decide) R4_95_F)

/-- R2 random test n = 4, triple 96 (seed 12): Lambda* = 11967654/8974745 -/
def R4_96p : List ℚ := [(0 : ℚ), (5517 / 43000 : ℚ), (5121 / 43000 : ℚ), (15 / 43 : ℚ), (261 / 2150 : ℚ), (2901 / 8600 : ℚ), (2073 / 5375 : ℚ), (2743 / 4300 : ℚ), (1217 / 10750 : ℚ), (2769 / 8600 : ℚ), (14307 / 43000 : ℚ), (61997 / 107500 : ℚ), (13713 / 43000 : ℚ), (58851 / 107500 : ℚ), (30927 / 53750 : ℚ), (1 : ℚ)]
def R4_96m : List ℚ := [(0 : ℚ), (104233 / 307500 : ℚ), (41743 / 123000 : ℚ), (7393 / 12300 : ℚ), (208217 / 615000 : ℚ), (7309 / 12300 : ℚ), (295 / 492 : ℚ), (33853 / 41000 : ℚ), (52241 / 153750 : ℚ), (7267 / 12300 : ℚ), (721 / 1230 : ℚ), (169601 / 205000 : ℚ), (7171 / 12300 : ℚ), (170819 / 205000 : ℚ), (42647 / 51250 : ℚ), (1 : ℚ)]
theorem R4_96_F : Fgap (castQ (tabQ 4 R4_96p)) (castQ (tabQ 4 R4_96m)) (((11967654 / 8974745 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [13] [0] [0] [2] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_96p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_96p) 13 (58851 / 107500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_96p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_96m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_96m) 2 (41743 / 123000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_96 : RandOK 4 (castQ (tabQ 4 R4_96p)) (castQ (tabQ 4 R4_96m)) (((11967654 / 8974745 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (11967654 / 8974745 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, 0, 0, 1, 1, 1, 1] (by decide) R4_96_F)

/-- R2 random test n = 4, triple 97 (seed 12): Lambda* = 157612/102125 -/
def R4_97p : List ℚ := [(0 : ℚ), (303 / 5375 : ℚ), (1237 / 21500 : ℚ), (7061 / 26875 : ℚ), (306 / 5375 : ℚ), (7084 / 26875 : ℚ), (7199 / 26875 : ℚ), (16458 / 26875 : ℚ), (1209 / 21500 : ℚ), (29279 / 107500 : ℚ), (29417 / 107500 : ℚ), (15678 / 26875 : ℚ), (2921 / 10750 : ℚ), (16887 / 26875 : ℚ), (16653 / 26875 : ℚ), (1 : ℚ)]
def R4_97m : List ℚ := [(0 : ℚ), (3991 / 7000 : ℚ), (83 / 140 : ℚ), (5917 / 7875 : ℚ), (3853 / 7000 : ℚ), (5891 / 7875 : ℚ), (5921 / 7875 : ℚ), (9511 / 10500 : ℚ), (2057 / 3500 : ℚ), (847 / 1125 : ℚ), (851 / 1125 : ℚ), (3161 / 3500 : ℚ), (5863 / 7875 : ℚ), (9491 / 10500 : ℚ), (4727 / 5250 : ℚ), (1 : ℚ)]
theorem R4_97_F : Fgap (castQ (tabQ 4 R4_97p)) (castQ (tabQ 4 R4_97m)) (((157612 / 102125 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 1, 1] 1 (by decide) (by decide) [0] [2] [0] [15] [13] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_97p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_97p) 13 (16887 / 26875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_97m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_97m) 2 (83 / 140 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_97m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_97 : RandOK 4 (castQ (tabQ 4 R4_97p)) (castQ (tabQ 4 R4_97m)) (((157612 / 102125 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (157612 / 102125 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 13, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 1, 1] (by decide) R4_97_F)

/-- R2 random test n = 4, triple 98 (seed 12): Lambda* = 51550/30069 -/
def R4_98p : List ℚ := [(0 : ℚ), (2883 / 26000 : ℚ), (2967 / 26000 : ℚ), (241 / 780 : ℚ), (3093 / 26000 : ℚ), (259 / 780 : ℚ), (959 / 3120 : ℚ), (13653 / 26000 : ℚ), (303 / 2600 : ℚ), (1031 / 3120 : ℚ), (67 / 208 : ℚ), (41779 / 78000 : ℚ), (127 / 390 : ℚ), (4141 / 7800 : ℚ), (13981 / 26000 : ℚ), (1 : ℚ)]
def R4_98m : List ℚ := [(0 : ℚ), (192891 / 380000 : ℚ), (100053 / 190000 : ℚ), (12173 / 15200 : ℚ), (99831 / 190000 : ℚ), (15187 / 19000 : ℚ), (3229 / 4000 : ℚ), (345861 / 380000 : ℚ), (192891 / 380000 : ℚ), (30491 / 38000 : ℚ), (60703 / 76000 : ℚ), (86187 / 95000 : ℚ), (60901 / 76000 : ℚ), (172773 / 190000 : ℚ), (34437 / 38000 : ℚ), (1 : ℚ)]
theorem R4_98_F : Fgap (castQ (tabQ 4 R4_98p)) (castQ (tabQ 4 R4_98m)) (((51550 / 30069 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 1] 1 (by decide) (by decide) [0] [6] [0] [15] [9] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_98p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_98p) 9 (1031 / 3120 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_98m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_98m) 6 (3229 / 4000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_98m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_98 : RandOK 4 (castQ (tabQ 4 R4_98p)) (castQ (tabQ 4 R4_98m)) (((51550 / 30069 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (51550 / 30069 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 9, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 1] (by decide) R4_98_F)

/-- R2 random test n = 4, triple 99 (seed 12): Lambda* = 209753/173250 -/
def R4_99p : List ℚ := [(0 : ℚ), (4953 / 137500 : ℚ), (5039 / 137500 : ℚ), (32227 / 137500 : ℚ), (459 / 12500 : ℚ), (2613 / 11000 : ℚ), (2951 / 12500 : ℚ), (17374 / 34375 : ℚ), (5031 / 137500 : ℚ), (64389 / 275000 : ℚ), (65247 / 275000 : ℚ), (17542 / 34375 : ℚ), (13091 / 55000 : ℚ), (17346 / 34375 : ℚ), (34741 / 68750 : ℚ), (1 : ℚ)]
def R4_99m : List ℚ := [(0 : ℚ), (22921 / 47500 : ℚ), (2599 / 4750 : ℚ), (10099 / 15000 : ℚ), (46733 / 95000 : ℚ), (63 / 100 : ℚ), (10297 / 15000 : ℚ), (89571 / 95000 : ℚ), (45149 / 95000 : ℚ), (5143 / 7500 : ℚ), (641 / 1000 : ℚ), (44923 / 47500 : ℚ), (9703 / 15000 : ℚ), (45187 / 47500 : ℚ), (11261 / 11875 : ℚ), (1 : ℚ)]
theorem R4_99_F : Fgap (castQ (tabQ 4 R4_99p)) (castQ (tabQ 4 R4_99m)) (((209753 / 173250 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, -1, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, -1, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [10] [0] [0] [5] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_99p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_99p) 10 (65247 / 275000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_99p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_99m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_99m) 5 (63 / 100 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_99 : RandOK 4 (castQ (tabQ 4 R4_99p)) (castQ (tabQ 4 R4_99m)) (((209753 / 173250 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (209753 / 173250 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 5, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, -1, 0, 1, 1, 1, 1] (by decide) R4_99_F)

end FanO
