import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 4, triple 20 (seed 12): Lambda* = 1093265/329868 -/
def R4_20p : List ℚ := [(0 : ℚ), (509 / 6600 : ℚ), (5333 / 66000 : ℚ), (14789 / 41250 : ℚ), (1259 / 16500 : ℚ), (30199 / 82500 : ℚ), (22379 / 66000 : ℚ), (74431 / 165000 : ℚ), (58 / 825 : ℚ), (2783 / 7500 : ℚ), (123487 / 330000 : ℚ), (83917 / 165000 : ℚ), (112723 / 330000 : ℚ), (159743 / 330000 : ℚ), (162533 / 330000 : ℚ), (1 : ℚ)]
def R4_20m : List ℚ := [(0 : ℚ), (28417 / 51250 : ℚ), (14519 / 25625 : ℚ), (20649 / 25625 : ℚ), (28939 / 51250 : ℚ), (20583 / 25625 : ℚ), (4143 / 5125 : ℚ), (99987 / 102500 : ℚ), (5813 / 10250 : ℚ), (4117 / 5125 : ℚ), (20527 / 25625 : ℚ), (99959 / 102500 : ℚ), (20551 / 25625 : ℚ), (100001 / 102500 : ℚ), (24991 / 25625 : ℚ), (1 : ℚ)]
theorem R4_20_F : Fgap (castQ (tabQ 4 R4_20p)) (castQ (tabQ 4 R4_20m)) (((1093265 / 329868 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_20p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_20p) 2 (5333 / 66000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_20m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_20m) 13 (100001 / 102500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_20m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_20 : RandOK 4 (castQ (tabQ 4 R4_20p)) (castQ (tabQ 4 R4_20m)) (((1093265 / 329868 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (1093265 / 329868 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_20_F)

/-- R2 random test n = 4, triple 21 (seed 12): Lambda* = 443207/373389 -/
def R4_21p : List ℚ := [(0 : ℚ), (604 / 44375 : ℚ), (131 / 8875 : ℚ), (3453 / 17750 : ℚ), (1337 / 88750 : ℚ), (3471 / 17750 : ℚ), (15 / 71 : ℚ), (4068 / 8875 : ℚ), (619 / 44375 : ℚ), (723 / 3550 : ℚ), (3867 / 17750 : ℚ), (4014 / 8875 : ℚ), (384 / 1775 : ℚ), (23148 / 44375 : ℚ), (20232 / 44375 : ℚ), (1 : ℚ)]
def R4_21m : List ℚ := [(0 : ℚ), (164101 / 310000 : ℚ), (82819 / 155000 : ℚ), (1049 / 1550 : ℚ), (165667 / 310000 : ℚ), (5243 / 7750 : ℚ), (2093 / 3100 : ℚ), (57027 / 62000 : ℚ), (82123 / 155000 : ℚ), (10483 / 15500 : ℚ), (5263 / 7750 : ℚ), (28517 / 31000 : ℚ), (5259 / 7750 : ℚ), (57031 / 62000 : ℚ), (28503 / 31000 : ℚ), (1 : ℚ)]
theorem R4_21_F : Fgap (castQ (tabQ 4 R4_21p)) (castQ (tabQ 4 R4_21m)) (((443207 / 373389 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, -1, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, -1, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [9] [0] [0] [6] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_21p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_21p) 9 (723 / 3550 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_21p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_21m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_21m) 6 (2093 / 3100 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_21 : RandOK 4 (castQ (tabQ 4 R4_21p)) (castQ (tabQ 4 R4_21m)) (((443207 / 373389 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (443207 / 373389 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 12, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, -1, 0, 1, 1, 1, 1] (by decide) R4_21_F)

/-- R2 random test n = 4, triple 22 (seed 12): Lambda* = 562606/349375 -/
def R4_22p : List ℚ := [(0 : ℚ), (629 / 26875 : ℚ), (674 / 26875 : ℚ), (42 / 125 : ℚ), (652 / 26875 : ℚ), (1652 / 5375 : ℚ), (8372 / 26875 : ℚ), (11458 / 26875 : ℚ), (673 / 26875 : ℚ), (378 / 1075 : ℚ), (364 / 1075 : ℚ), (2261 / 5375 : ℚ), (9338 / 26875 : ℚ), (11101 / 26875 : ℚ), (10081 / 26875 : ℚ), (1 : ℚ)]
def R4_22m : List ℚ := [(0 : ℚ), (26041 / 66875 : ℚ), (39 / 107 : ℚ), (365611 / 535000 : ℚ), (54581 / 133750 : ℚ), (74693 / 107000 : ℚ), (379933 / 535000 : ℚ), (64368 / 66875 : ℚ), (4994 / 13375 : ℚ), (184769 / 267500 : ℚ), (46943 / 66875 : ℚ), (128827 / 133750 : ℚ), (187541 / 267500 : ℚ), (64501 / 66875 : ℚ), (64508 / 66875 : ℚ), (1 : ℚ)]
theorem R4_22_F : Fgap (castQ (tabQ 4 R4_22p)) (castQ (tabQ 4 R4_22m)) (((562606 / 349375 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_22p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_22p) 14 (10081 / 26875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_22p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_22m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_22m) 1 (26041 / 66875 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_22 : RandOK 4 (castQ (tabQ 4 R4_22p)) (castQ (tabQ 4 R4_22m)) (((562606 / 349375 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (562606 / 349375 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_22_F)

/-- R2 random test n = 4, triple 23 (seed 12): Lambda* = 418647/85540 -/
def R4_23p : List ℚ := [(0 : ℚ), (7899 / 87500 : ℚ), (3687 / 43750 : ℚ), (13423 / 43750 : ℚ), (3561 / 43750 : ℚ), (78151 / 262500 : ℚ), (78151 / 262500 : ℚ), (21879 / 35000 : ℚ), (2811 / 35000 : ℚ), (54343 / 175000 : ℚ), (36797 / 131250 : ℚ), (15977 / 26250 : ℚ), (25327 / 87500 : ℚ), (10621 / 17500 : ℚ), (68549 / 105000 : ℚ), (1 : ℚ)]
def R4_23m : List ℚ := [(0 : ℚ), (3153 / 6625 : ℚ), (15877 / 33125 : ℚ), (24389 / 33125 : ℚ), (16549 / 33125 : ℚ), (24584 / 33125 : ℚ), (24649 / 33125 : ℚ), (6496 / 6625 : ℚ), (289 / 625 : ℚ), (24714 / 33125 : ℚ), (24896 / 33125 : ℚ), (614 / 625 : ℚ), (5091 / 6625 : ℚ), (32453 / 33125 : ℚ), (32514 / 33125 : ℚ), (1 : ℚ)]
theorem R4_23_F : Fgap (castQ (tabQ 4 R4_23p)) (castQ (tabQ 4 R4_23m)) (((418647 / 85540 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_23p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_23p) 1 (7899 / 87500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_23m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_23m) 14 (32514 / 33125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_23m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_23 : RandOK 4 (castQ (tabQ 4 R4_23p)) (castQ (tabQ 4 R4_23m)) (((418647 / 85540 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (418647 / 85540 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 0] (by decide) R4_23_F)

/-- R2 random test n = 4, triple 24 (seed 12): Lambda* = 531058/69977 -/
def R4_24p : List ℚ := [(0 : ℚ), (1199 / 18125 : ℚ), (2629 / 36250 : ℚ), (22382 / 54375 : ℚ), (2401 / 36250 : ℚ), (47443 / 108750 : ℚ), (45277 / 108750 : ℚ), (1259 / 2175 : ℚ), (1193 / 18125 : ℚ), (49153 / 108750 : ℚ), (24548 / 54375 : ℚ), (1217 / 2175 : ℚ), (22553 / 54375 : ℚ), (2521 / 4350 : ℚ), (2509 / 4350 : ℚ), (1 : ℚ)]
def R4_24m : List ℚ := [(0 : ℚ), (104261 / 252500 : ℚ), (1711 / 5050 : ℚ), (1757 / 2525 : ℚ), (101993 / 252500 : ℚ), (8803 / 12625 : ℚ), (8902 / 12625 : ℚ), (124931 / 126250 : ℚ), (25451 / 63125 : ℚ), (17813 / 25250 : ℚ), (17867 / 25250 : ℚ), (62509 / 63125 : ℚ), (17597 / 25250 : ℚ), (250087 / 252500 : ℚ), (249889 / 252500 : ℚ), (1 : ℚ)]
theorem R4_24_F : Fgap (castQ (tabQ 4 R4_24p)) (castQ (tabQ 4 R4_24m)) (((531058 / 69977 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_24p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_24p) 2 (2629 / 36250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_24m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_24m) 13 (250087 / 252500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_24m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_24 : RandOK 4 (castQ (tabQ 4 R4_24p)) (castQ (tabQ 4 R4_24m)) (((531058 / 69977 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (531058 / 69977 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_24_F)

/-- R2 random test n = 4, triple 25 (seed 12): Lambda* = 270256/114195 -/
def R4_25p : List ℚ := [(0 : ℚ), (1437 / 11500 : ℚ), (3723 / 28750 : ℚ), (479 / 1840 : ℚ), (7239 / 57500 : ℚ), (148 / 575 : ℚ), (32 / 115 : ℚ), (8981 / 14375 : ℚ), (141 / 1150 : ℚ), (649 / 2300 : ℚ), (643 / 2300 : ℚ), (9128 / 14375 : ℚ), (1307 / 4600 : ℚ), (17311 / 28750 : ℚ), (9044 / 14375 : ℚ), (1 : ℚ)]
def R4_25m : List ℚ := [(0 : ℚ), (116537 / 280000 : ℚ), (131293 / 280000 : ℚ), (215273 / 280000 : ℚ), (62283 / 140000 : ℚ), (43 / 56 : ℚ), (4209 / 5600 : ℚ), (52853 / 56000 : ℚ), (123481 / 280000 : ℚ), (217093 / 280000 : ℚ), (213453 / 280000 : ℚ), (53021 / 56000 : ℚ), (109411 / 140000 : ℚ), (13229 / 14000 : ℚ), (265189 / 280000 : ℚ), (1 : ℚ)]
theorem R4_25_F : Fgap (castQ (tabQ 4 R4_25p)) (castQ (tabQ 4 R4_25m)) (((270256 / 114195 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_25p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_25p) 1 (1437 / 11500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_25m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_25m) 14 (265189 / 280000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_25m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_25 : RandOK 4 (castQ (tabQ 4 R4_25p)) (castQ (tabQ 4 R4_25m)) (((270256 / 114195 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (270256 / 114195 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 0] (by decide) R4_25_F)

/-- R2 random test n = 4, triple 26 (seed 12): Lambda* = 18745/10654 -/
def R4_26p : List ℚ := [(0 : ℚ), (1253 / 26875 : ℚ), (1284 / 26875 : ℚ), (11349 / 53750 : ℚ), (1202 / 26875 : ℚ), (11277 / 53750 : ℚ), (11511 / 53750 : ℚ), (87 / 250 : ℚ), (1246 / 26875 : ℚ), (5598 / 26875 : ℚ), (5787 / 26875 : ℚ), (747 / 2150 : ℚ), (5724 / 26875 : ℚ), (1848 / 5375 : ℚ), (1836 / 5375 : ℚ), (1 : ℚ)]
def R4_26m : List ℚ := [(0 : ℚ), (86073 / 230000 : ℚ), (86073 / 230000 : ℚ), (3341 / 4600 : ℚ), (21511 / 57500 : ℚ), (13417 / 18400 : ℚ), (418 / 575 : ℚ), (202401 / 230000 : ℚ), (5327 / 14375 : ℚ), (3353 / 4600 : ℚ), (6699 / 9200 : ℚ), (202489 / 230000 : ℚ), (3343 / 4600 : ℚ), (404769 / 460000 : ℚ), (20261 / 23000 : ℚ), (1 : ℚ)]
theorem R4_26_F : Fgap (castQ (tabQ 4 R4_26p)) (castQ (tabQ 4 R4_26m)) (((18745 / 10654 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_26p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_26p) 14 (1836 / 5375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_26p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_26m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_26m) 1 (86073 / 230000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_26 : RandOK 4 (castQ (tabQ 4 R4_26p)) (castQ (tabQ 4 R4_26m)) (((18745 / 10654 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (18745 / 10654 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_26_F)

/-- R2 random test n = 4, triple 27 (seed 12): Lambda* = 69276/37465 -/
def R4_27p : List ℚ := [(0 : ℚ), (2671 / 73750 : ℚ), (2491 / 73750 : ℚ), (5441 / 59000 : ℚ), (2671 / 73750 : ℚ), (2383 / 29500 : ℚ), (5189 / 59000 : ℚ), (12181 / 29500 : ℚ), (1304 / 36875 : ℚ), (509 / 5900 : ℚ), (679 / 7375 : ℚ), (15197 / 36875 : ℚ), (2473 / 29500 : ℚ), (61841 / 147500 : ℚ), (26 / 59 : ℚ), (1 : ℚ)]
def R4_27m : List ℚ := [(0 : ℚ), (30649 / 96000 : ℚ), (6239 / 19200 : ℚ), (871 / 1500 : ℚ), (5093 / 16000 : ℚ), (2321 / 4000 : ℚ), (1757 / 3000 : ℚ), (43013 / 48000 : ℚ), (127 / 400 : ℚ), (117 / 200 : ℚ), (3491 / 6000 : ℚ), (10759 / 12000 : ℚ), (1171 / 2000 : ℚ), (14349 / 16000 : ℚ), (14323 / 16000 : ℚ), (1 : ℚ)]
theorem R4_27_F : Fgap (castQ (tabQ 4 R4_27p)) (castQ (tabQ 4 R4_27m)) (((69276 / 37465 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, 0, -1, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, -1, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [11] [0] [0] [4] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_27p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_27p) 11 (15197 / 36875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_27p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_27m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_27m) 4 (5093 / 16000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_27 : RandOK 4 (castQ (tabQ 4 R4_27p)) (castQ (tabQ 4 R4_27m)) (((69276 / 37465 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (69276 / 37465 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, 0, -1, 0, 1, 1, 1, 1] (by decide) R4_27_F)

/-- R2 random test n = 4, triple 28 (seed 12): Lambda* = 439648/315063 -/
def R4_28p : List ℚ := [(0 : ℚ), (4996 / 39375 : ℚ), (716 / 5625 : ℚ), (64571 / 157500 : ℚ), (142 / 1125 : ℚ), (5447 / 13125 : ℚ), (64909 / 157500 : ℚ), (6171 / 8750 : ℚ), (4958 / 39375 : ℚ), (10777 / 26250 : ℚ), (1547 / 3750 : ℚ), (27346 / 39375 : ℚ), (32461 / 78750 : ℚ), (1309 / 1875 : ℚ), (9218 / 13125 : ℚ), (1 : ℚ)]
def R4_28m : List ℚ := [(0 : ℚ), (44701 / 110000 : ℚ), (44701 / 110000 : ℚ), (14979 / 22000 : ℚ), (4513 / 11000 : ℚ), (3757 / 5500 : ℚ), (74951 / 110000 : ℚ), (12499 / 13750 : ℚ), (44883 / 110000 : ℚ), (9403 / 13750 : ℚ), (9333 / 13750 : ℚ), (24993 / 27500 : ℚ), (75063 / 110000 : ℚ), (999 / 1100 : ℚ), (49999 / 55000 : ℚ), (1 : ℚ)]
theorem R4_28_F : Fgap (castQ (tabQ 4 R4_28p)) (castQ (tabQ 4 R4_28m)) (((439648 / 315063 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_28p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_28p) 1 (4996 / 39375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_28m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_28m) 14 (49999 / 55000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_28m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_28 : RandOK 4 (castQ (tabQ 4 R4_28p)) (castQ (tabQ 4 R4_28m)) (((439648 / 315063 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (439648 / 315063 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 0] (by decide) R4_28_F)

/-- R2 random test n = 4, triple 29 (seed 12): Lambda* = 254375/167028 -/
def R4_29p : List ℚ := [(0 : ℚ), (1 / 32 : ℚ), (1 / 32 : ℚ), (9 / 64 : ℚ), (1 / 32 : ℚ), (9 / 64 : ℚ), (9 / 64 : ℚ), (31 / 64 : ℚ), (1 / 32 : ℚ), (9 / 64 : ℚ), (9 / 64 : ℚ), (31 / 64 : ℚ), (9 / 64 : ℚ), (31 / 64 : ℚ), (31 / 64 : ℚ), (1 : ℚ)]
def R4_29m : List ℚ := [(0 : ℚ), (125271 / 370000 : ℚ), (135423 / 370000 : ℚ), (22947 / 37000 : ℚ), (147267 / 370000 : ℚ), (30819 / 46250 : ℚ), (24351 / 37000 : ℚ), (32333 / 37000 : ℚ), (135423 / 370000 : ℚ), (122691 / 185000 : ℚ), (119649 / 185000 : ℚ), (4018 / 4625 : ℚ), (14298 / 23125 : ℚ), (7937 / 9250 : ℚ), (1609 / 1850 : ℚ), (1 : ℚ)]
theorem R4_29_F : Fgap (castQ (tabQ 4 R4_29p)) (castQ (tabQ 4 R4_29m)) (((254375 / 167028 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_29p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_29p) 14 (31 / 64 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_29p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_29m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_29m) 1 (125271 / 370000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_29 : RandOK 4 (castQ (tabQ 4 R4_29p)) (castQ (tabQ 4 R4_29m)) (((254375 / 167028 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (254375 / 167028 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_29_F)

end FanO
