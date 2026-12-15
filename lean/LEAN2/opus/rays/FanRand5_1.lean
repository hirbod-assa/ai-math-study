import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 5, triple 10 (seed 13): Lambda* = 154928/74385 -/
def R5_10p : List ℚ := [(0 : ℚ), (247 / 22500 : ℚ), (106 / 9375 : ℚ), (3887 / 15000 : ℚ), (316 / 28125 : ℚ), (11569 / 45000 : ℚ), (18883 / 75000 : ℚ), (32669 / 75000 : ℚ), (279 / 25000 : ℚ), (4853 / 18750 : ℚ), (19159 / 75000 : ℚ), (8099 / 18750 : ℚ), (57799 / 225000 : ℚ), (221 / 500 : ℚ), (33137 / 75000 : ℚ), (4769 / 7500 : ℚ), (167 / 15000 : ℚ), (14467 / 56250 : ℚ), (9683 / 37500 : ℚ), (1651 / 3750 : ℚ), (2369 / 9375 : ℚ), (32591 / 75000 : ℚ), (33007 / 75000 : ℚ), (47177 / 75000 : ℚ), (28727 / 112500 : ℚ), (10829 / 25000 : ℚ), (5499 / 12500 : ℚ), (46873 / 75000 : ℚ), (33059 / 75000 : ℚ), (5833 / 9375 : ℚ), (6004 / 9375 : ℚ), (1 : ℚ)]
def R5_10m : List ℚ := [(0 : ℚ), (32203 / 100000 : ℚ), (65567 / 200000 : ℚ), (15409 / 25000 : ℚ), (65297 / 200000 : ℚ), (23263 / 37500 : ℚ), (61521 / 100000 : ℚ), (17483 / 20000 : ℚ), (16061 / 50000 : ℚ), (185897 / 300000 : ℚ), (185161 / 300000 : ℚ), (34987 / 40000 : ℚ), (92569 / 150000 : ℚ), (35041 / 40000 : ℚ), (1749 / 2000 : ℚ), (97517 / 100000 : ℚ), (8179 / 25000 : ℚ), (7423 / 12000 : ℚ), (30979 / 50000 : ℚ), (3497 / 4000 : ℚ), (92983 / 150000 : ℚ), (4371 / 5000 : ℚ), (4373 / 5000 : ℚ), (6093 / 6250 : ℚ), (30887 / 50000 : ℚ), (35023 / 40000 : ℚ), (35021 / 40000 : ℚ), (9749 / 10000 : ℚ), (35019 / 40000 : ℚ), (48749 / 50000 : ℚ), (19497 / 20000 : ℚ), (1 : ℚ)]
theorem R5_10_F : Fgap (castQ (tabQ 5 R5_10p)) (castQ (tabQ 5 R5_10m)) (((154928 / 74385 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 1, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [28] [0] [31] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_10p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_10p) 3 (3887 / 15000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_10m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_10m) 28 (35019 / 40000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_10m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_10 : RandOK 5 (castQ (tabQ 5 R5_10p)) (castQ (tabQ 5 R5_10m)) (((154928 / 74385 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (154928 / 74385 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 18, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 1, 1, 0, 0, 0] (by decide) R5_10_F)

/-- R2 random test n = 5, triple 11 (seed 13): Lambda* = 117000/51689 -/
def R5_11p : List ℚ := [(0 : ℚ), (67 / 2200 : ℚ), (491 / 16500 : ℚ), (793 / 4125 : ℚ), (989 / 33000 : ℚ), (12571 / 66000 : ℚ), (6461 / 33000 : ℚ), (12701 / 33000 : ℚ), (122 / 4125 : ℚ), (4173 / 22000 : ℚ), (13481 / 66000 : ℚ), (2067 / 5500 : ℚ), (12857 / 66000 : ℚ), (559 / 1375 : ℚ), (13403 / 33000 : ℚ), (159 / 250 : ℚ), (122 / 4125 : ℚ), (1261 / 6600 : ℚ), (611 / 3000 : ℚ), (2561 / 6600 : ℚ), (6461 / 33000 : ℚ), (247 / 600 : ℚ), (2509 / 6600 : ℚ), (517 / 750 : ℚ), (52 / 275 : ℚ), (6799 / 16500 : ℚ), (169 / 440 : ℚ), (169 / 250 : ℚ), (2119 / 5500 : ℚ), (241 / 375 : ℚ), (82 / 125 : ℚ), (1 : ℚ)]
def R5_11m : List ℚ := [(0 : ℚ), (3671 / 9000 : ℚ), (467 / 1000 : ℚ), (13981 / 18750 : ℚ), (4147 / 9000 : ℚ), (6833 / 9375 : ℚ), (6994 / 9375 : ℚ), (51551 / 56250 : ℚ), (379 / 900 : ℚ), (2259 / 3125 : ℚ), (7036 / 9375 : ℚ), (16997 / 18750 : ℚ), (2701 / 3750 : ℚ), (17039 / 18750 : ℚ), (5104 / 5625 : ℚ), (55021 / 56250 : ℚ), (237 / 500 : ℚ), (1361 / 1875 : ℚ), (2252 / 3125 : ℚ), (51103 / 56250 : ℚ), (13967 / 18750 : ℚ), (51019 / 56250 : ℚ), (8551 / 9375 : ℚ), (219797 / 225000 : ℚ), (7001 / 9375 : ℚ), (227 / 250 : ℚ), (25604 / 28125 : ℚ), (110077 / 112500 : ℚ), (25618 / 28125 : ℚ), (5507 / 5625 : ℚ), (220301 / 225000 : ℚ), (1 : ℚ)]
theorem R5_11_F : Fgap (castQ (tabQ 5 R5_11p)) (castQ (tabQ 5 R5_11m)) (((117000 / 51689 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 0, 0, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 0, 0, 1, 1] 1 (by decide) (by decide) [0] [7] [0] [31] [24] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_11p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_11p) 24 (52 / 275 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_11m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_11m) 7 (51551 / 56250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_11m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_11 : RandOK 5 (castQ (tabQ 5 R5_11p)) (castQ (tabQ 5 R5_11m)) (((117000 / 51689 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (117000 / 51689 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 24, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 0, 0, 1, 1] (by decide) R5_11_F)

/-- R2 random test n = 5, triple 12 (seed 13): Lambda* = 5199840/4540067 -/
def R5_12p : List ℚ := [(0 : ℚ), (11259 / 163750 : ℚ), (4473 / 65500 : ℚ), (203237 / 655000 : ℚ), (45297 / 655000 : ℚ), (203237 / 655000 : ℚ), (103279 / 327500 : ℚ), (41674 / 81875 : ℚ), (5652 / 81875 : ℚ), (204221 / 655000 : ℚ), (203073 / 655000 : ℚ), (41607 / 81875 : ℚ), (5084 / 16375 : ℚ), (67603 / 131000 : ℚ), (6767 / 13100 : ℚ), (467511 / 655000 : ℚ), (44793 / 655000 : ℚ), (206599 / 655000 : ℚ), (204467 / 655000 : ℚ), (336943 / 655000 : ℚ), (40959 / 131000 : ℚ), (334263 / 655000 : ℚ), (334531 / 655000 : ℚ), (232779 / 327500 : ℚ), (41123 / 131000 : ℚ), (84353 / 163750 : ℚ), (334799 / 655000 : ℚ), (468069 / 655000 : ℚ), (83013 / 163750 : ℚ), (116343 / 163750 : ℚ), (116901 / 163750 : ℚ), (1 : ℚ)]
def R5_12m : List ℚ := [(0 : ℚ), (81229 / 287500 : ℚ), (82541 / 287500 : ℚ), (6902 / 14375 : ℚ), (42193 / 143750 : ℚ), (1381 / 2875 : ℚ), (13861 / 28750 : ℚ), (98633 / 143750 : ℚ), (3521 / 12500 : ℚ), (13681 / 28750 : ℚ), (13657 / 28750 : ℚ), (49339 / 71875 : ℚ), (593 / 1250 : ℚ), (98381 / 143750 : ℚ), (9839 / 14375 : ℚ), (21593 / 23000 : ℚ), (3259 / 11500 : ℚ), (6848 / 14375 : ℚ), (6944 / 14375 : ℚ), (49159 / 71875 : ℚ), (6902 / 14375 : ℚ), (99191 / 143750 : ℚ), (1984 / 2875 : ℚ), (540343 / 575000 : ℚ), (6947 / 14375 : ℚ), (98597 / 143750 : ℚ), (19687 / 28750 : ℚ), (270133 / 287500 : ℚ), (9848 / 14375 : ℚ), (540161 / 575000 : ℚ), (540273 / 575000 : ℚ), (1 : ℚ)]
theorem R5_12_F : Fgap (castQ (tabQ 5 R5_12p)) (castQ (tabQ 5 R5_12m)) (((5199840 / 4540067 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 1, 0, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [30] [0] [31] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_12p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_12p) 1 (11259 / 163750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_12m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_12m) 30 (540273 / 575000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_12m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_12 : RandOK 5 (castQ (tabQ 5 R5_12p)) (castQ (tabQ 5 R5_12m)) (((5199840 / 4540067 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (5199840 / 4540067 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 8, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 1, 0, 0, 0, 0] (by decide) R5_12_F)

/-- R2 random test n = 5, triple 13 (seed 13): Lambda* = 1640/117 -/
def R5_13p : List ℚ := [(0 : ℚ), (19 / 117 : ℚ), (19 / 117 : ℚ), (40 / 117 : ℚ), (19 / 117 : ℚ), (40 / 117 : ℚ), (40 / 117 : ℚ), (61 / 117 : ℚ), (19 / 117 : ℚ), (40 / 117 : ℚ), (40 / 117 : ℚ), (61 / 117 : ℚ), (40 / 117 : ℚ), (61 / 117 : ℚ), (61 / 117 : ℚ), (82 / 117 : ℚ), (19 / 117 : ℚ), (40 / 117 : ℚ), (40 / 117 : ℚ), (61 / 117 : ℚ), (40 / 117 : ℚ), (61 / 117 : ℚ), (61 / 117 : ℚ), (82 / 117 : ℚ), (40 / 117 : ℚ), (61 / 117 : ℚ), (61 / 117 : ℚ), (82 / 117 : ℚ), (61 / 117 : ℚ), (82 / 117 : ℚ), (82 / 117 : ℚ), (1 : ℚ)]
def R5_13m : List ℚ := [(0 : ℚ), (7733 / 16400 : ℚ), (7463 / 16400 : ℚ), (11639 / 16400 : ℚ), (1769 / 4100 : ℚ), (3722 / 5125 : ℚ), (59 / 82 : ℚ), (19027 / 20500 : ℚ), (7013 / 16400 : ℚ), (3676 / 5125 : ℚ), (29339 / 41000 : ℚ), (37877 / 41000 : ℚ), (59713 / 82000 : ℚ), (7573 / 8200 : ℚ), (7573 / 8200 : ℚ), (1621 / 1640 : ℚ), (3619 / 8200 : ℚ), (59 / 82 : ℚ), (59667 / 82000 : ℚ), (38 / 41 : ℚ), (2973 / 4100 : ℚ), (38099 / 41000 : ℚ), (953 / 1025 : ℚ), (20249 / 20500 : ℚ), (29017 / 41000 : ℚ), (37973 / 41000 : ℚ), (19027 / 20500 : ℚ), (40491 / 41000 : ℚ), (3809 / 4100 : ℚ), (81003 / 82000 : ℚ), (4051 / 4100 : ℚ), (1 : ℚ)]
theorem R5_13_F : Fgap (castQ (tabQ 5 R5_13p)) (castQ (tabQ 5 R5_13m)) (((1640 / 117 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 0, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 0, 0, 0, 1] 1 (by decide) (by decide) [0] [15] [0] [31] [16] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_13p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_13p) 16 (19 / 117 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_13m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_13m) 15 (1621 / 1640 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_13m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_13 : RandOK 5 (castQ (tabQ 5 R5_13p)) (castQ (tabQ 5 R5_13m)) (((1640 / 117 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (1640 / 117 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 16, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 0, 0, 0, 1] (by decide) R5_13_F)

/-- R2 random test n = 5, triple 14 (seed 13): Lambda* = 530355/100928 -/
def R5_14p : List ℚ := [(0 : ℚ), (14577 / 207500 : ℚ), (15423 / 207500 : ℚ), (491 / 2075 : ℚ), (15153 / 207500 : ℚ), (991 / 4150 : ℚ), (2476 / 10375 : ℚ), (20427 / 51875 : ℚ), (732 / 10375 : ℚ), (5021 / 20750 : ℚ), (4937 / 20750 : ℚ), (21219 / 51875 : ℚ), (61 / 250 : ℚ), (20229 / 51875 : ℚ), (41943 / 103750 : ℚ), (66131 / 103750 : ℚ), (6 / 83 : ℚ), (2434 / 10375 : ℚ), (4919 / 20750 : ℚ), (32703 / 83000 : ℚ), (61 / 250 : ℚ), (160347 / 415000 : ℚ), (33891 / 83000 : ℚ), (33436 / 51875 : ℚ), (2509 / 10375 : ℚ), (42339 / 103750 : ℚ), (82797 / 207500 : ℚ), (64571 / 103750 : ℚ), (3399 / 8300 : ℚ), (32617 / 51875 : ℚ), (6344 / 10375 : ℚ), (1 : ℚ)]
def R5_14m : List ℚ := [(0 : ℚ), (257 / 625 : ℚ), (359 / 875 : ℚ), (442 / 625 : ℚ), (1961 / 4375 : ℚ), (618 / 875 : ℚ), (3154 / 4375 : ℚ), (11223 / 12500 : ℚ), (1959 / 4375 : ℚ), (3131 / 4375 : ℚ), (449 / 625 : ℚ), (2801 / 3125 : ℚ), (3131 / 4375 : ℚ), (1121 / 1250 : ℚ), (2809 / 3125 : ℚ), (21561 / 21875 : ℚ), (1787 / 4375 : ℚ), (3137 / 4375 : ℚ), (3142 / 4375 : ℚ), (11279 / 12500 : ℚ), (5 / 7 : ℚ), (11299 / 12500 : ℚ), (11249 / 12500 : ℚ), (862 / 875 : ℚ), (3173 / 4375 : ℚ), (2253 / 2500 : ℚ), (11291 / 12500 : ℚ), (21571 / 21875 : ℚ), (11279 / 12500 : ℚ), (21561 / 21875 : ℚ), (4314 / 4375 : ℚ), (1 : ℚ)]
theorem R5_14_F : Fgap (castQ (tabQ 5 R5_14p)) (castQ (tabQ 5 R5_14m)) (((530355 / 100928 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [27] [0] [31] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_14p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_14p) 4 (15153 / 207500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_14m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_14m) 27 (21571 / 21875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_14m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_14 : RandOK 5 (castQ (tabQ 5 R5_14p)) (castQ (tabQ 5 R5_14m)) (((530355 / 100928 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (530355 / 100928 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 4, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 0, 1, 0, 0] (by decide) R5_14_F)

/-- R2 random test n = 5, triple 15 (seed 13): Lambda* = 503436/445825 -/
def R5_15p : List ℚ := [(0 : ℚ), (2451 / 62500 : ℚ), (2459 / 62500 : ℚ), (1668 / 15625 : ℚ), (2519 / 62500 : ℚ), (4918 / 46875 : ℚ), (4922 / 46875 : ℚ), (16289 / 46875 : ℚ), (2539 / 62500 : ℚ), (1654 / 15625 : ℚ), (4958 / 46875 : ℚ), (33059 / 93750 : ℚ), (1636 / 15625 : ℚ), (10777 / 31250 : ℚ), (32773 / 93750 : ℚ), (24157 / 37500 : ℚ), (2537 / 62500 : ℚ), (4958 / 46875 : ℚ), (1684 / 15625 : ℚ), (6617 / 18750 : ℚ), (1674 / 15625 : ℚ), (11011 / 31250 : ℚ), (5408 / 15625 : ℚ), (20237 / 31250 : ℚ), (1666 / 15625 : ℚ), (16094 / 46875 : ℚ), (10777 / 31250 : ℚ), (24941 / 37500 : ℚ), (16471 / 46875 : ℚ), (20629 / 31250 : ℚ), (122647 / 187500 : ℚ), (1 : ℚ)]
def R5_15m : List ℚ := [(0 : ℚ), (13381 / 35000 : ℚ), (6749 / 17500 : ℚ), (3593 / 5250 : ℚ), (40013 / 105000 : ℚ), (5357 / 7875 : ℚ), (239 / 350 : ℚ), (10421 / 13125 : ℚ), (13121 / 35000 : ℚ), (596 / 875 : ℚ), (10729 / 15750 : ℚ), (27707 / 35000 : ℚ), (10729 / 15750 : ℚ), (41567 / 52500 : ℚ), (12487 / 15750 : ℚ), (36866 / 39375 : ℚ), (13537 / 35000 : ℚ), (5393 / 7875 : ℚ), (10721 / 15750 : ℚ), (83303 / 105000 : ℚ), (431 / 630 : ℚ), (6943 / 8750 : ℚ), (10408 / 13125 : ℚ), (73733 / 78750 : ℚ), (359 / 525 : ℚ), (17833 / 22500 : ℚ), (250351 / 315000 : ℚ), (2458 / 2625 : ℚ), (83173 / 105000 : ℚ), (73757 / 78750 : ℚ), (4099 / 4375 : ℚ), (1 : ℚ)]
theorem R5_15_F : Fgap (castQ (tabQ 5 R5_15p)) (castQ (tabQ 5 R5_15m)) (((503436 / 445825 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, 0, 0, 1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [24] [0] [0] [7] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_15p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_15p) 24 (1666 / 15625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_15p) 31 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_15m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_15m) 7 (10421 / 13125 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_15 : RandOK 5 (castQ (tabQ 5 R5_15p)) (castQ (tabQ 5 R5_15m)) (((503436 / 445825 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (503436 / 445825 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 5 25, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, 0, 0, 1, 1, 1, 1, 1] (by decide) R5_15_F)

/-- R2 random test n = 5, triple 16 (seed 13): Lambda* = 527954/391875 -/
def R5_16p : List ℚ := [(0 : ℚ), (967 / 95000 : ℚ), (119 / 11875 : ℚ), (2853 / 19000 : ℚ), (959 / 95000 : ℚ), (372 / 2375 : ℚ), (1551 / 9500 : ℚ), (10179 / 23750 : ℚ), (1011 / 95000 : ℚ), (2871 / 19000 : ℚ), (147 / 950 : ℚ), (3939 / 9500 : ℚ), (297 / 1900 : ℚ), (39429 / 95000 : ℚ), (39663 / 95000 : ℚ), (58351 / 95000 : ℚ), (122 / 11875 : ℚ), (2877 / 19000 : ℚ), (3147 / 19000 : ℚ), (19461 / 47500 : ℚ), (3081 / 19000 : ℚ), (1989 / 5000 : ℚ), (4836 / 11875 : ℚ), (57289 / 95000 : ℚ), (1521 / 9500 : ℚ), (19227 / 47500 : ℚ), (4017 / 9500 : ℚ), (58351 / 95000 : ℚ), (1911 / 4750 : ℚ), (11977 / 19000 : ℚ), (60003 / 95000 : ℚ), (1 : ℚ)]
def R5_16m : List ℚ := [(0 : ℚ), (33 / 112 : ℚ), (33 / 112 : ℚ), (29 / 56 : ℚ), (33 / 112 : ℚ), (29 / 56 : ℚ), (29 / 56 : ℚ), (81 / 112 : ℚ), (33 / 112 : ℚ), (29 / 56 : ℚ), (29 / 56 : ℚ), (81 / 112 : ℚ), (29 / 56 : ℚ), (81 / 112 : ℚ), (81 / 112 : ℚ), (25 / 28 : ℚ), (33 / 112 : ℚ), (29 / 56 : ℚ), (29 / 56 : ℚ), (81 / 112 : ℚ), (29 / 56 : ℚ), (81 / 112 : ℚ), (81 / 112 : ℚ), (25 / 28 : ℚ), (29 / 56 : ℚ), (81 / 112 : ℚ), (81 / 112 : ℚ), (25 / 28 : ℚ), (81 / 112 : ℚ), (25 / 28 : ℚ), (25 / 28 : ℚ), (1 : ℚ)]
theorem R5_16_F : Fgap (castQ (tabQ 5 R5_16p)) (castQ (tabQ 5 R5_16m)) (((527954 / 391875 : ℚ) : ℚ) - 1/100) (ofZ 5 [0, 0, 0, -1, 0, 1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, 0, -1, 0, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [23] [0] [0] [8] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_16p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_16p) 23 (57289 / 95000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_16p) 31 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_16m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_16m) 8 (33 / 112 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_16 : RandOK 5 (castQ (tabQ 5 R5_16p)) (castQ (tabQ 5 R5_16m)) (((527954 / 391875 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (527954 / 391875 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 5 8, by decide +kernel⟩) (ctrl_of 5 _ _ _ [0, 0, 0, -1, 0, 1, 1, 1, 1, 1] (by decide) R5_16_F)

/-- R2 random test n = 5, triple 17 (seed 13): Lambda* = 5522341/3655000 -/
def R5_17p : List ℚ := [(0 : ℚ), (759 / 10750 : ℚ), (7257 / 107500 : ℚ), (44489 / 215000 : ℚ), (3651 / 53750 : ℚ), (901 / 4300 : ℚ), (8857 / 43000 : ℚ), (10199 / 26875 : ℚ), (1437 / 21500 : ℚ), (1088 / 5375 : ℚ), (11237 / 53750 : ℚ), (39959 / 107500 : ℚ), (41327 / 215000 : ℚ), (9641 / 26875 : ℚ), (80011 / 215000 : ℚ), (66609 / 107500 : ℚ), (777 / 10750 : ℚ), (20689 / 107500 : ℚ), (5389 / 26875 : ℚ), (1891 / 5375 : ℚ), (10727 / 53750 : ℚ), (75547 / 215000 : ℚ), (1643 / 4300 : ℚ), (69363 / 107500 : ℚ), (5083 / 26875 : ℚ), (9641 / 26875 : ℚ), (9548 / 26875 : ℚ), (64017 / 107500 : ℚ), (36983 / 107500 : ℚ), (66609 / 107500 : ℚ), (64179 / 107500 : ℚ), (1 : ℚ)]
def R5_17m : List ℚ := [(0 : ℚ), (34 / 127 : ℚ), (34 / 127 : ℚ), (66 / 127 : ℚ), (34 / 127 : ℚ), (66 / 127 : ℚ), (66 / 127 : ℚ), (97 / 127 : ℚ), (34 / 127 : ℚ), (66 / 127 : ℚ), (66 / 127 : ℚ), (97 / 127 : ℚ), (66 / 127 : ℚ), (97 / 127 : ℚ), (97 / 127 : ℚ), (114 / 127 : ℚ), (34 / 127 : ℚ), (66 / 127 : ℚ), (66 / 127 : ℚ), (97 / 127 : ℚ), (66 / 127 : ℚ), (97 / 127 : ℚ), (97 / 127 : ℚ), (114 / 127 : ℚ), (66 / 127 : ℚ), (97 / 127 : ℚ), (97 / 127 : ℚ), (114 / 127 : ℚ), (97 / 127 : ℚ), (114 / 127 : ℚ), (114 / 127 : ℚ), (1 : ℚ)]
theorem R5_17_F : Fgap (castQ (tabQ 5 R5_17p)) (castQ (tabQ 5 R5_17m)) (((5522341 / 3655000 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, 0, 0, 0, 0, 1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 0, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [30] [0] [0] [1] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_17p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_17p) 30 (64179 / 107500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_17p) 31 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_17m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_17m) 1 (34 / 127 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_17 : RandOK 5 (castQ (tabQ 5 R5_17p)) (castQ (tabQ 5 R5_17m)) (((5522341 / 3655000 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (5522341 / 3655000 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 5 4, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, 0, 0, 0, 0, 1, 1, 1, 1, 1] (by decide) R5_17_F)

/-- R2 random test n = 5, triple 18 (seed 13): Lambda* = 162491/130000 -/
def R5_18p : List ℚ := [(0 : ℚ), (1863 / 81250 : ℚ), (939 / 40625 : ℚ), (19313 / 81250 : ℚ), (753 / 32500 : ℚ), (7719 / 32500 : ℚ), (154659 / 650000 : ℚ), (12261 / 26000 : ℚ), (2997 / 130000 : ℚ), (77531 / 325000 : ℚ), (154969 / 650000 : ℚ), (306769 / 650000 : ℚ), (38409 / 162500 : ℚ), (19093 / 40625 : ℚ), (305427 / 650000 : ℚ), (57891 / 81250 : ℚ), (15009 / 650000 : ℚ), (155651 / 650000 : ℚ), (154039 / 650000 : ℚ), (75701 / 162500 : ℚ), (156271 / 650000 : ℚ), (306769 / 650000 : ℚ), (153537 / 325000 : ℚ), (28773 / 40625 : ℚ), (156209 / 650000 : ℚ), (307257 / 650000 : ℚ), (61549 / 130000 : ℚ), (2277 / 3250 : ℚ), (38369 / 81250 : ℚ), (57523 / 81250 : ℚ), (28566 / 40625 : ℚ), (1 : ℚ)]
def R5_18m : List ℚ := [(0 : ℚ), (40 / 167 : ℚ), (40 / 167 : ℚ), (80 / 167 : ℚ), (40 / 167 : ℚ), (80 / 167 : ℚ), (80 / 167 : ℚ), (109 / 167 : ℚ), (40 / 167 : ℚ), (80 / 167 : ℚ), (80 / 167 : ℚ), (109 / 167 : ℚ), (80 / 167 : ℚ), (109 / 167 : ℚ), (109 / 167 : ℚ), (146 / 167 : ℚ), (40 / 167 : ℚ), (80 / 167 : ℚ), (80 / 167 : ℚ), (109 / 167 : ℚ), (80 / 167 : ℚ), (109 / 167 : ℚ), (109 / 167 : ℚ), (146 / 167 : ℚ), (80 / 167 : ℚ), (109 / 167 : ℚ), (109 / 167 : ℚ), (146 / 167 : ℚ), (109 / 167 : ℚ), (146 / 167 : ℚ), (146 / 167 : ℚ), (1 : ℚ)]
theorem R5_18_F : Fgap (castQ (tabQ 5 R5_18p)) (castQ (tabQ 5 R5_18m)) (((162491 / 130000 : ℚ) : ℚ) - 1/100) (ofZ 5 [0, 0, -1, 0, 0, 1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, -1, 0, 0, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [27] [0] [0] [4] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_18p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_18p) 27 (2277 / 3250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_18p) 31 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_18m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_18m) 4 (40 / 167 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_18 : RandOK 5 (castQ (tabQ 5 R5_18p)) (castQ (tabQ 5 R5_18m)) (((162491 / 130000 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (162491 / 130000 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 5 4, by decide +kernel⟩) (ctrl_of 5 _ _ _ [0, 0, -1, 0, 0, 1, 1, 1, 1, 1] (by decide) R5_18_F)

/-- R2 random test n = 5, triple 19 (seed 13): Lambda* = 3070192/1453125 -/
def R5_19p : List ℚ := [(0 : ℚ), (497 / 12500 : ℚ), (5003 / 125000 : ℚ), (1286 / 9375 : ℚ), (1229 / 31250 : ℚ), (4973 / 37500 : ℚ), (991 / 7500 : ℚ), (2479 / 9375 : ℚ), (5039 / 125000 : ℚ), (5021 / 37500 : ℚ), (503 / 3750 : ℚ), (2488 / 9375 : ℚ), (4883 / 37500 : ℚ), (5003 / 18750 : ℚ), (5027 / 18750 : ℚ), (46139 / 93750 : ℚ), (253 / 6250 : ℚ), (4961 / 37500 : ℚ), (5051 / 37500 : ℚ), (4871 / 18750 : ℚ), (4949 / 37500 : ℚ), (103 / 375 : ℚ), (4943 / 18750 : ℚ), (183113 / 375000 : ℚ), (4853 / 37500 : ℚ), (2554 / 9375 : ℚ), (488 / 1875 : ℚ), (23014 / 46875 : ℚ), (4973 / 18750 : ℚ), (7511 / 15000 : ℚ), (185111 / 375000 : ℚ), (1 : ℚ)]
def R5_19m : List ℚ := [(0 : ℚ), (31 / 128 : ℚ), (31 / 128 : ℚ), (57 / 128 : ℚ), (31 / 128 : ℚ), (57 / 128 : ℚ), (57 / 128 : ℚ), (81 / 128 : ℚ), (31 / 128 : ℚ), (57 / 128 : ℚ), (57 / 128 : ℚ), (81 / 128 : ℚ), (57 / 128 : ℚ), (81 / 128 : ℚ), (81 / 128 : ℚ), (105 / 128 : ℚ), (31 / 128 : ℚ), (57 / 128 : ℚ), (57 / 128 : ℚ), (81 / 128 : ℚ), (57 / 128 : ℚ), (81 / 128 : ℚ), (81 / 128 : ℚ), (105 / 128 : ℚ), (57 / 128 : ℚ), (81 / 128 : ℚ), (81 / 128 : ℚ), (105 / 128 : ℚ), (81 / 128 : ℚ), (105 / 128 : ℚ), (105 / 128 : ℚ), (1 : ℚ)]
theorem R5_19_F : Fgap (castQ (tabQ 5 R5_19p)) (castQ (tabQ 5 R5_19m)) (((3070192 / 1453125 : ℚ) : ℚ) - 1/100) (ofZ 5 [0, 0, 0, -1, 0, 1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, 0, -1, 0, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [23] [0] [0] [8] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_19p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_19p) 23 (183113 / 375000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_19p) 31 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_19m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_19m) 8 (31 / 128 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_19 : RandOK 5 (castQ (tabQ 5 R5_19p)) (castQ (tabQ 5 R5_19m)) (((3070192 / 1453125 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (3070192 / 1453125 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 5 8, by decide +kernel⟩) (ctrl_of 5 _ _ _ [0, 0, 0, -1, 0, 1, 1, 1, 1, 1] (by decide) R5_19_F)

end FanO
