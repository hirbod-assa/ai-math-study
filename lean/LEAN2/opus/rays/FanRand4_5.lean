import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 4, triple 50 (seed 12): Lambda* = 4180/383 -/
def R4_50p : List ℚ := [(0 : ℚ), (247 / 1750 : ℚ), (173 / 1250 : ℚ), (1253 / 3000 : ℚ), (2371 / 17500 : ℚ), (2431 / 6000 : ℚ), (5 / 12 : ℚ), (8086 / 13125 : ℚ), (2419 / 17500 : ℚ), (61 / 150 : ℚ), (241 / 600 : ℚ), (2249 / 3750 : ℚ), (479 / 1200 : ℚ), (33007 / 52500 : ℚ), (4849 / 7500 : ℚ), (1 : ℚ)]
def R4_50m : List ℚ := [(0 : ℚ), (19889 / 38500 : ℚ), (201739 / 385000 : ℚ), (43084 / 48125 : ℚ), (199223 / 385000 : ℚ), (43084 / 48125 : ℚ), (3919 / 4375 : ℚ), (190011 / 192500 : ℚ), (99889 / 192500 : ℚ), (6154 / 6875 : ℚ), (43128 / 48125 : ℚ), (34541 / 35000 : ℚ), (8634 / 9625 : ℚ), (17273 / 17500 : ℚ), (380021 / 385000 : ℚ), (1 : ℚ)]
theorem R4_50_F : Fgap (castQ (tabQ 4 R4_50p)) (castQ (tabQ 4 R4_50m)) (((4180 / 383 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_50p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_50p) 1 (247 / 1750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_50m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_50m) 14 (380021 / 385000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_50m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_50 : RandOK 4 (castQ (tabQ 4 R4_50p)) (castQ (tabQ 4 R4_50m)) (((4180 / 383 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (4180 / 383 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 0] (by decide) R4_50_F)

/-- R2 random test n = 4, triple 51 (seed 12): Lambda* = 301888/74505 -/
def R4_51p : List ℚ := [(0 : ℚ), (509 / 3750 : ℚ), (424 / 3125 : ℚ), (27599 / 93750 : ℚ), (2461 / 18750 : ℚ), (9119 / 31250 : ℚ), (5467 / 18750 : ℚ), (32669 / 62500 : ℚ), (1247 / 9375 : ℚ), (27401 / 93750 : ℚ), (27973 / 93750 : ℚ), (8112 / 15625 : ℚ), (2783 / 9375 : ℚ), (16497 / 31250 : ℚ), (16419 / 31250 : ℚ), (1 : ℚ)]
def R4_51m : List ℚ := [(0 : ℚ), (49951 / 111250 : ℚ), (24706 / 55625 : ℚ), (29593 / 44500 : ℚ), (24951 / 55625 : ℚ), (29371 / 44500 : ℚ), (7381 / 11125 : ℚ), (429889 / 445000 : ℚ), (200931 / 445000 : ℚ), (29461 / 44500 : ℚ), (29371 / 44500 : ℚ), (430009 / 445000 : ℚ), (1472 / 2225 : ℚ), (430099 / 445000 : ℚ), (21497 / 22250 : ℚ), (1 : ℚ)]
theorem R4_51_F : Fgap (castQ (tabQ 4 R4_51p)) (castQ (tabQ 4 R4_51m)) (((301888 / 74505 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_51p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_51p) 2 (424 / 3125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_51m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_51m) 13 (430099 / 445000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_51m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_51 : RandOK 4 (castQ (tabQ 4 R4_51p)) (castQ (tabQ 4 R4_51m)) (((301888 / 74505 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (301888 / 74505 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_51_F)

/-- R2 random test n = 4, triple 52 (seed 12): Lambda* = 989450/180529 -/
def R4_52p : List ℚ := [(0 : ℚ), (2849 / 18250 : ℚ), (13959 / 91250 : ℚ), (41877 / 91250 : ℚ), (7073 / 45625 : ℚ), (20394 / 45625 : ℚ), (39963 / 91250 : ℚ), (30576 / 45625 : ℚ), (6776 / 45625 : ℚ), (8481 / 18250 : ℚ), (20658 / 45625 : ℚ), (30429 / 45625 : ℚ), (19866 / 45625 : ℚ), (61887 / 91250 : ℚ), (31164 / 45625 : ℚ), (1 : ℚ)]
def R4_52m : List ℚ := [(0 : ℚ), (16931 / 21875 : ℚ), (16899 / 21875 : ℚ), (80123 / 87500 : ℚ), (3379 / 4375 : ℚ), (1597 / 1750 : ℚ), (80081 / 87500 : ℚ), (42489 / 43750 : ℚ), (16811 / 21875 : ℚ), (229 / 250 : ℚ), (3197 / 3500 : ℚ), (12139 / 12500 : ℚ), (79913 / 87500 : ℚ), (21251 / 21875 : ℚ), (3399 / 3500 : ℚ), (1 : ℚ)]
theorem R4_52_F : Fgap (castQ (tabQ 4 R4_52p)) (castQ (tabQ 4 R4_52m)) (((989450 / 180529 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 1] 1 (by decide) (by decide) [0] [6] [0] [15] [9] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_52p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_52p) 9 (8481 / 18250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_52m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_52m) 6 (80081 / 87500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_52m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_52 : RandOK 4 (castQ (tabQ 4 R4_52p)) (castQ (tabQ 4 R4_52m)) (((989450 / 180529 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (989450 / 180529 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 9, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 1] (by decide) R4_52_F)

/-- R2 random test n = 4, triple 53 (seed 12): Lambda* = 121910/85149 -/
def R4_53p : List ℚ := [(0 : ℚ), (103 / 950 : ℚ), (1217 / 11875 : ℚ), (607 / 2375 : ℚ), (269 / 2500 : ℚ), (616 / 2375 : ℚ), (4889 / 19000 : ℚ), (1052 / 1875 : ℚ), (5087 / 47500 : ℚ), (1271 / 4750 : ℚ), (5087 / 19000 : ℚ), (20396 / 35625 : ℚ), (5003 / 19000 : ℚ), (20456 / 35625 : ℚ), (208 / 375 : ℚ), (1 : ℚ)]
def R4_53m : List ℚ := [(0 : ℚ), (28383 / 91250 : ℚ), (15294 / 45625 : ℚ), (27873 / 45625 : ℚ), (116619 / 365000 : ℚ), (27978 / 45625 : ℚ), (11397 / 18250 : ℚ), (76493 / 91250 : ℚ), (417 / 1250 : ℚ), (45 / 73 : ℚ), (28104 / 45625 : ℚ), (37972 / 45625 : ℚ), (2271 / 3650 : ℚ), (38197 / 45625 : ℚ), (38017 / 45625 : ℚ), (1 : ℚ)]
theorem R4_53_F : Fgap (castQ (tabQ 4 R4_53p)) (castQ (tabQ 4 R4_53m)) (((121910 / 85149 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_53p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_53p) 14 (208 / 375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_53p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_53m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_53m) 1 (28383 / 91250 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_53 : RandOK 4 (castQ (tabQ 4 R4_53p)) (castQ (tabQ 4 R4_53m)) (((121910 / 85149 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (121910 / 85149 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_53_F)

/-- R2 random test n = 4, triple 54 (seed 12): Lambda* = 276250/111693 -/
def R4_54p : List ℚ := [(0 : ℚ), (17 / 93 : ℚ), (17 / 93 : ℚ), (41 / 93 : ℚ), (17 / 93 : ℚ), (41 / 93 : ℚ), (41 / 93 : ℚ), (64 / 93 : ℚ), (17 / 93 : ℚ), (41 / 93 : ℚ), (41 / 93 : ℚ), (64 / 93 : ℚ), (41 / 93 : ℚ), (64 / 93 : ℚ), (64 / 93 : ℚ), (1 : ℚ)]
def R4_54m : List ℚ := [(0 : ℚ), (29591 / 65000 : ℚ), (29533 / 65000 : ℚ), (19091 / 32500 : ℚ), (14897 / 32500 : ℚ), (9441 / 16250 : ℚ), (9397 / 16250 : ℚ), (7517 / 8125 : ℚ), (2817 / 6500 : ℚ), (932 / 1625 : ℚ), (18717 / 32500 : ℚ), (15049 / 16250 : ℚ), (4682 / 8125 : ℚ), (14957 / 16250 : ℚ), (1153 / 1250 : ℚ), (1 : ℚ)]
theorem R4_54_F : Fgap (castQ (tabQ 4 R4_54p)) (castQ (tabQ 4 R4_54m)) (((276250 / 111693 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 1, 0] 1 (by decide) (by decide) [0] [11] [0] [15] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_54p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_54p) 4 (17 / 93 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_54m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_54m) 11 (15049 / 16250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_54m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_54 : RandOK 4 (castQ (tabQ 4 R4_54p)) (castQ (tabQ 4 R4_54m)) (((276250 / 111693 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (276250 / 111693 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 1, 0] (by decide) R4_54_F)

/-- R2 random test n = 4, triple 55 (seed 12): Lambda* = 101643/76285 -/
def R4_55p : List ℚ := [(0 : ℚ), (1247 / 27500 : ℚ), (249 / 5500 : ℚ), (729 / 5500 : ℚ), (1273 / 27500 : ℚ), (3867 / 27500 : ℚ), (3 / 22 : ℚ), (2889 / 6875 : ℚ), (1231 / 27500 : ℚ), (3897 / 27500 : ℚ), (1869 / 13750 : ℚ), (2313 / 5500 : ℚ), (3897 / 27500 : ℚ), (11223 / 27500 : ℚ), (459 / 1100 : ℚ), (1 : ℚ)]
def R4_55m : List ℚ := [(0 : ℚ), (14923 / 31875 : ℚ), (2852 / 6375 : ℚ), (467 / 625 : ℚ), (193 / 375 : ℚ), (7957 / 10625 : ℚ), (313 / 425 : ℚ), (9931 / 10625 : ℚ), (2774 / 6375 : ℚ), (7969 / 10625 : ℚ), (7933 / 10625 : ℚ), (16 / 17 : ℚ), (97 / 125 : ℚ), (19961 / 21250 : ℚ), (20123 / 21250 : ℚ), (1 : ℚ)]
theorem R4_55_F : Fgap (castQ (tabQ 4 R4_55p)) (castQ (tabQ 4 R4_55m)) (((101643 / 76285 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [13] [0] [0] [2] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_55p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_55p) 13 (11223 / 27500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_55p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_55m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_55m) 2 (2852 / 6375 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_55 : RandOK 4 (castQ (tabQ 4 R4_55p)) (castQ (tabQ 4 R4_55m)) (((101643 / 76285 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (101643 / 76285 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, 0, 0, 1, 1, 1, 1] (by decide) R4_55_F)

/-- R2 random test n = 4, triple 56 (seed 12): Lambda* = 135156/112607 -/
def R4_56p : List ℚ := [(0 : ℚ), (1911 / 18125 : ℚ), (1986 / 18125 : ℚ), (1254 / 3625 : ℚ), (1818 / 18125 : ℚ), (1159 / 3625 : ℚ), (11267 / 36250 : ℚ), (2016 / 3625 : ℚ), (369 / 3625 : ℚ), (6042 / 18125 : ℚ), (38 / 125 : ℚ), (2079 / 3625 : ℚ), (19 / 58 : ℚ), (4403 / 7250 : ℚ), (4347 / 7250 : ℚ), (1 : ℚ)]
def R4_56m : List ℚ := [(0 : ℚ), (41521 / 105000 : ℚ), (40819 / 105000 : ℚ), (1341 / 2000 : ℚ), (21989 / 52500 : ℚ), (9117 / 14000 : ℚ), (4563 / 7000 : ℚ), (3714 / 4375 : ℚ), (3883 / 10500 : ℚ), (2151 / 3500 : ℚ), (873 / 1400 : ℚ), (30297 / 35000 : ℚ), (27 / 40 : ℚ), (15207 / 17500 : ℚ), (2121 / 2500 : ℚ), (1 : ℚ)]
theorem R4_56_F : Fgap (castQ (tabQ 4 R4_56p)) (castQ (tabQ 4 R4_56m)) (((135156 / 112607 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, 0, 0, -1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, 0, -1, 1, 1, 1, 1] 1 (by decide) (by decide) [7] [0] [0] [8] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_56p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_56p) 7 (2016 / 3625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_56p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_56m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_56m) 8 (3883 / 10500 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_56 : RandOK 4 (castQ (tabQ 4 R4_56p)) (castQ (tabQ 4 R4_56m)) (((135156 / 112607 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (135156 / 112607 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, 0, 0, -1, 1, 1, 1, 1] (by decide) R4_56_F)

/-- R2 random test n = 4, triple 57 (seed 12): Lambda* = 1512371/1175877 -/
def R4_57p : List ℚ := [(0 : ℚ), (499 / 10125 : ℚ), (278 / 5625 : ℚ), (409 / 1350 : ℚ), (2452 / 50625 : ℚ), (421 / 1350 : ℚ), (83 / 270 : ℚ), (8347 / 13500 : ℚ), (844 / 16875 : ℚ), (139 / 450 : ℚ), (124 / 405 : ℚ), (10829 / 16875 : ℚ), (31 / 100 : ℚ), (20927 / 33750 : ℚ), (21301 / 33750 : ℚ), (1 : ℚ)]
def R4_57m : List ℚ := [(0 : ℚ), (45199 / 88750 : ℚ), (45703 / 88750 : ℚ), (29732 / 44375 : ℚ), (21308 / 44375 : ℚ), (30089 / 44375 : ℚ), (5812 / 8875 : ℚ), (169601 / 177500 : ℚ), (1813 / 3550 : ℚ), (30299 / 44375 : ℚ), (28766 / 44375 : ℚ), (6821 / 7100 : ℚ), (28367 / 44375 : ℚ), (16979 / 17750 : ℚ), (34021 / 35500 : ℚ), (1 : ℚ)]
theorem R4_57_F : Fgap (castQ (tabQ 4 R4_57p)) (castQ (tabQ 4 R4_57m)) (((1512371 / 1175877 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 1, 1] 1 (by decide) (by decide) [0] [2] [0] [15] [13] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_57p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_57p) 13 (20927 / 33750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_57m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_57m) 2 (45703 / 88750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_57m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_57 : RandOK 4 (castQ (tabQ 4 R4_57p)) (castQ (tabQ 4 R4_57m)) (((1512371 / 1175877 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (1512371 / 1175877 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 14, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 1, 1] (by decide) R4_57_F)

/-- R2 random test n = 4, triple 58 (seed 12): Lambda* = 5938515/2081198 -/
def R4_58p : List ℚ := [(0 : ℚ), (4577 / 24400 : ℚ), (114517 / 610000 : ℚ), (27621 / 61000 : ℚ), (1426 / 7625 : ℚ), (3443 / 7625 : ℚ), (10989 / 24400 : ℚ), (213409 / 305000 : ℚ), (115391 / 610000 : ℚ), (54923 / 122000 : ℚ), (2211 / 4880 : ℚ), (214441 / 305000 : ℚ), (27687 / 61000 : ℚ), (216849 / 305000 : ℚ), (21629 / 30500 : ℚ), (1 : ℚ)]
def R4_58m : List ℚ := [(0 : ℚ), (121311 / 215000 : ℚ), (15342 / 26875 : ℚ), (1047 / 1250 : ℚ), (23943 / 43000 : ℚ), (44853 / 53750 : ℚ), (179769 / 215000 : ℚ), (49991 / 53750 : ℚ), (2943 / 5375 : ℚ), (7221 / 8600 : ℚ), (45189 / 53750 : ℚ), (5009 / 5375 : ℚ), (90441 / 107500 : ℚ), (24946 / 26875 : ℚ), (39919 / 43000 : ℚ), (1 : ℚ)]
theorem R4_58_F : Fgap (castQ (tabQ 4 R4_58p)) (castQ (tabQ 4 R4_58m)) (((5938515 / 2081198 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 1, 0, 0] 1 (by decide) (by decide) [0] [12] [0] [15] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_58p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_58p) 3 (27621 / 61000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_58m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_58m) 12 (90441 / 107500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_58m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_58 : RandOK 4 (castQ (tabQ 4 R4_58p)) (castQ (tabQ 4 R4_58m)) (((5938515 / 2081198 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (5938515 / 2081198 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 3, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 1, 0, 0] (by decide) R4_58_F)

/-- R2 random test n = 4, triple 59 (seed 12): Lambda* = 524799/195650 -/
def R4_59p : List ℚ := [(0 : ℚ), (4818 / 40625 : ℚ), (4916 / 40625 : ℚ), (44937 / 162500 : ℚ), (1049 / 8125 : ℚ), (21933 / 81250 : ℚ), (21429 / 81250 : ℚ), (21549 / 40625 : ℚ), (5301 / 40625 : ℚ), (42039 / 162500 : ℚ), (45063 / 162500 : ℚ), (43791 / 81250 : ℚ), (22563 / 81250 : ℚ), (85503 / 162500 : ℚ), (161073 / 325000 : ℚ), (1 : ℚ)]
def R4_59m : List ℚ := [(0 : ℚ), (993 / 2750 : ℚ), (5343 / 13750 : ℚ), (14477 / 20625 : ℚ), (107 / 275 : ℚ), (4932 / 6875 : ℚ), (43286 / 61875 : ℚ), (11773 / 12375 : ℚ), (2654 / 6875 : ℚ), (43808 / 61875 : ℚ), (1324 / 1875 : ℚ), (523 / 550 : ℚ), (9719 / 13750 : ℚ), (11738 / 12375 : ℚ), (23461 / 24750 : ℚ), (1 : ℚ)]
theorem R4_59_F : Fgap (castQ (tabQ 4 R4_59p)) (castQ (tabQ 4 R4_59m)) (((524799 / 195650 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 0, 1] 1 (by decide) (by decide) [0] [7] [0] [15] [8] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_59p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_59p) 8 (5301 / 40625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_59m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_59m) 7 (11773 / 12375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_59m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_59 : RandOK 4 (castQ (tabQ 4 R4_59p)) (castQ (tabQ 4 R4_59m)) (((524799 / 195650 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (524799 / 195650 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 0, 1] (by decide) R4_59_F)

end FanO
