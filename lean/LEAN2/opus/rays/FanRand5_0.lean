import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 5, triple 0 (seed 13): Lambda* = 41312/36105 -/
def R5_0p : List ℚ := [(0 : ℚ), (617 / 40625 : ℚ), (636 / 40625 : ℚ), (1276 / 8125 : ℚ), (1289 / 81250 : ℚ), (93 / 625 : ℚ), (252 / 1625 : ℚ), (3798 / 8125 : ℚ), (623 / 40625 : ℚ), (1204 / 8125 : ℚ), (48 / 325 : ℚ), (744 / 1625 : ℚ), (1242 / 8125 : ℚ), (3657 / 8125 : ℚ), (3789 / 8125 : ℚ), (24149 / 40625 : ℚ), (634 / 40625 : ℚ), (1266 / 8125 : ℚ), (252 / 1625 : ℚ), (3684 / 8125 : ℚ), (257 / 1625 : ℚ), (3678 / 8125 : ℚ), (3711 / 8125 : ℚ), (22876 / 40625 : ℚ), (96 / 625 : ℚ), (3792 / 8125 : ℚ), (3873 / 8125 : ℚ), (4636 / 8125 : ℚ), (3882 / 8125 : ℚ), (23142 / 40625 : ℚ), (23427 / 40625 : ℚ), (1 : ℚ)]
def R5_0m : List ℚ := [(0 : ℚ), (1623 / 4000 : ℚ), (1509 / 4000 : ℚ), (29203 / 52000 : ℚ), (1617 / 4000 : ℚ), (30337 / 52000 : ℚ), (28501 / 52000 : ℚ), (7957 / 10400 : ℚ), (33 / 80 : ℚ), (15209 / 26000 : ℚ), (3539 / 6500 : ℚ), (7843 / 10400 : ℚ), (30283 / 52000 : ℚ), (7927 / 10400 : ℚ), (251 / 325 : ℚ), (116811 / 130000 : ℚ), (1539 / 4000 : ℚ), (14507 / 26000 : ℚ), (14831 / 26000 : ℚ), (1607 / 2080 : ℚ), (5873 / 10400 : ℚ), (1957 / 2600 : ℚ), (1957 / 2600 : ℚ), (116151 / 130000 : ℚ), (3647 / 6500 : ℚ), (989 / 1300 : ℚ), (4007 / 5200 : ℚ), (116811 / 130000 : ℚ), (3959 / 5200 : ℚ), (117009 / 130000 : ℚ), (232929 / 260000 : ℚ), (1 : ℚ)]
theorem R5_0_F : Fgap (castQ (tabQ 5 R5_0p)) (castQ (tabQ 5 R5_0m)) (((41312 / 36105 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 1, 0, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 1, 0, 1, 1] 1 (by decide) (by decide) [0] [5] [0] [31] [26] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_0p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_0p) 26 (3873 / 8125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_0m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_0m) 5 (30337 / 52000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_0m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_0 : RandOK 5 (castQ (tabQ 5 R5_0p)) (castQ (tabQ 5 R5_0m)) (((41312 / 36105 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (41312 / 36105 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 26, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 1, 0, 1, 1] (by decide) R5_0_F)

/-- R2 random test n = 5, triple 1 (seed 13): Lambda* = 10082500/7637751 -/
def R5_1p : List ℚ := [(0 : ℚ), (4 / 99 : ℚ), (4 / 99 : ℚ), (5 / 33 : ℚ), (4 / 99 : ℚ), (5 / 33 : ℚ), (5 / 33 : ℚ), (35 / 99 : ℚ), (4 / 99 : ℚ), (5 / 33 : ℚ), (5 / 33 : ℚ), (35 / 99 : ℚ), (5 / 33 : ℚ), (35 / 99 : ℚ), (35 / 99 : ℚ), (62 / 99 : ℚ), (4 / 99 : ℚ), (5 / 33 : ℚ), (5 / 33 : ℚ), (35 / 99 : ℚ), (5 / 33 : ℚ), (35 / 99 : ℚ), (35 / 99 : ℚ), (62 / 99 : ℚ), (5 / 33 : ℚ), (35 / 99 : ℚ), (35 / 99 : ℚ), (62 / 99 : ℚ), (35 / 99 : ℚ), (62 / 99 : ℚ), (62 / 99 : ℚ), (1 : ℚ)]
def R5_1m : List ℚ := [(0 : ℚ), (77149 / 272500 : ℚ), (31 / 109 : ℚ), (300343 / 545000 : ℚ), (79099 / 272500 : ℚ), (59951 / 109000 : ℚ), (6049 / 10900 : ℚ), (53206 / 68125 : ℚ), (39413 / 136250 : ℚ), (59951 / 109000 : ℚ), (59951 / 109000 : ℚ), (53113 / 68125 : ℚ), (60147 / 109000 : ℚ), (52996 / 68125 : ℚ), (53098 / 68125 : ℚ), (500297 / 545000 : ℚ), (79021 / 272500 : ℚ), (148873 / 272500 : ℚ), (298873 / 545000 : ℚ), (53254 / 68125 : ℚ), (302009 / 545000 : ℚ), (53146 / 68125 : ℚ), (52993 / 68125 : ℚ), (250117 / 272500 : ℚ), (75539 / 136250 : ℚ), (53029 / 68125 : ℚ), (53179 / 68125 : ℚ), (12491 / 13625 : ℚ), (53173 / 68125 : ℚ), (99991 / 109000 : ℚ), (62518 / 68125 : ℚ), (1 : ℚ)]
theorem R5_1_F : Fgap (castQ (tabQ 5 R5_1p)) (castQ (tabQ 5 R5_1m)) (((10082500 / 7637751 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, 0, 0, 0, 0, 1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 0, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [30] [0] [0] [1] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_1p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_1p) 30 (62 / 99 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_1p) 31 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_1m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_1m) 1 (77149 / 272500 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_1 : RandOK 5 (castQ (tabQ 5 R5_1p)) (castQ (tabQ 5 R5_1m)) (((10082500 / 7637751 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (10082500 / 7637751 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 5 1, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, 0, 0, 0, 0, 1, 1, 1, 1, 1] (by decide) R5_1_F)

/-- R2 random test n = 5, triple 2 (seed 13): Lambda* = 233766/109559 -/
def R5_2p : List ℚ := [(0 : ℚ), (3996 / 55625 : ℚ), (3684 / 55625 : ℚ), (1881 / 11125 : ℚ), (3834 / 55625 : ℚ), (2007 / 11125 : ℚ), (1812 / 11125 : ℚ), (22268 / 55625 : ℚ), (3918 / 55625 : ℚ), (2022 / 11125 : ℚ), (1926 / 11125 : ℚ), (24168 / 55625 : ℚ), (1884 / 11125 : ℚ), (4826 / 11125 : ℚ), (4712 / 11125 : ℚ), (1164 / 2225 : ℚ), (3684 / 55625 : ℚ), (1758 / 11125 : ℚ), (354 / 2225 : ℚ), (23712 / 55625 : ℚ), (381 / 2225 : ℚ), (266 / 625 : ℚ), (4826 / 11125 : ℚ), (1344 / 2225 : ℚ), (384 / 2225 : ℚ), (4446 / 11125 : ℚ), (24434 / 55625 : ℚ), (1194 / 2225 : ℚ), (23408 / 55625 : ℚ), (268 / 445 : ℚ), (1174 / 2225 : ℚ), (1 : ℚ)]
def R5_2m : List ℚ := [(0 : ℚ), (1211 / 3750 : ℚ), (127 / 375 : ℚ), (44053 / 73125 : ℚ), (17 / 50 : ℚ), (29959 / 48750 : ℚ), (17911 / 29250 : ℚ), (19457 / 24375 : ℚ), (216 / 625 : ℚ), (88313 / 146250 : ℚ), (87899 / 146250 : ℚ), (19469 / 24375 : ℚ), (29453 / 48750 : ℚ), (6479 / 8125 : ℚ), (19291 / 24375 : ℚ), (70634 / 73125 : ℚ), (1253 / 3750 : ℚ), (89647 / 146250 : ℚ), (44743 / 73125 : ℚ), (19387 / 24375 : ℚ), (44513 / 73125 : ℚ), (19457 / 24375 : ℚ), (19343 / 24375 : ℚ), (70609 / 73125 : ℚ), (87761 / 146250 : ℚ), (19469 / 24375 : ℚ), (19373 / 24375 : ℚ), (70619 / 73125 : ℚ), (19313 / 24375 : ℚ), (14116 / 14625 : ℚ), (70663 / 73125 : ℚ), (1 : ℚ)]
theorem R5_2_F : Fgap (castQ (tabQ 5 R5_2p)) (castQ (tabQ 5 R5_2m)) (((233766 / 109559 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 1, 0, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [30] [0] [31] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_2p) 1 (3996 / 55625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_2m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_2m) 30 (70663 / 73125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_2m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_2 : RandOK 5 (castQ (tabQ 5 R5_2p)) (castQ (tabQ 5 R5_2m)) (((233766 / 109559 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (233766 / 109559 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 1, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 1, 0, 0, 0, 0] (by decide) R5_2_F)

/-- R2 random test n = 5, triple 3 (seed 13): Lambda* = 338247/68150 -/
def R5_3p : List ℚ := [(0 : ℚ), (15027 / 290000 : ℚ), (14871 / 290000 : ℚ), (7063 / 29000 : ℚ), (3717 / 72500 : ℚ), (7049 / 29000 : ℚ), (7063 / 29000 : ℚ), (8086 / 18125 : ℚ), (303 / 5800 : ℚ), (8799 / 36250 : ℚ), (35231 / 145000 : ℚ), (65273 / 145000 : ℚ), (35231 / 145000 : ℚ), (1131 / 2500 : ℚ), (12987 / 29000 : ℚ), (3861 / 5800 : ℚ), (3729 / 72500 : ℚ), (7021 / 29000 : ℚ), (35063 / 145000 : ℚ), (32253 / 72500 : ℚ), (35147 / 145000 : ℚ), (16289 / 36250 : ℚ), (64961 / 145000 : ℚ), (38883 / 58000 : ℚ), (6993 / 29000 : ℚ), (65117 / 145000 : ℚ), (65507 / 145000 : ℚ), (48711 / 72500 : ℚ), (8086 / 18125 : ℚ), (97383 / 145000 : ℚ), (39351 / 58000 : ℚ), (1 : ℚ)]
def R5_3m : List ℚ := [(0 : ℚ), (724 / 1625 : ℚ), (743 / 1750 : ℚ), (193 / 325 : ℚ), (101 / 260 : ℚ), (42 / 65 : ℚ), (423 / 650 : ℚ), (9339 / 11375 : ℚ), (8493 / 22750 : ℚ), (193 / 325 : ℚ), (821 / 1300 : ℚ), (9227 / 11375 : ℚ), (63 / 100 : ℚ), (9431 / 11375 : ℚ), (9283 / 11375 : ℚ), (6429 / 6500 : ℚ), (9871 / 22750 : ℚ), (779 / 1300 : ℚ), (807 / 1300 : ℚ), (9483 / 11375 : ℚ), (407 / 650 : ℚ), (1317 / 1625 : ℚ), (9283 / 11375 : ℚ), (8991 / 9100 : ℚ), (847 / 1300 : ℚ), (9339 / 11375 : ℚ), (9239 / 11375 : ℚ), (4503 / 4550 : ℚ), (9339 / 11375 : ℚ), (45007 / 45500 : ℚ), (11238 / 11375 : ℚ), (1 : ℚ)]
theorem R5_3_F : Fgap (castQ (tabQ 5 R5_3p)) (castQ (tabQ 5 R5_3m)) (((338247 / 68150 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [27] [0] [31] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_3p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_3p) 4 (3717 / 72500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_3m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_3m) 27 (4503 / 4550 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_3m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_3 : RandOK 5 (castQ (tabQ 5 R5_3p)) (castQ (tabQ 5 R5_3m)) (((338247 / 68150 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (338247 / 68150 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 4, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 0, 1, 0, 0] (by decide) R5_3_F)

/-- R2 random test n = 5, triple 4 (seed 13): Lambda* = 211500/25783 -/
def R5_4p : List ℚ := [(0 : ℚ), (18 / 115 : ℚ), (18 / 115 : ℚ), (36 / 115 : ℚ), (18 / 115 : ℚ), (36 / 115 : ℚ), (36 / 115 : ℚ), (12 / 23 : ℚ), (18 / 115 : ℚ), (36 / 115 : ℚ), (36 / 115 : ℚ), (12 / 23 : ℚ), (36 / 115 : ℚ), (12 / 23 : ℚ), (12 / 23 : ℚ), (16 / 23 : ℚ), (18 / 115 : ℚ), (36 / 115 : ℚ), (36 / 115 : ℚ), (12 / 23 : ℚ), (36 / 115 : ℚ), (12 / 23 : ℚ), (12 / 23 : ℚ), (16 / 23 : ℚ), (36 / 115 : ℚ), (12 / 23 : ℚ), (12 / 23 : ℚ), (16 / 23 : ℚ), (12 / 23 : ℚ), (16 / 23 : ℚ), (16 / 23 : ℚ), (1 : ℚ)]
def R5_4m : List ℚ := [(0 : ℚ), (10867 / 29375 : ℚ), (10447 / 29375 : ℚ), (7793 / 11750 : ℚ), (13471 / 29375 : ℚ), (8423 / 11750 : ℚ), (4027 / 5875 : ℚ), (26576 / 29375 : ℚ), (2459 / 5875 : ℚ), (8387 / 11750 : ℚ), (3784 / 5875 : ℚ), (105683 / 117500 : ℚ), (827 / 1175 : ℚ), (21169 / 23500 : ℚ), (26468 / 29375 : ℚ), (5744 / 5875 : ℚ), (10069 / 29375 : ℚ), (836 / 1175 : ℚ), (8081 / 11750 : ℚ), (107303 / 117500 : ℚ), (7991 / 11750 : ℚ), (105683 / 117500 : ℚ), (105899 / 117500 : ℚ), (57629 / 58750 : ℚ), (4207 / 5875 : ℚ), (52693 / 58750 : ℚ), (105413 / 117500 : ℚ), (57593 / 58750 : ℚ), (21331 / 23500 : ℚ), (2297 / 2350 : ℚ), (28753 / 29375 : ℚ), (1 : ℚ)]
theorem R5_4_F : Fgap (castQ (tabQ 5 R5_4p)) (castQ (tabQ 5 R5_4m)) (((211500 / 25783 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 0, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 0, 0, 1, 0] 1 (by decide) (by decide) [0] [23] [0] [31] [8] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_4p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_4p) 8 (18 / 115 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_4m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_4m) 23 (57629 / 58750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_4m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_4 : RandOK 5 (castQ (tabQ 5 R5_4p)) (castQ (tabQ 5 R5_4m)) (((211500 / 25783 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (211500 / 25783 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 8, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 0, 0, 1, 0] (by decide) R5_4_F)

/-- R2 random test n = 5, triple 5 (seed 13): Lambda* = 200000/64543 -/
def R5_5p : List ℚ := [(0 : ℚ), (5 / 79 : ℚ), (5 / 79 : ℚ), (13 / 79 : ℚ), (5 / 79 : ℚ), (13 / 79 : ℚ), (13 / 79 : ℚ), (31 / 79 : ℚ), (5 / 79 : ℚ), (13 / 79 : ℚ), (13 / 79 : ℚ), (31 / 79 : ℚ), (13 / 79 : ℚ), (31 / 79 : ℚ), (31 / 79 : ℚ), (54 / 79 : ℚ), (5 / 79 : ℚ), (13 / 79 : ℚ), (13 / 79 : ℚ), (31 / 79 : ℚ), (13 / 79 : ℚ), (31 / 79 : ℚ), (31 / 79 : ℚ), (54 / 79 : ℚ), (13 / 79 : ℚ), (31 / 79 : ℚ), (31 / 79 : ℚ), (54 / 79 : ℚ), (31 / 79 : ℚ), (54 / 79 : ℚ), (54 / 79 : ℚ), (1 : ℚ)]
def R5_5m : List ℚ := [(0 : ℚ), (32633 / 80000 : ℚ), (32367 / 80000 : ℚ), (341 / 500 : ℚ), (631 / 1600 : ℚ), (1371 / 2000 : ℚ), (5471 / 8000 : ℚ), (72557 / 80000 : ℚ), (509 / 1250 : ℚ), (2761 / 4000 : ℚ), (2773 / 4000 : ℚ), (72557 / 80000 : ℚ), (1367 / 2000 : ℚ), (72503 / 80000 : ℚ), (1447 / 1600 : ℚ), (117469 / 120000 : ℚ), (32177 / 80000 : ℚ), (11 / 16 : ℚ), (111 / 160 : ℚ), (9067 / 10000 : ℚ), (137 / 200 : ℚ), (14509 / 16000 : ℚ), (1447 / 1600 : ℚ), (19587 / 20000 : ℚ), (5463 / 8000 : ℚ), (72389 / 80000 : ℚ), (72557 / 80000 : ℚ), (117521 / 120000 : ℚ), (72389 / 80000 : ℚ), (39183 / 40000 : ℚ), (4699 / 4800 : ℚ), (1 : ℚ)]
theorem R5_5_F : Fgap (castQ (tabQ 5 R5_5p)) (castQ (tabQ 5 R5_5m)) (((200000 / 64543 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [29] [0] [31] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_5p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_5p) 2 (5 / 79 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_5m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_5m) 29 (39183 / 40000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_5m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_5 : RandOK 5 (castQ (tabQ 5 R5_5p)) (castQ (tabQ 5 R5_5m)) (((200000 / 64543 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (200000 / 64543 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 2, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0] (by decide) R5_5_F)

/-- R2 random test n = 5, triple 6 (seed 13): Lambda* = 5907/590 -/
def R5_6p : List ℚ := [(0 : ℚ), (15441 / 140000 : ℚ), (3081 / 28000 : ℚ), (491 / 1750 : ℚ), (537 / 5000 : ℚ), (1226 / 4375 : ℚ), (1027 / 3500 : ℚ), (33241 / 70000 : ℚ), (471 / 4375 : ℚ), (29 / 100 : ℚ), (4883 / 17500 : ℚ), (2041 / 4375 : ℚ), (4901 / 17500 : ℚ), (31603 / 70000 : ℚ), (31603 / 70000 : ℚ), (2669 / 4375 : ℚ), (7311 / 70000 : ℚ), (991 / 3500 : ℚ), (4889 / 17500 : ℚ), (4043 / 8750 : ℚ), (103 / 350 : ℚ), (65741 / 140000 : ℚ), (8203 / 17500 : ℚ), (83929 / 140000 : ℚ), (253 / 875 : ℚ), (31837 / 70000 : ℚ), (66131 / 140000 : ℚ), (10421 / 17500 : ℚ), (66911 / 140000 : ℚ), (82807 / 140000 : ℚ), (84031 / 140000 : ℚ), (1 : ℚ)]
def R5_6m : List ℚ := [(0 : ℚ), (2179 / 5500 : ℚ), (11921 / 27500 : ℚ), (1851 / 2750 : ℚ), (10517 / 27500 : ℚ), (36701 / 55000 : ℚ), (38209 / 55000 : ℚ), (10969 / 13750 : ℚ), (17 / 44 : ℚ), (18771 / 27500 : ℚ), (35483 / 55000 : ℚ), (4357 / 5500 : ℚ), (38209 / 55000 : ℚ), (2023 / 2500 : ℚ), (21983 / 27500 : ℚ), (6794 / 6875 : ℚ), (10193 / 27500 : ℚ), (1909 / 2750 : ℚ), (37919 / 55000 : ℚ), (5462 / 6875 : ℚ), (18307 / 27500 : ℚ), (11113 / 13750 : ℚ), (989 / 1250 : ℚ), (10873 / 11000 : ℚ), (35831 / 55000 : ℚ), (21587 / 27500 : ℚ), (2219 / 2750 : ℚ), (5441 / 5500 : ℚ), (10897 / 13750 : ℚ), (27183 / 27500 : ℚ), (54367 / 55000 : ℚ), (1 : ℚ)]
theorem R5_6_F : Fgap (castQ (tabQ 5 R5_6p)) (castQ (tabQ 5 R5_6m)) (((5907 / 590 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [27] [0] [31] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_6p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_6p) 4 (537 / 5000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_6m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_6m) 27 (5441 / 5500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_6m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_6 : RandOK 5 (castQ (tabQ 5 R5_6p)) (castQ (tabQ 5 R5_6m)) (((5907 / 590 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (5907 / 590 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 4, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 0, 1, 0, 0] (by decide) R5_6_F)

/-- R2 random test n = 5, triple 7 (seed 13): Lambda* = 25061/5246 -/
def R5_7p : List ℚ := [(0 : ℚ), (329 / 5375 : ℚ), (2419 / 43000 : ℚ), (3211 / 21500 : ℚ), (2557 / 43000 : ℚ), (7813 / 53750 : ℚ), (7657 / 53750 : ℚ), (7077 / 26875 : ℚ), (497 / 8600 : ℚ), (32617 / 215000 : ℚ), (16679 / 107500 : ℚ), (1581 / 5375 : ℚ), (6383 / 43000 : ℚ), (7842 / 26875 : ℚ), (7608 / 26875 : ℚ), (112001 / 215000 : ℚ), (1319 / 21500 : ℚ), (17147 / 107500 : ℚ), (32149 / 215000 : ℚ), (7203 / 26875 : ℚ), (30667 / 215000 : ℚ), (7707 / 26875 : ℚ), (7932 / 26875 : ℚ), (119897 / 215000 : ℚ), (1703 / 10750 : ℚ), (7248 / 26875 : ℚ), (7779 / 26875 : ℚ), (14476 / 26875 : ℚ), (7104 / 26875 : ℚ), (14476 / 26875 : ℚ), (5593 / 10750 : ℚ), (1 : ℚ)]
def R5_7m : List ℚ := [(0 : ℚ), (30973 / 76000 : ℚ), (30163 / 76000 : ℚ), (15057 / 20000 : ℚ), (1213 / 3040 : ℚ), (7497 / 10000 : ℚ), (15063 / 20000 : ℚ), (71051 / 76000 : ℚ), (7723 / 19000 : ℚ), (7557 / 10000 : ℚ), (14871 / 20000 : ℚ), (7091 / 7600 : ℚ), (15009 / 20000 : ℚ), (2221 / 2375 : ℚ), (8863 / 9500 : ℚ), (4689 / 4750 : ℚ), (8047 / 19000 : ℚ), (3771 / 5000 : ℚ), (1881 / 2500 : ℚ), (17729 / 19000 : ℚ), (1863 / 2500 : ℚ), (35437 / 38000 : ℚ), (70871 / 76000 : ℚ), (375057 / 380000 : ℚ), (15051 / 20000 : ℚ), (4439 / 4750 : ℚ), (8881 / 9500 : ℚ), (75027 / 76000 : ℚ), (8869 / 9500 : ℚ), (93729 / 95000 : ℚ), (74979 / 76000 : ℚ), (1 : ℚ)]
theorem R5_7_F : Fgap (castQ (tabQ 5 R5_7p)) (castQ (tabQ 5 R5_7m)) (((25061 / 5246 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 0, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 0, 0, 0, 1] 1 (by decide) (by decide) [0] [15] [0] [31] [16] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_7p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_7p) 16 (1319 / 21500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_7m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_7m) 15 (4689 / 4750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_7m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_7 : RandOK 5 (castQ (tabQ 5 R5_7p)) (castQ (tabQ 5 R5_7m)) (((25061 / 5246 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (25061 / 5246 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 16, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 0, 0, 0, 1] (by decide) R5_7_F)

/-- R2 random test n = 5, triple 8 (seed 13): Lambda* = 30144/11825 -/
def R5_8p : List ℚ := [(0 : ℚ), (624 / 26875 : ℚ), (628 / 26875 : ℚ), (1328 / 5375 : ℚ), (577 / 26875 : ℚ), (1294 / 5375 : ℚ), (256 / 1075 : ℚ), (9541 / 26875 : ℚ), (628 / 26875 : ℚ), (1254 / 5375 : ℚ), (1312 / 5375 : ℚ), (9251 / 26875 : ℚ), (1304 / 5375 : ℚ), (18647 / 53750 : ℚ), (9773 / 26875 : ℚ), (16632 / 26875 : ℚ), (586 / 26875 : ℚ), (46 / 215 : ℚ), (1322 / 5375 : ℚ), (9773 / 26875 : ℚ), (54 / 215 : ℚ), (1711 / 5375 : ℚ), (9454 / 26875 : ℚ), (17037 / 26875 : ℚ), (266 / 1075 : ℚ), (18879 / 53750 : ℚ), (783 / 2150 : ℚ), (18198 / 26875 : ℚ), (18821 / 53750 : ℚ), (16389 / 26875 : ℚ), (16443 / 26875 : ℚ), (1 : ℚ)]
def R5_8m : List ℚ := [(0 : ℚ), (9371 / 27000 : ℚ), (61 / 180 : ℚ), (11711 / 18000 : ℚ), (2381 / 6750 : ℚ), (35209 / 54000 : ℚ), (17899 / 27000 : ℚ), (577 / 675 : ℚ), (371 / 1000 : ℚ), (8693 / 13500 : ℚ), (2159 / 3375 : ℚ), (2858 / 3375 : ℚ), (763 / 1200 : ℚ), (964 / 1125 : ℚ), (5723 / 6750 : ℚ), (53477 / 54000 : ℚ), (428 / 1125 : ℚ), (35513 / 54000 : ℚ), (11863 / 18000 : ℚ), (962 / 1125 : ℚ), (8617 / 13500 : ℚ), (964 / 1125 : ℚ), (578 / 675 : ℚ), (21391 / 21600 : ℚ), (6829 / 10800 : ℚ), (1901 / 2250 : ℚ), (77 / 90 : ℚ), (1189 / 1200 : ℚ), (106 / 125 : ℚ), (1189 / 1200 : ℚ), (713 / 720 : ℚ), (1 : ℚ)]
theorem R5_8_F : Fgap (castQ (tabQ 5 R5_8p)) (castQ (tabQ 5 R5_8m)) (((30144 / 11825 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [29] [0] [31] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_8p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_8p) 2 (628 / 26875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_8m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_8m) 29 (1189 / 1200 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_8m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_8 : RandOK 5 (castQ (tabQ 5 R5_8p)) (castQ (tabQ 5 R5_8m)) (((30144 / 11825 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (30144 / 11825 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 2, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0] (by decide) R5_8_F)

/-- R2 random test n = 5, triple 9 (seed 13): Lambda* = 225841/201392 -/
def R5_9p : List ℚ := [(0 : ℚ), (628 / 76875 : ℚ), (2503 / 307500 : ℚ), (9141 / 51250 : ℚ), (1249 / 153750 : ℚ), (539 / 3075 : ℚ), (27863 / 153750 : ℚ), (60319 / 153750 : ℚ), (208 / 25625 : ℚ), (9339 / 51250 : ℚ), (22 / 123 : ℚ), (49 / 123 : ℚ), (27137 / 153750 : ℚ), (12299 / 30750 : ℚ), (123137 / 307500 : ℚ), (10472 / 15375 : ℚ), (2467 / 307500 : ℚ), (27841 / 153750 : ℚ), (4664 / 25625 : ℚ), (10192 / 25625 : ℚ), (9141 / 51250 : ℚ), (61397 / 153750 : ℚ), (20531 / 51250 : ℚ), (10642 / 15375 : ℚ), (9229 / 51250 : ℚ), (30331 / 76875 : ℚ), (123137 / 307500 : ℚ), (42619 / 61500 : ℚ), (62083 / 153750 : ℚ), (42551 / 61500 : ℚ), (10523 / 15375 : ℚ), (1 : ℚ)]
def R5_9m : List ℚ := [(0 : ℚ), (16519 / 49500 : ℚ), (109 / 330 : ℚ), (874 / 1375 : ℚ), (292 / 825 : ℚ), (4354 / 6875 : ℚ), (4344 / 6875 : ℚ), (1456 / 1875 : ℚ), (824 / 2475 : ℚ), (4419 / 6875 : ℚ), (4331 / 6875 : ℚ), (581 / 750 : ℚ), (396 / 625 : ℚ), (4351 / 5625 : ℚ), (977 / 1250 : ℚ), (11027 / 11250 : ℚ), (1103 / 3300 : ℚ), (4379 / 6875 : ℚ), (4387 / 6875 : ℚ), (583 / 750 : ℚ), (398 / 625 : ℚ), (4351 / 5625 : ℚ), (97 / 125 : ℚ), (40421 / 41250 : ℚ), (174 / 275 : ℚ), (1459 / 1875 : ℚ), (2917 / 3750 : ℚ), (121259 / 123750 : ℚ), (967 / 1250 : ℚ), (121217 / 123750 : ℚ), (121259 / 123750 : ℚ), (1 : ℚ)]
theorem R5_9_F : Fgap (castQ (tabQ 5 R5_9p)) (castQ (tabQ 5 R5_9m)) (((225841 / 201392 : ℚ) : ℚ) - 1/100) (ofZ 5 [-1, -1, -1, -1, -1, 0, 1, 1, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, -1, 0, 1, 1, 0, 1] 1 (by decide) (by decide) [0] [9] [0] [31] [22] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 R5_9p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_9p) 22 (20531 / 51250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_9m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_9m) 9 (4419 / 6875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 R5_9m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand5_9 : RandOK 5 (castQ (tabQ 5 R5_9p)) (castQ (tabQ 5 R5_9m)) (((225841 / 201392 : ℚ) : ℚ) : ℝ) :=
  randOK_of 5 (by norm_num) _ _ (225841 / 201392 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 5 22, by decide +kernel⟩) (ctrl_of 5 _ _ _ [-1, -1, -1, -1, -1, 0, 1, 1, 0, 1] (by decide) R5_9_F)

end FanO
