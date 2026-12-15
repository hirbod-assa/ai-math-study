import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 4, triple 60 (seed 12): Lambda* = 2752/631 -/
def R4_60p : List ℚ := [(0 : ℚ), (91 / 625 : ℚ), (516 / 3125 : ℚ), (14413 / 37500 : ℚ), (462 / 3125 : ℚ), (13079 / 37500 : ℚ), (261 / 625 : ℚ), (2303 / 3750 : ℚ), (473 / 3125 : ℚ), (5249 / 12500 : ℚ), (5133 / 12500 : ℚ), (6223 / 9375 : ℚ), (551 / 1500 : ℚ), (25039 / 37500 : ℚ), (23863 / 37500 : ℚ), (1 : ℚ)]
def R4_60m : List ℚ := [(0 : ℚ), (257 / 625 : ℚ), (23389 / 50000 : ℚ), (11481 / 20000 : ℚ), (5899 / 12500 : ℚ), (12237 / 20000 : ℚ), (12069 / 20000 : ℚ), (4799 / 5000 : ℚ), (10073 / 25000 : ℚ), (5121 / 10000 : ℚ), (1167 / 2000 : ℚ), (19187 / 20000 : ℚ), (11397 / 20000 : ℚ), (48107 / 50000 : ℚ), (95809 / 100000 : ℚ), (1 : ℚ)]
theorem R4_60_F : Fgap (castQ (tabQ 4 R4_60p)) (castQ (tabQ 4 R4_60m)) (((2752 / 631 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_60p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_60p) 2 (516 / 3125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_60m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_60m) 13 (48107 / 50000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_60m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_60 : RandOK 4 (castQ (tabQ 4 R4_60p)) (castQ (tabQ 4 R4_60m)) (((2752 / 631 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (2752 / 631 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_60_F)

/-- R2 random test n = 4, triple 61 (seed 12): Lambda* = 521872/342447 -/
def R4_61p : List ℚ := [(0 : ℚ), (5018 / 43125 : ℚ), (4913 / 43125 : ℚ), (7707 / 28750 : ℚ), (4964 / 43125 : ℚ), (15009 / 57500 : ℚ), (14937 / 57500 : ℚ), (97223 / 172500 : ℚ), (4874 / 43125 : ℚ), (14847 / 57500 : ℚ), (7491 / 28750 : ℚ), (96767 / 172500 : ℚ), (15423 / 57500 : ℚ), (4237 / 7500 : ℚ), (23066 / 43125 : ℚ), (1 : ℚ)]
def R4_61m : List ℚ := [(0 : ℚ), (10123 / 25000 : ℚ), (1979 / 5000 : ℚ), (117401 / 162500 : ℚ), (1973 / 5000 : ℚ), (11777 / 16250 : ℚ), (11759 / 16250 : ℚ), (12001 / 13000 : ℚ), (1253 / 3125 : ℚ), (29411 / 40625 : ℚ), (117797 / 162500 : ℚ), (12007 / 13000 : ℚ), (58867 / 81250 : ℚ), (59951 / 65000 : ℚ), (60037 / 65000 : ℚ), (1 : ℚ)]
theorem R4_61_F : Fgap (castQ (tabQ 4 R4_61p)) (castQ (tabQ 4 R4_61m)) (((521872 / 342447 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_61p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_61p) 1 (5018 / 43125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_61m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_61m) 14 (60037 / 65000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_61m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_61 : RandOK 4 (castQ (tabQ 4 R4_61p)) (castQ (tabQ 4 R4_61m)) (((521872 / 342447 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (521872 / 342447 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 0] (by decide) R4_61_F)

/-- R2 random test n = 4, triple 62 (seed 12): Lambda* = 1649375/245351 -/
def R4_62p : List ℚ := [(0 : ℚ), (4853 / 26750 : ℚ), (5063 / 26750 : ℚ), (1217 / 2675 : ℚ), (997 / 5350 : ℚ), (5129 / 10700 : ℚ), (5027 / 10700 : ℚ), (373979 / 535000 : ℚ), (203 / 1070 : ℚ), (4997 / 10700 : ℚ), (1232 / 2675 : ℚ), (365657 / 535000 : ℚ), (1253 / 2675 : ℚ), (37157 / 53500 : ℚ), (92783 / 133750 : ℚ), (1 : ℚ)]
def R4_62m : List ℚ := [(0 : ℚ), (195103 / 325000 : ℚ), (90869 / 162500 : ℚ), (20351 / 25000 : ℚ), (181981 / 325000 : ℚ), (20099 / 25000 : ℚ), (9991 / 12500 : ℚ), (78957 / 81250 : ℚ), (185869 / 325000 : ℚ), (19973 / 25000 : ℚ), (19883 / 25000 : ℚ), (15777 / 16250 : ℚ), (19991 / 25000 : ℚ), (39294 / 40625 : ℚ), (39447 / 40625 : ℚ), (1 : ℚ)]
theorem R4_62_F : Fgap (castQ (tabQ 4 R4_62p)) (castQ (tabQ 4 R4_62m)) (((1649375 / 245351 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 0, 1] 1 (by decide) (by decide) [0] [7] [0] [15] [8] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_62p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_62p) 8 (203 / 1070 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_62m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_62m) 7 (78957 / 81250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_62m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_62 : RandOK 4 (castQ (tabQ 4 R4_62p)) (castQ (tabQ 4 R4_62m)) (((1649375 / 245351 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (1649375 / 245351 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 0, 1] (by decide) R4_62_F)

/-- R2 random test n = 4, triple 63 (seed 12): Lambda* = 837500/200251 -/
def R4_63p : List ℚ := [(0 : ℚ), (15 / 86 : ℚ), (15 / 86 : ℚ), (16 / 43 : ℚ), (15 / 86 : ℚ), (16 / 43 : ℚ), (16 / 43 : ℚ), (51 / 86 : ℚ), (15 / 86 : ℚ), (16 / 43 : ℚ), (16 / 43 : ℚ), (51 / 86 : ℚ), (16 / 43 : ℚ), (51 / 86 : ℚ), (51 / 86 : ℚ), (1 : ℚ)]
def R4_63m : List ℚ := [(0 : ℚ), (188897 / 335000 : ℚ), (174141 / 335000 : ℚ), (30536 / 41875 : ℚ), (184123 / 335000 : ℚ), (5119 / 6700 : ℚ), (244407 / 335000 : ℚ), (159769 / 167500 : ℚ), (184557 / 335000 : ℚ), (10119 / 13400 : ℚ), (25119 / 33500 : ℚ), (321029 / 335000 : ℚ), (245121 / 335000 : ℚ), (159517 / 167500 : ℚ), (12821 / 13400 : ℚ), (1 : ℚ)]
theorem R4_63_F : Fgap (castQ (tabQ 4 R4_63p)) (castQ (tabQ 4 R4_63m)) (((837500 / 200251 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 1, 0] 1 (by decide) (by decide) [0] [11] [0] [15] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_63p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_63p) 4 (15 / 86 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_63m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_63m) 11 (321029 / 335000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_63m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_63 : RandOK 4 (castQ (tabQ 4 R4_63p)) (castQ (tabQ 4 R4_63m)) (((837500 / 200251 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (837500 / 200251 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 1, 0] (by decide) R4_63_F)

/-- R2 random test n = 4, triple 64 (seed 12): Lambda* = 466200/223123 -/
def R4_64p : List ℚ := [(0 : ℚ), (612 / 11125 : ℚ), (634 / 11125 : ℚ), (47931 / 111250 : ℚ), (603 / 11125 : ℚ), (10023 / 22250 : ℚ), (23829 / 55625 : ℚ), (32344 / 55625 : ℚ), (629 / 11125 : ℚ), (10101 / 22250 : ℚ), (936 / 2225 : ℚ), (33306 / 55625 : ℚ), (49647 / 111250 : ℚ), (31512 / 55625 : ℚ), (6344 / 11125 : ℚ), (1 : ℚ)]
def R4_64m : List ℚ := [(0 : ℚ), (1871 / 3125 : ℚ), (376 / 625 : ℚ), (116993 / 150000 : ℚ), (3797 / 6250 : ℚ), (58607 / 75000 : ℚ), (117409 / 150000 : ℚ), (27539 / 30000 : ℚ), (1857 / 3125 : ℚ), (117487 / 150000 : ℚ), (39171 / 50000 : ℚ), (4591 / 5000 : ℚ), (117929 / 150000 : ℚ), (9157 / 10000 : ℚ), (27509 / 30000 : ℚ), (1 : ℚ)]
theorem R4_64_F : Fgap (castQ (tabQ 4 R4_64p)) (castQ (tabQ 4 R4_64m)) (((466200 / 223123 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 1, 0] 1 (by decide) (by decide) [0] [10] [0] [15] [5] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_64p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_64p) 5 (10023 / 22250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_64m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_64m) 10 (39171 / 50000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_64m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_64 : RandOK 4 (castQ (tabQ 4 R4_64p)) (castQ (tabQ 4 R4_64m)) (((466200 / 223123 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (466200 / 223123 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 9, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 1, 0] (by decide) R4_64_F)

/-- R2 random test n = 4, triple 65 (seed 12): Lambda* = 74414/24325 -/
def R4_65p : List ℚ := [(0 : ℚ), (1313 / 25000 : ℚ), (317 / 6250 : ℚ), (16681 / 100000 : ℚ), (1283 / 25000 : ℚ), (17437 / 100000 : ℚ), (3311 / 20000 : ℚ), (48013 / 100000 : ℚ), (491 / 10000 : ℚ), (329 / 2000 : ℚ), (18193 / 100000 : ℚ), (12559 / 25000 : ℚ), (3521 / 20000 : ℚ), (49609 / 100000 : ℚ), (46531 / 100000 : ℚ), (1 : ℚ)]
def R4_65m : List ℚ := [(0 : ℚ), (14643 / 36250 : ℚ), (60051 / 145000 : ℚ), (204133 / 290000 : ℚ), (2451 / 5800 : ℚ), (25727 / 36250 : ℚ), (51709 / 72500 : ℚ), (284859 / 290000 : ℚ), (57807 / 145000 : ℚ), (206989 / 290000 : ℚ), (20653 / 29000 : ℚ), (57027 / 58000 : ℚ), (204337 / 290000 : ℚ), (284967 / 290000 : ℚ), (284949 / 290000 : ℚ), (1 : ℚ)]
theorem R4_65_F : Fgap (castQ (tabQ 4 R4_65p)) (castQ (tabQ 4 R4_65m)) (((74414 / 24325 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 1, 0] 1 (by decide) (by decide) [0] [11] [0] [15] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_65p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_65p) 4 (1283 / 25000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_65m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_65m) 11 (57027 / 58000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_65m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_65 : RandOK 4 (castQ (tabQ 4 R4_65p)) (castQ (tabQ 4 R4_65m)) (((74414 / 24325 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (74414 / 24325 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 1, 0] (by decide) R4_65_F)

/-- R2 random test n = 4, triple 66 (seed 12): Lambda* = 873136/197217 -/
def R4_66p : List ℚ := [(0 : ℚ), (4448 / 31875 : ℚ), (916 / 6375 : ℚ), (12397 / 31875 : ℚ), (5324 / 31875 : ℚ), (13882 / 31875 : ℚ), (12991 / 31875 : ℚ), (1262 / 2125 : ℚ), (4424 / 31875 : ℚ), (2816 / 6375 : ℚ), (14311 / 31875 : ℚ), (1364 / 2125 : ℚ), (13552 / 31875 : ℚ), (82 / 125 : ℚ), (1334 / 2125 : ℚ), (1 : ℚ)]
def R4_66m : List ℚ := [(0 : ℚ), (12568 / 25625 : ℚ), (13327 / 25625 : ℚ), (2709 / 4100 : ℚ), (13096 / 25625 : ℚ), (591 / 820 : ℚ), (2919 / 4100 : ℚ), (98867 / 102500 : ℚ), (10357 / 25625 : ℚ), (138 / 205 : ℚ), (732 / 1025 : ℚ), (98633 / 102500 : ℚ), (297 / 410 : ℚ), (24656 / 25625 : ℚ), (98417 / 102500 : ℚ), (1 : ℚ)]
theorem R4_66_F : Fgap (castQ (tabQ 4 R4_66p)) (castQ (tabQ 4 R4_66m)) (((873136 / 197217 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 1, 0] 1 (by decide) (by decide) [0] [11] [0] [15] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_66p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_66p) 4 (5324 / 31875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_66m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_66m) 11 (98633 / 102500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_66m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_66 : RandOK 4 (castQ (tabQ 4 R4_66p)) (castQ (tabQ 4 R4_66m)) (((873136 / 197217 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (873136 / 197217 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 1, 0] (by decide) R4_66_F)

/-- R2 random test n = 4, triple 67 (seed 12): Lambda* = 659009/567418 -/
def R4_67p : List ℚ := [(0 : ℚ), (1233 / 13250 : ℚ), (1251 / 13250 : ℚ), (46657 / 132500 : ℚ), (2539 / 26500 : ℚ), (90687 / 265000 : ℚ), (92833 / 265000 : ℚ), (40887 / 66250 : ℚ), (2463 / 26500 : ℚ), (18463 / 53000 : ℚ), (46361 / 132500 : ℚ), (81807 / 132500 : ℚ), (1813 / 5300 : ℚ), (40689 / 66250 : ℚ), (41613 / 66250 : ℚ), (1 : ℚ)]
def R4_67m : List ℚ := [(0 : ℚ), (10587 / 32500 : ℚ), (11471 / 32500 : ℚ), (10073 / 16250 : ℚ), (5353 / 16250 : ℚ), (2387 / 3750 : ℚ), (4687 / 7500 : ℚ), (1418 / 1625 : ℚ), (5659 / 16250 : ℚ), (5022 / 8125 : ℚ), (62149 / 97500 : ℚ), (853 / 975 : ℚ), (15182 / 24375 : ℚ), (4241 / 4875 : ℚ), (567 / 650 : ℚ), (1 : ℚ)]
theorem R4_67_F : Fgap (castQ (tabQ 4 R4_67p)) (castQ (tabQ 4 R4_67m)) (((659009 / 567418 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, 0, -1, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, -1, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [11] [0] [0] [4] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_67p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_67p) 11 (81807 / 132500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_67p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_67m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_67m) 4 (5353 / 16250 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_67 : RandOK 4 (castQ (tabQ 4 R4_67p)) (castQ (tabQ 4 R4_67m)) (((659009 / 567418 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (659009 / 567418 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, 0, -1, 0, 1, 1, 1, 1] (by decide) R4_67_F)

/-- R2 random test n = 4, triple 68 (seed 12): Lambda* = 3453565/1550976 -/
def R4_68p : List ℚ := [(0 : ℚ), (56603 / 280000 : ℚ), (116173 / 560000 : ℚ), (30957 / 70000 : ℚ), (11707 / 56000 : ℚ), (124287 / 280000 : ℚ), (252093 / 560000 : ℚ), (401399 / 560000 : ℚ), (2231 / 11200 : ℚ), (128571 / 280000 : ℚ), (52377 / 112000 : ℚ), (384809 / 560000 : ℚ), (5253 / 11200 : ℚ), (403769 / 560000 : ℚ), (12403 / 17500 : ℚ), (1 : ℚ)]
def R4_68m : List ℚ := [(0 : ℚ), (19533 / 36875 : ℚ), (7761 / 14750 : ℚ), (27642 / 36875 : ℚ), (19446 / 36875 : ℚ), (27453 / 36875 : ℚ), (27516 / 36875 : ℚ), (33062 / 36875 : ℚ), (20229 / 36875 : ℚ), (27747 / 36875 : ℚ), (27873 / 36875 : ℚ), (33413 / 36875 : ℚ), (27159 / 36875 : ℚ), (33287 / 36875 : ℚ), (33314 / 36875 : ℚ), (1 : ℚ)]
theorem R4_68_F : Fgap (castQ (tabQ 4 R4_68p)) (castQ (tabQ 4 R4_68m)) (((3453565 / 1550976 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 1, 0] 1 (by decide) (by decide) [0] [11] [0] [15] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_68p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_68p) 4 (11707 / 56000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_68m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_68m) 11 (33413 / 36875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_68m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_68 : RandOK 4 (castQ (tabQ 4 R4_68p)) (castQ (tabQ 4 R4_68m)) (((3453565 / 1550976 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (3453565 / 1550976 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 1, 0] (by decide) R4_68_F)

/-- R2 random test n = 4, triple 69 (seed 12): Lambda* = 51840/28079 -/
def R4_69p : List ℚ := [(0 : ℚ), (126 / 1075 : ℚ), (5039 / 43000 : ℚ), (67797 / 215000 : ℚ), (1241 / 10750 : ℚ), (133677 / 430000 : ℚ), (1701 / 5375 : ℚ), (57339 / 107500 : ℚ), (4977 / 43000 : ℚ), (67689 / 215000 : ℚ), (135297 / 430000 : ℚ), (28497 / 53750 : ℚ), (68013 / 215000 : ℚ), (114103 / 215000 : ℚ), (56971 / 107500 : ℚ), (1 : ℚ)]
def R4_69m : List ℚ := [(0 : ℚ), (3407 / 8000 : ℚ), (311 / 800 : ℚ), (413 / 625 : ℚ), (567 / 1600 : ℚ), (9527 / 15000 : ℚ), (9791 / 15000 : ℚ), (1051 / 1125 : ℚ), (3253 / 8000 : ℚ), (4769 / 7500 : ℚ), (9857 / 15000 : ℚ), (22447 / 24000 : ℚ), (9659 / 15000 : ℚ), (6689 / 7200 : ℚ), (67429 / 72000 : ℚ), (1 : ℚ)]
theorem R4_69_F : Fgap (castQ (tabQ 4 R4_69p)) (castQ (tabQ 4 R4_69m)) (((51840 / 28079 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_69p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_69p) 1 (126 / 1075 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_69m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_69m) 14 (67429 / 72000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_69m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_69 : RandOK 4 (castQ (tabQ 4 R4_69p)) (castQ (tabQ 4 R4_69m)) (((51840 / 28079 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (51840 / 28079 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 0] (by decide) R4_69_F)

end FanO
