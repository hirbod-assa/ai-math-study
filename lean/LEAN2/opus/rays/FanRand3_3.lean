import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 3, triple 30 (seed 11): Lambda* = 982532/566775 -/
def R3_30p : List ℚ := [(0 : ℚ), (1487 / 75000 : ℚ), (1597 / 75000 : ℚ), (58993 / 225000 : ℚ), (21 / 1000 : ℚ), (16841 / 75000 : ℚ), (4301 / 18750 : ℚ), (1 : ℚ)]
def R3_30m : List ℚ := [(0 : ℚ), (7557 / 17000 : ℚ), (19833 / 42500 : ℚ), (1681 / 2125 : ℚ), (38013 / 85000 : ℚ), (6553 / 8500 : ℚ), (3263 / 4250 : ℚ), (1 : ℚ)]
theorem R3_30_F : Fgap (castQ (tabQ 3 R3_30p)) (castQ (tabQ 3 R3_30m)) (((982532 / 566775 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, 0, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 1, 1, 1] 1 (by decide) (by decide) [6] [0] [0] [1] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_30p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_30p) 6 (4301 / 18750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_30p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_30m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_30m) 1 (7557 / 17000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_30 : RandOK 3 (castQ (tabQ 3 R3_30p)) (castQ (tabQ 3 R3_30m)) (((982532 / 566775 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (982532 / 566775 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, 0, 0, 1, 1, 1] (by decide) R3_30_F)

/-- R2 random test n = 3, triple 31 (seed 11): Lambda* = 97500/40103 -/
def R3_31p : List ℚ := [(0 : ℚ), (2 / 17 : ℚ), (2 / 17 : ℚ), (25 / 51 : ℚ), (2 / 17 : ℚ), (25 / 51 : ℚ), (25 / 51 : ℚ), (1 : ℚ)]
def R3_31m : List ℚ := [(0 : ℚ), (2009 / 3250 : ℚ), (803 / 1300 : ℚ), (46391 / 48750 : ℚ), (409 / 650 : ℚ), (23074 / 24375 : ℚ), (46361 / 48750 : ℚ), (1 : ℚ)]
theorem R3_31_F : Fgap (castQ (tabQ 3 R3_31p)) (castQ (tabQ 3 R3_31m)) (((97500 / 40103 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1] 1 (by decide) (by decide) [0] [3] [0] [7] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_31p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_31p) 4 (2 / 17 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_31m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_31m) 3 (46391 / 48750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_31m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_31 : RandOK 3 (castQ (tabQ 3 R3_31p)) (castQ (tabQ 3 R3_31m)) (((97500 / 40103 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (97500 / 40103 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 0, 1] (by decide) R3_31_F)

/-- R2 random test n = 3, triple 32 (seed 11): Lambda* = 1997079/1410770 -/
def R3_32p : List ℚ := [(0 : ℚ), (7428 / 44375 : ℚ), (7284 / 44375 : ℚ), (82401 / 177500 : ℚ), (21 / 125 : ℚ), (41943 / 88750 : ℚ), (42141 / 88750 : ℚ), (1 : ℚ)]
def R3_32m : List ℚ := [(0 : ℚ), (1987 / 5250 : ℚ), (19883 / 52500 : ℚ), (92159 / 131250 : ℚ), (1987 / 5250 : ℚ), (369473 / 525000 : ℚ), (184349 / 262500 : ℚ), (1 : ℚ)]
theorem R3_32_F : Fgap (castQ (tabQ 3 R3_32p)) (castQ (tabQ 3 R3_32m)) (((1997079 / 1410770 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, 0, -1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, -1, 1, 1, 1] 1 (by decide) (by decide) [3] [0] [0] [4] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_32p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_32p) 3 (82401 / 177500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_32p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_32m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_32m) 4 (1987 / 5250 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_32 : RandOK 3 (castQ (tabQ 3 R3_32p)) (castQ (tabQ 3 R3_32m)) (((1997079 / 1410770 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (1997079 / 1410770 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, 0, -1, 1, 1, 1] (by decide) R3_32_F)

/-- R2 random test n = 3, triple 33 (seed 11): Lambda* = 62064/41203 -/
def R3_33p : List ℚ := [(0 : ℚ), (97 / 1500 : ℚ), (1259 / 18750 : ℚ), (1214 / 3125 : ℚ), (479 / 7500 : ℚ), (2371 / 6250 : ℚ), (1241 / 3125 : ℚ), (1 : ℚ)]
def R3_33m : List ℚ := [(0 : ℚ), (41297 / 100000 : ℚ), (41203 / 100000 : ℚ), (3761 / 5000 : ℚ), (8673 / 20000 : ℚ), (3729 / 5000 : ℚ), (3759 / 5000 : ℚ), (1 : ℚ)]
theorem R3_33_F : Fgap (castQ (tabQ 3 R3_33p)) (castQ (tabQ 3 R3_33m)) (((62064 / 41203 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [5] [0] [0] [2] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_33p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_33p) 5 (2371 / 6250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_33p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_33m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_33m) 2 (41203 / 100000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_33 : RandOK 3 (castQ (tabQ 3 R3_33p)) (castQ (tabQ 3 R3_33m)) (((62064 / 41203 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (62064 / 41203 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, -1, 0, 1, 1, 1] (by decide) R3_33_F)

/-- R2 random test n = 3, triple 34 (seed 11): Lambda* = 24564/15521 -/
def R3_34p : List ℚ := [(0 : ℚ), (69 / 250 : ℚ), (10603 / 41500 : ℚ), (5967 / 10375 : ℚ), (6141 / 20750 : ℚ), (2499 / 4150 : ℚ), (13209 / 20750 : ℚ), (1 : ℚ)]
def R3_34m : List ℚ := [(0 : ℚ), (47001 / 115000 : ℚ), (1232 / 2875 : ℚ), (813 / 1000 : ℚ), (48909 / 115000 : ℚ), (23259 / 28750 : ℚ), (23429 / 28750 : ℚ), (1 : ℚ)]
theorem R3_34_F : Fgap (castQ (tabQ 3 R3_34p)) (castQ (tabQ 3 R3_34m)) (((24564 / 15521 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1] 1 (by decide) (by decide) [0] [3] [0] [7] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_34p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_34p) 4 (6141 / 20750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_34m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_34m) 3 (813 / 1000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_34m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_34 : RandOK 3 (castQ (tabQ 3 R3_34p)) (castQ (tabQ 3 R3_34m)) (((24564 / 15521 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (24564 / 15521 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 0, 1] (by decide) R3_34_F)

/-- R2 random test n = 3, triple 35 (seed 11): Lambda* = 113305/40744 -/
def R3_35p : List ℚ := [(0 : ℚ), (973 / 4000 : ℚ), (527 / 2000 : ℚ), (607 / 1000 : ℚ), (2347 / 10000 : ℚ), (2473 / 4000 : ℚ), (607 / 1000 : ℚ), (1 : ℚ)]
def R3_35m : List ℚ := [(0 : ℚ), (52929 / 107500 : ℚ), (25821 / 53750 : ℚ), (48831 / 53750 : ℚ), (25623 / 53750 : ℚ), (48657 / 53750 : ℚ), (24411 / 26875 : ℚ), (1 : ℚ)]
theorem R3_35_F : Fgap (castQ (tabQ 3 R3_35p)) (castQ (tabQ 3 R3_35m)) (((113305 / 40744 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 1, 0] 1 (by decide) (by decide) [0] [5] [0] [7] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_35p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_35p) 2 (527 / 2000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_35m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_35m) 5 (48657 / 53750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_35m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_35 : RandOK 3 (castQ (tabQ 3 R3_35p)) (castQ (tabQ 3 R3_35m)) (((113305 / 40744 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (113305 / 40744 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 1, 0] (by decide) R3_35_F)

/-- R2 random test n = 3, triple 36 (seed 11): Lambda* = 309/200 -/
def R3_36p : List ℚ := [(0 : ℚ), (103 / 900 : ℚ), (97 / 900 : ℚ), (8813 / 22500 : ℚ), (2437 / 22500 : ℚ), (16681 / 45000 : ℚ), (16513 / 45000 : ℚ), (1 : ℚ)]
def R3_36m : List ℚ := [(0 : ℚ), (20 / 27 : ℚ), (20 / 27 : ℚ), (25 / 27 : ℚ), (20 / 27 : ℚ), (25 / 27 : ℚ), (25 / 27 : ℚ), (1 : ℚ)]
theorem R3_36_F : Fgap (castQ (tabQ 3 R3_36p)) (castQ (tabQ 3 R3_36m)) (((309 / 200 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_36p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_36p) 1 (103 / 900 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_36m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_36m) 6 (25 / 27 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_36m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_36 : RandOK 3 (castQ (tabQ 3 R3_36p)) (castQ (tabQ 3 R3_36m)) (((309 / 200 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (309 / 200 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_36_F)

/-- R2 random test n = 3, triple 37 (seed 11): Lambda* = 2306861/1850674 -/
def R3_37p : List ℚ := [(0 : ℚ), (1009 / 33500 : ℚ), (1029 / 33500 : ℚ), (8721 / 16750 : ℚ), (209 / 6700 : ℚ), (16609 / 33500 : ℚ), (16541 / 33500 : ℚ), (1 : ℚ)]
def R3_37m : List ℚ := [(0 : ℚ), (4361 / 8875 : ℚ), (88219 / 177500 : ℚ), (27937 / 35500 : ℚ), (82891 / 177500 : ℚ), (5537 / 7100 : ℚ), (13811 / 17750 : ℚ), (1 : ℚ)]
theorem R3_37_F : Fgap (castQ (tabQ 3 R3_37p)) (castQ (tabQ 3 R3_37m)) (((2306861 / 1850674 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, 0, -1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, -1, 1, 1, 1] 1 (by decide) (by decide) [2] [0] [0] [5] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_37p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_37p) 2 (1029 / 33500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_37p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_37m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_37m) 5 (5537 / 7100 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_37 : RandOK 3 (castQ (tabQ 3 R3_37p)) (castQ (tabQ 3 R3_37m)) (((2306861 / 1850674 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (2306861 / 1850674 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 6, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, 0, -1, 1, 1, 1] (by decide) R3_37_F)

/-- R2 random test n = 3, triple 38 (seed 11): Lambda* = 319677/281294 -/
def R3_38p : List ℚ := [(0 : ℚ), (64337 / 310000 : ℚ), (6383 / 31000 : ℚ), (7189 / 12400 : ℚ), (66833 / 310000 : ℚ), (721 / 1240 : ℚ), (17101 / 31000 : ℚ), (1 : ℚ)]
def R3_38m : List ℚ := [(0 : ℚ), (4537 / 11500 : ℚ), (2329 / 5750 : ℚ), (3353 / 4600 : ℚ), (18951 / 46000 : ℚ), (6661 / 9200 : ℚ), (3327 / 4600 : ℚ), (1 : ℚ)]
theorem R3_38_F : Fgap (castQ (tabQ 3 R3_38p)) (castQ (tabQ 3 R3_38m)) (((319677 / 281294 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, 0, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 1, 1, 1] 1 (by decide) (by decide) [6] [0] [0] [1] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_38p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_38p) 6 (17101 / 31000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_38p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_38m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_38m) 1 (4537 / 11500 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_38 : RandOK 3 (castQ (tabQ 3 R3_38p)) (castQ (tabQ 3 R3_38m)) (((319677 / 281294 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (319677 / 281294 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, 0, 0, 1, 1, 1] (by decide) R3_38_F)

/-- R2 random test n = 3, triple 39 (seed 11): Lambda* = 28886/16875 -/
def R3_39p : List ℚ := [(0 : ℚ), (913 / 3750 : ℚ), (14443 / 60000 : ℚ), (19057 / 30000 : ℚ), (14443 / 60000 : ℚ), (33689 / 60000 : ℚ), (70387 / 120000 : ℚ), (1 : ℚ)]
def R3_39m : List ℚ := [(0 : ℚ), (429 / 800 : ℚ), (211 / 400 : ℚ), (55 / 64 : ℚ), (4731 / 8000 : ℚ), (2737 / 3200 : ℚ), (2721 / 3200 : ℚ), (1 : ℚ)]
theorem R3_39_F : Fgap (castQ (tabQ 3 R3_39p)) (castQ (tabQ 3 R3_39m)) (((28886 / 16875 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1] 1 (by decide) (by decide) [0] [3] [0] [7] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_39p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_39p) 4 (14443 / 60000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_39m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_39m) 3 (55 / 64 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_39m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_39 : RandOK 3 (castQ (tabQ 3 R3_39p)) (castQ (tabQ 3 R3_39m)) (((28886 / 16875 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (28886 / 16875 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 0, 1] (by decide) R3_39_F)

end FanO
