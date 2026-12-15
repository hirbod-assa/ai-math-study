import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 4, triple 10 (seed 12): Lambda* = 42660/27329 -/
def R4_10p : List ℚ := [(0 : ℚ), (113 / 5750 : ℚ), (278 / 14375 : ℚ), (5036 / 14375 : ℚ), (47 / 2300 : ℚ), (4496 / 14375 : ℚ), (5108 / 14375 : ℚ), (6347 / 14375 : ℚ), (223 / 11500 : ℚ), (4664 / 14375 : ℚ), (4412 / 14375 : ℚ), (6677 / 14375 : ℚ), (5192 / 14375 : ℚ), (539 / 1250 : ℚ), (14509 / 28750 : ℚ), (1 : ℚ)]
def R4_10m : List ℚ := [(0 : ℚ), (7103 / 18750 : ℚ), (27329 / 75000 : ℚ), (154327 / 225000 : ℚ), (57109 / 150000 : ℚ), (150847 / 225000 : ℚ), (150499 / 225000 : ℚ), (19289 / 22500 : ℚ), (55399 / 150000 : ℚ), (30587 / 45000 : ℚ), (30761 / 45000 : ℚ), (385741 / 450000 : ℚ), (61783 / 90000 : ℚ), (15439 / 18000 : ℚ), (96679 / 112500 : ℚ), (1 : ℚ)]
theorem R4_10_F : Fgap (castQ (tabQ 4 R4_10p)) (castQ (tabQ 4 R4_10m)) (((42660 / 27329 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [13] [0] [0] [2] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_10p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_10p) 13 (539 / 1250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_10p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_10m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_10m) 2 (27329 / 75000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_10 : RandOK 4 (castQ (tabQ 4 R4_10p)) (castQ (tabQ 4 R4_10m)) (((42660 / 27329 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (42660 / 27329 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, 0, 0, 1, 1, 1, 1] (by decide) R4_10_F)

/-- R2 random test n = 4, triple 11 (seed 12): Lambda* = 74841/51200 -/
def R4_11p : List ℚ := [(0 : ℚ), (3777 / 50000 : ℚ), (1947 / 25000 : ℚ), (723 / 4000 : ℚ), (1731 / 25000 : ℚ), (1947 / 10000 : ℚ), (969 / 5000 : ℚ), (28329 / 50000 : ℚ), (879 / 12500 : ℚ), (231 / 1250 : ℚ), (1731 / 10000 : ℚ), (1806 / 3125 : ℚ), (1041 / 5000 : ℚ), (1281 / 2500 : ℚ), (25053 / 50000 : ℚ), (1 : ℚ)]
def R4_11m : List ℚ := [(0 : ℚ), (128 / 375 : ℚ), (533 / 1500 : ℚ), (11951 / 18750 : ℚ), (539 / 1500 : ℚ), (2411 / 3750 : ℚ), (8119 / 12500 : ℚ), (16993 / 18750 : ℚ), (127 / 375 : ℚ), (6229 / 9375 : ℚ), (4991 / 7500 : ℚ), (13579 / 15000 : ℚ), (25033 / 37500 : ℚ), (34007 / 37500 : ℚ), (67769 / 75000 : ℚ), (1 : ℚ)]
theorem R4_11_F : Fgap (castQ (tabQ 4 R4_11p)) (castQ (tabQ 4 R4_11m)) (((74841 / 51200 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_11p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_11p) 14 (25053 / 50000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_11p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_11m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_11m) 1 (128 / 375 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_11 : RandOK 4 (castQ (tabQ 4 R4_11p)) (castQ (tabQ 4 R4_11m)) (((74841 / 51200 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (74841 / 51200 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_11_F)

/-- R2 random test n = 4, triple 12 (seed 12): Lambda* = 147523/115598 -/
def R4_12p : List ℚ := [(0 : ℚ), (2509 / 230000 : ℚ), (4961 / 460000 : ℚ), (34641 / 115000 : ℚ), (1 / 92 : ℚ), (27243 / 92000 : ℚ), (6021 / 20000 : ℚ), (1391 / 2500 : ℚ), (2521 / 230000 : ℚ), (68229 / 230000 : ℚ), (13257 / 46000 : ℚ), (65351 / 115000 : ℚ), (65637 / 230000 : ℚ), (66131 / 115000 : ℚ), (12727 / 23000 : ℚ), (1 : ℚ)]
def R4_12m : List ℚ := [(0 : ℚ), (80377 / 145000 : ℚ), (39831 / 72500 : ℚ), (185987 / 290000 : ℚ), (1369 / 2500 : ℚ), (184727 / 290000 : ℚ), (3679 / 5800 : ℚ), (2327 / 2500 : ℚ), (79519 / 145000 : ℚ), (185987 / 290000 : ℚ), (184937 / 290000 : ℚ), (33733 / 36250 : ℚ), (3173 / 5000 : ℚ), (67547 / 72500 : ℚ), (6747 / 7250 : ℚ), (1 : ℚ)]
theorem R4_12_F : Fgap (castQ (tabQ 4 R4_12p)) (castQ (tabQ 4 R4_12m)) (((147523 / 115598 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 1, 1] 1 (by decide) (by decide) [0] [2] [0] [15] [13] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_12p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_12p) 13 (66131 / 115000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_12m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_12m) 2 (39831 / 72500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_12m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_12 : RandOK 4 (castQ (tabQ 4 R4_12p)) (castQ (tabQ 4 R4_12m)) (((147523 / 115598 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (147523 / 115598 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 13, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 1, 1] (by decide) R4_12_F)

/-- R2 random test n = 4, triple 13 (seed 12): Lambda* = 725904/512677 -/
def R4_13p : List ℚ := [(0 : ℚ), (2509 / 16500 : ℚ), (4957 / 33000 : ℚ), (909 / 2200 : ℚ), (2503 / 16500 : ℚ), (45369 / 110000 : ℚ), (1017 / 2500 : ℚ), (2093 / 3000 : ℚ), (619 / 4125 : ℚ), (513 / 1250 : ℚ), (44559 / 110000 : ℚ), (114011 / 165000 : ℚ), (8937 / 22000 : ℚ), (19297 / 27500 : ℚ), (38433 / 55000 : ℚ), (1 : ℚ)]
def R4_13m : List ℚ := [(0 : ℚ), (36871 / 80000 : ℚ), (37721 / 80000 : ℚ), (4481 / 6400 : ℚ), (19073 / 40000 : ℚ), (22519 / 32000 : ℚ), (56117 / 80000 : ℚ), (68921 / 80000 : ℚ), (18971 / 40000 : ℚ), (56079 / 80000 : ℚ), (113393 / 160000 : ℚ), (34411 / 40000 : ℚ), (1759 / 2500 : ℚ), (137581 / 160000 : ℚ), (27527 / 32000 : ℚ), (1 : ℚ)]
theorem R4_13_F : Fgap (castQ (tabQ 4 R4_13p)) (castQ (tabQ 4 R4_13m)) (((725904 / 512677 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 1, 0] 1 (by decide) (by decide) [0] [10] [0] [15] [5] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_13p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_13p) 5 (45369 / 110000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_13m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_13m) 10 (113393 / 160000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_13m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_13 : RandOK 4 (castQ (tabQ 4 R4_13p)) (castQ (tabQ 4 R4_13m)) (((725904 / 512677 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (725904 / 512677 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 5, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 1, 0] (by decide) R4_13_F)

/-- R2 random test n = 4, triple 14 (seed 12): Lambda* = 304320/88111 -/
def R4_14p : List ℚ := [(0 : ℚ), (5096 / 44375 : ℚ), (5072 / 44375 : ℚ), (35021 / 88750 : ℚ), (4946 / 44375 : ℚ), (17017 / 44375 : ℚ), (7147 / 17750 : ℚ), (202417 / 355000 : ℚ), (5006 / 44375 : ℚ), (35063 / 88750 : ℚ), (17857 / 44375 : ℚ), (41369 / 71000 : ℚ), (35483 / 88750 : ℚ), (50389 / 88750 : ℚ), (104837 / 177500 : ℚ), (1 : ℚ)]
def R4_14m : List ℚ := [(0 : ℚ), (1306 / 3125 : ℚ), (5479 / 12500 : ℚ), (3799 / 5000 : ℚ), (1306 / 3125 : ℚ), (3713 / 5000 : ℚ), (3763 / 5000 : ℚ), (9067 / 9375 : ℚ), (5547 / 12500 : ℚ), (467 / 625 : ℚ), (1877 / 2500 : ℚ), (36223 / 37500 : ℚ), (3753 / 5000 : ℚ), (36259 / 37500 : ℚ), (362 / 375 : ℚ), (1 : ℚ)]
theorem R4_14_F : Fgap (castQ (tabQ 4 R4_14p)) (castQ (tabQ 4 R4_14m)) (((304320 / 88111 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_14p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_14p) 2 (5072 / 44375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_14m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_14m) 13 (36259 / 37500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_14m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_14 : RandOK 4 (castQ (tabQ 4 R4_14p)) (castQ (tabQ 4 R4_14m)) (((304320 / 88111 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (304320 / 88111 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_14_F)

/-- R2 random test n = 4, triple 15 (seed 12): Lambda* = 876273/682250 -/
def R4_15p : List ℚ := [(0 : ℚ), (4967 / 375000 : ℚ), (4877 / 375000 : ℚ), (41939 / 187500 : ℚ), (5027 / 375000 : ℚ), (82909 / 375000 : ℚ), (84847 / 375000 : ℚ), (14919 / 31250 : ℚ), (631 / 46875 : ℚ), (1751 / 7500 : ℚ), (85969 / 375000 : ℚ), (14721 / 31250 : ℚ), (87193 / 375000 : ℚ), (7599 / 15625 : ℚ), (7518 / 15625 : ℚ), (1 : ℚ)]
def R4_15m : List ℚ := [(0 : ℚ), (3067 / 7500 : ℚ), (2432 / 5625 : ℚ), (13561 / 22500 : ℚ), (28409 / 67500 : ℚ), (767 / 1250 : ℚ), (1527 / 2500 : ℚ), (1107 / 1250 : ℚ), (29897 / 67500 : ℚ), (1147 / 1875 : ℚ), (2729 / 4500 : ℚ), (133 / 150 : ℚ), (6931 / 11250 : ℚ), (997 / 1125 : ℚ), (10027 / 11250 : ℚ), (1 : ℚ)]
theorem R4_15_F : Fgap (castQ (tabQ 4 R4_15p)) (castQ (tabQ 4 R4_15m)) (((876273 / 682250 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, 0, -1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, -1, 1, 1, 1, 1] 1 (by decide) (by decide) [5] [0] [0] [10] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_15p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_15p) 5 (82909 / 375000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_15p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_15m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_15m) 10 (2729 / 4500 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_15 : RandOK 4 (castQ (tabQ 4 R4_15p)) (castQ (tabQ 4 R4_15m)) (((876273 / 682250 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (876273 / 682250 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 10, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, 0, -1, 1, 1, 1, 1] (by decide) R4_15_F)

/-- R2 random test n = 4, triple 16 (seed 12): Lambda* = 152866/56925 -/
def R4_16p : List ℚ := [(0 : ℚ), (866 / 20625 : ℚ), (2444 / 61875 : ℚ), (431 / 1250 : ℚ), (518 / 12375 : ℚ), (128 / 375 : ℚ), (1207 / 3750 : ℚ), (2432 / 4125 : ℚ), (2506 / 61875 : ℚ), (407 / 1250 : ℚ), (608 / 1875 : ℚ), (2482 / 4125 : ℚ), (1241 / 3750 : ℚ), (862 / 1375 : ℚ), (166 / 275 : ℚ), (1 : ℚ)]
def R4_16m : List ℚ := [(0 : ℚ), (2907 / 6100 : ℚ), (16333 / 30500 : ℚ), (11743 / 15250 : ℚ), (3093 / 6100 : ℚ), (5826 / 7625 : ℚ), (11939 / 15250 : ℚ), (1502 / 1525 : ℚ), (13729 / 30500 : ℚ), (5714 / 7625 : ℚ), (11491 / 15250 : ℚ), (29991 / 30500 : ℚ), (5728 / 7625 : ℚ), (1498 / 1525 : ℚ), (29973 / 30500 : ℚ), (1 : ℚ)]
theorem R4_16_F : Fgap (castQ (tabQ 4 R4_16p)) (castQ (tabQ 4 R4_16m)) (((152866 / 56925 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 0, 1] 1 (by decide) (by decide) [0] [7] [0] [15] [8] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_16p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_16p) 8 (2506 / 61875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_16m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_16m) 7 (1502 / 1525 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_16m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_16 : RandOK 4 (castQ (tabQ 4 R4_16p)) (castQ (tabQ 4 R4_16m)) (((152866 / 56925 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (152866 / 56925 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 0, 1] (by decide) R4_16_F)

/-- R2 random test n = 4, triple 17 (seed 12): Lambda* = 61584/21535 -/
def R4_17p : List ℚ := [(0 : ℚ), (7329 / 182500 : ℚ), (3849 / 91250 : ℚ), (2419 / 18250 : ℚ), (7059 / 182500 : ℚ), (1202 / 9125 : ℚ), (1256 / 9125 : ℚ), (7953 / 18250 : ℚ), (3 / 73 : ℚ), (1196 / 9125 : ℚ), (1319 / 9125 : ℚ), (86757 / 182500 : ℚ), (1262 / 9125 : ℚ), (77649 / 182500 : ℚ), (21417 / 45625 : ℚ), (1 : ℚ)]
def R4_17m : List ℚ := [(0 : ℚ), (15247 / 34000 : ℚ), (15817 / 34000 : ℚ), (27721 / 34000 : ℚ), (14677 / 34000 : ℚ), (6901 / 8500 : ℚ), (3259 / 4000 : ℚ), (33481 / 34000 : ℚ), (7063 / 17000 : ℚ), (54857 / 68000 : ℚ), (5487 / 6800 : ℚ), (33511 / 34000 : ℚ), (55299 / 68000 : ℚ), (3941 / 4000 : ℚ), (33509 / 34000 : ℚ), (1 : ℚ)]
theorem R4_17_F : Fgap (castQ (tabQ 4 R4_17p)) (castQ (tabQ 4 R4_17m)) (((61584 / 21535 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_17p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_17p) 2 (3849 / 91250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_17m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_17m) 13 (3941 / 4000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_17m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_17 : RandOK 4 (castQ (tabQ 4 R4_17p)) (castQ (tabQ 4 R4_17m)) (((61584 / 21535 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (61584 / 21535 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_17_F)

/-- R2 random test n = 4, triple 18 (seed 12): Lambda* = 2981916/2266721 -/
def R4_18p : List ℚ := [(0 : ℚ), (3849 / 73750 : ℚ), (3693 / 73750 : ℚ), (16159 / 73750 : ℚ), (3621 / 73750 : ℚ), (8281 / 36875 : ℚ), (3133 / 14750 : ℚ), (12831 / 36875 : ℚ), (1884 / 36875 : ℚ), (338 / 1475 : ℚ), (8424 / 36875 : ℚ), (5439 / 14750 : ℚ), (16393 / 73750 : ℚ), (26691 / 73750 : ℚ), (13209 / 36875 : ℚ), (1 : ℚ)]
def R4_18m : List ℚ := [(0 : ℚ), (38419 / 78750 : ℚ), (81953 / 157500 : ℚ), (149 / 252 : ℚ), (598 / 1125 : ℚ), (3833 / 6300 : ℚ), (3917 / 6300 : ℚ), (1787 / 1875 : ℚ), (41767 / 78750 : ℚ), (277 / 450 : ℚ), (79 / 126 : ℚ), (9973 / 10500 : ℚ), (1903 / 3150 : ℚ), (49853 / 52500 : ℚ), (12518 / 13125 : ℚ), (1 : ℚ)]
theorem R4_18_F : Fgap (castQ (tabQ 4 R4_18p)) (castQ (tabQ 4 R4_18m)) (((2981916 / 2266721 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [12] [0] [0] [3] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_18p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_18p) 12 (16393 / 73750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_18p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_18m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_18m) 3 (149 / 252 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_18 : RandOK 4 (castQ (tabQ 4 R4_18p)) (castQ (tabQ 4 R4_18m)) (((2981916 / 2266721 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (2981916 / 2266721 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, 0, 0, 1, 1, 1, 1] (by decide) R4_18_F)

/-- R2 random test n = 4, triple 19 (seed 12): Lambda* = 1354320/707353 -/
def R4_19p : List ℚ := [(0 : ℚ), (1208 / 31875 : ℚ), (1168 / 31875 : ℚ), (1246 / 10625 : ℚ), (436 / 10625 : ℚ), (1244 / 10625 : ℚ), (1214 / 10625 : ℚ), (632 / 2125 : ℚ), (1256 / 31875 : ℚ), (1336 / 10625 : ℚ), (1244 / 10625 : ℚ), (616 / 2125 : ℚ), (248 / 2125 : ℚ), (586 / 2125 : ℚ), (581 / 2125 : ℚ), (1 : ℚ)]
def R4_19m : List ℚ := [(0 : ℚ), (10463 / 27500 : ℚ), (41609 / 110000 : ℚ), (75231 / 110000 : ℚ), (3481 / 8800 : ℚ), (75567 / 110000 : ℚ), (75693 / 110000 : ℚ), (4319 / 5000 : ℚ), (10949 / 27500 : ℚ), (74601 / 110000 : ℚ), (15063 / 22000 : ℚ), (94631 / 110000 : ℚ), (18561 / 27500 : ℚ), (3791 / 4400 : ℚ), (9527 / 11000 : ℚ), (1 : ℚ)]
theorem R4_19_F : Fgap (castQ (tabQ 4 R4_19p)) (castQ (tabQ 4 R4_19m)) (((1354320 / 707353 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_19p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_19p) 14 (581 / 2125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_19p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_19m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_19m) 1 (10463 / 27500 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_19 : RandOK 4 (castQ (tabQ 4 R4_19p)) (castQ (tabQ 4 R4_19m)) (((1354320 / 707353 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (1354320 / 707353 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_19_F)

end FanO
