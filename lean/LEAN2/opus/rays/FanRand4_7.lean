import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 4, triple 70 (seed 12): Lambda* = 9163/4500 -/
def R4_70p : List ℚ := [(0 : ℚ), (203 / 7200 : ℚ), (4913 / 180000 : ℚ), (17101 / 90000 : ℚ), (4973 / 180000 : ℚ), (35567 / 180000 : ℚ), (35441 / 180000 : ℚ), (5021 / 18000 : ℚ), (2479 / 90000 : ℚ), (17227 / 90000 : ℚ), (8729 / 45000 : ℚ), (491 / 1800 : ℚ), (34013 / 180000 : ℚ), (308 / 1125 : ℚ), (619 / 2250 : ℚ), (1 : ℚ)]
def R4_70m : List ℚ := [(0 : ℚ), (5 / 14 : ℚ), (5 / 14 : ℚ), (13 / 21 : ℚ), (5 / 14 : ℚ), (13 / 21 : ℚ), (13 / 21 : ℚ), (37 / 42 : ℚ), (5 / 14 : ℚ), (13 / 21 : ℚ), (13 / 21 : ℚ), (37 / 42 : ℚ), (13 / 21 : ℚ), (37 / 42 : ℚ), (37 / 42 : ℚ), (1 : ℚ)]
theorem R4_70_F : Fgap (castQ (tabQ 4 R4_70p)) (castQ (tabQ 4 R4_70m)) (((9163 / 4500 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_70p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_70p) 14 (619 / 2250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_70p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_70m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_70m) 1 (5 / 14 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_70 : RandOK 4 (castQ (tabQ 4 R4_70p)) (castQ (tabQ 4 R4_70m)) (((9163 / 4500 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (9163 / 4500 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_70_F)

/-- R2 random test n = 4, triple 71 (seed 12): Lambda* = 656/217 -/
def R4_71p : List ℚ := [(0 : ℚ), (2509 / 35000 : ℚ), (123 / 1750 : ℚ), (2451 / 14000 : ℚ), (51 / 700 : ℚ), (2537 / 14000 : ℚ), (2473 / 14000 : ℚ), (2529 / 4375 : ℚ), (1261 / 17500 : ℚ), (2501 / 14000 : ℚ), (317 / 1750 : ℚ), (101 / 175 : ℚ), (621 / 3500 : ℚ), (2549 / 4375 : ℚ), (99 / 175 : ℚ), (1 : ℚ)]
def R4_71m : List ℚ := [(0 : ℚ), (316 / 625 : ℚ), (2507 / 5000 : ℚ), (6563 / 8000 : ℚ), (2493 / 5000 : ℚ), (64013 / 80000 : ℚ), (16271 / 20000 : ℚ), (194951 / 200000 : ℚ), (2507 / 5000 : ℚ), (64433 / 80000 : ℚ), (65399 / 80000 : ℚ), (97493 / 100000 : ℚ), (64349 / 80000 : ℚ), (3907 / 4000 : ℚ), (7793 / 8000 : ℚ), (1 : ℚ)]
theorem R4_71_F : Fgap (castQ (tabQ 4 R4_71p)) (castQ (tabQ 4 R4_71m)) (((656 / 217 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_71p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_71p) 2 (123 / 1750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_71m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_71m) 13 (3907 / 4000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_71m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_71 : RandOK 4 (castQ (tabQ 4 R4_71p)) (castQ (tabQ 4 R4_71m)) (((656 / 217 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (656 / 217 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_71_F)

/-- R2 random test n = 4, triple 72 (seed 12): Lambda* = 4438/3107 -/
def R4_72p : List ℚ := [(0 : ℚ), (241 / 6125 : ℚ), (1184 / 30625 : ℚ), (27533 / 122500 : ℚ), (2539 / 61250 : ℚ), (6842 / 30625 : ℚ), (26213 / 122500 : ℚ), (2353 / 8750 : ℚ), (1304 / 30625 : ℚ), (2717 / 12250 : ℚ), (13189 / 61250 : ℚ), (1223 / 4375 : ℚ), (26543 / 122500 : ℚ), (241 / 875 : ℚ), (2467 / 8750 : ℚ), (1 : ℚ)]
def R4_72m : List ℚ := [(0 : ℚ), (16417 / 30625 : ℚ), (3107 / 6125 : ℚ), (30 / 49 : ℚ), (661 / 1225 : ℚ), (18351 / 30625 : ℚ), (38583 / 61250 : ℚ), (29312 / 30625 : ℚ), (15877 / 30625 : ℚ), (36873 / 61250 : ℚ), (38811 / 61250 : ℚ), (29432 / 30625 : ℚ), (5463 / 8750 : ℚ), (29381 / 30625 : ℚ), (29333 / 30625 : ℚ), (1 : ℚ)]
theorem R4_72_F : Fgap (castQ (tabQ 4 R4_72p)) (castQ (tabQ 4 R4_72m)) (((4438 / 3107 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [13] [0] [0] [2] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_72p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_72p) 13 (241 / 875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_72p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_72m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_72m) 2 (3107 / 6125 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_72 : RandOK 4 (castQ (tabQ 4 R4_72p)) (castQ (tabQ 4 R4_72m)) (((4438 / 3107 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (4438 / 3107 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, 0, 0, 1, 1, 1, 1] (by decide) R4_72_F)

/-- R2 random test n = 4, triple 73 (seed 12): Lambda* = 1152921/490456 -/
def R4_73p : List ℚ := [(0 : ℚ), (15069 / 505000 : ℚ), (7557 / 252500 : ℚ), (82071 / 252500 : ℚ), (15069 / 505000 : ℚ), (164703 / 505000 : ℚ), (163713 / 505000 : ℚ), (82401 / 126250 : ℚ), (3771 / 126250 : ℚ), (33 / 100 : ℚ), (41283 / 126250 : ℚ), (165693 / 252500 : ℚ), (165297 / 505000 : ℚ), (40887 / 63125 : ℚ), (33033 / 50500 : ℚ), (1 : ℚ)]
def R4_73m : List ℚ := [(0 : ℚ), (1931 / 4375 : ℚ), (1899 / 4375 : ℚ), (748 / 875 : ℚ), (1963 / 4375 : ℚ), (3729 / 4375 : ℚ), (3736 / 4375 : ℚ), (16897 / 17500 : ℚ), (1923 / 4375 : ℚ), (7477 / 8750 : ℚ), (3768 / 4375 : ℚ), (33753 / 35000 : ℚ), (7463 / 8750 : ℚ), (33767 / 35000 : ℚ), (16853 / 17500 : ℚ), (1 : ℚ)]
theorem R4_73_F : Fgap (castQ (tabQ 4 R4_73p)) (castQ (tabQ 4 R4_73m)) (((1152921 / 490456 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 1, 0] 1 (by decide) (by decide) [0] [10] [0] [15] [5] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_73p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_73p) 5 (164703 / 505000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_73m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_73m) 10 (3768 / 4375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_73m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_73 : RandOK 4 (castQ (tabQ 4 R4_73p)) (castQ (tabQ 4 R4_73m)) (((1152921 / 490456 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (1152921 / 490456 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 5, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 1, 0] (by decide) R4_73_F)

/-- R2 random test n = 4, triple 74 (seed 12): Lambda* = 4960/3723 -/
def R4_74p : List ℚ := [(0 : ℚ), (17227 / 200000 : ℚ), (917 / 10000 : ℚ), (248 / 625 : ℚ), (17941 / 200000 : ℚ), (38657 / 100000 : ℚ), (75361 / 200000 : ℚ), (26359 / 50000 : ℚ), (4291 / 50000 : ℚ), (37169 / 100000 : ℚ), (75733 / 200000 : ℚ), (113821 / 200000 : ℚ), (38657 / 100000 : ℚ), (27133 / 50000 : ℚ), (21887 / 40000 : ℚ), (1 : ℚ)]
def R4_74m : List ℚ := [(0 : ℚ), (72131 / 175000 : ℚ), (146353 / 350000 : ℚ), (34907 / 50000 : ℚ), (146927 / 350000 : ℚ), (35069 / 50000 : ℚ), (8753 / 12500 : ℚ), (2323 / 2500 : ℚ), (10281 / 25000 : ℚ), (3497 / 5000 : ℚ), (35147 / 50000 : ℚ), (32499 / 35000 : ℚ), (8777 / 12500 : ℚ), (32503 / 35000 : ℚ), (64993 / 70000 : ℚ), (1 : ℚ)]
theorem R4_74_F : Fgap (castQ (tabQ 4 R4_74p)) (castQ (tabQ 4 R4_74m)) (((4960 / 3723 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 1, 0, 0] 1 (by decide) (by decide) [0] [12] [0] [15] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_74p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_74p) 3 (248 / 625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_74m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_74m) 12 (8777 / 12500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_74m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_74 : RandOK 4 (castQ (tabQ 4 R4_74p)) (castQ (tabQ 4 R4_74m)) (((4960 / 3723 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (4960 / 3723 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 3, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 1, 0, 0] (by decide) R4_74_F)

/-- R2 random test n = 4, triple 75 (seed 12): Lambda* = 105630/28913 -/
def R4_75p : List ℚ := [(0 : ℚ), (503 / 3625 : ℚ), (169 / 1250 : ℚ), (9 / 29 : ℚ), (5039 / 36250 : ℚ), (4581 / 14500 : ℚ), (44487 / 145000 : ℚ), (2176 / 3625 : ℚ), (2452 / 18125 : ℚ), (5544 / 18125 : ℚ), (22527 / 72500 : ℚ), (42551 / 72500 : ℚ), (9243 / 29000 : ℚ), (43163 / 72500 : ℚ), (85459 / 145000 : ℚ), (1 : ℚ)]
def R4_75m : List ℚ := [(0 : ℚ), (40013 / 105000 : ℚ), (19961 / 52500 : ℚ), (9961 / 15000 : ℚ), (13173 / 35000 : ℚ), (1253 / 1875 : ℚ), (3349 / 5000 : ℚ), (1804 / 1875 : ℚ), (40429 / 105000 : ℚ), (669 / 1000 : ℚ), (3333 / 5000 : ℚ), (3006 / 3125 : ℚ), (3341 / 5000 : ℚ), (4208 / 4375 : ℚ), (25253 / 26250 : ℚ), (1 : ℚ)]
theorem R4_75_F : Fgap (castQ (tabQ 4 R4_75p)) (castQ (tabQ 4 R4_75m)) (((105630 / 28913 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_75p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_75p) 1 (503 / 3625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_75m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_75m) 14 (25253 / 26250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_75m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_75 : RandOK 4 (castQ (tabQ 4 R4_75p)) (castQ (tabQ 4 R4_75m)) (((105630 / 28913 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (105630 / 28913 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 0] (by decide) R4_75_F)

/-- R2 random test n = 4, triple 76 (seed 12): Lambda* = 1645272/1439879 -/
def R4_76p : List ℚ := [(0 : ℚ), (2557 / 17500 : ℚ), (4859 / 35000 : ℚ), (7599 / 17500 : ℚ), (4883 / 35000 : ℚ), (3741 / 8750 : ℚ), (14919 / 35000 : ℚ), (2569 / 3750 : ℚ), (122 / 875 : ℚ), (7617 / 17500 : ℚ), (1839 / 4375 : ℚ), (491 / 750 : ℚ), (7473 / 17500 : ℚ), (4979 / 7500 : ℚ), (2491 / 3750 : ℚ), (1 : ℚ)]
def R4_76m : List ℚ := [(0 : ℚ), (5051 / 13500 : ℚ), (2791 / 7500 : ℚ), (20999 / 33750 : ℚ), (661 / 1800 : ℚ), (37081 / 60000 : ℚ), (334303 / 540000 : ℚ), (3297 / 4000 : ℚ), (6182 / 16875 : ℚ), (20917 / 33750 : ℚ), (5597 / 9000 : ℚ), (444943 / 540000 : ℚ), (6659 / 10800 : ℚ), (444487 / 540000 : ℚ), (148213 / 180000 : ℚ), (1 : ℚ)]
theorem R4_76_F : Fgap (castQ (tabQ 4 R4_76p)) (castQ (tabQ 4 R4_76m)) (((1645272 / 1439879 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 1] 1 (by decide) (by decide) [0] [6] [0] [15] [9] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_76p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_76p) 9 (7617 / 17500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_76m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_76m) 6 (334303 / 540000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_76m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_76 : RandOK 4 (castQ (tabQ 4 R4_76p)) (castQ (tabQ 4 R4_76m)) (((1645272 / 1439879 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (1645272 / 1439879 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 9, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 1] (by decide) R4_76_F)

/-- R2 random test n = 4, triple 77 (seed 12): Lambda* = 4980249/3467500 -/
def R4_77p : List ℚ := [(0 : ℚ), (5027 / 365000 : ℚ), (991 / 73000 : ℚ), (17479 / 91250 : ℚ), (126 / 9125 : ℚ), (34671 / 182500 : ℚ), (35021 / 182500 : ℚ), (23921 / 45625 : ℚ), (17 / 1250 : ℚ), (34769 / 182500 : ℚ), (1736 / 9125 : ℚ), (94791 / 182500 : ℚ), (17563 / 91250 : ℚ), (94753 / 182500 : ℚ), (47177 / 91250 : ℚ), (1 : ℚ)]
def R4_77m : List ℚ := [(0 : ℚ), (38 / 113 : ℚ), (38 / 113 : ℚ), (73 / 113 : ℚ), (38 / 113 : ℚ), (73 / 113 : ℚ), (73 / 113 : ℚ), (101 / 113 : ℚ), (38 / 113 : ℚ), (73 / 113 : ℚ), (73 / 113 : ℚ), (101 / 113 : ℚ), (73 / 113 : ℚ), (101 / 113 : ℚ), (101 / 113 : ℚ), (1 : ℚ)]
theorem R4_77_F : Fgap (castQ (tabQ 4 R4_77p)) (castQ (tabQ 4 R4_77m)) (((4980249 / 3467500 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_77p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_77p) 14 (47177 / 91250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_77p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_77m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_77m) 1 (38 / 113 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_77 : RandOK 4 (castQ (tabQ 4 R4_77p)) (castQ (tabQ 4 R4_77m)) (((4980249 / 3467500 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (4980249 / 3467500 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_77_F)

/-- R2 random test n = 4, triple 78 (seed 12): Lambda* = 72691/53816 -/
def R4_78p : List ℚ := [(0 : ℚ), (4747 / 155000 : ℚ), (5473 / 155000 : ℚ), (793 / 2500 : ℚ), (2247 / 77500 : ℚ), (1509 / 5000 : ℚ), (1597 / 5000 : ℚ), (10653 / 19375 : ℚ), (5011 / 155000 : ℚ), (1349 / 3750 : ℚ), (5077 / 15000 : ℚ), (290069 / 465000 : ℚ), (5539 / 15000 : ℚ), (47753 / 93000 : ℚ), (82309 / 155000 : ℚ), (1 : ℚ)]
def R4_78m : List ℚ := [(0 : ℚ), (217 / 625 : ℚ), (943 / 2500 : ℚ), (392 / 625 : ℚ), (1147 / 2500 : ℚ), (78 / 125 : ℚ), (797 / 1250 : ℚ), (1723 / 1875 : ℚ), (23 / 50 : ℚ), (371 / 625 : ℚ), (386 / 625 : ℚ), (5162 / 5625 : ℚ), (31 / 50 : ℚ), (1711 / 1875 : ℚ), (5144 / 5625 : ℚ), (1 : ℚ)]
theorem R4_78_F : Fgap (castQ (tabQ 4 R4_78p)) (castQ (tabQ 4 R4_78m)) (((72691 / 53816 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [14] [0] [0] [1] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_78p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_78p) 14 (82309 / 155000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_78p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_78m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_78m) 1 (217 / 625 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_78 : RandOK 4 (castQ (tabQ 4 R4_78p)) (castQ (tabQ 4 R4_78m)) (((72691 / 53816 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (72691 / 53816 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, 0, 1, 1, 1, 1] (by decide) R4_78_F)

/-- R2 random test n = 4, triple 79 (seed 12): Lambda* = 1642221/1449029 -/
def R4_79p : List ℚ := [(0 : ℚ), (6479 / 42500 : ℚ), (28193 / 170000 : ℚ), (31 / 80 : ℚ), (6809 / 42500 : ℚ), (2593 / 6800 : ℚ), (1223 / 3400 : ℚ), (27907 / 42500 : ℚ), (7007 / 42500 : ℚ), (131 / 340 : ℚ), (2593 / 6800 : ℚ), (55943 / 85000 : ℚ), (2473 / 6800 : ℚ), (109177 / 170000 : ℚ), (43 / 68 : ℚ), (1 : ℚ)]
def R4_79m : List ℚ := [(0 : ℚ), (17719 / 54000 : ℚ), (85237 / 270000 : ℚ), (10132 / 16875 : ℚ), (17719 / 54000 : ℚ), (39923 / 67500 : ℚ), (40451 / 67500 : ℚ), (14206 / 16875 : ℚ), (1756 / 5625 : ℚ), (20099 / 33750 : ℚ), (40517 / 67500 : ℚ), (8453 / 10000 : ℚ), (10066 / 16875 : ℚ), (45347 / 54000 : ℚ), (45347 / 54000 : ℚ), (1 : ℚ)]
theorem R4_79_F : Fgap (castQ (tabQ 4 R4_79p)) (castQ (tabQ 4 R4_79m)) (((1642221 / 1449029 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [13] [0] [0] [2] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_79p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_79p) 13 (109177 / 170000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_79p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_79m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_79m) 2 (85237 / 270000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_79 : RandOK 4 (castQ (tabQ 4 R4_79p)) (castQ (tabQ 4 R4_79m)) (((1642221 / 1449029 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (1642221 / 1449029 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, 0, 0, 1, 1, 1, 1] (by decide) R4_79_F)

end FanO
