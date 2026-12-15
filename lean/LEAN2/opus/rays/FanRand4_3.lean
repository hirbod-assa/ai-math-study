import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 4, triple 30 (seed 12): Lambda* = 634205/543434 -/
def R4_30p : List ℚ := [(0 : ℚ), (2871 / 89000 : ℚ), (1449 / 44500 : ℚ), (7091 / 22250 : ℚ), (381 / 11125 : ℚ), (7007 / 22250 : ℚ), (7217 / 22250 : ℚ), (12493 / 22250 : ℚ), (117 / 3560 : ℚ), (7147 / 22250 : ℚ), (6797 / 22250 : ℚ), (1287 / 2225 : ℚ), (3661 / 11125 : ℚ), (6721 / 11125 : ℚ), (13377 / 22250 : ℚ), (1 : ℚ)]
def R4_30m : List ℚ := [(0 : ℚ), (709 / 1625 : ℚ), (3641 / 8125 : ℚ), (5951 / 9750 : ℚ), (2981 / 8125 : ℚ), (62207 / 97500 : ℚ), (63773 / 97500 : ℚ), (14913 / 16250 : ℚ), (3053 / 8125 : ℚ), (56987 / 97500 : ℚ), (2503 / 3750 : ℚ), (15129 / 16250 : ℚ), (1121 / 1875 : ℚ), (579 / 625 : ℚ), (7476 / 8125 : ℚ), (1 : ℚ)]
theorem R4_30_F : Fgap (castQ (tabQ 4 R4_30p)) (castQ (tabQ 4 R4_30m)) (((634205 / 543434 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, 0, 0, -1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, 0, -1, 1, 1, 1, 1] 1 (by decide) (by decide) [7] [0] [0] [8] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_30p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_30p) 7 (12493 / 22250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_30p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_30m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_30m) 8 (3053 / 8125 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_30 : RandOK 4 (castQ (tabQ 4 R4_30p)) (castQ (tabQ 4 R4_30m)) (((634205 / 543434 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (634205 / 543434 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, 0, 0, -1, 1, 1, 1, 1] (by decide) R4_30_F)

/-- R2 random test n = 4, triple 31 (seed 12): Lambda* = 2587/1746 -/
def R4_31p : List ℚ := [(0 : ℚ), (31 / 1200 : ℚ), (511 / 18000 : ℚ), (11 / 75 : ℚ), (547 / 18000 : ℚ), (5027 / 36000 : ℚ), (1001 / 7200 : ℚ), (649 / 1500 : ℚ), (137 / 4500 : ℚ), (847 / 6000 : ℚ), (77 / 500 : ℚ), (176 / 375 : ℚ), (341 / 2400 : ℚ), (1397 / 3000 : ℚ), (1309 / 3000 : ℚ), (1 : ℚ)]
def R4_31m : List ℚ := [(0 : ℚ), (672 / 1625 : ℚ), (593 / 1625 : ℚ), (74271 / 104000 : ℚ), (582 / 1625 : ℚ), (14507 / 20800 : ℚ), (2791 / 4000 : ℚ), (12153 / 13000 : ℚ), (644 / 1625 : ℚ), (7207 / 10400 : ℚ), (7207 / 10400 : ℚ), (97 / 104 : ℚ), (73899 / 104000 : ℚ), (48493 / 52000 : ℚ), (3727 / 4000 : ℚ), (1 : ℚ)]
theorem R4_31_F : Fgap (castQ (tabQ 4 R4_31p)) (castQ (tabQ 4 R4_31m)) (((2587 / 1746 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, 0, -1, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, -1, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [11] [0] [0] [4] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_31p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_31p) 11 (176 / 375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_31p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_31m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_31m) 4 (582 / 1625 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_31 : RandOK 4 (castQ (tabQ 4 R4_31p)) (castQ (tabQ 4 R4_31m)) (((2587 / 1746 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (2587 / 1746 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, 0, -1, 0, 1, 1, 1, 1] (by decide) R4_31_F)

/-- R2 random test n = 4, triple 32 (seed 12): Lambda* = 630975/500354 -/
def R4_32p : List ℚ := [(0 : ℚ), (3381 / 25250 : ℚ), (1893 / 12625 : ℚ), (58891 / 126250 : ℚ), (3759 / 25250 : ℚ), (52969 / 126250 : ℚ), (25991 / 63125 : ℚ), (82343 / 126250 : ℚ), (3867 / 25250 : ℚ), (28952 / 63125 : ℚ), (5593 / 12625 : ℚ), (17353 / 25250 : ℚ), (51841 / 126250 : ℚ), (79529 / 126250 : ℚ), (83147 / 126250 : ℚ), (1 : ℚ)]
def R4_32m : List ℚ := [(0 : ℚ), (5619 / 15625 : ℚ), (5687 / 15625 : ℚ), (29473 / 46875 : ℚ), (5661 / 15625 : ℚ), (58589 / 93750 : ℚ), (781 / 1250 : ℚ), (13143 / 15625 : ℚ), (1119 / 3125 : ℚ), (29354 / 46875 : ℚ), (9843 / 15625 : ℚ), (26219 / 31250 : ℚ), (29536 / 46875 : ℚ), (26207 / 31250 : ℚ), (526 / 625 : ℚ), (1 : ℚ)]
theorem R4_32_F : Fgap (castQ (tabQ 4 R4_32p)) (castQ (tabQ 4 R4_32m)) (((630975 / 500354 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 1, 0, 0] 1 (by decide) (by decide) [0] [12] [0] [15] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_32p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_32p) 3 (58891 / 126250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_32m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_32m) 12 (29536 / 46875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_32m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_32 : RandOK 4 (castQ (tabQ 4 R4_32p)) (castQ (tabQ 4 R4_32m)) (((630975 / 500354 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (630975 / 500354 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 3, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 1, 0, 0] (by decide) R4_32_F)

/-- R2 random test n = 4, triple 33 (seed 12): Lambda* = 2941091/2414000 -/
def R4_33p : List ℚ := [(0 : ℚ), (3521 / 50000 : ℚ), (3689 / 50000 : ℚ), (32049 / 125000 : ℚ), (17227 / 250000 : ℚ), (12771 / 50000 : ℚ), (67581 / 250000 : ℚ), (1893 / 3125 : ℚ), (17017 / 250000 : ℚ), (32049 / 125000 : ℚ), (67257 / 250000 : ℚ), (3867 / 6250 : ℚ), (65151 / 250000 : ℚ), (7329 / 12500 : ℚ), (1893 / 3125 : ℚ), (1 : ℚ)]
def R4_33m : List ℚ := [(0 : ℚ), (3527 / 9875 : ℚ), (4211 / 9875 : ℚ), (2597 / 3950 : ℚ), (847 / 1975 : ℚ), (2531 / 3950 : ℚ), (511 / 790 : ℚ), (8929 / 9875 : ℚ), (727 / 1975 : ℚ), (1297 / 1975 : ℚ), (1207 / 1975 : ℚ), (1763 / 1975 : ℚ), (1219 / 1975 : ℚ), (8781 / 9875 : ℚ), (8893 / 9875 : ℚ), (1 : ℚ)]
theorem R4_33_F : Fgap (castQ (tabQ 4 R4_33p)) (castQ (tabQ 4 R4_33m)) (((2941091 / 2414000 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, 0, -1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, -1, 1, 1, 1, 1] 1 (by decide) (by decide) [5] [0] [0] [10] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_33p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_33p) 5 (12771 / 50000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_33p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_33m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_33m) 10 (1207 / 1975 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_33 : RandOK 4 (castQ (tabQ 4 R4_33p)) (castQ (tabQ 4 R4_33m)) (((2941091 / 2414000 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (2941091 / 2414000 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 10, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, 0, -1, 1, 1, 1, 1] (by decide) R4_33_F)

/-- R2 random test n = 4, triple 34 (seed 12): Lambda* = 374662/208765 -/
def R4_34p : List ℚ := [(0 : ℚ), (1187 / 53750 : ℚ), (5063 / 215000 : ℚ), (54109 / 215000 : ℚ), (491 / 21500 : ℚ), (14443 / 53750 : ℚ), (2651 / 10750 : ℚ), (36071 / 107500 : ℚ), (2329 / 107500 : ℚ), (5401 / 21500 : ℚ), (58663 / 215000 : ℚ), (37961 / 107500 : ℚ), (50941 / 215000 : ℚ), (8246 / 26875 : ℚ), (1624 / 5375 : ℚ), (1 : ℚ)]
def R4_34m : List ℚ := [(0 : ℚ), (1361 / 2960 : ℚ), (34649 / 74000 : ℚ), (7159 / 9250 : ℚ), (36599 / 74000 : ℚ), (28721 / 37000 : ℚ), (28211 / 37000 : ℚ), (14591 / 14800 : ℚ), (34649 / 74000 : ℚ), (56711 / 74000 : ℚ), (56269 / 74000 : ℚ), (73033 / 74000 : ℚ), (14437 / 18500 : ℚ), (73029 / 74000 : ℚ), (73031 / 74000 : ℚ), (1 : ℚ)]
theorem R4_34_F : Fgap (castQ (tabQ 4 R4_34p)) (castQ (tabQ 4 R4_34m)) (((374662 / 208765 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_34p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_34p) 2 (5063 / 215000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_34m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_34m) 13 (73029 / 74000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_34m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_34 : RandOK 4 (castQ (tabQ 4 R4_34p)) (castQ (tabQ 4 R4_34m)) (((374662 / 208765 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (374662 / 208765 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_34_F)

/-- R2 random test n = 4, triple 35 (seed 12): Lambda* = 51880/27189 -/
def R4_35p : List ℚ := [(0 : ℚ), (1201 / 14250 : ℚ), (1297 / 14250 : ℚ), (1792 / 7125 : ℚ), (613 / 7125 : ℚ), (1799 / 7125 : ℚ), (2849 / 11875 : ℚ), (5724 / 11875 : ℚ), (1229 / 14250 : ℚ), (8701 / 35625 : ℚ), (8918 / 35625 : ℚ), (1134 / 2375 : ℚ), (8729 / 35625 : ℚ), (2169 / 4750 : ℚ), (11277 / 23750 : ℚ), (1 : ℚ)]
def R4_35m : List ℚ := [(0 : ℚ), (5873 / 16000 : ℚ), (29119 / 80000 : ℚ), (106933 / 160000 : ℚ), (29611 / 80000 : ℚ), (13511 / 20000 : ℚ), (107143 / 160000 : ℚ), (6103 / 6400 : ℚ), (7413 / 20000 : ℚ), (1349 / 2000 : ℚ), (106471 / 160000 : ℚ), (152611 / 160000 : ℚ), (53309 / 80000 : ℚ), (9523 / 10000 : ℚ), (30503 / 32000 : ℚ), (1 : ℚ)]
theorem R4_35_F : Fgap (castQ (tabQ 4 R4_35p)) (castQ (tabQ 4 R4_35m)) (((51880 / 27189 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_35p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_35p) 2 (1297 / 14250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_35m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_35m) 13 (9523 / 10000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_35m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_35 : RandOK 4 (castQ (tabQ 4 R4_35p)) (castQ (tabQ 4 R4_35m)) (((51880 / 27189 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (51880 / 27189 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_35_F)

/-- R2 random test n = 4, triple 36 (seed 12): Lambda* = 1888796/1220589 -/
def R4_36p : List ℚ := [(0 : ℚ), (4919 / 50625 : ℚ), (5117 / 50625 : ℚ), (1349 / 3750 : ℚ), (5189 / 50625 : ℚ), (1277 / 3750 : ℚ), (2383 / 7500 : ℚ), (211273 / 405000 : ℚ), (4568 / 50625 : ℚ), (4973 / 15000 : ℚ), (2581 / 7500 : ℚ), (205369 / 405000 : ℚ), (4991 / 15000 : ℚ), (50143 / 101250 : ℚ), (207583 / 405000 : ℚ), (1 : ℚ)]
def R4_36m : List ℚ := [(0 : ℚ), (19053 / 45500 : ℚ), (14489 / 35000 : ℚ), (6327 / 11375 : ℚ), (47977 / 113750 : ℚ), (6394 / 11375 : ℚ), (493 / 875 : ℚ), (106199 / 113750 : ℚ), (47023 / 113750 : ℚ), (6421 / 11375 : ℚ), (6418 / 11375 : ℚ), (212431 / 227500 : ℚ), (6338 / 11375 : ℚ), (53149 / 56875 : ℚ), (4087 / 4375 : ℚ), (1 : ℚ)]
theorem R4_36_F : Fgap (castQ (tabQ 4 R4_36p)) (castQ (tabQ 4 R4_36m)) (((1888796 / 1220589 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_36p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_36p) 2 (5117 / 50625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_36m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_36m) 13 (53149 / 56875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_36m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_36 : RandOK 4 (castQ (tabQ 4 R4_36p)) (castQ (tabQ 4 R4_36m)) (((1888796 / 1220589 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (1888796 / 1220589 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_36_F)

/-- R2 random test n = 4, triple 37 (seed 12): Lambda* = 516464/155043 -/
def R4_37p : List ℚ := [(0 : ℚ), (2483 / 13125 : ℚ), (121 / 625 : ℚ), (213 / 500 : ℚ), (2489 / 13125 : ℚ), (381 / 875 : ℚ), (1878 / 4375 : ℚ), (18113 / 26250 : ℚ), (848 / 4375 : ℚ), (267 / 625 : ℚ), (297 / 700 : ℚ), (3481 / 5000 : ℚ), (369 / 875 : ℚ), (7021 / 10000 : ℚ), (36521 / 52500 : ℚ), (1 : ℚ)]
def R4_37m : List ℚ := [(0 : ℚ), (14707 / 26000 : ℚ), (18539 / 32500 : ℚ), (6827 / 8125 : ℚ), (69809 / 130000 : ℚ), (6923 / 8125 : ℚ), (13843 / 16250 : ℚ), (30553 / 32500 : ℚ), (75743 / 130000 : ℚ), (2753 / 3250 : ℚ), (6881 / 8125 : ℚ), (1529 / 1625 : ℚ), (13603 / 16250 : ℚ), (122131 / 130000 : ℚ), (122617 / 130000 : ℚ), (1 : ℚ)]
theorem R4_37_F : Fgap (castQ (tabQ 4 R4_37p)) (castQ (tabQ 4 R4_37m)) (((516464 / 155043 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_37p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_37p) 1 (2483 / 13125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_37m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_37m) 14 (122617 / 130000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_37m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_37 : RandOK 4 (castQ (tabQ 4 R4_37p)) (castQ (tabQ 4 R4_37m)) (((516464 / 155043 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (516464 / 155043 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 1, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 0] (by decide) R4_37_F)

/-- R2 random test n = 4, triple 38 (seed 12): Lambda* = 1189123/627368 -/
def R4_38p : List ℚ := [(0 : ℚ), (459 / 5000 : ℚ), (3801 / 40000 : ℚ), (27853 / 80000 : ℚ), (3639 / 40000 : ℚ), (29601 / 80000 : ℚ), (14053 / 40000 : ℚ), (611 / 1250 : ℚ), (363 / 4000 : ℚ), (27991 / 80000 : ℚ), (29003 / 80000 : ℚ), (249 / 500 : ℚ), (14421 / 40000 : ℚ), (1223 / 2500 : ℚ), (1257 / 2500 : ℚ), (1 : ℚ)]
def R4_38m : List ℚ := [(0 : ℚ), (101323 / 205000 : ℚ), (48677 / 102500 : ℚ), (322093 / 410000 : ℚ), (93007 / 205000 : ℚ), (331579 / 410000 : ℚ), (328213 / 410000 : ℚ), (23341 / 25625 : ℚ), (18299 / 41000 : ℚ), (159593 / 205000 : ℚ), (317503 / 410000 : ℚ), (46331 / 51250 : ℚ), (320257 / 410000 : ℚ), (566 / 625 : ℚ), (46241 / 51250 : ℚ), (1 : ℚ)]
theorem R4_38_F : Fgap (castQ (tabQ 4 R4_38p)) (castQ (tabQ 4 R4_38m)) (((1189123 / 627368 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 1] 1 (by decide) (by decide) [0] [5] [0] [15] [10] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_38p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_38p) 10 (29003 / 80000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_38m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_38m) 5 (331579 / 410000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_38m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_38 : RandOK 4 (castQ (tabQ 4 R4_38p)) (castQ (tabQ 4 R4_38m)) (((1189123 / 627368 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (1189123 / 627368 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 10, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 1] (by decide) R4_38_F)

/-- R2 random test n = 4, triple 39 (seed 12): Lambda* = 135903/99688 -/
def R4_39p : List ℚ := [(0 : ℚ), (57 / 2125 : ℚ), (9 / 340 : ℚ), (491 / 2000 : ℚ), (91 / 3400 : ℚ), (113 / 500 : ℚ), (487 / 2000 : ℚ), (49 / 85 : ℚ), (239 / 8500 : ℚ), (521 / 2000 : ℚ), (479 / 2000 : ℚ), (236 / 425 : ℚ), (473 / 2000 : ℚ), (467 / 850 : ℚ), (479 / 850 : ℚ), (1 : ℚ)]
def R4_39m : List ℚ := [(0 : ℚ), (797 / 2225 : ℚ), (4209 / 11125 : ℚ), (12461 / 22250 : ℚ), (4069 / 11125 : ℚ), (125117 / 222500 : ℚ), (63007 / 111250 : ℚ), (46854 / 55625 : ℚ), (233 / 625 : ℚ), (125819 / 222500 : ℚ), (63241 / 111250 : ℚ), (46973 / 55625 : ℚ), (2539 / 4450 : ℚ), (47022 / 55625 : ℚ), (93463 / 111250 : ℚ), (1 : ℚ)]
theorem R4_39_F : Fgap (castQ (tabQ 4 R4_39p)) (castQ (tabQ 4 R4_39m)) (((135903 / 99688 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [12] [0] [0] [3] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_39p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_39p) 12 (473 / 2000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_39p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_39m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_39m) 3 (12461 / 22250 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_39 : RandOK 4 (castQ (tabQ 4 R4_39p)) (castQ (tabQ 4 R4_39m)) (((135903 / 99688 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (135903 / 99688 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 3, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, 0, 0, 1, 1, 1, 1] (by decide) R4_39_F)

end FanO
