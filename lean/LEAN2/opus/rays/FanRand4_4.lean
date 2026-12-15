import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 4, triple 40 (seed 12): Lambda* = 3682250/1231767 -/
def R4_40p : List ℚ := [(0 : ℚ), (1417 / 9000 : ℚ), (104 / 675 : ℚ), (1337 / 4050 : ℚ), (1339 / 8100 : ℚ), (7301 / 20250 : ℚ), (7133 / 20250 : ℚ), (10637 / 20250 : ℚ), (6253 / 40500 : ℚ), (3458 / 10125 : ℚ), (728 / 2025 : ℚ), (11099 / 20250 : ℚ), (3409 / 10125 : ℚ), (3839 / 6750 : ℚ), (10813 / 20250 : ℚ), (1 : ℚ)]
def R4_40m : List ℚ := [(0 : ℚ), (9811 / 25000 : ℚ), (10423 / 25000 : ℚ), (4881 / 6875 : ℚ), (5009 / 12500 : ℚ), (24327 / 34375 : ℚ), (24273 / 34375 : ℚ), (260243 / 275000 : ℚ), (10261 / 25000 : ℚ), (24531 / 34375 : ℚ), (24159 / 34375 : ℚ), (259793 / 275000 : ℚ), (24627 / 34375 : ℚ), (51991 / 55000 : ℚ), (259613 / 275000 : ℚ), (1 : ℚ)]
theorem R4_40_F : Fgap (castQ (tabQ 4 R4_40p)) (castQ (tabQ 4 R4_40m)) (((3682250 / 1231767 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 1, 0] 1 (by decide) (by decide) [0] [11] [0] [15] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_40p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_40p) 4 (1339 / 8100 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_40m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_40m) 11 (259793 / 275000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_40m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_40 : RandOK 4 (castQ (tabQ 4 R4_40p)) (castQ (tabQ 4 R4_40m)) (((3682250 / 1231767 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (3682250 / 1231767 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 1, 0] (by decide) R4_40_F)

/-- R2 random test n = 4, triple 41 (seed 12): Lambda* = 458607/195650 -/
def R4_41p : List ℚ := [(0 : ℚ), (7479 / 53750 : ℚ), (7689 / 53750 : ℚ), (34317 / 107500 : ℚ), (14433 / 107500 : ℚ), (27567 / 86000 : ℚ), (128007 / 430000 : ℚ), (218879 / 430000 : ℚ), (7773 / 53750 : ℚ), (127251 / 430000 : ℚ), (16497 / 53750 : ℚ), (235329 / 430000 : ℚ), (69957 / 215000 : ℚ), (30033 / 53750 : ℚ), (232039 / 430000 : ℚ), (1 : ℚ)]
def R4_41m : List ℚ := [(0 : ℚ), (169477 / 295000 : ℚ), (74411 / 147500 : ℚ), (241683 / 295000 : ℚ), (7757 / 14750 : ℚ), (236139 / 295000 : ℚ), (61089 / 73750 : ℚ), (1384 / 1475 : ℚ), (41701 / 73750 : ℚ), (59109 / 73750 : ℚ), (5901 / 7375 : ℚ), (68453 / 73750 : ℚ), (59109 / 73750 : ℚ), (584 / 625 : ℚ), (69137 / 73750 : ℚ), (1 : ℚ)]
theorem R4_41_F : Fgap (castQ (tabQ 4 R4_41p)) (castQ (tabQ 4 R4_41m)) (((458607 / 195650 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 0, 1] 1 (by decide) (by decide) [0] [7] [0] [15] [8] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_41p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_41p) 8 (7773 / 53750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_41m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_41m) 7 (1384 / 1475 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_41m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_41 : RandOK 4 (castQ (tabQ 4 R4_41p)) (castQ (tabQ 4 R4_41m)) (((458607 / 195650 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (458607 / 195650 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 0, 1] (by decide) R4_41_F)

/-- R2 random test n = 4, triple 42 (seed 12): Lambda* = 62292/29507 -/
def R4_42p : List ℚ := [(0 : ℚ), (3741 / 23750 : ℚ), (3759 / 23750 : ℚ), (18817 / 47500 : ℚ), (3849 / 23750 : ℚ), (154163 / 380000 : ℚ), (15779 / 38000 : ℚ), (112861 / 190000 : ℚ), (14757 / 95000 : ℚ), (39401 / 95000 : ℚ), (6293 / 15200 : ℚ), (27991 / 47500 : ℚ), (18817 / 47500 : ℚ), (28129 / 47500 : ℚ), (112447 / 190000 : ℚ), (1 : ℚ)]
def R4_42m : List ℚ := [(0 : ℚ), (4484 / 10875 : ℚ), (34057 / 87000 : ℚ), (2474 / 3625 : ℚ), (631 / 1500 : ℚ), (9511 / 14500 : ℚ), (9533 / 14500 : ℚ), (132589 / 145000 : ℚ), (30427 / 87000 : ℚ), (961 / 1450 : ℚ), (4607 / 7250 : ℚ), (399307 / 435000 : ℚ), (4739 / 7250 : ℚ), (134129 / 145000 : ℚ), (132589 / 145000 : ℚ), (1 : ℚ)]
theorem R4_42_F : Fgap (castQ (tabQ 4 R4_42p)) (castQ (tabQ 4 R4_42m)) (((62292 / 29507 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_42p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_42p) 2 (3759 / 23750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_42m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_42m) 13 (134129 / 145000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_42m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_42 : RandOK 4 (castQ (tabQ 4 R4_42p)) (castQ (tabQ 4 R4_42m)) (((62292 / 29507 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (62292 / 29507 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_42_F)

/-- R2 random test n = 4, triple 43 (seed 12): Lambda* = 64987/27160 -/
def R4_43p : List ℚ := [(0 : ℚ), (2497 / 28000 : ℚ), (991 / 11200 : ℚ), (7503 / 20000 : ℚ), (4999 / 56000 : ℚ), (14937 / 40000 : ℚ), (2997 / 8000 : ℚ), (94411 / 140000 : ℚ), (4971 / 56000 : ℚ), (753 / 2000 : ℚ), (3717 / 10000 : ℚ), (95019 / 140000 : ℚ), (93 / 250 : ℚ), (5909 / 8750 : ℚ), (94867 / 140000 : ℚ), (1 : ℚ)]
def R4_43m : List ℚ := [(0 : ℚ), (5401 / 13000 : ℚ), (10793 / 26000 : ℚ), (10787 / 15000 : ℚ), (674 / 1625 : ℚ), (35297 / 48750 : ℚ), (70627 / 97500 : ℚ), (125057 / 130000 : ℚ), (1073 / 2600 : ℚ), (34901 / 48750 : ℚ), (5567 / 7800 : ℚ), (2503 / 2600 : ℚ), (28099 / 39000 : ℚ), (9623 / 10000 : ℚ), (25 / 26 : ℚ), (1 : ℚ)]
theorem R4_43_F : Fgap (castQ (tabQ 4 R4_43p)) (castQ (tabQ 4 R4_43m)) (((64987 / 27160 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 1, 0] 1 (by decide) (by decide) [0] [11] [0] [15] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_43p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_43p) 4 (4999 / 56000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_43m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_43m) 11 (2503 / 2600 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_43m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_43 : RandOK 4 (castQ (tabQ 4 R4_43p)) (castQ (tabQ 4 R4_43m)) (((64987 / 27160 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (64987 / 27160 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 1, 0] (by decide) R4_43_F)

/-- R2 random test n = 4, triple 44 (seed 12): Lambda* = 14814024/10233623 -/
def R4_44p : List ℚ := [(0 : ℚ), (472 / 12625 : ℚ), (2592 / 63125 : ℚ), (21219 / 63125 : ℚ), (2552 / 63125 : ℚ), (4224 / 12625 : ℚ), (19767 / 63125 : ℚ), (38241 / 63125 : ℚ), (2512 / 63125 : ℚ), (19437 / 63125 : ℚ), (20559 / 63125 : ℚ), (38241 / 63125 : ℚ), (20097 / 63125 : ℚ), (36288 / 63125 : ℚ), (42147 / 63125 : ℚ), (1 : ℚ)]
def R4_44m : List ℚ := [(0 : ℚ), (12353 / 43125 : ℚ), (101323 / 345000 : ℚ), (190589 / 345000 : ℚ), (33121 / 115000 : ℚ), (31677 / 57500 : ℚ), (31429 / 57500 : ℚ), (34459 / 43125 : ℚ), (49559 / 172500 : ℚ), (188729 / 345000 : ℚ), (15947 / 28750 : ℚ), (34438 / 43125 : ℚ), (19031 / 34500 : ℚ), (137437 / 172500 : ℚ), (45719 / 57500 : ℚ), (1 : ℚ)]
theorem R4_44_F : Fgap (castQ (tabQ 4 R4_44p)) (castQ (tabQ 4 R4_44m)) (((14814024 / 10233623 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, 0, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [13] [0] [0] [2] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_44p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_44p) 13 (36288 / 63125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_44p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_44m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_44m) 2 (101323 / 345000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_44 : RandOK 4 (castQ (tabQ 4 R4_44p)) (castQ (tabQ 4 R4_44m)) (((14814024 / 10233623 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (14814024 / 10233623 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, 0, 0, 1, 1, 1, 1] (by decide) R4_44_F)

/-- R2 random test n = 4, triple 45 (seed 12): Lambda* = 245673/178792 -/
def R4_45p : List ℚ := [(0 : ℚ), (5319 / 190000 : ℚ), (1151 / 47500 : ℚ), (2247 / 10000 : ℚ), (669 / 23750 : ℚ), (4879 / 20000 : ℚ), (5033 / 20000 : ℚ), (95067 / 190000 : ℚ), (533 / 19000 : ℚ), (967 / 4000 : ℚ), (1239 / 5000 : ℚ), (56427 / 95000 : ℚ), (4857 / 20000 : ℚ), (23709 / 47500 : ℚ), (12201 / 23750 : ℚ), (1 : ℚ)]
def R4_45m : List ℚ := [(0 : ℚ), (391 / 900 : ℚ), (518 / 1125 : ℚ), (23231 / 40500 : ℚ), (2117 / 4500 : ℚ), (4747 / 8100 : ℚ), (22349 / 40500 : ℚ), (32557 / 33750 : ℚ), (1991 / 4500 : ℚ), (22433 / 40500 : ℚ), (23609 / 40500 : ℚ), (32521 / 33750 : ℚ), (5729 / 10125 : ℚ), (13003 / 13500 : ℚ), (64901 / 67500 : ℚ), (1 : ℚ)]
theorem R4_45_F : Fgap (castQ (tabQ 4 R4_45p)) (castQ (tabQ 4 R4_45m)) (((245673 / 178792 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, -1, -1, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, -1, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [9] [0] [0] [6] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_45p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_45p) 9 (967 / 4000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_45p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_45m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_45m) 6 (22349 / 40500 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_45 : RandOK 4 (castQ (tabQ 4 R4_45p)) (castQ (tabQ 4 R4_45m)) (((245673 / 178792 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (245673 / 178792 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 6, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, -1, -1, 0, 1, 1, 1, 1] (by decide) R4_45_F)

/-- R2 random test n = 4, triple 46 (seed 12): Lambda* = 534128/161115 -/
def R4_46p : List ℚ := [(0 : ℚ), (33 / 2300 : ℚ), (4967 / 345000 : ℚ), (17374 / 43125 : ℚ), (2521 / 172500 : ℚ), (34853 / 86250 : ℚ), (35021 / 86250 : ℚ), (23636 / 43125 : ℚ), (1261 / 86250 : ℚ), (3514 / 8625 : ℚ), (28 / 69 : ℚ), (95437 / 172500 : ℚ), (34993 / 86250 : ℚ), (94867 / 172500 : ℚ), (23522 / 43125 : ℚ), (1 : ℚ)]
def R4_46m : List ℚ := [(0 : ℚ), (34051 / 47500 : ℚ), (33457 / 47500 : ℚ), (8327 / 9500 : ℚ), (8389 / 11875 : ℚ), (33011 / 38000 : ℚ), (3333 / 3800 : ℚ), (22533 / 23750 : ℚ), (15953 / 23750 : ℚ), (16401 / 19000 : ℚ), (33099 / 38000 : ℚ), (44791 / 47500 : ℚ), (4169 / 4750 : ℚ), (90099 / 95000 : ℚ), (44769 / 47500 : ℚ), (1 : ℚ)]
theorem R4_46_F : Fgap (castQ (tabQ 4 R4_46p)) (castQ (tabQ 4 R4_46m)) (((534128 / 161115 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 1] 1 (by decide) (by decide) [0] [6] [0] [15] [9] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_46p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_46p) 9 (3514 / 8625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_46m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_46m) 6 (3333 / 3800 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_46m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_46 : RandOK 4 (castQ (tabQ 4 R4_46p)) (castQ (tabQ 4 R4_46m)) (((534128 / 161115 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (534128 / 161115 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 9, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 1] (by decide) R4_46_F)

/-- R2 random test n = 4, triple 47 (seed 12): Lambda* = 10168/6875 -/
def R4_47p : List ℚ := [(0 : ℚ), (2899 / 15000 : ℚ), (16523 / 82500 : ℚ), (177 / 400 : ℚ), (32123 / 165000 : ℚ), (24249 / 55000 : ℚ), (29677 / 66000 : ℚ), (23641 / 33000 : ℚ), (5473 / 27500 : ℚ), (48439 / 110000 : ℚ), (9263 / 20625 : ℚ), (116419 / 165000 : ℚ), (29441 / 66000 : ℚ), (23453 / 33000 : ℚ), (58891 / 82500 : ℚ), (1 : ℚ)]
def R4_47m : List ℚ := [(0 : ℚ), (11 / 32 : ℚ), (11 / 32 : ℚ), (11 / 16 : ℚ), (11 / 32 : ℚ), (11 / 16 : ℚ), (11 / 16 : ℚ), (83 / 96 : ℚ), (11 / 32 : ℚ), (11 / 16 : ℚ), (11 / 16 : ℚ), (83 / 96 : ℚ), (11 / 16 : ℚ), (83 / 96 : ℚ), (83 / 96 : ℚ), (1 : ℚ)]
theorem R4_47_F : Fgap (castQ (tabQ 4 R4_47p)) (castQ (tabQ 4 R4_47m)) (((10168 / 6875 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_47p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_47p) 2 (16523 / 82500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_47m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_47m) 13 (83 / 96 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_47m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_47 : RandOK 4 (castQ (tabQ 4 R4_47p)) (castQ (tabQ 4 R4_47m)) (((10168 / 6875 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (10168 / 6875 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_47_F)

/-- R2 random test n = 4, triple 48 (seed 12): Lambda* = 13026/10529 -/
def R4_48p : List ℚ := [(0 : ℚ), (117 / 4750 : ℚ), (643 / 23750 : ℚ), (744 / 2375 : ℚ), (667 / 23750 : ℚ), (3966 / 11875 : ℚ), (3972 / 11875 : ℚ), (653 / 1250 : ℚ), (657 / 23750 : ℚ), (3786 / 11875 : ℚ), (4008 / 11875 : ℚ), (291 / 625 : ℚ), (3894 / 11875 : ℚ), (314 / 625 : ℚ), (633 / 1250 : ℚ), (1 : ℚ)]
def R4_48m : List ℚ := [(0 : ℚ), (11776 / 24375 : ℚ), (23767 / 48750 : ℚ), (13928 / 24375 : ℚ), (10529 / 24375 : ℚ), (15044 / 24375 : ℚ), (15323 / 24375 : ℚ), (309 / 325 : ℚ), (7349 / 16250 : ℚ), (371 / 650 : ℚ), (14114 / 24375 : ℚ), (1543 / 1625 : ℚ), (14858 / 24375 : ℚ), (7729 / 8125 : ℚ), (23053 / 24375 : ℚ), (1 : ℚ)]
theorem R4_48_F : Fgap (castQ (tabQ 4 R4_48p)) (castQ (tabQ 4 R4_48m)) (((13026 / 10529 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, 0, -1, 0, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, -1, 0, 1, 1, 1, 1] 1 (by decide) (by decide) [11] [0] [0] [4] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_48p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_48p) 11 (291 / 625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_48p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_48m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_48m) 4 (10529 / 24375 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_48 : RandOK 4 (castQ (tabQ 4 R4_48p)) (castQ (tabQ 4 R4_48m)) (((13026 / 10529 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (13026 / 10529 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 4, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, 0, -1, 0, 1, 1, 1, 1] (by decide) R4_48_F)

/-- R2 random test n = 4, triple 49 (seed 12): Lambda* = 333999/171640 -/
def R4_49p : List ℚ := [(0 : ℚ), (14949 / 125000 : ℚ), (3009 / 25000 : ℚ), (64753 / 250000 : ℚ), (1503 / 12500 : ℚ), (16211 / 62500 : ℚ), (65533 / 250000 : ℚ), (9641 / 15625 : ℚ), (14943 / 125000 : ℚ), (6513 / 25000 : ℚ), (16133 / 62500 : ℚ), (154287 / 250000 : ℚ), (13091 / 50000 : ℚ), (15469 / 25000 : ℚ), (153977 / 250000 : ℚ), (1 : ℚ)]
def R4_49m : List ℚ := [(0 : ℚ), (1631 / 4625 : ℚ), (8419 / 23125 : ℚ), (1679 / 2500 : ℚ), (8329 / 23125 : ℚ), (2503 / 3750 : ℚ), (837 / 1250 : ℚ), (64993 / 69375 : ℚ), (7831 / 23125 : ℚ), (503 / 750 : ℚ), (4997 / 7500 : ℚ), (259811 / 277500 : ℚ), (333 / 500 : ℚ), (65084 / 69375 : ℚ), (4331 / 4625 : ℚ), (1 : ℚ)]
theorem R4_49_F : Fgap (castQ (tabQ 4 R4_49p)) (castQ (tabQ 4 R4_49m)) (((333999 / 171640 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_49p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_49p) 2 (3009 / 25000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_49m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_49m) 13 (65084 / 69375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_49m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_49 : RandOK 4 (castQ (tabQ 4 R4_49p)) (castQ (tabQ 4 R4_49m)) (((333999 / 171640 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (333999 / 171640 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_49_F)

end FanO
