import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 4, triple 80 (seed 12): Lambda* = 333/158 -/
def R4_80p : List ℚ := [(0 : ℚ), (128 / 2625 : ℚ), (607 / 13125 : ℚ), (1312 / 4375 : ℚ), (23 / 525 : ℚ), (186 / 625 : ℚ), (166 / 625 : ℚ), (2176 / 4375 : ℚ), (222 / 4375 : ℚ), (1234 / 4375 : ℚ), (1208 / 4375 : ℚ), (3094 / 5625 : ℚ), (1334 / 4375 : ℚ), (22916 / 39375 : ℚ), (7072 / 13125 : ℚ), (1 : ℚ)]
def R4_80m : List ℚ := [(0 : ℚ), (46997 / 105000 : ℚ), (5077 / 10500 : ℚ), (6917 / 8750 : ℚ), (2423 / 5250 : ℚ), (7001 / 8750 : ℚ), (5563 / 7000 : ℚ), (12809 / 13125 : ℚ), (49307 / 105000 : ℚ), (54727 / 70000 : ℚ), (6791 / 8750 : ℚ), (40937 / 42000 : ℚ), (2729 / 3500 : ℚ), (102409 / 105000 : ℚ), (51271 / 52500 : ℚ), (1 : ℚ)]
theorem R4_80_F : Fgap (castQ (tabQ 4 R4_80p)) (castQ (tabQ 4 R4_80m)) (((333 / 158 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 0, 1] 1 (by decide) (by decide) [0] [7] [0] [15] [8] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_80p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_80p) 8 (222 / 4375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_80m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_80m) 7 (12809 / 13125 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_80m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_80 : RandOK 4 (castQ (tabQ 4 R4_80p)) (castQ (tabQ 4 R4_80m)) (((333 / 158 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (333 / 158 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 0, 1] (by decide) R4_80_F)

/-- R2 random test n = 4, triple 81 (seed 12): Lambda* = 176551/151064 -/
def R4_81p : List ℚ := [(0 : ℚ), (5123 / 230000 : ℚ), (5039 / 230000 : ℚ), (13717 / 57500 : ℚ), (308 / 14375 : ℚ), (27731 / 115000 : ℚ), (53449 / 230000 : ℚ), (17731 / 28750 : ℚ), (4883 / 230000 : ℚ), (55363 / 230000 : ℚ), (54703 / 230000 : ℚ), (35399 / 57500 : ℚ), (11 / 46 : ℚ), (17437 / 28750 : ℚ), (17017 / 28750 : ℚ), (1 : ℚ)]
def R4_81m : List ℚ := [(0 : ℚ), (20147 / 50000 : ℚ), (411 / 1000 : ℚ), (33599 / 50000 : ℚ), (17481 / 50000 : ℚ), (17047 / 25000 : ℚ), (33599 / 50000 : ℚ), (24277 / 25000 : ℚ), (8849 / 25000 : ℚ), (821 / 1250 : ℚ), (66307 / 100000 : ℚ), (48503 / 50000 : ℚ), (3383 / 5000 : ℚ), (97141 / 100000 : ℚ), (19391 / 20000 : ℚ), (1 : ℚ)]
theorem R4_81_F : Fgap (castQ (tabQ 4 R4_81p)) (castQ (tabQ 4 R4_81m)) (((176551 / 151064 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, -1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, -1, 1, 1, 1, 1] 1 (by decide) (by decide) [6] [0] [0] [9] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_81p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_81p) 6 (53449 / 230000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_81p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_81m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_81m) 9 (821 / 1250 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_81 : RandOK 4 (castQ (tabQ 4 R4_81p)) (castQ (tabQ 4 R4_81m)) (((176551 / 151064 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (176551 / 151064 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 9, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, -1, 1, 1, 1, 1] (by decide) R4_81_F)

/-- R2 random test n = 4, triple 82 (seed 12): Lambda* = 742975/583934 -/
def R4_82p : List ℚ := [(0 : ℚ), (269 / 9750 : ℚ), (33 / 1300 : ℚ), (122 / 325 : ℚ), (113 / 4875 : ℚ), (513 / 1300 : ℚ), (457 / 1300 : ℚ), (20941 / 39000 : ℚ), (128 / 4875 : ℚ), (263 / 650 : ℚ), (479 / 1300 : ℚ), (4343 / 7800 : ℚ), (97 / 260 : ℚ), (3483 / 6500 : ℚ), (2752 / 4875 : ℚ), (1 : ℚ)]
def R4_82m : List ℚ := [(0 : ℚ), (20657 / 56500 : ℚ), (104599 / 282500 : ℚ), (376337 / 565000 : ℚ), (49343 / 141250 : ℚ), (377669 / 565000 : ℚ), (48166 / 70625 : ℚ), (65027 / 70625 : ℚ), (5219 / 14125 : ℚ), (191443 / 282500 : ℚ), (381221 / 565000 : ℚ), (259487 / 282500 : ℚ), (37667 / 56500 : ℚ), (52081 / 56500 : ℚ), (519163 / 565000 : ℚ), (1 : ℚ)]
theorem R4_82_F : Fgap (castQ (tabQ 4 R4_82p)) (castQ (tabQ 4 R4_82m)) (((742975 / 583934 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 1] 1 (by decide) (by decide) [0] [6] [0] [15] [9] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_82p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_82p) 9 (263 / 650 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_82m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_82m) 6 (48166 / 70625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_82m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_82 : RandOK 4 (castQ (tabQ 4 R4_82p)) (castQ (tabQ 4 R4_82m)) (((742975 / 583934 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (742975 / 583934 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 9, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 1] (by decide) R4_82_F)

/-- R2 random test n = 4, triple 83 (seed 12): Lambda* = 21903/14600 -/
def R4_83p : List ℚ := [(0 : ℚ), (2491 / 100000 : ℚ), (53 / 2000 : ℚ), (7599 / 50000 : ℚ), (2557 / 100000 : ℚ), (7347 / 50000 : ℚ), (7203 / 50000 : ℚ), (2479 / 5000 : ℚ), (61 / 2500 : ℚ), (444 / 3125 : ℚ), (7077 / 50000 : ℚ), (2503 / 5000 : ℚ), (453 / 3125 : ℚ), (1229 / 2500 : ℚ), (2629 / 5000 : ℚ), (1 : ℚ)]
def R4_83m : List ℚ := [(0 : ℚ), (73803 / 122500 : ℚ), (147207 / 245000 : ℚ), (44021 / 49000 : ℚ), (37329 / 61250 : ℚ), (44081 / 49000 : ℚ), (21949 / 24500 : ℚ), (239979 / 245000 : ℚ), (76197 / 122500 : ℚ), (251 / 280 : ℚ), (8779 / 9800 : ℚ), (240099 / 245000 : ℚ), (11009 / 12250 : ℚ), (11997 / 12250 : ℚ), (30018 / 30625 : ℚ), (1 : ℚ)]
theorem R4_83_F : Fgap (castQ (tabQ 4 R4_83p)) (castQ (tabQ 4 R4_83m)) (((21903 / 14600 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 1, 0, 0] 1 (by decide) (by decide) [0] [12] [0] [15] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_83p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_83p) 3 (7599 / 50000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_83m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_83m) 12 (11009 / 12250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_83m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_83 : RandOK 4 (castQ (tabQ 4 R4_83p)) (castQ (tabQ 4 R4_83m)) (((21903 / 14600 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (21903 / 14600 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 3, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 1, 0, 0] (by decide) R4_83_F)

/-- R2 random test n = 4, triple 84 (seed 12): Lambda* = 2153125/1930124 -/
def R4_84p : List ℚ := [(0 : ℚ), (17 / 116 : ℚ), (17 / 116 : ℚ), (53 / 116 : ℚ), (17 / 116 : ℚ), (53 / 116 : ℚ), (53 / 116 : ℚ), (77 / 116 : ℚ), (17 / 116 : ℚ), (53 / 116 : ℚ), (53 / 116 : ℚ), (77 / 116 : ℚ), (53 / 116 : ℚ), (77 / 116 : ℚ), (77 / 116 : ℚ), (1 : ℚ)]
def R4_84m : List ℚ := [(0 : ℚ), (4587 / 12500 : ℚ), (471 / 1250 : ℚ), (23986 / 40625 : ℚ), (14631 / 40625 : ℚ), (23419 / 40625 : ℚ), (4646 / 8125 : ℚ), (27231 / 32500 : ℚ), (15246 / 40625 : ℚ), (1816 / 3125 : ℚ), (23734 / 40625 : ℚ), (135561 / 162500 : ℚ), (359 / 625 : ℚ), (26703 / 32500 : ℚ), (10377 / 12500 : ℚ), (1 : ℚ)]
theorem R4_84_F : Fgap (castQ (tabQ 4 R4_84p)) (castQ (tabQ 4 R4_84m)) (((2153125 / 1930124 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 0, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 0, 1, 1] 1 (by decide) (by decide) [0] [3] [0] [15] [12] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_84p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_84p) 12 (53 / 116 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_84m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_84m) 3 (23986 / 40625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_84m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_84 : RandOK 4 (castQ (tabQ 4 R4_84p)) (castQ (tabQ 4 R4_84m)) (((2153125 / 1930124 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (2153125 / 1930124 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 12, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 0, 1, 1] (by decide) R4_84_F)

/-- R2 random test n = 4, triple 85 (seed 12): Lambda* = 56875/29742 -/
def R4_85p : List ℚ := [(0 : ℚ), (1 / 48 : ℚ), (1 / 48 : ℚ), (7 / 48 : ℚ), (1 / 48 : ℚ), (7 / 48 : ℚ), (7 / 48 : ℚ), (19 / 48 : ℚ), (1 / 48 : ℚ), (7 / 48 : ℚ), (7 / 48 : ℚ), (19 / 48 : ℚ), (7 / 48 : ℚ), (19 / 48 : ℚ), (19 / 48 : ℚ), (1 : ℚ)]
def R4_85m : List ℚ := [(0 : ℚ), (49883 / 65000 : ℚ), (12533 / 16250 : ℚ), (30001 / 32500 : ℚ), (2003 / 2600 : ℚ), (30021 / 32500 : ℚ), (14997 / 16250 : ℚ), (25497 / 26000 : ℚ), (6232 / 8125 : ℚ), (60041 / 65000 : ℚ), (60001 / 65000 : ℚ), (254989 / 260000 : ℚ), (60043 / 65000 : ℚ), (15937 / 16250 : ℚ), (1594 / 1625 : ℚ), (1 : ℚ)]
theorem R4_85_F : Fgap (castQ (tabQ 4 R4_85p)) (castQ (tabQ 4 R4_85m)) (((56875 / 29742 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 1, 0, 0] 1 (by decide) (by decide) [0] [12] [0] [15] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_85p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_85p) 3 (7 / 48 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_85m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_85m) 12 (60043 / 65000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_85m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_85 : RandOK 4 (castQ (tabQ 4 R4_85p)) (castQ (tabQ 4 R4_85m)) (((56875 / 29742 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (56875 / 29742 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 3, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 1, 0, 0] (by decide) R4_85_F)

/-- R2 random test n = 4, triple 86 (seed 12): Lambda* = 2770/589 -/
def R4_86p : List ℚ := [(0 : ℚ), (2398 / 46875 : ℚ), (554 / 9375 : ℚ), (5156 / 15625 : ℚ), (2488 / 46875 : ℚ), (5372 / 15625 : ℚ), (4592 / 15625 : ℚ), (6816 / 15625 : ℚ), (2248 / 46875 : ℚ), (4472 / 15625 : ℚ), (1012 / 3125 : ℚ), (8328 / 15625 : ℚ), (1012 / 3125 : ℚ), (8382 / 15625 : ℚ), (7266 / 15625 : ℚ), (1 : ℚ)]
def R4_86m : List ℚ := [(0 : ℚ), (7487 / 15625 : ℚ), (6876 / 15625 : ℚ), (12909 / 15625 : ℚ), (7123 / 15625 : ℚ), (38111 / 46875 : ℚ), (38083 / 46875 : ℚ), (46279 / 46875 : ℚ), (7474 / 15625 : ℚ), (37999 / 46875 : ℚ), (12713 / 15625 : ℚ), (46267 / 46875 : ℚ), (38489 / 46875 : ℚ), (46286 / 46875 : ℚ), (46289 / 46875 : ℚ), (1 : ℚ)]
theorem R4_86_F : Fgap (castQ (tabQ 4 R4_86p)) (castQ (tabQ 4 R4_86m)) (((2770 / 589 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 0, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 0, 1, 0, 0] 1 (by decide) (by decide) [0] [13] [0] [15] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_86p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_86p) 2 (554 / 9375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_86m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_86m) 13 (46286 / 46875 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_86m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_86 : RandOK 4 (castQ (tabQ 4 R4_86p)) (castQ (tabQ 4 R4_86m)) (((2770 / 589 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (2770 / 589 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 2, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 0, 1, 0, 0] (by decide) R4_86_F)

/-- R2 random test n = 4, triple 87 (seed 12): Lambda* = 3283125/2548832 -/
def R4_87p : List ℚ := [(0 : ℚ), (4991 / 110000 : ℚ), (2551 / 55000 : ℚ), (233 / 800 : ℚ), (4883 / 110000 : ℚ), (5003 / 17600 : ℚ), (97 / 352 : ℚ), (631 / 1000 : ℚ), (2521 / 55000 : ℚ), (5039 / 17600 : ℚ), (1259 / 4400 : ℚ), (4889 / 8000 : ℚ), (4967 / 17600 : ℚ), (97 / 160 : ℚ), (1253 / 2000 : ℚ), (1 : ℚ)]
def R4_87m : List ℚ := [(0 : ℚ), (41603 / 128750 : ℚ), (4181 / 12875 : ℚ), (7376 / 12875 : ℚ), (19801 / 64375 : ℚ), (2963 / 5150 : ℚ), (7142 / 12875 : ℚ), (2116 / 2575 : ℚ), (41603 / 128750 : ℚ), (7241 / 12875 : ℚ), (7277 / 12875 : ℚ), (52936 / 64375 : ℚ), (14653 / 25750 : ℚ), (53188 / 64375 : ℚ), (52963 / 64375 : ℚ), (1 : ℚ)]
theorem R4_87_F : Fgap (castQ (tabQ 4 R4_87p)) (castQ (tabQ 4 R4_87m)) (((3283125 / 2548832 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, 0, 0, -1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, -1, 1, 1, 1, 1] 1 (by decide) (by decide) [6] [0] [0] [9] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_87p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_87p) 6 (97 / 352 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_87p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_87m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_87m) 9 (7241 / 12875 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_87 : RandOK 4 (castQ (tabQ 4 R4_87p)) (castQ (tabQ 4 R4_87m)) (((3283125 / 2548832 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (3283125 / 2548832 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 9, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, 0, 0, -1, 1, 1, 1, 1] (by decide) R4_87_F)

/-- R2 random test n = 4, triple 88 (seed 12): Lambda* = 25047/19133 -/
def R4_88p : List ℚ := [(0 : ℚ), (127 / 3750 : ℚ), (171 / 5000 : ℚ), (1331 / 3750 : ℚ), (1001 / 30000 : ℚ), (3487 / 10000 : ℚ), (1837 / 5000 : ℚ), (19171 / 30000 : ℚ), (977 / 30000 : ℚ), (759 / 2000 : ℚ), (2101 / 6000 : ℚ), (18791 / 30000 : ℚ), (1837 / 5000 : ℚ), (323 / 500 : ℚ), (779 / 1250 : ℚ), (1 : ℚ)]
def R4_88m : List ℚ := [(0 : ℚ), (647 / 1650 : ℚ), (329 / 825 : ℚ), (46487 / 66000 : ℚ), (233 / 550 : ℚ), (839 / 1200 : ℚ), (46867 / 66000 : ℚ), (3628 / 4125 : ℚ), (11 / 30 : ℚ), (15407 / 22000 : ℚ), (46867 / 66000 : ℚ), (3616 / 4125 : ℚ), (3961 / 5500 : ℚ), (7267 / 8250 : ℚ), (7237 / 8250 : ℚ), (1 : ℚ)]
theorem R4_88_F : Fgap (castQ (tabQ 4 R4_88p)) (castQ (tabQ 4 R4_88m)) (((25047 / 19133 : ℚ) : ℚ) - 1/100) (ofZ 4 [-1, -1, -1, -1, 1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, -1, 1, 0, 0, 1] 1 (by decide) (by decide) [0] [6] [0] [15] [9] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_88p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_88p) 9 (759 / 2000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_88m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_88m) 6 (46867 / 66000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_88m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_88 : RandOK 4 (castQ (tabQ 4 R4_88p)) (castQ (tabQ 4 R4_88m)) (((25047 / 19133 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (25047 / 19133 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 4 9, by decide +kernel⟩) (ctrl_of 4 _ _ _ [-1, -1, -1, -1, 1, 0, 0, 1] (by decide) R4_88_F)

/-- R2 random test n = 4, triple 89 (seed 12): Lambda* = 80993/54375 -/
def R4_89p : List ℚ := [(0 : ℚ), (2356 / 46875 : ℚ), (2752 / 46875 : ℚ), (10552 / 46875 : ℚ), (2662 / 46875 : ℚ), (10384 / 46875 : ℚ), (9112 / 46875 : ℚ), (1561 / 3750 : ℚ), (548 / 9375 : ℚ), (1952 / 9375 : ℚ), (8872 / 46875 : ℚ), (1729 / 3750 : ℚ), (9136 / 46875 : ℚ), (9233 / 18750 : ℚ), (4459 / 9375 : ℚ), (1 : ℚ)]
def R4_89m : List ℚ := [(0 : ℚ), (29 / 74 : ℚ), (29 / 74 : ℚ), (24 / 37 : ℚ), (29 / 74 : ℚ), (24 / 37 : ℚ), (24 / 37 : ℚ), (31 / 37 : ℚ), (29 / 74 : ℚ), (24 / 37 : ℚ), (24 / 37 : ℚ), (31 / 37 : ℚ), (24 / 37 : ℚ), (31 / 37 : ℚ), (31 / 37 : ℚ), (1 : ℚ)]
theorem R4_89_F : Fgap (castQ (tabQ 4 R4_89p)) (castQ (tabQ 4 R4_89m)) (((80993 / 54375 : ℚ) : ℚ) - 1/100) (ofZ 4 [0, 0, 0, -1, 1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, 0, 0, -1, 1, 1, 1, 1] 1 (by decide) (by decide) [7] [0] [0] [8] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 R4_89p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_89p) 7 (1561 / 3750 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_89p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_89m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 R4_89m) 8 (29 / 74 : ℚ) (by decide +kernel)]
  norm_num
theorem rand4_89 : RandOK 4 (castQ (tabQ 4 R4_89p)) (castQ (tabQ 4 R4_89m)) (((80993 / 54375 : ℚ) : ℚ) : ℝ) :=
  randOK_of 4 (by norm_num) _ _ (80993 / 54375 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 4 8, by decide +kernel⟩) (ctrl_of 4 _ _ _ [0, 0, 0, -1, 1, 1, 1, 1] (by decide) R4_89_F)

end FanO
