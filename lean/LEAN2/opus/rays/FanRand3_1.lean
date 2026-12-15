import FanRandBase

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- R2 random test n = 3, triple 10 (seed 11): Lambda* = 87740/51177 -/
def R3_10p : List ℚ := [(0 : ℚ), (68 / 875 : ℚ), (69 / 875 : ℚ), (6512 / 13125 : ℚ), (214 / 2625 : ℚ), (7117 / 13125 : ℚ), (6644 / 13125 : ℚ), (1 : ℚ)]
def R3_10m : List ℚ := [(0 : ℚ), (48971 / 102500 : ℚ), (105733 / 205000 : ℚ), (48813 / 51250 : ℚ), (105439 / 205000 : ℚ), (97661 / 102500 : ℚ), (48589 / 51250 : ℚ), (1 : ℚ)]
theorem R3_10_F : Fgap (castQ (tabQ 3 R3_10p)) (castQ (tabQ 3 R3_10m)) (((87740 / 51177 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 0, 1] 1 (by decide) (by decide) [0] [3] [0] [7] [4] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_10p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_10p) 4 (214 / 2625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_10m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_10m) 3 (48813 / 51250 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_10m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_10 : RandOK 3 (castQ (tabQ 3 R3_10p)) (castQ (tabQ 3 R3_10m)) (((87740 / 51177 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (87740 / 51177 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 4, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 0, 1] (by decide) R3_10_F)

/-- R2 random test n = 3, triple 11 (seed 11): Lambda* = 75361/58100 -/
def R3_11p : List ℚ := [(0 : ℚ), (2482 / 10375 : ℚ), (473 / 2075 : ℚ), (26543 / 51875 : ℚ), (2488 / 10375 : ℚ), (5797 / 10375 : ℚ), (26708 / 51875 : ℚ), (1 : ℚ)]
def R3_11m : List ℚ := [(0 : ℚ), (37 / 65 : ℚ), (37 / 65 : ℚ), (51 / 65 : ℚ), (37 / 65 : ℚ), (51 / 65 : ℚ), (51 / 65 : ℚ), (1 : ℚ)]
theorem R3_11_F : Fgap (castQ (tabQ 3 R3_11p)) (castQ (tabQ 3 R3_11m)) (((75361 / 58100 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 1] 1 (by decide) (by decide) [0] [2] [0] [7] [5] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_11p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_11p) 5 (5797 / 10375 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_11m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_11m) 2 (37 / 65 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_11m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_11 : RandOK 3 (castQ (tabQ 3 R3_11p)) (castQ (tabQ 3 R3_11m)) (((75361 / 58100 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (75361 / 58100 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 5, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 1] (by decide) R3_11_F)

/-- R2 random test n = 3, triple 12 (seed 11): Lambda* = 788409/305890 -/
def R3_12p : List ℚ := [(0 : ℚ), (15459 / 65000 : ℚ), (579 / 2500 : ℚ), (2639 / 5000 : ℚ), (6933 / 32500 : ℚ), (34181 / 65000 : ℚ), (36071 / 65000 : ℚ), (1 : ℚ)]
def R3_12m : List ℚ := [(0 : ℚ), (10027 / 21250 : ℚ), (10297 / 21250 : ℚ), (5762 / 6375 : ℚ), (10567 / 21250 : ℚ), (11473 / 12750 : ℚ), (23147 / 25500 : ℚ), (1 : ℚ)]
theorem R3_12_F : Fgap (castQ (tabQ 3 R3_12p)) (castQ (tabQ 3 R3_12m)) (((788409 / 305890 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_12p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_12p) 1 (15459 / 65000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_12m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_12m) 6 (23147 / 25500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_12m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_12 : RandOK 3 (castQ (tabQ 3 R3_12p)) (castQ (tabQ 3 R3_12m)) (((788409 / 305890 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (788409 / 305890 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_12_F)

/-- R2 random test n = 3, triple 13 (seed 11): Lambda* = 5330000/3796127 -/
def R3_13p : List ℚ := [(0 : ℚ), (1 / 69 : ℚ), (1 / 69 : ℚ), (10 / 23 : ℚ), (1 / 69 : ℚ), (10 / 23 : ℚ), (10 / 23 : ℚ), (1 : ℚ)]
def R3_13m : List ℚ := [(0 : ℚ), (165049 / 410000 : ℚ), (167107 / 410000 : ℚ), (18134 / 25625 : ℚ), (82843 / 205000 : ℚ), (18107 / 25625 : ℚ), (3634 / 5125 : ℚ), (1 : ℚ)]
theorem R3_13_F : Fgap (castQ (tabQ 3 R3_13p)) (castQ (tabQ 3 R3_13m)) (((5330000 / 3796127 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, 0, -1, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, -1, 1, 1, 1] 1 (by decide) (by decide) [2] [0] [0] [5] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_13p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_13p) 2 (1 / 69 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_13p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_13m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_13m) 5 (18107 / 25625 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_13 : RandOK 3 (castQ (tabQ 3 R3_13p)) (castQ (tabQ 3 R3_13m)) (((5330000 / 3796127 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (5330000 / 3796127 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, 0, -1, 1, 1, 1] (by decide) R3_13_F)

/-- R2 random test n = 3, triple 14 (seed 11): Lambda* = 31688/22931 -/
def R3_14p : List ℚ := [(0 : ℚ), (2563 / 11500 : ℚ), (5093 / 23000 : ℚ), (7511 / 13800 : ℚ), (5111 / 23000 : ℚ), (182447 / 345000 : ℚ), (184001 / 345000 : ℚ), (1 : ℚ)]
def R3_14m : List ℚ := [(0 : ℚ), (29261 / 68000 : ℚ), (3211 / 6800 : ℚ), (56769 / 68000 : ℚ), (15093 / 34000 : ℚ), (56681 / 68000 : ℚ), (57033 / 68000 : ℚ), (1 : ℚ)]
theorem R3_14_F : Fgap (castQ (tabQ 3 R3_14p)) (castQ (tabQ 3 R3_14m)) (((31688 / 22931 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 1, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_14p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_14p) 1 (2563 / 11500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_14m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_14m) 6 (57033 / 68000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_14m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_14 : RandOK 3 (castQ (tabQ 3 R3_14p)) (castQ (tabQ 3 R3_14m)) (((31688 / 22931 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (31688 / 22931 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 1, 0, 0] (by decide) R3_14_F)

/-- R2 random test n = 3, triple 15 (seed 11): Lambda* = 1534000/1182897 -/
def R3_15p : List ℚ := [(0 : ℚ), (277 / 4500 : ℚ), (1253 / 22500 : ℚ), (323 / 675 : ℚ), (1391 / 22500 : ℚ), (583 / 1350 : ℚ), (64 / 135 : ℚ), (1 : ℚ)]
def R3_15m : List ℚ := [(0 : ℚ), (87139 / 200000 : ℚ), (43811 / 100000 : ℚ), (85297 / 100000 : ℚ), (87001 / 200000 : ℚ), (42419 / 50000 : ℚ), (85261 / 100000 : ℚ), (1 : ℚ)]
theorem R3_15_F : Fgap (castQ (tabQ 3 R3_15p)) (castQ (tabQ 3 R3_15m)) (((1534000 / 1182897 : ℚ) : ℚ) - 1/100) (ofZ 3 [0, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [0, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [5] [0] [0] [2] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_15p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_15p) 5 (583 / 1350 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_15p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_15m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_15m) 2 (43811 / 100000 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_15 : RandOK 3 (castQ (tabQ 3 R3_15p)) (castQ (tabQ 3 R3_15m)) (((1534000 / 1182897 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (1534000 / 1182897 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [0, -1, 0, 1, 1, 1] (by decide) R3_15_F)

/-- R2 random test n = 3, triple 16 (seed 11): Lambda* = 1994/1485 -/
def R3_16p : List ℚ := [(0 : ℚ), (1603 / 6250 : ℚ), (6979 / 27500 : ℚ), (14901 / 25000 : ℚ), (707 / 2750 : ℚ), (3753 / 6250 : ℚ), (603 / 1000 : ℚ), (1 : ℚ)]
def R3_16m : List ℚ := [(0 : ℚ), (16873 / 34000 : ℚ), (18259 / 34000 : ℚ), (13353 / 17000 : ℚ), (18457 / 34000 : ℚ), (811 / 1000 : ℚ), (13227 / 17000 : ℚ), (1 : ℚ)]
theorem R3_16_F : Fgap (castQ (tabQ 3 R3_16p)) (castQ (tabQ 3 R3_16m)) (((1994 / 1485 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 1, 0] 1 (by decide) (by decide) [0] [5] [0] [7] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_16p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_16p) 2 (6979 / 27500 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_16m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_16m) 5 (811 / 1000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_16m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_16 : RandOK 3 (castQ (tabQ 3 R3_16p)) (castQ (tabQ 3 R3_16m)) (((1994 / 1485 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (1994 / 1485 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 1, 0] (by decide) R3_16_F)

/-- R2 random test n = 3, triple 17 (seed 11): Lambda* = 90049/50900 -/
def R3_17p : List ℚ := [(0 : ℚ), (973 / 4000 : ℚ), (5297 / 20000 : ℚ), (11191 / 20000 : ℚ), (29 / 125 : ℚ), (23921 / 40000 : ℚ), (98249 / 160000 : ℚ), (1 : ℚ)]
def R3_17m : List ℚ := [(0 : ℚ), (1222 / 2125 : ℚ), (5119 / 8500 : ℚ), (169 / 200 : ℚ), (2549 / 4250 : ℚ), (2891 / 3400 : ℚ), (43 / 50 : ℚ), (1 : ℚ)]
theorem R3_17_F : Fgap (castQ (tabQ 3 R3_17p)) (castQ (tabQ 3 R3_17m)) (((90049 / 50900 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 1, 0] 1 (by decide) (by decide) [0] [5] [0] [7] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_17p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_17p) 2 (5297 / 20000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_17m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_17m) 5 (2891 / 3400 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_17m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_17 : RandOK 3 (castQ (tabQ 3 R3_17p)) (castQ (tabQ 3 R3_17m)) (((90049 / 50900 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (90049 / 50900 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 1, 0] (by decide) R3_17_F)

/-- R2 random test n = 3, triple 18 (seed 11): Lambda* = 20034/13039 -/
def R3_18p : List ℚ := [(0 : ℚ), (87 / 1625 : ℚ), (987 / 16250 : ℚ), (2698 / 8125 : ℚ), (303 / 5000 : ℚ), (2578 / 8125 : ℚ), (512 / 1625 : ℚ), (1 : ℚ)]
def R3_18m : List ℚ := [(0 : ℚ), (1003 / 2250 : ℚ), (4 / 9 : ℚ), (8321 / 10000 : ℚ), (443 / 1000 : ℚ), (6253 / 7500 : ℚ), (8327 / 10000 : ℚ), (1 : ℚ)]
theorem R3_18_F : Fgap (castQ (tabQ 3 R3_18p)) (castQ (tabQ 3 R3_18m)) (((20034 / 13039 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, 0, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, 0, 0, 1, 1, 1] 1 (by decide) (by decide) [6] [0] [0] [1] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_18p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_18p) 6 (512 / 1625 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_18p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_18m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_18m) 1 (1003 / 2250 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_18 : RandOK 3 (castQ (tabQ 3 R3_18p)) (castQ (tabQ 3 R3_18m)) (((20034 / 13039 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (20034 / 13039 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl ⟨sb 3 1, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, 0, 0, 1, 1, 1] (by decide) R3_18_F)

/-- R2 random test n = 3, triple 19 (seed 11): Lambda* = 8125/2446 -/
def R3_19p : List ℚ := [(0 : ℚ), (13 / 80 : ℚ), (13 / 80 : ℚ), (21 / 40 : ℚ), (13 / 80 : ℚ), (21 / 40 : ℚ), (21 / 40 : ℚ), (1 : ℚ)]
def R3_19m : List ℚ := [(0 : ℚ), (3787 / 5000 : ℚ), (3747 / 5000 : ℚ), (2966 / 3125 : ℚ), (3719 / 5000 : ℚ), (23777 / 25000 : ℚ), (5927 / 6250 : ℚ), (1 : ℚ)]
theorem R3_19_F : Fgap (castQ (tabQ 3 R3_19p)) (castQ (tabQ 3 R3_19m)) (((8125 / 2446 : ℚ) : ℚ) - 1/100) (ofZ 3 [-1, -1, -1, 0, 1, 0]) < 0 := by
  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) [-1, -1, -1, 0, 1, 0] 1 (by decide) (by decide) [0] [5] [0] [7] [2] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 R3_19p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_19p) 2 (13 / 80 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_19m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_19m) 5 (23777 / 25000 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 R3_19m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
theorem rand3_19 : RandOK 3 (castQ (tabQ 3 R3_19p)) (castQ (tabQ 3 R3_19m)) (((8125 / 2446 : ℚ) : ℚ) : ℝ) :=
  randOK_of 3 (by norm_num) _ _ (8125 / 2446 : ℚ) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨sb 3 2, by decide +kernel⟩) (ctrl_of 3 _ _ _ [-1, -1, -1, 0, 1, 0] (by decide) R3_19_F)

end FanO
