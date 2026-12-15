import FcBase

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_1_2_2 : famCnt (([0] ++ [1]) ++ [2]) (2 + 1) 2 = 153 := by
  decide +kernel
theorem fc_0_1_3_2 : famCnt (([0] ++ [1]) ++ [3]) (3 + 1) 2 = 135 := by
  decide +kernel
theorem fc_0_1_4_2 : famCnt (([0] ++ [1]) ++ [4]) (4 + 1) 2 = 118 := by
  decide +kernel
theorem fc_0_1_5_2 : famCnt (([0] ++ [1]) ++ [5]) (5 + 1) 2 = 102 := by
  decide +kernel
theorem fc_0_1_6_2 : famCnt (([0] ++ [1]) ++ [6]) (6 + 1) 2 = 87 := by
  decide +kernel
theorem fc_0_1_7_2 : famCnt (([0] ++ [1]) ++ [7]) (7 + 1) 2 = 73 := by
  decide +kernel
theorem fc_0_1_8_2 : famCnt (([0] ++ [1]) ++ [8]) (8 + 1) 2 = 60 := by
  decide +kernel
theorem fc_0_1_9_2 : famCnt (([0] ++ [1]) ++ [9]) (9 + 1) 2 = 48 := by
  decide +kernel
theorem fc_0_1_10_2 : famCnt (([0] ++ [1]) ++ [10]) (10 + 1) 2 = 37 := by
  decide +kernel
theorem fc_0_1_11_2 : famCnt (([0] ++ [1]) ++ [11]) (11 + 1) 2 = 28 := by
  decide +kernel
theorem fc_0_1_12_2 : famCnt (([0] ++ [1]) ++ [12]) (12 + 1) 2 = 21 := by
  decide +kernel
theorem fc_0_1_13_2 : famCnt (([0] ++ [1]) ++ [13]) (13 + 1) 2 = 15 := by
  decide +kernel
theorem fc_0_1_14_2 : famCnt (([0] ++ [1]) ++ [14]) (14 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_1_15_2 : famCnt (([0] ++ [1]) ++ [15]) (15 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_1_16_2 : famCnt (([0] ++ [1]) ++ [16]) (16 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_1_17_2 : famCnt (([0] ++ [1]) ++ [17]) (17 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_1_18_2 : famCnt (([0] ++ [1]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_19_2 : famCnt (([0] ++ [1]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_20_2 : famCnt (([0] ++ [1]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_3 : famCnt ([0] ++ [1]) (1 + 1) 3 = 897 := by
  exact (famCnt_succ _ _ _).trans ((asm_2 famCnt ([0] ++ [1]) (1 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_2_2 fc_0_1_3_2 fc_0_1_4_2 fc_0_1_5_2 fc_0_1_6_2 fc_0_1_7_2 fc_0_1_8_2 fc_0_1_9_2 fc_0_1_10_2 fc_0_1_11_2 fc_0_1_12_2 fc_0_1_13_2 fc_0_1_14_2 fc_0_1_15_2 fc_0_1_16_2 fc_0_1_17_2 fc_0_1_18_2 fc_0_1_19_2 fc_0_1_20_2).trans (by rfl))
theorem fc_0_1_2_3_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [3]) (3 + 1) 2 = 136 := by
  decide +kernel
theorem fc_0_1_2_4_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [4]) (4 + 1) 2 = 120 := by
  decide +kernel
theorem fc_0_1_2_5_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [5]) (5 + 1) 2 = 105 := by
  decide +kernel
theorem fc_0_1_2_6_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [6]) (6 + 1) 2 = 91 := by
  decide +kernel
theorem fc_0_1_2_7_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [7]) (7 + 1) 2 = 78 := by
  decide +kernel
theorem fc_0_1_2_8_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [8]) (8 + 1) 2 = 66 := by
  decide +kernel
theorem fc_0_1_2_9_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [9]) (9 + 1) 2 = 55 := by
  decide +kernel
theorem fc_0_1_2_10_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [10]) (10 + 1) 2 = 45 := by
  decide +kernel
theorem fc_0_1_2_11_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [11]) (11 + 1) 2 = 36 := by
  decide +kernel
theorem fc_0_1_2_12_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [12]) (12 + 1) 2 = 28 := by
  decide +kernel
theorem fc_0_1_2_13_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [13]) (13 + 1) 2 = 21 := by
  decide +kernel
theorem fc_0_1_2_14_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [14]) (14 + 1) 2 = 15 := by
  decide +kernel
theorem fc_0_1_2_15_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [15]) (15 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_1_2_16_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [16]) (16 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_1_2_17_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [17]) (17 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_1_2_18_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [18]) (18 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_1_2_19_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_2_20_2 : famCnt ((([0] ++ [1]) ++ [2]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_2_3 : famCnt (([0] ++ [1]) ++ [2]) (2 + 1) 3 = 816 := by
  exact (famCnt_succ _ _ _).trans ((asm_3 famCnt (([0] ++ [1]) ++ [2]) (2 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_2_3_2 fc_0_1_2_4_2 fc_0_1_2_5_2 fc_0_1_2_6_2 fc_0_1_2_7_2 fc_0_1_2_8_2 fc_0_1_2_9_2 fc_0_1_2_10_2 fc_0_1_2_11_2 fc_0_1_2_12_2 fc_0_1_2_13_2 fc_0_1_2_14_2 fc_0_1_2_15_2 fc_0_1_2_16_2 fc_0_1_2_17_2 fc_0_1_2_18_2 fc_0_1_2_19_2 fc_0_1_2_20_2).trans (by rfl))
theorem fc_0_1_3_4_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [4]) (4 + 1) 2 = 119 := by
  decide +kernel
theorem fc_0_1_3_5_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [5]) (5 + 1) 2 = 104 := by
  decide +kernel
theorem fc_0_1_3_6_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [6]) (6 + 1) 2 = 90 := by
  decide +kernel

end CxMin3
