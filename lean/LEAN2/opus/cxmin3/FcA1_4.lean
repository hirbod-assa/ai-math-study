import FcA1_3

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_1_2_18_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_2_19_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_2_20_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_2_4 : famCnt (([0] ++ [1]) ++ [2]) (2 + 1) 4 = 3004 := by
  exact (famCnt_succ _ _ _).trans ((asm_3 famCnt (([0] ++ [1]) ++ [2]) (2 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_2_3_3 fc_0_1_2_4_3 fc_0_1_2_5_3 fc_0_1_2_6_3 fc_0_1_2_7_3 fc_0_1_2_8_3 fc_0_1_2_9_3 fc_0_1_2_10_3 fc_0_1_2_11_3 fc_0_1_2_12_3 fc_0_1_2_13_3 fc_0_1_2_14_3 fc_0_1_2_15_3 fc_0_1_2_16_3 fc_0_1_2_17_3 fc_0_1_2_18_3 fc_0_1_2_19_3 fc_0_1_2_20_3).trans (by rfl))
theorem fc_0_1_3_4_5_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [5]) (5 + 1) 2 = 104 := by
  decide +kernel
theorem fc_0_1_3_4_6_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [6]) (6 + 1) 2 = 90 := by
  decide +kernel
theorem fc_0_1_3_4_7_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [7]) (7 + 1) 2 = 77 := by
  decide +kernel
theorem fc_0_1_3_4_8_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [8]) (8 + 1) 2 = 65 := by
  decide +kernel
theorem fc_0_1_3_4_9_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [9]) (9 + 1) 2 = 54 := by
  decide +kernel
theorem fc_0_1_3_4_10_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [10]) (10 + 1) 2 = 44 := by
  decide +kernel
theorem fc_0_1_3_4_11_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [11]) (11 + 1) 2 = 35 := by
  decide +kernel
theorem fc_0_1_3_4_12_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [12]) (12 + 1) 2 = 27 := by
  decide +kernel
theorem fc_0_1_3_4_13_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [13]) (13 + 1) 2 = 20 := by
  decide +kernel
theorem fc_0_1_3_4_14_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [14]) (14 + 1) 2 = 14 := by
  decide +kernel
theorem fc_0_1_3_4_15_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [15]) (15 + 1) 2 = 9 := by
  decide +kernel
theorem fc_0_1_3_4_16_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [16]) (16 + 1) 2 = 5 := by
  decide +kernel
theorem fc_0_1_3_4_17_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [17]) (17 + 1) 2 = 2 := by
  decide +kernel
theorem fc_0_1_3_4_18_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_3_4_19_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_3_4_20_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [4]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_3_4_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [4]) (4 + 1) 3 = 546 := by
  exact (famCnt_succ _ _ _).trans ((asm_5 famCnt ((([0] ++ [1]) ++ [3]) ++ [4]) (4 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_3_4_5_2 fc_0_1_3_4_6_2 fc_0_1_3_4_7_2 fc_0_1_3_4_8_2 fc_0_1_3_4_9_2 fc_0_1_3_4_10_2 fc_0_1_3_4_11_2 fc_0_1_3_4_12_2 fc_0_1_3_4_13_2 fc_0_1_3_4_14_2 fc_0_1_3_4_15_2 fc_0_1_3_4_16_2 fc_0_1_3_4_17_2 fc_0_1_3_4_18_2 fc_0_1_3_4_19_2 fc_0_1_3_4_20_2).trans (by rfl))
theorem fc_0_1_3_5_6_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [6]) (6 + 1) 2 = 89 := by
  decide +kernel
theorem fc_0_1_3_5_7_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [7]) (7 + 1) 2 = 77 := by
  decide +kernel
theorem fc_0_1_3_5_8_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [8]) (8 + 1) 2 = 65 := by
  decide +kernel
theorem fc_0_1_3_5_9_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [9]) (9 + 1) 2 = 54 := by
  decide +kernel
theorem fc_0_1_3_5_10_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [10]) (10 + 1) 2 = 44 := by
  decide +kernel
theorem fc_0_1_3_5_11_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [11]) (11 + 1) 2 = 35 := by
  decide +kernel
theorem fc_0_1_3_5_12_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [12]) (12 + 1) 2 = 27 := by
  decide +kernel
theorem fc_0_1_3_5_13_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [13]) (13 + 1) 2 = 20 := by
  decide +kernel
theorem fc_0_1_3_5_14_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [14]) (14 + 1) 2 = 14 := by
  decide +kernel
theorem fc_0_1_3_5_15_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [15]) (15 + 1) 2 = 9 := by
  decide +kernel
theorem fc_0_1_3_5_16_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [16]) (16 + 1) 2 = 5 := by
  decide +kernel
theorem fc_0_1_3_5_17_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [17]) (17 + 1) 2 = 2 := by
  decide +kernel
theorem fc_0_1_3_5_18_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_3_5_19_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_3_5_20_2 : famCnt (((([0] ++ [1]) ++ [3]) ++ [5]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_3_5_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [5]) (5 + 1) 3 = 441 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt ((([0] ++ [1]) ++ [3]) ++ [5]) (5 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_3_5_6_2 fc_0_1_3_5_7_2 fc_0_1_3_5_8_2 fc_0_1_3_5_9_2 fc_0_1_3_5_10_2 fc_0_1_3_5_11_2 fc_0_1_3_5_12_2 fc_0_1_3_5_13_2 fc_0_1_3_5_14_2 fc_0_1_3_5_15_2 fc_0_1_3_5_16_2 fc_0_1_3_5_17_2 fc_0_1_3_5_18_2 fc_0_1_3_5_19_2 fc_0_1_3_5_20_2).trans (by rfl))
theorem fc_0_1_3_6_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [6]) (6 + 1) 3 = 350 := by
  decide +kernel
theorem fc_0_1_3_7_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [7]) (7 + 1) 3 = 272 := by
  decide +kernel
theorem fc_0_1_3_8_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [8]) (8 + 1) 3 = 206 := by
  decide +kernel
theorem fc_0_1_3_9_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [9]) (9 + 1) 3 = 151 := by
  decide +kernel
theorem fc_0_1_3_10_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [10]) (10 + 1) 3 = 106 := by
  decide +kernel
theorem fc_0_1_3_11_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [11]) (11 + 1) 3 = 71 := by
  decide +kernel

end CxMin3
