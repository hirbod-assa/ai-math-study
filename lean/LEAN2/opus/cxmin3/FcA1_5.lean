import FcA1_4

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_1_3_12_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [12]) (12 + 1) 3 = 45 := by
  decide +kernel
theorem fc_0_1_3_13_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [13]) (13 + 1) 3 = 26 := by
  decide +kernel
theorem fc_0_1_3_14_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [14]) (14 + 1) 3 = 13 := by
  decide +kernel
theorem fc_0_1_3_15_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [15]) (15 + 1) 3 = 5 := by
  decide +kernel
theorem fc_0_1_3_16_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [16]) (16 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_1_3_17_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_3_18_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_3_19_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_3_20_3 : famCnt ((([0] ++ [1]) ++ [3]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_3_4 : famCnt (([0] ++ [1]) ++ [3]) (3 + 1) 4 = 2233 := by
  exact (famCnt_succ _ _ _).trans ((asm_4 famCnt (([0] ++ [1]) ++ [3]) (3 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_3_4_3 fc_0_1_3_5_3 fc_0_1_3_6_3 fc_0_1_3_7_3 fc_0_1_3_8_3 fc_0_1_3_9_3 fc_0_1_3_10_3 fc_0_1_3_11_3 fc_0_1_3_12_3 fc_0_1_3_13_3 fc_0_1_3_14_3 fc_0_1_3_15_3 fc_0_1_3_16_3 fc_0_1_3_17_3 fc_0_1_3_18_3 fc_0_1_3_19_3 fc_0_1_3_20_3).trans (by rfl))
theorem fc_0_1_4_5_6_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [6]) (6 + 1) 2 = 89 := by
  decide +kernel
theorem fc_0_1_4_5_7_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [7]) (7 + 1) 2 = 76 := by
  decide +kernel
theorem fc_0_1_4_5_8_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [8]) (8 + 1) 2 = 64 := by
  decide +kernel
theorem fc_0_1_4_5_9_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [9]) (9 + 1) 2 = 53 := by
  decide +kernel
theorem fc_0_1_4_5_10_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [10]) (10 + 1) 2 = 43 := by
  decide +kernel
theorem fc_0_1_4_5_11_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [11]) (11 + 1) 2 = 34 := by
  decide +kernel
theorem fc_0_1_4_5_12_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [12]) (12 + 1) 2 = 26 := by
  decide +kernel
theorem fc_0_1_4_5_13_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [13]) (13 + 1) 2 = 19 := by
  decide +kernel
theorem fc_0_1_4_5_14_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [14]) (14 + 1) 2 = 13 := by
  decide +kernel
theorem fc_0_1_4_5_15_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [15]) (15 + 1) 2 = 8 := by
  decide +kernel
theorem fc_0_1_4_5_16_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [16]) (16 + 1) 2 = 4 := by
  decide +kernel
theorem fc_0_1_4_5_17_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [17]) (17 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_1_4_5_18_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_4_5_19_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_4_5_20_2 : famCnt (((([0] ++ [1]) ++ [4]) ++ [5]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_4_5_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [5]) (5 + 1) 3 = 430 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt ((([0] ++ [1]) ++ [4]) ++ [5]) (5 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_4_5_6_2 fc_0_1_4_5_7_2 fc_0_1_4_5_8_2 fc_0_1_4_5_9_2 fc_0_1_4_5_10_2 fc_0_1_4_5_11_2 fc_0_1_4_5_12_2 fc_0_1_4_5_13_2 fc_0_1_4_5_14_2 fc_0_1_4_5_15_2 fc_0_1_4_5_16_2 fc_0_1_4_5_17_2 fc_0_1_4_5_18_2 fc_0_1_4_5_19_2 fc_0_1_4_5_20_2).trans (by rfl))
theorem fc_0_1_4_6_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [6]) (6 + 1) 3 = 340 := by
  decide +kernel
theorem fc_0_1_4_7_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [7]) (7 + 1) 3 = 263 := by
  decide +kernel
theorem fc_0_1_4_8_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [8]) (8 + 1) 3 = 198 := by
  decide +kernel
theorem fc_0_1_4_9_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [9]) (9 + 1) 3 = 144 := by
  decide +kernel
theorem fc_0_1_4_10_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [10]) (10 + 1) 3 = 100 := by
  decide +kernel
theorem fc_0_1_4_11_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [11]) (11 + 1) 3 = 66 := by
  decide +kernel
theorem fc_0_1_4_12_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [12]) (12 + 1) 3 = 41 := by
  decide +kernel
theorem fc_0_1_4_13_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [13]) (13 + 1) 3 = 23 := by
  decide +kernel
theorem fc_0_1_4_14_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [14]) (14 + 1) 3 = 11 := by
  decide +kernel
theorem fc_0_1_4_15_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [15]) (15 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_1_4_16_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [16]) (16 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_1_4_17_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_4_18_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_4_19_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_4_20_3 : famCnt ((([0] ++ [1]) ++ [4]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_4_4 : famCnt (([0] ++ [1]) ++ [4]) (4 + 1) 4 = 1621 := by
  exact (famCnt_succ _ _ _).trans ((asm_5 famCnt (([0] ++ [1]) ++ [4]) (4 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_4_5_3 fc_0_1_4_6_3 fc_0_1_4_7_3 fc_0_1_4_8_3 fc_0_1_4_9_3 fc_0_1_4_10_3 fc_0_1_4_11_3 fc_0_1_4_12_3 fc_0_1_4_13_3 fc_0_1_4_14_3 fc_0_1_4_15_3 fc_0_1_4_16_3 fc_0_1_4_17_3 fc_0_1_4_18_3 fc_0_1_4_19_3 fc_0_1_4_20_3).trans (by rfl))
theorem fc_0_1_5_6_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [6]) (6 + 1) 3 = 331 := by
  decide +kernel

end CxMin3
