import FcA1_2

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_1_2_4_8_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [8]) (8 + 1) 2 = 66 := by
  decide +kernel
theorem fc_0_1_2_4_9_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [9]) (9 + 1) 2 = 55 := by
  decide +kernel
theorem fc_0_1_2_4_10_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [10]) (10 + 1) 2 = 45 := by
  decide +kernel
theorem fc_0_1_2_4_11_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [11]) (11 + 1) 2 = 36 := by
  decide +kernel
theorem fc_0_1_2_4_12_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [12]) (12 + 1) 2 = 28 := by
  decide +kernel
theorem fc_0_1_2_4_13_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [13]) (13 + 1) 2 = 21 := by
  decide +kernel
theorem fc_0_1_2_4_14_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [14]) (14 + 1) 2 = 15 := by
  decide +kernel
theorem fc_0_1_2_4_15_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [15]) (15 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_1_2_4_16_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [16]) (16 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_1_2_4_17_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [17]) (17 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_1_2_4_18_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [18]) (18 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_1_2_4_19_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_2_4_20_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_2_4_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [4]) (4 + 1) 3 = 559 := by
  exact (famCnt_succ _ _ _).trans ((asm_5 famCnt ((([0] ++ [1]) ++ [2]) ++ [4]) (4 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_2_4_5_2 fc_0_1_2_4_6_2 fc_0_1_2_4_7_2 fc_0_1_2_4_8_2 fc_0_1_2_4_9_2 fc_0_1_2_4_10_2 fc_0_1_2_4_11_2 fc_0_1_2_4_12_2 fc_0_1_2_4_13_2 fc_0_1_2_4_14_2 fc_0_1_2_4_15_2 fc_0_1_2_4_16_2 fc_0_1_2_4_17_2 fc_0_1_2_4_18_2 fc_0_1_2_4_19_2 fc_0_1_2_4_20_2).trans (by rfl))
theorem fc_0_1_2_5_6_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [6]) (6 + 1) 2 = 90 := by
  decide +kernel
theorem fc_0_1_2_5_7_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [7]) (7 + 1) 2 = 77 := by
  decide +kernel
theorem fc_0_1_2_5_8_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [8]) (8 + 1) 2 = 66 := by
  decide +kernel
theorem fc_0_1_2_5_9_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [9]) (9 + 1) 2 = 55 := by
  decide +kernel
theorem fc_0_1_2_5_10_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [10]) (10 + 1) 2 = 45 := by
  decide +kernel
theorem fc_0_1_2_5_11_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [11]) (11 + 1) 2 = 36 := by
  decide +kernel
theorem fc_0_1_2_5_12_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [12]) (12 + 1) 2 = 28 := by
  decide +kernel
theorem fc_0_1_2_5_13_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [13]) (13 + 1) 2 = 21 := by
  decide +kernel
theorem fc_0_1_2_5_14_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [14]) (14 + 1) 2 = 15 := by
  decide +kernel
theorem fc_0_1_2_5_15_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [15]) (15 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_1_2_5_16_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [16]) (16 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_1_2_5_17_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [17]) (17 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_1_2_5_18_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [18]) (18 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_1_2_5_19_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_2_5_20_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [5]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_2_5_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [5]) (5 + 1) 3 = 453 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt ((([0] ++ [1]) ++ [2]) ++ [5]) (5 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_2_5_6_2 fc_0_1_2_5_7_2 fc_0_1_2_5_8_2 fc_0_1_2_5_9_2 fc_0_1_2_5_10_2 fc_0_1_2_5_11_2 fc_0_1_2_5_12_2 fc_0_1_2_5_13_2 fc_0_1_2_5_14_2 fc_0_1_2_5_15_2 fc_0_1_2_5_16_2 fc_0_1_2_5_17_2 fc_0_1_2_5_18_2 fc_0_1_2_5_19_2 fc_0_1_2_5_20_2).trans (by rfl))
theorem fc_0_1_2_6_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [6]) (6 + 1) 3 = 361 := by
  decide +kernel
theorem fc_0_1_2_7_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [7]) (7 + 1) 3 = 282 := by
  decide +kernel
theorem fc_0_1_2_8_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [8]) (8 + 1) 3 = 215 := by
  decide +kernel
theorem fc_0_1_2_9_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [9]) (9 + 1) 3 = 159 := by
  decide +kernel
theorem fc_0_1_2_10_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [10]) (10 + 1) 3 = 113 := by
  decide +kernel
theorem fc_0_1_2_11_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [11]) (11 + 1) 3 = 77 := by
  decide +kernel
theorem fc_0_1_2_12_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [12]) (12 + 1) 3 = 50 := by
  decide +kernel
theorem fc_0_1_2_13_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [13]) (13 + 1) 3 = 30 := by
  decide +kernel
theorem fc_0_1_2_14_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [14]) (14 + 1) 3 = 16 := by
  decide +kernel
theorem fc_0_1_2_15_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [15]) (15 + 1) 3 = 7 := by
  decide +kernel
theorem fc_0_1_2_16_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [16]) (16 + 1) 3 = 2 := by
  decide +kernel
theorem fc_0_1_2_17_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel

end CxMin3
