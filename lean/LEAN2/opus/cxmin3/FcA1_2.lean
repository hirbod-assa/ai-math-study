import FcA1_1

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_1_5_16_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [16]) (16 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_1_5_17_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [17]) (17 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_1_5_18_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_5_19_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_5_20_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_5_3 : famCnt (([0] ++ [1]) ++ [5]) (5 + 1) 3 = 419 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt (([0] ++ [1]) ++ [5]) (5 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_5_6_2 fc_0_1_5_7_2 fc_0_1_5_8_2 fc_0_1_5_9_2 fc_0_1_5_10_2 fc_0_1_5_11_2 fc_0_1_5_12_2 fc_0_1_5_13_2 fc_0_1_5_14_2 fc_0_1_5_15_2 fc_0_1_5_16_2 fc_0_1_5_17_2 fc_0_1_5_18_2 fc_0_1_5_19_2 fc_0_1_5_20_2).trans (by rfl))
theorem fc_0_1_6_3 : famCnt (([0] ++ [1]) ++ [6]) (6 + 1) 3 = 322 := by
  decide +kernel
theorem fc_0_1_7_3 : famCnt (([0] ++ [1]) ++ [7]) (7 + 1) 3 = 241 := by
  decide +kernel
theorem fc_0_1_8_3 : famCnt (([0] ++ [1]) ++ [8]) (8 + 1) 3 = 175 := by
  decide +kernel
theorem fc_0_1_9_3 : famCnt (([0] ++ [1]) ++ [9]) (9 + 1) 3 = 123 := by
  decide +kernel
theorem fc_0_1_10_3 : famCnt (([0] ++ [1]) ++ [10]) (10 + 1) 3 = 84 := by
  decide +kernel
theorem fc_0_1_11_3 : famCnt (([0] ++ [1]) ++ [11]) (11 + 1) 3 = 56 := by
  decide +kernel
theorem fc_0_1_12_3 : famCnt (([0] ++ [1]) ++ [12]) (12 + 1) 3 = 35 := by
  decide +kernel
theorem fc_0_1_13_3 : famCnt (([0] ++ [1]) ++ [13]) (13 + 1) 3 = 20 := by
  decide +kernel
theorem fc_0_1_14_3 : famCnt (([0] ++ [1]) ++ [14]) (14 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_1_15_3 : famCnt (([0] ++ [1]) ++ [15]) (15 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_1_16_3 : famCnt (([0] ++ [1]) ++ [16]) (16 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_1_17_3 : famCnt (([0] ++ [1]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_18_3 : famCnt (([0] ++ [1]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_19_3 : famCnt (([0] ++ [1]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_20_3 : famCnt (([0] ++ [1]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_4 : famCnt ([0] ++ [1]) (1 + 1) 4 = 3504 := by
  exact (famCnt_succ _ _ _).trans ((asm_2 famCnt ([0] ++ [1]) (1 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_2_3 fc_0_1_3_3 fc_0_1_4_3 fc_0_1_5_3 fc_0_1_6_3 fc_0_1_7_3 fc_0_1_8_3 fc_0_1_9_3 fc_0_1_10_3 fc_0_1_11_3 fc_0_1_12_3 fc_0_1_13_3 fc_0_1_14_3 fc_0_1_15_3 fc_0_1_16_3 fc_0_1_17_3 fc_0_1_18_3 fc_0_1_19_3 fc_0_1_20_3).trans (by rfl))
theorem fc_0_1_2_3_4_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [4]) (4 + 1) 2 = 120 := by
  decide +kernel
theorem fc_0_1_2_3_5_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [5]) (5 + 1) 2 = 105 := by
  decide +kernel
theorem fc_0_1_2_3_6_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [6]) (6 + 1) 2 = 91 := by
  decide +kernel
theorem fc_0_1_2_3_7_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [7]) (7 + 1) 2 = 78 := by
  decide +kernel
theorem fc_0_1_2_3_8_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [8]) (8 + 1) 2 = 66 := by
  decide +kernel
theorem fc_0_1_2_3_9_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [9]) (9 + 1) 2 = 55 := by
  decide +kernel
theorem fc_0_1_2_3_10_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [10]) (10 + 1) 2 = 45 := by
  decide +kernel
theorem fc_0_1_2_3_11_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [11]) (11 + 1) 2 = 36 := by
  decide +kernel
theorem fc_0_1_2_3_12_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [12]) (12 + 1) 2 = 28 := by
  decide +kernel
theorem fc_0_1_2_3_13_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [13]) (13 + 1) 2 = 21 := by
  decide +kernel
theorem fc_0_1_2_3_14_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [14]) (14 + 1) 2 = 15 := by
  decide +kernel
theorem fc_0_1_2_3_15_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [15]) (15 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_1_2_3_16_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [16]) (16 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_1_2_3_17_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [17]) (17 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_1_2_3_18_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [18]) (18 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_1_2_3_19_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_2_3_20_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [3]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_2_3_3 : famCnt ((([0] ++ [1]) ++ [2]) ++ [3]) (3 + 1) 3 = 680 := by
  exact (famCnt_succ _ _ _).trans ((asm_4 famCnt ((([0] ++ [1]) ++ [2]) ++ [3]) (3 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_2_3_4_2 fc_0_1_2_3_5_2 fc_0_1_2_3_6_2 fc_0_1_2_3_7_2 fc_0_1_2_3_8_2 fc_0_1_2_3_9_2 fc_0_1_2_3_10_2 fc_0_1_2_3_11_2 fc_0_1_2_3_12_2 fc_0_1_2_3_13_2 fc_0_1_2_3_14_2 fc_0_1_2_3_15_2 fc_0_1_2_3_16_2 fc_0_1_2_3_17_2 fc_0_1_2_3_18_2 fc_0_1_2_3_19_2 fc_0_1_2_3_20_2).trans (by rfl))
theorem fc_0_1_2_4_5_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [5]) (5 + 1) 2 = 104 := by
  decide +kernel
theorem fc_0_1_2_4_6_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [6]) (6 + 1) 2 = 91 := by
  decide +kernel
theorem fc_0_1_2_4_7_2 : famCnt (((([0] ++ [1]) ++ [2]) ++ [4]) ++ [7]) (7 + 1) 2 = 78 := by
  decide +kernel

end CxMin3
