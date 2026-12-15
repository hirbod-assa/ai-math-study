import FcA2_2

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_2_3_14_3 : famCnt ((([0] ++ [2]) ++ [3]) ++ [14]) (14 + 1) 3 = 7 := by
  decide +kernel
theorem fc_0_2_3_15_3 : famCnt ((([0] ++ [2]) ++ [3]) ++ [15]) (15 + 1) 3 = 2 := by
  decide +kernel
theorem fc_0_2_3_16_3 : famCnt ((([0] ++ [2]) ++ [3]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_3_17_3 : famCnt ((([0] ++ [2]) ++ [3]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_3_18_3 : famCnt ((([0] ++ [2]) ++ [3]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_3_19_3 : famCnt ((([0] ++ [2]) ++ [3]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_3_20_3 : famCnt ((([0] ++ [2]) ++ [3]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_3_4 : famCnt (([0] ++ [2]) ++ [3]) (3 + 1) 4 = 1778 := by
  exact (famCnt_succ _ _ _).trans ((asm_4 famCnt (([0] ++ [2]) ++ [3]) (3 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_3_4_3 fc_0_2_3_5_3 fc_0_2_3_6_3 fc_0_2_3_7_3 fc_0_2_3_8_3 fc_0_2_3_9_3 fc_0_2_3_10_3 fc_0_2_3_11_3 fc_0_2_3_12_3 fc_0_2_3_13_3 fc_0_2_3_14_3 fc_0_2_3_15_3 fc_0_2_3_16_3 fc_0_2_3_17_3 fc_0_2_3_18_3 fc_0_2_3_19_3 fc_0_2_3_20_3).trans (by rfl))
theorem fc_0_2_4_5_6_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [6]) (6 + 1) 2 = 77 := by
  decide +kernel
theorem fc_0_2_4_5_7_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [7]) (7 + 1) 2 = 65 := by
  decide +kernel
theorem fc_0_2_4_5_8_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [8]) (8 + 1) 2 = 54 := by
  decide +kernel
theorem fc_0_2_4_5_9_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [9]) (9 + 1) 2 = 44 := by
  decide +kernel
theorem fc_0_2_4_5_10_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [10]) (10 + 1) 2 = 35 := by
  decide +kernel
theorem fc_0_2_4_5_11_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [11]) (11 + 1) 2 = 27 := by
  decide +kernel
theorem fc_0_2_4_5_12_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [12]) (12 + 1) 2 = 20 := by
  decide +kernel
theorem fc_0_2_4_5_13_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [13]) (13 + 1) 2 = 14 := by
  decide +kernel
theorem fc_0_2_4_5_14_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [14]) (14 + 1) 2 = 9 := by
  decide +kernel
theorem fc_0_2_4_5_15_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [15]) (15 + 1) 2 = 5 := by
  decide +kernel
theorem fc_0_2_4_5_16_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [16]) (16 + 1) 2 = 2 := by
  decide +kernel
theorem fc_0_2_4_5_17_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [17]) (17 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_4_5_18_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_4_5_19_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_4_5_20_2 : famCnt (((([0] ++ [2]) ++ [4]) ++ [5]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_4_5_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [5]) (5 + 1) 3 = 352 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt ((([0] ++ [2]) ++ [4]) ++ [5]) (5 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_4_5_6_2 fc_0_2_4_5_7_2 fc_0_2_4_5_8_2 fc_0_2_4_5_9_2 fc_0_2_4_5_10_2 fc_0_2_4_5_11_2 fc_0_2_4_5_12_2 fc_0_2_4_5_13_2 fc_0_2_4_5_14_2 fc_0_2_4_5_15_2 fc_0_2_4_5_16_2 fc_0_2_4_5_17_2 fc_0_2_4_5_18_2 fc_0_2_4_5_19_2 fc_0_2_4_5_20_2).trans (by rfl))
theorem fc_0_2_4_6_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [6]) (6 + 1) 3 = 239 := by
  decide +kernel
theorem fc_0_2_4_7_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [7]) (7 + 1) 3 = 208 := by
  decide +kernel
theorem fc_0_2_4_8_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [8]) (8 + 1) 3 = 134 := by
  decide +kernel
theorem fc_0_2_4_9_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [9]) (9 + 1) 3 = 108 := by
  decide +kernel
theorem fc_0_2_4_10_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [10]) (10 + 1) 3 = 64 := by
  decide +kernel
theorem fc_0_2_4_11_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [11]) (11 + 1) 3 = 45 := by
  decide +kernel
theorem fc_0_2_4_12_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [12]) (12 + 1) 3 = 24 := by
  decide +kernel
theorem fc_0_2_4_13_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [13]) (13 + 1) 3 = 13 := by
  decide +kernel
theorem fc_0_2_4_14_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [14]) (14 + 1) 3 = 5 := by
  decide +kernel
theorem fc_0_2_4_15_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [15]) (15 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_2_4_16_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_4_17_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_4_18_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_4_19_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_4_20_3 : famCnt ((([0] ++ [2]) ++ [4]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_4_4 : famCnt (([0] ++ [2]) ++ [4]) (4 + 1) 4 = 1193 := by
  exact (famCnt_succ _ _ _).trans ((asm_5 famCnt (([0] ++ [2]) ++ [4]) (4 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_4_5_3 fc_0_2_4_6_3 fc_0_2_4_7_3 fc_0_2_4_8_3 fc_0_2_4_9_3 fc_0_2_4_10_3 fc_0_2_4_11_3 fc_0_2_4_12_3 fc_0_2_4_13_3 fc_0_2_4_14_3 fc_0_2_4_15_3 fc_0_2_4_16_3 fc_0_2_4_17_3 fc_0_2_4_18_3 fc_0_2_4_19_3 fc_0_2_4_20_3).trans (by rfl))
theorem fc_0_2_5_6_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [6]) (6 + 1) 3 = 265 := by
  decide +kernel
theorem fc_0_2_5_7_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [7]) (7 + 1) 3 = 200 := by
  decide +kernel
theorem fc_0_2_5_8_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [8]) (8 + 1) 3 = 146 := by
  decide +kernel

end CxMin3
