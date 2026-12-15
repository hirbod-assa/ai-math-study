import FcA2_0

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_2_4_10_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [10]) (10 + 1) 2 = 25 := by
  decide +kernel
theorem fc_0_2_4_11_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [11]) (11 + 1) 2 = 27 := by
  decide +kernel
theorem fc_0_2_4_12_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [12]) (12 + 1) 2 = 14 := by
  decide +kernel
theorem fc_0_2_4_13_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [13]) (13 + 1) 2 = 14 := by
  decide +kernel
theorem fc_0_2_4_14_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [14]) (14 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_2_4_15_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [15]) (15 + 1) 2 = 5 := by
  decide +kernel
theorem fc_0_2_4_16_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [16]) (16 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_2_4_17_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [17]) (17 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_4_18_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_4_19_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_4_20_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_4_3 : famCnt (([0] ++ [2]) ++ [4]) (4 + 1) 3 = 386 := by
  exact (famCnt_succ _ _ _).trans ((asm_5 famCnt (([0] ++ [2]) ++ [4]) (4 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_4_5_2 fc_0_2_4_6_2 fc_0_2_4_7_2 fc_0_2_4_8_2 fc_0_2_4_9_2 fc_0_2_4_10_2 fc_0_2_4_11_2 fc_0_2_4_12_2 fc_0_2_4_13_2 fc_0_2_4_14_2 fc_0_2_4_15_2 fc_0_2_4_16_2 fc_0_2_4_17_2 fc_0_2_4_18_2 fc_0_2_4_19_2 fc_0_2_4_20_2).trans (by rfl))
theorem fc_0_2_5_6_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [6]) (6 + 1) 2 = 76 := by
  decide +kernel
theorem fc_0_2_5_7_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [7]) (7 + 1) 2 = 64 := by
  decide +kernel
theorem fc_0_2_5_8_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [8]) (8 + 1) 2 = 53 := by
  decide +kernel
theorem fc_0_2_5_9_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [9]) (9 + 1) 2 = 43 := by
  decide +kernel
theorem fc_0_2_5_10_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [10]) (10 + 1) 2 = 34 := by
  decide +kernel
theorem fc_0_2_5_11_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [11]) (11 + 1) 2 = 26 := by
  decide +kernel
theorem fc_0_2_5_12_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [12]) (12 + 1) 2 = 19 := by
  decide +kernel
theorem fc_0_2_5_13_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [13]) (13 + 1) 2 = 13 := by
  decide +kernel
theorem fc_0_2_5_14_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [14]) (14 + 1) 2 = 8 := by
  decide +kernel
theorem fc_0_2_5_15_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [15]) (15 + 1) 2 = 4 := by
  decide +kernel
theorem fc_0_2_5_16_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [16]) (16 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_2_5_17_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [17]) (17 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_5_18_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_5_19_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_5_20_2 : famCnt ((([0] ++ [2]) ++ [5]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_5_3 : famCnt (([0] ++ [2]) ++ [5]) (5 + 1) 3 = 341 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt (([0] ++ [2]) ++ [5]) (5 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_5_6_2 fc_0_2_5_7_2 fc_0_2_5_8_2 fc_0_2_5_9_2 fc_0_2_5_10_2 fc_0_2_5_11_2 fc_0_2_5_12_2 fc_0_2_5_13_2 fc_0_2_5_14_2 fc_0_2_5_15_2 fc_0_2_5_16_2 fc_0_2_5_17_2 fc_0_2_5_18_2 fc_0_2_5_19_2 fc_0_2_5_20_2).trans (by rfl))
theorem fc_0_2_6_3 : famCnt (([0] ++ [2]) ++ [6]) (6 + 1) 3 = 226 := by
  decide +kernel
theorem fc_0_2_7_3 : famCnt (([0] ++ [2]) ++ [7]) (7 + 1) 3 = 186 := by
  decide +kernel
theorem fc_0_2_8_3 : famCnt (([0] ++ [2]) ++ [8]) (8 + 1) 3 = 117 := by
  decide +kernel
theorem fc_0_2_9_3 : famCnt (([0] ++ [2]) ++ [9]) (9 + 1) 3 = 87 := by
  decide +kernel
theorem fc_0_2_10_3 : famCnt (([0] ++ [2]) ++ [10]) (10 + 1) 3 = 52 := by
  decide +kernel
theorem fc_0_2_11_3 : famCnt (([0] ++ [2]) ++ [11]) (11 + 1) 3 = 35 := by
  decide +kernel
theorem fc_0_2_12_3 : famCnt (([0] ++ [2]) ++ [12]) (12 + 1) 3 = 19 := by
  decide +kernel
theorem fc_0_2_13_3 : famCnt (([0] ++ [2]) ++ [13]) (13 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_2_14_3 : famCnt (([0] ++ [2]) ++ [14]) (14 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_2_15_3 : famCnt (([0] ++ [2]) ++ [15]) (15 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_2_16_3 : famCnt (([0] ++ [2]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_17_3 : famCnt (([0] ++ [2]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_18_3 : famCnt (([0] ++ [2]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_19_3 : famCnt (([0] ++ [2]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel

end CxMin3
