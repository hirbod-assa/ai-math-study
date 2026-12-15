import FcA1_0

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_1_3_7_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [7]) (7 + 1) 2 = 77 := by
  decide +kernel
theorem fc_0_1_3_8_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [8]) (8 + 1) 2 = 65 := by
  decide +kernel
theorem fc_0_1_3_9_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [9]) (9 + 1) 2 = 54 := by
  decide +kernel
theorem fc_0_1_3_10_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [10]) (10 + 1) 2 = 44 := by
  decide +kernel
theorem fc_0_1_3_11_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [11]) (11 + 1) 2 = 35 := by
  decide +kernel
theorem fc_0_1_3_12_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [12]) (12 + 1) 2 = 27 := by
  decide +kernel
theorem fc_0_1_3_13_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [13]) (13 + 1) 2 = 20 := by
  decide +kernel
theorem fc_0_1_3_14_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [14]) (14 + 1) 2 = 14 := by
  decide +kernel
theorem fc_0_1_3_15_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [15]) (15 + 1) 2 = 9 := by
  decide +kernel
theorem fc_0_1_3_16_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [16]) (16 + 1) 2 = 5 := by
  decide +kernel
theorem fc_0_1_3_17_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [17]) (17 + 1) 2 = 2 := by
  decide +kernel
theorem fc_0_1_3_18_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_3_19_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_3_20_2 : famCnt ((([0] ++ [1]) ++ [3]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_3_3 : famCnt (([0] ++ [1]) ++ [3]) (3 + 1) 3 = 665 := by
  exact (famCnt_succ _ _ _).trans ((asm_4 famCnt (([0] ++ [1]) ++ [3]) (3 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_3_4_2 fc_0_1_3_5_2 fc_0_1_3_6_2 fc_0_1_3_7_2 fc_0_1_3_8_2 fc_0_1_3_9_2 fc_0_1_3_10_2 fc_0_1_3_11_2 fc_0_1_3_12_2 fc_0_1_3_13_2 fc_0_1_3_14_2 fc_0_1_3_15_2 fc_0_1_3_16_2 fc_0_1_3_17_2 fc_0_1_3_18_2 fc_0_1_3_19_2 fc_0_1_3_20_2).trans (by rfl))
theorem fc_0_1_4_5_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [5]) (5 + 1) 2 = 103 := by
  decide +kernel
theorem fc_0_1_4_6_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [6]) (6 + 1) 2 = 89 := by
  decide +kernel
theorem fc_0_1_4_7_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [7]) (7 + 1) 2 = 76 := by
  decide +kernel
theorem fc_0_1_4_8_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [8]) (8 + 1) 2 = 64 := by
  decide +kernel
theorem fc_0_1_4_9_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [9]) (9 + 1) 2 = 53 := by
  decide +kernel
theorem fc_0_1_4_10_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [10]) (10 + 1) 2 = 43 := by
  decide +kernel
theorem fc_0_1_4_11_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [11]) (11 + 1) 2 = 34 := by
  decide +kernel
theorem fc_0_1_4_12_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [12]) (12 + 1) 2 = 26 := by
  decide +kernel
theorem fc_0_1_4_13_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [13]) (13 + 1) 2 = 19 := by
  decide +kernel
theorem fc_0_1_4_14_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [14]) (14 + 1) 2 = 13 := by
  decide +kernel
theorem fc_0_1_4_15_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [15]) (15 + 1) 2 = 8 := by
  decide +kernel
theorem fc_0_1_4_16_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [16]) (16 + 1) 2 = 4 := by
  decide +kernel
theorem fc_0_1_4_17_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [17]) (17 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_1_4_18_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_4_19_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_4_20_2 : famCnt ((([0] ++ [1]) ++ [4]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_1_4_3 : famCnt (([0] ++ [1]) ++ [4]) (4 + 1) 3 = 533 := by
  exact (famCnt_succ _ _ _).trans ((asm_5 famCnt (([0] ++ [1]) ++ [4]) (4 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_4_5_2 fc_0_1_4_6_2 fc_0_1_4_7_2 fc_0_1_4_8_2 fc_0_1_4_9_2 fc_0_1_4_10_2 fc_0_1_4_11_2 fc_0_1_4_12_2 fc_0_1_4_13_2 fc_0_1_4_14_2 fc_0_1_4_15_2 fc_0_1_4_16_2 fc_0_1_4_17_2 fc_0_1_4_18_2 fc_0_1_4_19_2 fc_0_1_4_20_2).trans (by rfl))
theorem fc_0_1_5_6_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [6]) (6 + 1) 2 = 88 := by
  decide +kernel
theorem fc_0_1_5_7_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [7]) (7 + 1) 2 = 75 := by
  decide +kernel
theorem fc_0_1_5_8_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [8]) (8 + 1) 2 = 63 := by
  decide +kernel
theorem fc_0_1_5_9_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [9]) (9 + 1) 2 = 52 := by
  decide +kernel
theorem fc_0_1_5_10_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [10]) (10 + 1) 2 = 42 := by
  decide +kernel
theorem fc_0_1_5_11_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [11]) (11 + 1) 2 = 33 := by
  decide +kernel
theorem fc_0_1_5_12_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [12]) (12 + 1) 2 = 25 := by
  decide +kernel
theorem fc_0_1_5_13_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [13]) (13 + 1) 2 = 18 := by
  decide +kernel
theorem fc_0_1_5_14_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [14]) (14 + 1) 2 = 12 := by
  decide +kernel
theorem fc_0_1_5_15_2 : famCnt ((([0] ++ [1]) ++ [5]) ++ [15]) (15 + 1) 2 = 7 := by
  decide +kernel

end CxMin3
