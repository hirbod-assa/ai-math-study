import FcBase

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_2_3_2 : famCnt (([0] ++ [2]) ++ [3]) (3 + 1) 2 = 120 := by
  decide +kernel
theorem fc_0_2_4_2 : famCnt (([0] ++ [2]) ++ [4]) (4 + 1) 2 = 76 := by
  decide +kernel
theorem fc_0_2_5_2 : famCnt (([0] ++ [2]) ++ [5]) (5 + 1) 2 = 89 := by
  decide +kernel
theorem fc_0_2_6_2 : famCnt (([0] ++ [2]) ++ [6]) (6 + 1) 2 = 55 := by
  decide +kernel
theorem fc_0_2_7_2 : famCnt (([0] ++ [2]) ++ [7]) (7 + 1) 2 = 62 := by
  decide +kernel
theorem fc_0_2_8_2 : famCnt (([0] ++ [2]) ++ [8]) (8 + 1) 2 = 37 := by
  decide +kernel
theorem fc_0_2_9_2 : famCnt (([0] ++ [2]) ++ [9]) (9 + 1) 2 = 39 := by
  decide +kernel
theorem fc_0_2_10_2 : famCnt (([0] ++ [2]) ++ [10]) (10 + 1) 2 = 22 := by
  decide +kernel
theorem fc_0_2_11_2 : famCnt (([0] ++ [2]) ++ [11]) (11 + 1) 2 = 21 := by
  decide +kernel
theorem fc_0_2_12_2 : famCnt (([0] ++ [2]) ++ [12]) (12 + 1) 2 = 12 := by
  decide +kernel
theorem fc_0_2_13_2 : famCnt (([0] ++ [2]) ++ [13]) (13 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_2_14_2 : famCnt (([0] ++ [2]) ++ [14]) (14 + 1) 2 = 5 := by
  decide +kernel
theorem fc_0_2_15_2 : famCnt (([0] ++ [2]) ++ [15]) (15 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_2_16_2 : famCnt (([0] ++ [2]) ++ [16]) (16 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_2_17_2 : famCnt (([0] ++ [2]) ++ [17]) (17 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_18_2 : famCnt (([0] ++ [2]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_19_2 : famCnt (([0] ++ [2]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_20_2 : famCnt (([0] ++ [2]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_3 : famCnt ([0] ++ [2]) (2 + 1) 3 = 552 := by
  exact (famCnt_succ _ _ _).trans ((asm_3 famCnt ([0] ++ [2]) (2 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_3_2 fc_0_2_4_2 fc_0_2_5_2 fc_0_2_6_2 fc_0_2_7_2 fc_0_2_8_2 fc_0_2_9_2 fc_0_2_10_2 fc_0_2_11_2 fc_0_2_12_2 fc_0_2_13_2 fc_0_2_14_2 fc_0_2_15_2 fc_0_2_16_2 fc_0_2_17_2 fc_0_2_18_2 fc_0_2_19_2 fc_0_2_20_2).trans (by rfl))
theorem fc_0_2_3_4_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [4]) (4 + 1) 2 = 105 := by
  decide +kernel
theorem fc_0_2_3_5_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [5]) (5 + 1) 2 = 91 := by
  decide +kernel
theorem fc_0_2_3_6_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [6]) (6 + 1) 2 = 78 := by
  decide +kernel
theorem fc_0_2_3_7_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [7]) (7 + 1) 2 = 66 := by
  decide +kernel
theorem fc_0_2_3_8_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [8]) (8 + 1) 2 = 55 := by
  decide +kernel
theorem fc_0_2_3_9_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [9]) (9 + 1) 2 = 45 := by
  decide +kernel
theorem fc_0_2_3_10_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [10]) (10 + 1) 2 = 36 := by
  decide +kernel
theorem fc_0_2_3_11_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [11]) (11 + 1) 2 = 28 := by
  decide +kernel
theorem fc_0_2_3_12_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [12]) (12 + 1) 2 = 21 := by
  decide +kernel
theorem fc_0_2_3_13_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [13]) (13 + 1) 2 = 15 := by
  decide +kernel
theorem fc_0_2_3_14_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [14]) (14 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_2_3_15_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [15]) (15 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_2_3_16_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [16]) (16 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_2_3_17_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [17]) (17 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_2_3_18_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_3_19_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_3_20_2 : famCnt ((([0] ++ [2]) ++ [3]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_2_3_3 : famCnt (([0] ++ [2]) ++ [3]) (3 + 1) 3 = 560 := by
  exact (famCnt_succ _ _ _).trans ((asm_4 famCnt (([0] ++ [2]) ++ [3]) (3 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_3_4_2 fc_0_2_3_5_2 fc_0_2_3_6_2 fc_0_2_3_7_2 fc_0_2_3_8_2 fc_0_2_3_9_2 fc_0_2_3_10_2 fc_0_2_3_11_2 fc_0_2_3_12_2 fc_0_2_3_13_2 fc_0_2_3_14_2 fc_0_2_3_15_2 fc_0_2_3_16_2 fc_0_2_3_17_2 fc_0_2_3_18_2 fc_0_2_3_19_2 fc_0_2_3_20_2).trans (by rfl))
theorem fc_0_2_4_5_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [5]) (5 + 1) 2 = 90 := by
  decide +kernel
theorem fc_0_2_4_6_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [6]) (6 + 1) 2 = 56 := by
  decide +kernel
theorem fc_0_2_4_7_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [7]) (7 + 1) 2 = 65 := by
  decide +kernel
theorem fc_0_2_4_8_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [8]) (8 + 1) 2 = 39 := by
  decide +kernel
theorem fc_0_2_4_9_2 : famCnt ((([0] ++ [2]) ++ [4]) ++ [9]) (9 + 1) 2 = 44 := by
  decide +kernel

end CxMin3
