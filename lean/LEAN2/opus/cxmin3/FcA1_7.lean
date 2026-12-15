import FcA1_6

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_1_7_20_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_7_4 : famCnt (([0] ++ [1]) ++ [7]) (7 + 1) 4 = 524 := by
  exact (famCnt_succ _ _ _).trans ((asm_8 famCnt (([0] ++ [1]) ++ [7]) (7 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_7_8_3 fc_0_1_7_9_3 fc_0_1_7_10_3 fc_0_1_7_11_3 fc_0_1_7_12_3 fc_0_1_7_13_3 fc_0_1_7_14_3 fc_0_1_7_15_3 fc_0_1_7_16_3 fc_0_1_7_17_3 fc_0_1_7_18_3 fc_0_1_7_19_3 fc_0_1_7_20_3).trans (by rfl))
theorem fc_0_1_8_9_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [9]) (9 + 1) 3 = 126 := by
  decide +kernel
theorem fc_0_1_8_10_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [10]) (10 + 1) 3 = 86 := by
  decide +kernel
theorem fc_0_1_8_11_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [11]) (11 + 1) 3 = 56 := by
  decide +kernel
theorem fc_0_1_8_12_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [12]) (12 + 1) 3 = 35 := by
  decide +kernel
theorem fc_0_1_8_13_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [13]) (13 + 1) 3 = 20 := by
  decide +kernel
theorem fc_0_1_8_14_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [14]) (14 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_1_8_15_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [15]) (15 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_1_8_16_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [16]) (16 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_1_8_17_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_8_18_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_8_19_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_8_20_3 : famCnt ((([0] ++ [1]) ++ [8]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_8_4 : famCnt (([0] ++ [1]) ++ [8]) (8 + 1) 4 = 338 := by
  exact (famCnt_succ _ _ _).trans ((asm_9 famCnt (([0] ++ [1]) ++ [8]) (8 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_8_9_3 fc_0_1_8_10_3 fc_0_1_8_11_3 fc_0_1_8_12_3 fc_0_1_8_13_3 fc_0_1_8_14_3 fc_0_1_8_15_3 fc_0_1_8_16_3 fc_0_1_8_17_3 fc_0_1_8_18_3 fc_0_1_8_19_3 fc_0_1_8_20_3).trans (by rfl))
theorem fc_0_1_9_4 : famCnt (([0] ++ [1]) ++ [9]) (9 + 1) 4 = 211 := by
  decide +kernel
theorem fc_0_1_10_4 : famCnt (([0] ++ [1]) ++ [10]) (10 + 1) 4 = 126 := by
  decide +kernel
theorem fc_0_1_11_4 : famCnt (([0] ++ [1]) ++ [11]) (11 + 1) 4 = 70 := by
  decide +kernel
theorem fc_0_1_12_4 : famCnt (([0] ++ [1]) ++ [12]) (12 + 1) 4 = 35 := by
  decide +kernel
theorem fc_0_1_13_4 : famCnt (([0] ++ [1]) ++ [13]) (13 + 1) 4 = 15 := by
  decide +kernel
theorem fc_0_1_14_4 : famCnt (([0] ++ [1]) ++ [14]) (14 + 1) 4 = 5 := by
  decide +kernel
theorem fc_0_1_15_4 : famCnt (([0] ++ [1]) ++ [15]) (15 + 1) 4 = 1 := by
  decide +kernel
theorem fc_0_1_16_4 : famCnt (([0] ++ [1]) ++ [16]) (16 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_1_17_4 : famCnt (([0] ++ [1]) ++ [17]) (17 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_1_18_4 : famCnt (([0] ++ [1]) ++ [18]) (18 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_1_19_4 : famCnt (([0] ++ [1]) ++ [19]) (19 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_1_20_4 : famCnt (([0] ++ [1]) ++ [20]) (20 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_1_5 : famCnt ([0] ++ [1]) (1 + 1) 5 = 10116 := by
  exact (famCnt_succ _ _ _).trans ((asm_2 famCnt ([0] ++ [1]) (1 + 1) 4 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_2_4 fc_0_1_3_4 fc_0_1_4_4 fc_0_1_5_4 fc_0_1_6_4 fc_0_1_7_4 fc_0_1_8_4 fc_0_1_9_4 fc_0_1_10_4 fc_0_1_11_4 fc_0_1_12_4 fc_0_1_13_4 fc_0_1_14_4 fc_0_1_15_4 fc_0_1_16_4 fc_0_1_17_4 fc_0_1_18_4 fc_0_1_19_4 fc_0_1_20_4).trans (by rfl))

end CxMin3
