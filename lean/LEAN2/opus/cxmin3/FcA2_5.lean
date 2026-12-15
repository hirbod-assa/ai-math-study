import FcA2_4

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_2_8_10_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [10]) (10 + 1) 3 = 53 := by
  decide +kernel
theorem fc_0_2_8_11_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [11]) (11 + 1) 3 = 35 := by
  decide +kernel
theorem fc_0_2_8_12_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [12]) (12 + 1) 3 = 19 := by
  decide +kernel
theorem fc_0_2_8_13_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [13]) (13 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_2_8_14_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [14]) (14 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_2_8_15_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [15]) (15 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_2_8_16_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_8_17_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_8_18_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_8_19_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_8_20_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_8_4 : famCnt (([0] ++ [2]) ++ [8]) (8 + 1) 4 = 212 := by
  exact (famCnt_succ _ _ _).trans ((asm_9 famCnt (([0] ++ [2]) ++ [8]) (8 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_8_9_3 fc_0_2_8_10_3 fc_0_2_8_11_3 fc_0_2_8_12_3 fc_0_2_8_13_3 fc_0_2_8_14_3 fc_0_2_8_15_3 fc_0_2_8_16_3 fc_0_2_8_17_3 fc_0_2_8_18_3 fc_0_2_8_19_3 fc_0_2_8_20_3).trans (by rfl))
theorem fc_0_2_9_4 : famCnt (([0] ++ [2]) ++ [9]) (9 + 1) 4 = 127 := by
  decide +kernel
theorem fc_0_2_10_4 : famCnt (([0] ++ [2]) ++ [10]) (10 + 1) 4 = 69 := by
  decide +kernel
theorem fc_0_2_11_4 : famCnt (([0] ++ [2]) ++ [11]) (11 + 1) 4 = 35 := by
  decide +kernel
theorem fc_0_2_12_4 : famCnt (([0] ++ [2]) ++ [12]) (12 + 1) 4 = 15 := by
  decide +kernel
theorem fc_0_2_13_4 : famCnt (([0] ++ [2]) ++ [13]) (13 + 1) 4 = 5 := by
  decide +kernel
theorem fc_0_2_14_4 : famCnt (([0] ++ [2]) ++ [14]) (14 + 1) 4 = 1 := by
  decide +kernel
theorem fc_0_2_15_4 : famCnt (([0] ++ [2]) ++ [15]) (15 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_2_16_4 : famCnt (([0] ++ [2]) ++ [16]) (16 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_2_17_4 : famCnt (([0] ++ [2]) ++ [17]) (17 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_2_18_4 : famCnt (([0] ++ [2]) ++ [18]) (18 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_2_19_4 : famCnt (([0] ++ [2]) ++ [19]) (19 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_2_20_4 : famCnt (([0] ++ [2]) ++ [20]) (20 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_2_5 : famCnt ([0] ++ [2]) (2 + 1) 5 = 5198 := by
  exact (famCnt_succ _ _ _).trans ((asm_3 famCnt ([0] ++ [2]) (2 + 1) 4 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_3_4 fc_0_2_4_4 fc_0_2_5_4 fc_0_2_6_4 fc_0_2_7_4 fc_0_2_8_4 fc_0_2_9_4 fc_0_2_10_4 fc_0_2_11_4 fc_0_2_12_4 fc_0_2_13_4 fc_0_2_14_4 fc_0_2_15_4 fc_0_2_16_4 fc_0_2_17_4 fc_0_2_18_4 fc_0_2_19_4 fc_0_2_20_4).trans (by rfl))

end CxMin3
