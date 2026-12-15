import FcA1_5

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_1_5_7_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [7]) (7 + 1) 3 = 255 := by
  decide +kernel
theorem fc_0_1_5_8_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [8]) (8 + 1) 3 = 191 := by
  decide +kernel
theorem fc_0_1_5_9_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [9]) (9 + 1) 3 = 138 := by
  decide +kernel
theorem fc_0_1_5_10_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [10]) (10 + 1) 3 = 95 := by
  decide +kernel
theorem fc_0_1_5_11_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [11]) (11 + 1) 3 = 62 := by
  decide +kernel
theorem fc_0_1_5_12_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [12]) (12 + 1) 3 = 38 := by
  decide +kernel
theorem fc_0_1_5_13_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [13]) (13 + 1) 3 = 21 := by
  decide +kernel
theorem fc_0_1_5_14_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [14]) (14 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_1_5_15_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [15]) (15 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_1_5_16_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [16]) (16 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_1_5_17_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_5_18_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_5_19_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_5_20_3 : famCnt ((([0] ++ [1]) ++ [5]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_5_4 : famCnt (([0] ++ [1]) ++ [5]) (5 + 1) 4 = 1146 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt (([0] ++ [1]) ++ [5]) (5 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_5_6_3 fc_0_1_5_7_3 fc_0_1_5_8_3 fc_0_1_5_9_3 fc_0_1_5_10_3 fc_0_1_5_11_3 fc_0_1_5_12_3 fc_0_1_5_13_3 fc_0_1_5_14_3 fc_0_1_5_15_3 fc_0_1_5_16_3 fc_0_1_5_17_3 fc_0_1_5_18_3 fc_0_1_5_19_3 fc_0_1_5_20_3).trans (by rfl))
theorem fc_0_1_6_7_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [7]) (7 + 1) 3 = 248 := by
  decide +kernel
theorem fc_0_1_6_8_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [8]) (8 + 1) 3 = 185 := by
  decide +kernel
theorem fc_0_1_6_9_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [9]) (9 + 1) 3 = 133 := by
  decide +kernel
theorem fc_0_1_6_10_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [10]) (10 + 1) 3 = 91 := by
  decide +kernel
theorem fc_0_1_6_11_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [11]) (11 + 1) 3 = 59 := by
  decide +kernel
theorem fc_0_1_6_12_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [12]) (12 + 1) 3 = 36 := by
  decide +kernel
theorem fc_0_1_6_13_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [13]) (13 + 1) 3 = 20 := by
  decide +kernel
theorem fc_0_1_6_14_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [14]) (14 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_1_6_15_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [15]) (15 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_1_6_16_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [16]) (16 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_1_6_17_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_6_18_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_6_19_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_6_20_3 : famCnt ((([0] ++ [1]) ++ [6]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_6_4 : famCnt (([0] ++ [1]) ++ [6]) (6 + 1) 4 = 787 := by
  exact (famCnt_succ _ _ _).trans ((asm_7 famCnt (([0] ++ [1]) ++ [6]) (6 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_6_7_3 fc_0_1_6_8_3 fc_0_1_6_9_3 fc_0_1_6_10_3 fc_0_1_6_11_3 fc_0_1_6_12_3 fc_0_1_6_13_3 fc_0_1_6_14_3 fc_0_1_6_15_3 fc_0_1_6_16_3 fc_0_1_6_17_3 fc_0_1_6_18_3 fc_0_1_6_19_3 fc_0_1_6_20_3).trans (by rfl))
theorem fc_0_1_7_8_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [8]) (8 + 1) 3 = 180 := by
  decide +kernel
theorem fc_0_1_7_9_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [9]) (9 + 1) 3 = 129 := by
  decide +kernel
theorem fc_0_1_7_10_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [10]) (10 + 1) 3 = 88 := by
  decide +kernel
theorem fc_0_1_7_11_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [11]) (11 + 1) 3 = 57 := by
  decide +kernel
theorem fc_0_1_7_12_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [12]) (12 + 1) 3 = 35 := by
  decide +kernel
theorem fc_0_1_7_13_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [13]) (13 + 1) 3 = 20 := by
  decide +kernel
theorem fc_0_1_7_14_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [14]) (14 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_1_7_15_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [15]) (15 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_1_7_16_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [16]) (16 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_1_7_17_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_7_18_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_1_7_19_3 : famCnt ((([0] ++ [1]) ++ [7]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel

end CxMin3
