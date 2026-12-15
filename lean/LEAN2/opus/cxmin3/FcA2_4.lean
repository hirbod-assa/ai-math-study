import FcA2_3

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_2_5_9_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [9]) (9 + 1) 3 = 102 := by
  decide +kernel
theorem fc_0_2_5_10_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [10]) (10 + 1) 3 = 67 := by
  decide +kernel
theorem fc_0_2_5_11_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [11]) (11 + 1) 3 = 41 := by
  decide +kernel
theorem fc_0_2_5_12_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [12]) (12 + 1) 3 = 23 := by
  decide +kernel
theorem fc_0_2_5_13_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [13]) (13 + 1) 3 = 11 := by
  decide +kernel
theorem fc_0_2_5_14_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [14]) (14 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_2_5_15_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [15]) (15 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_2_5_16_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_5_17_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_5_18_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_5_19_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_5_20_3 : famCnt ((([0] ++ [2]) ++ [5]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_5_4 : famCnt (([0] ++ [2]) ++ [5]) (5 + 1) 4 = 860 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt (([0] ++ [2]) ++ [5]) (5 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_5_6_3 fc_0_2_5_7_3 fc_0_2_5_8_3 fc_0_2_5_9_3 fc_0_2_5_10_3 fc_0_2_5_11_3 fc_0_2_5_12_3 fc_0_2_5_13_3 fc_0_2_5_14_3 fc_0_2_5_15_3 fc_0_2_5_16_3 fc_0_2_5_17_3 fc_0_2_5_18_3 fc_0_2_5_19_3 fc_0_2_5_20_3).trans (by rfl))
theorem fc_0_2_6_7_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [7]) (7 + 1) 3 = 193 := by
  decide +kernel
theorem fc_0_2_6_8_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [8]) (8 + 1) 3 = 124 := by
  decide +kernel
theorem fc_0_2_6_9_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [9]) (9 + 1) 3 = 97 := by
  decide +kernel
theorem fc_0_2_6_10_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [10]) (10 + 1) 3 = 57 := by
  decide +kernel
theorem fc_0_2_6_11_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [11]) (11 + 1) 3 = 38 := by
  decide +kernel
theorem fc_0_2_6_12_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [12]) (12 + 1) 3 = 20 := by
  decide +kernel
theorem fc_0_2_6_13_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [13]) (13 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_2_6_14_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [14]) (14 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_2_6_15_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [15]) (15 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_2_6_16_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_6_17_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_6_18_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_6_19_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_6_20_3 : famCnt ((([0] ++ [2]) ++ [6]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_6_4 : famCnt (([0] ++ [2]) ++ [6]) (6 + 1) 4 = 544 := by
  exact (famCnt_succ _ _ _).trans ((asm_7 famCnt (([0] ++ [2]) ++ [6]) (6 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_6_7_3 fc_0_2_6_8_3 fc_0_2_6_9_3 fc_0_2_6_10_3 fc_0_2_6_11_3 fc_0_2_6_12_3 fc_0_2_6_13_3 fc_0_2_6_14_3 fc_0_2_6_15_3 fc_0_2_6_16_3 fc_0_2_6_17_3 fc_0_2_6_18_3 fc_0_2_6_19_3 fc_0_2_6_20_3).trans (by rfl))
theorem fc_0_2_7_8_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [8]) (8 + 1) 3 = 135 := by
  decide +kernel
theorem fc_0_2_7_9_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [9]) (9 + 1) 3 = 93 := by
  decide +kernel
theorem fc_0_2_7_10_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [10]) (10 + 1) 3 = 60 := by
  decide +kernel
theorem fc_0_2_7_11_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [11]) (11 + 1) 3 = 36 := by
  decide +kernel
theorem fc_0_2_7_12_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [12]) (12 + 1) 3 = 20 := by
  decide +kernel
theorem fc_0_2_7_13_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [13]) (13 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_2_7_14_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [14]) (14 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_2_7_15_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [15]) (15 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_2_7_16_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_7_17_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_7_18_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_7_19_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_7_20_3 : famCnt ((([0] ++ [2]) ++ [7]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_2_7_4 : famCnt (([0] ++ [2]) ++ [7]) (7 + 1) 4 = 359 := by
  exact (famCnt_succ _ _ _).trans ((asm_8 famCnt (([0] ++ [2]) ++ [7]) (7 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_2_7_8_3 fc_0_2_7_9_3 fc_0_2_7_10_3 fc_0_2_7_11_3 fc_0_2_7_12_3 fc_0_2_7_13_3 fc_0_2_7_14_3 fc_0_2_7_15_3 fc_0_2_7_16_3 fc_0_2_7_17_3 fc_0_2_7_18_3 fc_0_2_7_19_3 fc_0_2_7_20_3).trans (by rfl))
theorem fc_0_2_8_9_3 : famCnt ((([0] ++ [2]) ++ [8]) ++ [9]) (9 + 1) 3 = 90 := by
  decide +kernel

end CxMin3
