import FcA3_1

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_3_4_8_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [8]) (8 + 1) 3 = 117 := by
  decide +kernel
theorem fc_0_3_4_9_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [9]) (9 + 1) 3 = 80 := by
  decide +kernel
theorem fc_0_3_4_10_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [10]) (10 + 1) 3 = 51 := by
  decide +kernel
theorem fc_0_3_4_11_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [11]) (11 + 1) 3 = 30 := by
  decide +kernel
theorem fc_0_3_4_12_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [12]) (12 + 1) 3 = 16 := by
  decide +kernel
theorem fc_0_3_4_13_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [13]) (13 + 1) 3 = 7 := by
  decide +kernel
theorem fc_0_3_4_14_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [14]) (14 + 1) 3 = 2 := by
  decide +kernel
theorem fc_0_3_4_15_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_4_16_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_4_17_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_4_18_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_4_19_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_4_20_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_4_4 : famCnt (([0] ++ [3]) ++ [4]) (4 + 1) 4 = 971 := by
  exact (famCnt_succ _ _ _).trans ((asm_5 famCnt (([0] ++ [3]) ++ [4]) (4 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_3_4_5_3 fc_0_3_4_6_3 fc_0_3_4_7_3 fc_0_3_4_8_3 fc_0_3_4_9_3 fc_0_3_4_10_3 fc_0_3_4_11_3 fc_0_3_4_12_3 fc_0_3_4_13_3 fc_0_3_4_14_3 fc_0_3_4_15_3 fc_0_3_4_16_3 fc_0_3_4_17_3 fc_0_3_4_18_3 fc_0_3_4_19_3 fc_0_3_4_20_3).trans (by rfl))
theorem fc_0_3_5_6_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [6]) (6 + 1) 3 = 210 := by
  decide +kernel
theorem fc_0_3_5_7_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [7]) (7 + 1) 3 = 155 := by
  decide +kernel
theorem fc_0_3_5_8_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [8]) (8 + 1) 3 = 110 := by
  decide +kernel
theorem fc_0_3_5_9_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [9]) (9 + 1) 3 = 74 := by
  decide +kernel
theorem fc_0_3_5_10_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [10]) (10 + 1) 3 = 46 := by
  decide +kernel
theorem fc_0_3_5_11_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [11]) (11 + 1) 3 = 26 := by
  decide +kernel
theorem fc_0_3_5_12_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [12]) (12 + 1) 3 = 13 := by
  decide +kernel
theorem fc_0_3_5_13_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [13]) (13 + 1) 3 = 5 := by
  decide +kernel
theorem fc_0_3_5_14_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [14]) (14 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_3_5_15_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_5_16_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_5_17_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_5_18_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_5_19_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_5_20_3 : famCnt ((([0] ++ [3]) ++ [5]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_5_4 : famCnt (([0] ++ [3]) ++ [5]) (5 + 1) 4 = 640 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt (([0] ++ [3]) ++ [5]) (5 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_3_5_6_3 fc_0_3_5_7_3 fc_0_3_5_8_3 fc_0_3_5_9_3 fc_0_3_5_10_3 fc_0_3_5_11_3 fc_0_3_5_12_3 fc_0_3_5_13_3 fc_0_3_5_14_3 fc_0_3_5_15_3 fc_0_3_5_16_3 fc_0_3_5_17_3 fc_0_3_5_18_3 fc_0_3_5_19_3 fc_0_3_5_20_3).trans (by rfl))
theorem fc_0_3_6_7_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [7]) (7 + 1) 3 = 148 := by
  decide +kernel
theorem fc_0_3_6_8_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [8]) (8 + 1) 3 = 104 := by
  decide +kernel
theorem fc_0_3_6_9_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [9]) (9 + 1) 3 = 68 := by
  decide +kernel
theorem fc_0_3_6_10_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [10]) (10 + 1) 3 = 42 := by
  decide +kernel
theorem fc_0_3_6_11_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [11]) (11 + 1) 3 = 23 := by
  decide +kernel
theorem fc_0_3_6_12_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [12]) (12 + 1) 3 = 11 := by
  decide +kernel
theorem fc_0_3_6_13_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [13]) (13 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_3_6_14_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [14]) (14 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_3_6_15_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_6_16_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_6_17_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_6_18_3 : famCnt ((([0] ++ [3]) ++ [6]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel

end CxMin3
