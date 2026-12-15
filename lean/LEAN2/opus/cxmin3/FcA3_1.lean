import FcA3_0

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_3_5_13_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [13]) (13 + 1) 2 = 9 := by
  decide +kernel
theorem fc_0_3_5_14_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [14]) (14 + 1) 2 = 5 := by
  decide +kernel
theorem fc_0_3_5_15_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [15]) (15 + 1) 2 = 2 := by
  decide +kernel
theorem fc_0_3_5_16_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [16]) (16 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_5_17_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [17]) (17 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_5_18_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_5_19_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_5_20_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_5_3 : famCnt (([0] ++ [3]) ++ [5]) (5 + 1) 3 = 275 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt (([0] ++ [3]) ++ [5]) (5 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_3_5_6_2 fc_0_3_5_7_2 fc_0_3_5_8_2 fc_0_3_5_9_2 fc_0_3_5_10_2 fc_0_3_5_11_2 fc_0_3_5_12_2 fc_0_3_5_13_2 fc_0_3_5_14_2 fc_0_3_5_15_2 fc_0_3_5_16_2 fc_0_3_5_17_2 fc_0_3_5_18_2 fc_0_3_5_19_2 fc_0_3_5_20_2).trans (by rfl))
theorem fc_0_3_6_3 : famCnt (([0] ++ [3]) ++ [6]) (6 + 1) 3 = 197 := by
  decide +kernel
theorem fc_0_3_7_3 : famCnt (([0] ++ [3]) ++ [7]) (7 + 1) 3 = 141 := by
  decide +kernel
theorem fc_0_3_8_3 : famCnt (([0] ++ [3]) ++ [8]) (8 + 1) 3 = 94 := by
  decide +kernel
theorem fc_0_3_9_3 : famCnt (([0] ++ [3]) ++ [9]) (9 + 1) 3 = 59 := by
  decide +kernel
theorem fc_0_3_10_3 : famCnt (([0] ++ [3]) ++ [10]) (10 + 1) 3 = 35 := by
  decide +kernel
theorem fc_0_3_11_3 : famCnt (([0] ++ [3]) ++ [11]) (11 + 1) 3 = 20 := by
  decide +kernel
theorem fc_0_3_12_3 : famCnt (([0] ++ [3]) ++ [12]) (12 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_3_13_3 : famCnt (([0] ++ [3]) ++ [13]) (13 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_3_14_3 : famCnt (([0] ++ [3]) ++ [14]) (14 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_3_15_3 : famCnt (([0] ++ [3]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_16_3 : famCnt (([0] ++ [3]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_17_3 : famCnt (([0] ++ [3]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_18_3 : famCnt (([0] ++ [3]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_19_3 : famCnt (([0] ++ [3]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_20_3 : famCnt (([0] ++ [3]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_3_4 : famCnt ([0] ++ [3]) (3 + 1) 4 = 1200 := by
  exact (famCnt_succ _ _ _).trans ((asm_4 famCnt ([0] ++ [3]) (3 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_3_4_3 fc_0_3_5_3 fc_0_3_6_3 fc_0_3_7_3 fc_0_3_8_3 fc_0_3_9_3 fc_0_3_10_3 fc_0_3_11_3 fc_0_3_12_3 fc_0_3_13_3 fc_0_3_14_3 fc_0_3_15_3 fc_0_3_16_3 fc_0_3_17_3 fc_0_3_18_3 fc_0_3_19_3 fc_0_3_20_3).trans (by rfl))
theorem fc_0_3_4_5_6_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [6]) (6 + 1) 2 = 66 := by
  decide +kernel
theorem fc_0_3_4_5_7_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [7]) (7 + 1) 2 = 55 := by
  decide +kernel
theorem fc_0_3_4_5_8_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [8]) (8 + 1) 2 = 45 := by
  decide +kernel
theorem fc_0_3_4_5_9_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [9]) (9 + 1) 2 = 36 := by
  decide +kernel
theorem fc_0_3_4_5_10_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [10]) (10 + 1) 2 = 28 := by
  decide +kernel
theorem fc_0_3_4_5_11_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [11]) (11 + 1) 2 = 21 := by
  decide +kernel
theorem fc_0_3_4_5_12_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [12]) (12 + 1) 2 = 15 := by
  decide +kernel
theorem fc_0_3_4_5_13_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [13]) (13 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_3_4_5_14_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [14]) (14 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_3_4_5_15_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [15]) (15 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_3_4_5_16_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [16]) (16 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_3_4_5_17_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [17]) (17 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_4_5_18_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_4_5_19_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_4_5_20_2 : famCnt (((([0] ++ [3]) ++ [4]) ++ [5]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_4_5_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [5]) (5 + 1) 3 = 286 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt ((([0] ++ [3]) ++ [4]) ++ [5]) (5 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_3_4_5_6_2 fc_0_3_4_5_7_2 fc_0_3_4_5_8_2 fc_0_3_4_5_9_2 fc_0_3_4_5_10_2 fc_0_3_4_5_11_2 fc_0_3_4_5_12_2 fc_0_3_4_5_13_2 fc_0_3_4_5_14_2 fc_0_3_4_5_15_2 fc_0_3_4_5_16_2 fc_0_3_4_5_17_2 fc_0_3_4_5_18_2 fc_0_3_4_5_19_2 fc_0_3_4_5_20_2).trans (by rfl))
theorem fc_0_3_4_6_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [6]) (6 + 1) 3 = 219 := by
  decide +kernel
theorem fc_0_3_4_7_3 : famCnt ((([0] ++ [3]) ++ [4]) ++ [7]) (7 + 1) 3 = 163 := by
  decide +kernel

end CxMin3
