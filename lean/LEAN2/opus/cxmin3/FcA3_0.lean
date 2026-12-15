import FcBase

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_3_4_2 : famCnt (([0] ++ [3]) ++ [4]) (4 + 1) 2 = 91 := by
  decide +kernel
theorem fc_0_3_5_2 : famCnt (([0] ++ [3]) ++ [5]) (5 + 1) 2 = 77 := by
  decide +kernel
theorem fc_0_3_6_2 : famCnt (([0] ++ [3]) ++ [6]) (6 + 1) 2 = 58 := by
  decide +kernel
theorem fc_0_3_7_2 : famCnt (([0] ++ [3]) ++ [7]) (7 + 1) 2 = 52 := by
  decide +kernel
theorem fc_0_3_8_2 : famCnt (([0] ++ [3]) ++ [8]) (8 + 1) 2 = 41 := by
  decide +kernel
theorem fc_0_3_9_2 : famCnt (([0] ++ [3]) ++ [9]) (9 + 1) 2 = 29 := by
  decide +kernel
theorem fc_0_3_10_2 : famCnt (([0] ++ [3]) ++ [10]) (10 + 1) 2 = 22 := by
  decide +kernel
theorem fc_0_3_11_2 : famCnt (([0] ++ [3]) ++ [11]) (11 + 1) 2 = 15 := by
  decide +kernel
theorem fc_0_3_12_2 : famCnt (([0] ++ [3]) ++ [12]) (12 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_3_13_2 : famCnt (([0] ++ [3]) ++ [13]) (13 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_3_14_2 : famCnt (([0] ++ [3]) ++ [14]) (14 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_3_15_2 : famCnt (([0] ++ [3]) ++ [15]) (15 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_3_16_2 : famCnt (([0] ++ [3]) ++ [16]) (16 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_17_2 : famCnt (([0] ++ [3]) ++ [17]) (17 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_18_2 : famCnt (([0] ++ [3]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_19_2 : famCnt (([0] ++ [3]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_20_2 : famCnt (([0] ++ [3]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_3 : famCnt ([0] ++ [3]) (3 + 1) 3 = 405 := by
  exact (famCnt_succ _ _ _).trans ((asm_4 famCnt ([0] ++ [3]) (3 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_3_4_2 fc_0_3_5_2 fc_0_3_6_2 fc_0_3_7_2 fc_0_3_8_2 fc_0_3_9_2 fc_0_3_10_2 fc_0_3_11_2 fc_0_3_12_2 fc_0_3_13_2 fc_0_3_14_2 fc_0_3_15_2 fc_0_3_16_2 fc_0_3_17_2 fc_0_3_18_2 fc_0_3_19_2 fc_0_3_20_2).trans (by rfl))
theorem fc_0_3_4_5_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [5]) (5 + 1) 2 = 78 := by
  decide +kernel
theorem fc_0_3_4_6_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [6]) (6 + 1) 2 = 66 := by
  decide +kernel
theorem fc_0_3_4_7_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [7]) (7 + 1) 2 = 55 := by
  decide +kernel
theorem fc_0_3_4_8_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [8]) (8 + 1) 2 = 45 := by
  decide +kernel
theorem fc_0_3_4_9_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [9]) (9 + 1) 2 = 36 := by
  decide +kernel
theorem fc_0_3_4_10_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [10]) (10 + 1) 2 = 28 := by
  decide +kernel
theorem fc_0_3_4_11_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [11]) (11 + 1) 2 = 21 := by
  decide +kernel
theorem fc_0_3_4_12_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [12]) (12 + 1) 2 = 15 := by
  decide +kernel
theorem fc_0_3_4_13_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [13]) (13 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_3_4_14_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [14]) (14 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_3_4_15_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [15]) (15 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_3_4_16_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [16]) (16 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_3_4_17_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [17]) (17 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_4_18_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_4_19_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_4_20_2 : famCnt ((([0] ++ [3]) ++ [4]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_3_4_3 : famCnt (([0] ++ [3]) ++ [4]) (4 + 1) 3 = 364 := by
  exact (famCnt_succ _ _ _).trans ((asm_5 famCnt (([0] ++ [3]) ++ [4]) (4 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_3_4_5_2 fc_0_3_4_6_2 fc_0_3_4_7_2 fc_0_3_4_8_2 fc_0_3_4_9_2 fc_0_3_4_10_2 fc_0_3_4_11_2 fc_0_3_4_12_2 fc_0_3_4_13_2 fc_0_3_4_14_2 fc_0_3_4_15_2 fc_0_3_4_16_2 fc_0_3_4_17_2 fc_0_3_4_18_2 fc_0_3_4_19_2 fc_0_3_4_20_2).trans (by rfl))
theorem fc_0_3_5_6_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [6]) (6 + 1) 2 = 65 := by
  decide +kernel
theorem fc_0_3_5_7_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [7]) (7 + 1) 2 = 54 := by
  decide +kernel
theorem fc_0_3_5_8_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [8]) (8 + 1) 2 = 44 := by
  decide +kernel
theorem fc_0_3_5_9_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [9]) (9 + 1) 2 = 35 := by
  decide +kernel
theorem fc_0_3_5_10_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [10]) (10 + 1) 2 = 27 := by
  decide +kernel
theorem fc_0_3_5_11_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [11]) (11 + 1) 2 = 20 := by
  decide +kernel
theorem fc_0_3_5_12_2 : famCnt ((([0] ++ [3]) ++ [5]) ++ [12]) (12 + 1) 2 = 14 := by
  decide +kernel

end CxMin3
