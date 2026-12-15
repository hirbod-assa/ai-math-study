import FcBase

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_5_6_2 : famCnt (([0] ++ [5]) ++ [6]) (6 + 1) 2 = 45 := by
  decide +kernel
theorem fc_0_5_7_2 : famCnt (([0] ++ [5]) ++ [7]) (7 + 1) 2 = 35 := by
  decide +kernel
theorem fc_0_5_8_2 : famCnt (([0] ++ [5]) ++ [8]) (8 + 1) 2 = 26 := by
  decide +kernel
theorem fc_0_5_9_2 : famCnt (([0] ++ [5]) ++ [9]) (9 + 1) 2 = 18 := by
  decide +kernel
theorem fc_0_5_10_2 : famCnt (([0] ++ [5]) ++ [10]) (10 + 1) 2 = 10 := by
  decide +kernel
theorem fc_0_5_11_2 : famCnt (([0] ++ [5]) ++ [11]) (11 + 1) 2 = 6 := by
  decide +kernel
theorem fc_0_5_12_2 : famCnt (([0] ++ [5]) ++ [12]) (12 + 1) 2 = 3 := by
  decide +kernel
theorem fc_0_5_13_2 : famCnt (([0] ++ [5]) ++ [13]) (13 + 1) 2 = 1 := by
  decide +kernel
theorem fc_0_5_14_2 : famCnt (([0] ++ [5]) ++ [14]) (14 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_5_15_2 : famCnt (([0] ++ [5]) ++ [15]) (15 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_5_16_2 : famCnt (([0] ++ [5]) ++ [16]) (16 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_5_17_2 : famCnt (([0] ++ [5]) ++ [17]) (17 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_5_18_2 : famCnt (([0] ++ [5]) ++ [18]) (18 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_5_19_2 : famCnt (([0] ++ [5]) ++ [19]) (19 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_5_20_2 : famCnt (([0] ++ [5]) ++ [20]) (20 + 1) 2 = 0 := by
  decide +kernel
theorem fc_0_5_3 : famCnt ([0] ++ [5]) (5 + 1) 3 = 144 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt ([0] ++ [5]) (5 + 1) 2 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_5_6_2 fc_0_5_7_2 fc_0_5_8_2 fc_0_5_9_2 fc_0_5_10_2 fc_0_5_11_2 fc_0_5_12_2 fc_0_5_13_2 fc_0_5_14_2 fc_0_5_15_2 fc_0_5_16_2 fc_0_5_17_2 fc_0_5_18_2 fc_0_5_19_2 fc_0_5_20_2).trans (by rfl))
theorem fc_0_5_6_3 : famCnt (([0] ++ [5]) ++ [6]) (6 + 1) 3 = 120 := by
  decide +kernel
theorem fc_0_5_7_3 : famCnt (([0] ++ [5]) ++ [7]) (7 + 1) 3 = 77 := by
  decide +kernel
theorem fc_0_5_8_3 : famCnt (([0] ++ [5]) ++ [8]) (8 + 1) 3 = 45 := by
  decide +kernel
theorem fc_0_5_9_3 : famCnt (([0] ++ [5]) ++ [9]) (9 + 1) 3 = 23 := by
  decide +kernel
theorem fc_0_5_10_3 : famCnt (([0] ++ [5]) ++ [10]) (10 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_5_11_3 : famCnt (([0] ++ [5]) ++ [11]) (11 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_5_12_3 : famCnt (([0] ++ [5]) ++ [12]) (12 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_5_13_3 : famCnt (([0] ++ [5]) ++ [13]) (13 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_14_3 : famCnt (([0] ++ [5]) ++ [14]) (14 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_15_3 : famCnt (([0] ++ [5]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_16_3 : famCnt (([0] ++ [5]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_17_3 : famCnt (([0] ++ [5]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_18_3 : famCnt (([0] ++ [5]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_19_3 : famCnt (([0] ++ [5]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_20_3 : famCnt (([0] ++ [5]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_4 : famCnt ([0] ++ [5]) (5 + 1) 4 = 280 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt ([0] ++ [5]) (5 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_5_6_3 fc_0_5_7_3 fc_0_5_8_3 fc_0_5_9_3 fc_0_5_10_3 fc_0_5_11_3 fc_0_5_12_3 fc_0_5_13_3 fc_0_5_14_3 fc_0_5_15_3 fc_0_5_16_3 fc_0_5_17_3 fc_0_5_18_3 fc_0_5_19_3 fc_0_5_20_3).trans (by rfl))
theorem fc_0_5_6_7_3 : famCnt ((([0] ++ [5]) ++ [6]) ++ [7]) (7 + 1) 3 = 84 := by
  decide +kernel
theorem fc_0_5_6_8_3 : famCnt ((([0] ++ [5]) ++ [6]) ++ [8]) (8 + 1) 3 = 55 := by
  decide +kernel
theorem fc_0_5_6_9_3 : famCnt ((([0] ++ [5]) ++ [6]) ++ [9]) (9 + 1) 3 = 33 := by
  decide +kernel
theorem fc_0_5_6_10_3 : famCnt ((([0] ++ [5]) ++ [6]) ++ [10]) (10 + 1) 3 = 17 := by
  decide +kernel
theorem fc_0_5_6_11_3 : famCnt ((([0] ++ [5]) ++ [6]) ++ [11]) (11 + 1) 3 = 7 := by
  decide +kernel
theorem fc_0_5_6_12_3 : famCnt ((([0] ++ [5]) ++ [6]) ++ [12]) (12 + 1) 3 = 2 := by
  decide +kernel
theorem fc_0_5_6_13_3 : famCnt ((([0] ++ [5]) ++ [6]) ++ [13]) (13 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_6_14_3 : famCnt ((([0] ++ [5]) ++ [6]) ++ [14]) (14 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_6_15_3 : famCnt ((([0] ++ [5]) ++ [6]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_5_6_16_3 : famCnt ((([0] ++ [5]) ++ [6]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel

end CxMin3
