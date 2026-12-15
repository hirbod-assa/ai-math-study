import FcBase

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_6_3 : famCnt ([0] ++ [6]) (6 + 1) 3 = 63 := by
  decide +kernel
theorem fc_0_6_7_3 : famCnt (([0] ++ [6]) ++ [7]) (7 + 1) 3 = 56 := by
  decide +kernel
theorem fc_0_6_8_3 : famCnt (([0] ++ [6]) ++ [8]) (8 + 1) 3 = 26 := by
  decide +kernel
theorem fc_0_6_9_3 : famCnt (([0] ++ [6]) ++ [9]) (9 + 1) 3 = 13 := by
  decide +kernel
theorem fc_0_6_10_3 : famCnt (([0] ++ [6]) ++ [10]) (10 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_6_11_3 : famCnt (([0] ++ [6]) ++ [11]) (11 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_6_12_3 : famCnt (([0] ++ [6]) ++ [12]) (12 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_13_3 : famCnt (([0] ++ [6]) ++ [13]) (13 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_14_3 : famCnt (([0] ++ [6]) ++ [14]) (14 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_15_3 : famCnt (([0] ++ [6]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_16_3 : famCnt (([0] ++ [6]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_17_3 : famCnt (([0] ++ [6]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_18_3 : famCnt (([0] ++ [6]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_19_3 : famCnt (([0] ++ [6]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_20_3 : famCnt (([0] ++ [6]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_4 : famCnt ([0] ++ [6]) (6 + 1) 4 = 100 := by
  exact (famCnt_succ _ _ _).trans ((asm_7 famCnt ([0] ++ [6]) (6 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_6_7_3 fc_0_6_8_3 fc_0_6_9_3 fc_0_6_10_3 fc_0_6_11_3 fc_0_6_12_3 fc_0_6_13_3 fc_0_6_14_3 fc_0_6_15_3 fc_0_6_16_3 fc_0_6_17_3 fc_0_6_18_3 fc_0_6_19_3 fc_0_6_20_3).trans (by rfl))
theorem fc_0_6_7_8_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [8]) (8 + 1) 3 = 35 := by
  decide +kernel
theorem fc_0_6_7_9_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [9]) (9 + 1) 3 = 19 := by
  decide +kernel
theorem fc_0_6_7_10_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [10]) (10 + 1) 3 = 8 := by
  decide +kernel
theorem fc_0_6_7_11_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [11]) (11 + 1) 3 = 2 := by
  decide +kernel
theorem fc_0_6_7_12_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [12]) (12 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_7_13_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [13]) (13 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_7_14_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [14]) (14 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_7_15_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_7_16_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_7_17_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_7_18_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_7_19_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_7_20_3 : famCnt ((([0] ++ [6]) ++ [7]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_7_4 : famCnt (([0] ++ [6]) ++ [7]) (7 + 1) 4 = 64 := by
  exact (famCnt_succ _ _ _).trans ((asm_8 famCnt (([0] ++ [6]) ++ [7]) (7 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_6_7_8_3 fc_0_6_7_9_3 fc_0_6_7_10_3 fc_0_6_7_11_3 fc_0_6_7_12_3 fc_0_6_7_13_3 fc_0_6_7_14_3 fc_0_6_7_15_3 fc_0_6_7_16_3 fc_0_6_7_17_3 fc_0_6_7_18_3 fc_0_6_7_19_3 fc_0_6_7_20_3).trans (by rfl))
theorem fc_0_6_8_9_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [9]) (9 + 1) 3 = 16 := by
  decide +kernel
theorem fc_0_6_8_10_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [10]) (10 + 1) 3 = 5 := by
  decide +kernel
theorem fc_0_6_8_11_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [11]) (11 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_6_8_12_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [12]) (12 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_8_13_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [13]) (13 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_8_14_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [14]) (14 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_8_15_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_8_16_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_8_17_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_8_18_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_8_19_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_8_20_3 : famCnt ((([0] ++ [6]) ++ [8]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_6_8_4 : famCnt (([0] ++ [6]) ++ [8]) (8 + 1) 4 = 22 := by
  exact (famCnt_succ _ _ _).trans ((asm_9 famCnt (([0] ++ [6]) ++ [8]) (8 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ fc_0_6_8_9_3 fc_0_6_8_10_3 fc_0_6_8_11_3 fc_0_6_8_12_3 fc_0_6_8_13_3 fc_0_6_8_14_3 fc_0_6_8_15_3 fc_0_6_8_16_3 fc_0_6_8_17_3 fc_0_6_8_18_3 fc_0_6_8_19_3 fc_0_6_8_20_3).trans (by rfl))

end CxMin3
