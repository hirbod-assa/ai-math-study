import FcBase

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_7_3 : famCnt ([0] ++ [7]) (7 + 1) 3 = 29 := by
  decide +kernel
theorem fc_0_7_8_3 : famCnt (([0] ++ [7]) ++ [8]) (8 + 1) 3 = 20 := by
  decide +kernel
theorem fc_0_7_9_3 : famCnt (([0] ++ [7]) ++ [9]) (9 + 1) 3 = 7 := by
  decide +kernel
theorem fc_0_7_10_3 : famCnt (([0] ++ [7]) ++ [10]) (10 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_7_11_3 : famCnt (([0] ++ [7]) ++ [11]) (11 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_12_3 : famCnt (([0] ++ [7]) ++ [12]) (12 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_13_3 : famCnt (([0] ++ [7]) ++ [13]) (13 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_14_3 : famCnt (([0] ++ [7]) ++ [14]) (14 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_15_3 : famCnt (([0] ++ [7]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_16_3 : famCnt (([0] ++ [7]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_17_3 : famCnt (([0] ++ [7]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_18_3 : famCnt (([0] ++ [7]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_19_3 : famCnt (([0] ++ [7]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_20_3 : famCnt (([0] ++ [7]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_4 : famCnt ([0] ++ [7]) (7 + 1) 4 = 28 := by
  exact (famCnt_succ _ _ _).trans ((asm_8 famCnt ([0] ++ [7]) (7 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_7_8_3 fc_0_7_9_3 fc_0_7_10_3 fc_0_7_11_3 fc_0_7_12_3 fc_0_7_13_3 fc_0_7_14_3 fc_0_7_15_3 fc_0_7_16_3 fc_0_7_17_3 fc_0_7_18_3 fc_0_7_19_3 fc_0_7_20_3).trans (by rfl))
theorem fc_0_7_8_9_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [9]) (9 + 1) 3 = 10 := by
  decide +kernel
theorem fc_0_7_8_10_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [10]) (10 + 1) 3 = 3 := by
  decide +kernel
theorem fc_0_7_8_11_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [11]) (11 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_8_12_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [12]) (12 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_8_13_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [13]) (13 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_8_14_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [14]) (14 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_8_15_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_8_16_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_8_17_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_8_18_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_8_19_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_8_20_3 : famCnt ((([0] ++ [7]) ++ [8]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_7_8_4 : famCnt (([0] ++ [7]) ++ [8]) (8 + 1) 4 = 13 := by
  exact (famCnt_succ _ _ _).trans ((asm_9 famCnt (([0] ++ [7]) ++ [8]) (8 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ fc_0_7_8_9_3 fc_0_7_8_10_3 fc_0_7_8_11_3 fc_0_7_8_12_3 fc_0_7_8_13_3 fc_0_7_8_14_3 fc_0_7_8_15_3 fc_0_7_8_16_3 fc_0_7_8_17_3 fc_0_7_8_18_3 fc_0_7_8_19_3 fc_0_7_8_20_3).trans (by rfl))
theorem fc_0_7_9_4 : famCnt (([0] ++ [7]) ++ [9]) (9 + 1) 4 = 2 := by
  decide +kernel
theorem fc_0_7_10_4 : famCnt (([0] ++ [7]) ++ [10]) (10 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_11_4 : famCnt (([0] ++ [7]) ++ [11]) (11 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_12_4 : famCnt (([0] ++ [7]) ++ [12]) (12 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_13_4 : famCnt (([0] ++ [7]) ++ [13]) (13 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_14_4 : famCnt (([0] ++ [7]) ++ [14]) (14 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_15_4 : famCnt (([0] ++ [7]) ++ [15]) (15 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_16_4 : famCnt (([0] ++ [7]) ++ [16]) (16 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_17_4 : famCnt (([0] ++ [7]) ++ [17]) (17 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_18_4 : famCnt (([0] ++ [7]) ++ [18]) (18 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_19_4 : famCnt (([0] ++ [7]) ++ [19]) (19 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_20_4 : famCnt (([0] ++ [7]) ++ [20]) (20 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_7_5 : famCnt ([0] ++ [7]) (7 + 1) 5 = 15 := by
  exact (famCnt_succ _ _ _).trans ((asm_8 famCnt ([0] ++ [7]) (7 + 1) 4 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_7_8_4 fc_0_7_9_4 fc_0_7_10_4 fc_0_7_11_4 fc_0_7_12_4 fc_0_7_13_4 fc_0_7_14_4 fc_0_7_15_4 fc_0_7_16_4 fc_0_7_17_4 fc_0_7_18_4 fc_0_7_19_4 fc_0_7_20_4).trans (by rfl))

end CxMin3
