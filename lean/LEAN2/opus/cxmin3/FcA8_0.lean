import FcBase

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_8_3 : famCnt ([0] ++ [8]) (8 + 1) 3 = 7 := by
  decide +kernel
theorem fc_0_8_9_3 : famCnt (([0] ++ [8]) ++ [9]) (9 + 1) 3 = 4 := by
  decide +kernel
theorem fc_0_8_10_3 : famCnt (([0] ++ [8]) ++ [10]) (10 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_11_3 : famCnt (([0] ++ [8]) ++ [11]) (11 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_12_3 : famCnt (([0] ++ [8]) ++ [12]) (12 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_13_3 : famCnt (([0] ++ [8]) ++ [13]) (13 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_14_3 : famCnt (([0] ++ [8]) ++ [14]) (14 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_15_3 : famCnt (([0] ++ [8]) ++ [15]) (15 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_16_3 : famCnt (([0] ++ [8]) ++ [16]) (16 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_17_3 : famCnt (([0] ++ [8]) ++ [17]) (17 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_18_3 : famCnt (([0] ++ [8]) ++ [18]) (18 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_19_3 : famCnt (([0] ++ [8]) ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_20_3 : famCnt (([0] ++ [8]) ++ [20]) (20 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_8_4 : famCnt ([0] ++ [8]) (8 + 1) 4 = 4 := by
  exact (famCnt_succ _ _ _).trans ((asm_9 famCnt ([0] ++ [8]) (8 + 1) 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ fc_0_8_9_3 fc_0_8_10_3 fc_0_8_11_3 fc_0_8_12_3 fc_0_8_13_3 fc_0_8_14_3 fc_0_8_15_3 fc_0_8_16_3 fc_0_8_17_3 fc_0_8_18_3 fc_0_8_19_3 fc_0_8_20_3).trans (by rfl))
theorem fc_0_8_9_4 : famCnt (([0] ++ [8]) ++ [9]) (9 + 1) 4 = 1 := by
  decide +kernel
theorem fc_0_8_10_4 : famCnt (([0] ++ [8]) ++ [10]) (10 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_11_4 : famCnt (([0] ++ [8]) ++ [11]) (11 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_12_4 : famCnt (([0] ++ [8]) ++ [12]) (12 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_13_4 : famCnt (([0] ++ [8]) ++ [13]) (13 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_14_4 : famCnt (([0] ++ [8]) ++ [14]) (14 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_15_4 : famCnt (([0] ++ [8]) ++ [15]) (15 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_16_4 : famCnt (([0] ++ [8]) ++ [16]) (16 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_17_4 : famCnt (([0] ++ [8]) ++ [17]) (17 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_18_4 : famCnt (([0] ++ [8]) ++ [18]) (18 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_19_4 : famCnt (([0] ++ [8]) ++ [19]) (19 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_20_4 : famCnt (([0] ++ [8]) ++ [20]) (20 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_8_5 : famCnt ([0] ++ [8]) (8 + 1) 5 = 1 := by
  exact (famCnt_succ _ _ _).trans ((asm_9 famCnt ([0] ++ [8]) (8 + 1) 4 rfl _ _ _ _ _ _ _ _ _ _ _ _ fc_0_8_9_4 fc_0_8_10_4 fc_0_8_11_4 fc_0_8_12_4 fc_0_8_13_4 fc_0_8_14_4 fc_0_8_15_4 fc_0_8_16_4 fc_0_8_17_4 fc_0_8_18_4 fc_0_8_19_4 fc_0_8_20_4).trans (by rfl))

end CxMin3
