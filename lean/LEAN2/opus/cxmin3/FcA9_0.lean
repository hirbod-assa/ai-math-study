import FcBase

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_9_3 : famCnt ([0] ++ [9]) (9 + 1) 3 = 1 := by
  decide +kernel
theorem fc_0_9_4 : famCnt ([0] ++ [9]) (9 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_10_4 : famCnt (([0] ++ [9]) ++ [10]) (10 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_11_4 : famCnt (([0] ++ [9]) ++ [11]) (11 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_12_4 : famCnt (([0] ++ [9]) ++ [12]) (12 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_13_4 : famCnt (([0] ++ [9]) ++ [13]) (13 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_14_4 : famCnt (([0] ++ [9]) ++ [14]) (14 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_15_4 : famCnt (([0] ++ [9]) ++ [15]) (15 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_16_4 : famCnt (([0] ++ [9]) ++ [16]) (16 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_17_4 : famCnt (([0] ++ [9]) ++ [17]) (17 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_18_4 : famCnt (([0] ++ [9]) ++ [18]) (18 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_19_4 : famCnt (([0] ++ [9]) ++ [19]) (19 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_20_4 : famCnt (([0] ++ [9]) ++ [20]) (20 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_9_5 : famCnt ([0] ++ [9]) (9 + 1) 5 = 0 := by
  exact (famCnt_succ _ _ _).trans ((asm_10 famCnt ([0] ++ [9]) (9 + 1) 4 rfl _ _ _ _ _ _ _ _ _ _ _ fc_0_9_10_4 fc_0_9_11_4 fc_0_9_12_4 fc_0_9_13_4 fc_0_9_14_4 fc_0_9_15_4 fc_0_9_16_4 fc_0_9_17_4 fc_0_9_18_4 fc_0_9_19_4 fc_0_9_20_4).trans (by rfl))

end CxMin3
