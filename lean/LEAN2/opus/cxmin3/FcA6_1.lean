import FcA6_0

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_6_9_4 : famCnt (([0] ++ [6]) ++ [9]) (9 + 1) 4 = 6 := by
  decide +kernel
theorem fc_0_6_10_4 : famCnt (([0] ++ [6]) ++ [10]) (10 + 1) 4 = 1 := by
  decide +kernel
theorem fc_0_6_11_4 : famCnt (([0] ++ [6]) ++ [11]) (11 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_6_12_4 : famCnt (([0] ++ [6]) ++ [12]) (12 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_6_13_4 : famCnt (([0] ++ [6]) ++ [13]) (13 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_6_14_4 : famCnt (([0] ++ [6]) ++ [14]) (14 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_6_15_4 : famCnt (([0] ++ [6]) ++ [15]) (15 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_6_16_4 : famCnt (([0] ++ [6]) ++ [16]) (16 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_6_17_4 : famCnt (([0] ++ [6]) ++ [17]) (17 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_6_18_4 : famCnt (([0] ++ [6]) ++ [18]) (18 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_6_19_4 : famCnt (([0] ++ [6]) ++ [19]) (19 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_6_20_4 : famCnt (([0] ++ [6]) ++ [20]) (20 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_6_5 : famCnt ([0] ++ [6]) (6 + 1) 5 = 93 := by
  exact (famCnt_succ _ _ _).trans ((asm_7 famCnt ([0] ++ [6]) (6 + 1) 4 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_6_7_4 fc_0_6_8_4 fc_0_6_9_4 fc_0_6_10_4 fc_0_6_11_4 fc_0_6_12_4 fc_0_6_13_4 fc_0_6_14_4 fc_0_6_15_4 fc_0_6_16_4 fc_0_6_17_4 fc_0_6_18_4 fc_0_6_19_4 fc_0_6_20_4).trans (by rfl))

end CxMin3
