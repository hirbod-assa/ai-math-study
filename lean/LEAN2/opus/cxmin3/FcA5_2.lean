import FcA5_1

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_5_20_4 : famCnt (([0] ++ [5]) ++ [20]) (20 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_5_5 : famCnt ([0] ++ [5]) (5 + 1) 5 = 362 := by
  exact (famCnt_succ _ _ _).trans ((asm_6 famCnt ([0] ++ [5]) (5 + 1) 4 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_5_6_4 fc_0_5_7_4 fc_0_5_8_4 fc_0_5_9_4 fc_0_5_10_4 fc_0_5_11_4 fc_0_5_12_4 fc_0_5_13_4 fc_0_5_14_4 fc_0_5_15_4 fc_0_5_16_4 fc_0_5_17_4 fc_0_5_18_4 fc_0_5_19_4 fc_0_5_20_4).trans (by rfl))

end CxMin3
