import FcBase

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_13_3 : famCnt ([0] ++ [13]) (13 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_13_4 : famCnt ([0] ++ [13]) (13 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_13_5 : famCnt ([0] ++ [13]) (13 + 1) 5 = 0 := by
  decide +kernel

end CxMin3
