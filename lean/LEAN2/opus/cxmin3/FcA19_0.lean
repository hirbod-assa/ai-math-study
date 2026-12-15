import FcBase

namespace CxMin3

set_option maxRecDepth 10000

theorem fc_0_19_3 : famCnt ([0] ++ [19]) (19 + 1) 3 = 0 := by
  decide +kernel
theorem fc_0_19_4 : famCnt ([0] ++ [19]) (19 + 1) 4 = 0 := by
  decide +kernel
theorem fc_0_19_5 : famCnt ([0] ++ [19]) (19 + 1) 5 = 0 := by
  decide +kernel

end CxMin3
