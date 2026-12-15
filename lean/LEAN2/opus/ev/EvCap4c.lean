/- rdu:ev (opus/ev), assertion (2), four states: the AC pairs outside T_min ∪ T_max and the witnesses. -/
import EvCapData4

namespace RduEv

theorem kACxN4_0 : allOK 4 true true tabACxN4 (testsOf 4 (fun X Y => acF X Y && !(tminF X Y || tmaxF X Y)) [2, 3, 4] (List.range' 0 81))
    idxACxN4_0 = true := by
  decide +kernel

theorem k4_4 : dsWitOK 4 = true := by decide +kernel
theorem k5_4 : ddsWitOK 4 = true := by decide +kernel

end RduEv
