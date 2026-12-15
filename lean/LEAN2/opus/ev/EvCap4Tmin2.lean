/- rdu:ev (opus/ev), assertion (2), four states: kernel checks of the Tmin tests, chunks 6-8. -/
import EvCapData4

namespace RduEv

theorem kTminN4_6 : allOK 4 true false tabTminN4 (testsOf 4 tminF [2, 3, 4] (List.range' 54 9))
    idxTminN4_6 = true := by
  decide +kernel

theorem kTminN4_7 : allOK 4 true false tabTminN4 (testsOf 4 tminF [2, 3, 4] (List.range' 63 9))
    idxTminN4_7 = true := by
  decide +kernel

theorem kTminN4_8 : allOK 4 true false tabTminN4 (testsOf 4 tminF [2, 3, 4] (List.range' 72 9))
    idxTminN4_8 = true := by
  decide +kernel

end RduEv
