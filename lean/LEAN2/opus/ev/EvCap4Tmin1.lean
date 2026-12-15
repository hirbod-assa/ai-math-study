/- rdu:ev (opus/ev), assertion (2), four states: kernel checks of the Tmin tests, chunks 3-5. -/
import EvCapData4

namespace RduEv

theorem kTminN4_3 : allOK 4 true false tabTminN4 (testsOf 4 tminF [2, 3, 4] (List.range' 27 9))
    idxTminN4_3 = true := by
  decide +kernel

theorem kTminN4_4 : allOK 4 true false tabTminN4 (testsOf 4 tminF [2, 3, 4] (List.range' 36 9))
    idxTminN4_4 = true := by
  decide +kernel

theorem kTminN4_5 : allOK 4 true false tabTminN4 (testsOf 4 tminF [2, 3, 4] (List.range' 45 9))
    idxTminN4_5 = true := by
  decide +kernel

end RduEv
