/- rdu:ev (opus/ev), assertion (2), four states: kernel checks of the Tmin tests, chunks 0-2. -/
import EvCapData4

namespace RduEv

theorem kTminN4_0 : allOK 4 true false tabTminN4 (testsOf 4 tminF [2, 3, 4] (List.range' 0 9))
    idxTminN4_0 = true := by
  decide +kernel

theorem kTminN4_1 : allOK 4 true false tabTminN4 (testsOf 4 tminF [2, 3, 4] (List.range' 9 9))
    idxTminN4_1 = true := by
  decide +kernel

theorem kTminN4_2 : allOK 4 true false tabTminN4 (testsOf 4 tminF [2, 3, 4] (List.range' 18 9))
    idxTminN4_2 = true := by
  decide +kernel

end RduEv
