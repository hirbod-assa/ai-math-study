/- rdu:ev (opus/ev), assertion (2), four states: kernel checks of the Tmax tests, chunks 0-2. -/
import EvCapData4

namespace RduEv

theorem kTmaxN4_0 : allOK 4 false true tabTmaxN4 (testsOf 4 tmaxF [2, 3, 4] (List.range' 0 9))
    idxTmaxN4_0 = true := by
  decide +kernel

theorem kTmaxN4_1 : allOK 4 false true tabTmaxN4 (testsOf 4 tmaxF [2, 3, 4] (List.range' 9 9))
    idxTmaxN4_1 = true := by
  decide +kernel

theorem kTmaxN4_2 : allOK 4 false true tabTmaxN4 (testsOf 4 tmaxF [2, 3, 4] (List.range' 18 9))
    idxTmaxN4_2 = true := by
  decide +kernel

end RduEv
