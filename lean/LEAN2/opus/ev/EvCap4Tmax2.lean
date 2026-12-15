/- rdu:ev (opus/ev), assertion (2), four states: kernel checks of the Tmax tests, chunks 6-8. -/
import EvCapData4

namespace RduEv

theorem kTmaxN4_6 : allOK 4 false true tabTmaxN4 (testsOf 4 tmaxF [2, 3, 4] (List.range' 54 9))
    idxTmaxN4_6 = true := by
  decide +kernel

theorem kTmaxN4_7 : allOK 4 false true tabTmaxN4 (testsOf 4 tmaxF [2, 3, 4] (List.range' 63 9))
    idxTmaxN4_7 = true := by
  decide +kernel

theorem kTmaxN4_8 : allOK 4 false true tabTmaxN4 (testsOf 4 tmaxF [2, 3, 4] (List.range' 72 9))
    idxTmaxN4_8 = true := by
  decide +kernel

end RduEv
