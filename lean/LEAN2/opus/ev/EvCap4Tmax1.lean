/- rdu:ev (opus/ev), assertion (2), four states: kernel checks of the Tmax tests, chunks 3-5. -/
import EvCapData4

namespace RduEv

theorem kTmaxN4_3 : allOK 4 false true tabTmaxN4 (testsOf 4 tmaxF [2, 3, 4] (List.range' 27 9))
    idxTmaxN4_3 = true := by
  decide +kernel

theorem kTmaxN4_4 : allOK 4 false true tabTmaxN4 (testsOf 4 tmaxF [2, 3, 4] (List.range' 36 9))
    idxTmaxN4_4 = true := by
  decide +kernel

theorem kTmaxN4_5 : allOK 4 false true tabTmaxN4 (testsOf 4 tmaxF [2, 3, 4] (List.range' 45 9))
    idxTmaxN4_5 = true := by
  decide +kernel

end RduEv
