import FanData1

set_option linter.all false
set_option maxRecDepth 100000

namespace FanO

def tr1_0 : Tree := (.split 0 (.line [0, 1] 1 [([1], 1), ([0], 1)]) (.split 1 (.line [1, 0] 0 [([0], 1), ([1], 1)]) (.split 2 (.line [-1, 1] 0 [([0], 1), ([-1], 1)]) (.two [1, 0] [0, 1] 0 1))))

theorem good1_0 : Good 1 listed1 [] [] :=
  check_sound 1 H1 KF1 listed1 [] H1_eq KF1_eq (by simp) tr1_0 [] [] (by decide +kernel)


end FanO
