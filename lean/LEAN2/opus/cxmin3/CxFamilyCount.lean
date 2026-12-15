/-
CxFamilyCount (opus/cxmin3): the sizes of the reduced family of the search.
`famCount p lo r` = number of laws p ++ x (x increasing of length r, entries in [lo,20])
with `keepC` (gcd 1, reflection representative).  Evaluated branch by branch (modules
FcA<a>_<j>, kernel computation), assembled here: 2325, 7732, 19329 for 5, 6, 7 atoms.
-/
import FcBase
import FcA1_7
import FcA2_5
import FcA3_3
import FcA4_2
import FcA5_2
import FcA6_1
import FcA7_0
import FcA8_0
import FcA9_0
import FcA10_0
import FcA11_0
import FcA12_0
import FcA13_0
import FcA14_0
import FcA15_0
import FcA16_0
import FcA17_0
import FcA18_0
import FcA19_0
import FcA20_0

namespace CxMin3
set_option maxRecDepth 10000

theorem famCount_5 : famCount [0] 1 4 = 2325 := by
  rw [famCount_eq]
  exact (famCnt_succ _ _ _).trans ((asm_1 famCnt [0] 1 3 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_3 fc_0_2_3 fc_0_3_3 fc_0_4_3 fc_0_5_3 fc_0_6_3 fc_0_7_3 fc_0_8_3 fc_0_9_3 fc_0_10_3 fc_0_11_3 fc_0_12_3 fc_0_13_3 fc_0_14_3 fc_0_15_3 fc_0_16_3 fc_0_17_3 fc_0_18_3 fc_0_19_3 fc_0_20_3).trans (by rfl))

theorem famCount_6 : famCount [0] 1 5 = 7732 := by
  rw [famCount_eq]
  exact (famCnt_succ _ _ _).trans ((asm_1 famCnt [0] 1 4 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_4 fc_0_2_4 fc_0_3_4 fc_0_4_4 fc_0_5_4 fc_0_6_4 fc_0_7_4 fc_0_8_4 fc_0_9_4 fc_0_10_4 fc_0_11_4 fc_0_12_4 fc_0_13_4 fc_0_14_4 fc_0_15_4 fc_0_16_4 fc_0_17_4 fc_0_18_4 fc_0_19_4 fc_0_20_4).trans (by rfl))

theorem famCount_7 : famCount [0] 1 6 = 19329 := by
  rw [famCount_eq]
  exact (famCnt_succ _ _ _).trans ((asm_1 famCnt [0] 1 5 rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fc_0_1_5 fc_0_2_5 fc_0_3_5 fc_0_4_5 fc_0_5_5 fc_0_6_5 fc_0_7_5 fc_0_8_5 fc_0_9_5 fc_0_10_5 fc_0_11_5 fc_0_12_5 fc_0_13_5 fc_0_14_5 fc_0_15_5 fc_0_16_5 fc_0_17_5 fc_0_18_5 fc_0_19_5 fc_0_20_5).trans (by rfl))

end CxMin3

#print axioms CxMin3.famCount_5
#print axioms CxMin3.famCount_6
#print axioms CxMin3.famCount_7
