import FanCert3_0
import FanData3

set_option linter.all false

namespace FanO

def certL3_c0 : List (List ℤ) := [[-2, -1, -1, 1, 1, 0], [-1, -1, -1, 0, 0, 0], [-1, -1, -1, 1, 0, 0], [-1, -1, -1, 1, 1, 0], [-1, -1, -1, 1, 1, 1], [-1, -1, 0, 0, -1, -1], [-1, -1, 0, 0, 0, -1], [-1, -1, 0, 0, 0, 0], [-1, -1, 0, 1, 0, -1], [-1, -1, 0, 1, 0, 0], [-1, -1, 0, 1, 1, 0], [-1, -1, 0, 1, 1, 1], [-1, -1, 0, 2, 1, 1], [-1, 0, 0, 0, -1, -1], [-1, 0, 0, 0, 0, -1], [-1, 0, 0, 0, 0, 0]]
def certL3_c1 : List (List ℤ) := [[-1, 0, 0, 1, 0, 0], [-1, 0, 0, 1, 1, 0], [-1, 0, 0, 1, 1, 1], [-1, 0, 1, 0, -1, -1], [-1, 0, 1, 1, 1, 0], [0, 0, 0, -1, -1, -1], [0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, -1], [0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1], [0, 0, 1, -1, -1, -1], [0, 0, 1, 0, -1, -1], [0, 0, 1, 0, 0, -1], [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0]]
def certL3_c2 : List (List ℤ) := [[0, 0, 1, 1, 1, 0], [0, 1, 1, -1, -1, -2], [0, 1, 1, -1, -1, -1], [0, 1, 1, 0, -1, -1], [0, 1, 1, 0, 0, -1], [0, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, -1], [0, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0], [1, 1, 1, -1, -1, -1], [1, 1, 1, 0, -1, -1], [1, 1, 1, 0, 0, -1], [1, 1, 1, 0, 0, 0], [1, 1, 2, 0, -1, -1]]
def certL3 : List (List ℤ) := certL3_c0 ++ certL3_c1 ++ certL3_c2
theorem certA3_0 : AllP (CertP 3) certL3_c0 := ⟨cert3_0, cert3_1, cert3_2, cert3_3, cert3_4, cert3_5, cert3_6, cert3_7, cert3_8, cert3_9, cert3_10, cert3_11, cert3_12, cert3_13, cert3_14, cert3_15, trivial⟩
theorem certA3_1 : AllP (CertP 3) certL3_c1 := ⟨cert3_16, cert3_17, cert3_18, cert3_19, cert3_20, cert3_21, cert3_22, cert3_23, cert3_24, cert3_25, cert3_26, cert3_27, cert3_28, cert3_29, cert3_30, cert3_31, trivial⟩
theorem certA3_2 : AllP (CertP 3) certL3_c2 := ⟨cert3_32, cert3_33, cert3_34, cert3_35, cert3_36, cert3_37, cert3_38, cert3_39, cert3_40, cert3_41, cert3_42, cert3_43, cert3_44, cert3_45, trivial⟩
/-- an exact certificate for every ray of the list (46 rays) -/
theorem certs3_all : ∀ g ∈ certL3, CertP 3 g := AllP_mem (AllP_append (AllP_append certA3_0 certA3_1) certA3_2)
theorem certL3_count : certL3.length = 46 := by decide +kernel
theorem certL3_eq : certL3 = listed3 := by decide +kernel

end FanO
