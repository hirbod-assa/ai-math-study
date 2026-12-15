import FanData7L_0
import FanData7L_1
import FanData7L_2
import FanData7L_3
import FanData7L_4
import FanData7L_5
import FanData7L_6
import FanData7L_7

set_option linter.all false
set_option maxRecDepth 100000

namespace FanO
def lcerts7 : List (List ℤ × ℕ × List ℕ × List (ℤ × List ℤ × ℤ)) := lcerts7_c0 ++ lcerts7_c1 ++ lcerts7_c2 ++ lcerts7_c3 ++ lcerts7_c4 ++ lcerts7_c5 ++ lcerts7_c6 ++ lcerts7_c7 ++ lcerts7_c8 ++ lcerts7_c9 ++ lcerts7_c10 ++ lcerts7_c11 ++ lcerts7_c12 ++ lcerts7_c13 ++ lcerts7_c14 ++ lcerts7_c15 ++ lcerts7_c16 ++ lcerts7_c17 ++ lcerts7_c18 ++ lcerts7_c19 ++ lcerts7_c20 ++ lcerts7_c21 ++ lcerts7_c22 ++ lcerts7_c23 ++ lcerts7_c24 ++ lcerts7_c25 ++ lcerts7_c26 ++ lcerts7_c27 ++ lcerts7_c28 ++ lcerts7_c29 ++ lcerts7_c30 ++ lcerts7_c31 ++ lcerts7_c32 ++ lcerts7_c33 ++ lcerts7_c34 ++ lcerts7_c35 ++ lcerts7_c36 ++ lcerts7_c37 ++ lcerts7_c38 ++ lcerts7_c39 ++ lcerts7_c40 ++ lcerts7_c41 ++ lcerts7_c42 ++ lcerts7_c43 ++ lcerts7_c44 ++ lcerts7_c45 ++ lcerts7_c46 ++ lcerts7_c47 ++ lcerts7_c48 ++ lcerts7_c49 ++ lcerts7_c50 ++ lcerts7_c51 ++ lcerts7_c52 ++ lcerts7_c53 ++ lcerts7_c54 ++ lcerts7_c55 ++ lcerts7_c56 ++ lcerts7_c57 ++ lcerts7_c58 ++ lcerts7_c59 ++ lcerts7_c60 ++ lcerts7_c61 ++ lcerts7_c62 ++ lcerts7_c63 ++ lcerts7_c64 ++ lcerts7_c65 ++ lcerts7_c66 ++ lcerts7_c67 ++ lcerts7_c68 ++ lcerts7_c69 ++ lcerts7_c70 ++ lcerts7_c71 ++ lcerts7_c72 ++ lcerts7_c73 ++ lcerts7_c74 ++ lcerts7_c75 ++ lcerts7_c76 ++ lcerts7_c77 ++ lcerts7_c78 ++ lcerts7_c79 ++ lcerts7_c80 ++ lcerts7_c81 ++ lcerts7_c82 ++ lcerts7_c83 ++ lcerts7_c84 ++ lcerts7_c85 ++ lcerts7_c86 ++ lcerts7_c87 ++ lcerts7_c88 ++ lcerts7_c89 ++ lcerts7_c90 ++ lcerts7_c91 ++ lcerts7_c92 ++ lcerts7_c93 ++ lcerts7_c94 ++ lcerts7_c95 ++ lcerts7_c96 ++ lcerts7_c97 ++ lcerts7_c98 ++ lcerts7_c99 ++ lcerts7_c100 ++ lcerts7_c101 ++ lcerts7_c102 ++ lcerts7_c103 ++ lcerts7_c104 ++ lcerts7_c105 ++ lcerts7_c106 ++ lcerts7_c107 ++ lcerts7_c108 ++ lcerts7_c109 ++ lcerts7_c110 ++ lcerts7_c111 ++ lcerts7_c112 ++ lcerts7_c113 ++ lcerts7_c114 ++ lcerts7_c115 ++ lcerts7_c116 ++ lcerts7_c117 ++ lcerts7_c118 ++ lcerts7_c119 ++ lcerts7_c120 ++ lcerts7_c121 ++ lcerts7_c122 ++ lcerts7_c123 ++ lcerts7_c124 ++ lcerts7_c125 ++ lcerts7_c126 ++ lcerts7_c127 ++ lcerts7_c128 ++ lcerts7_c129 ++ lcerts7_c130 ++ lcerts7_c131 ++ lcerts7_c132 ++ lcerts7_c133 ++ lcerts7_c134 ++ lcerts7_c135 ++ lcerts7_c136 ++ lcerts7_c137 ++ lcerts7_c138 ++ lcerts7_c139 ++ lcerts7_c140 ++ lcerts7_c141 ++ lcerts7_c142 ++ lcerts7_c143 ++ lcerts7_c144 ++ lcerts7_c145 ++ lcerts7_c146 ++ lcerts7_c147

theorem lcerts7_fst : lcerts7.map (fun q => q.1) = listed7 := by decide +kernel

theorem lcerts7_ok : lcerts7.all (fun q => lineCert 7 H7 q.1 q.2.1 q.2.2.1 q.2.2.2) = true := by
  simp only [lcerts7, List.all_append, lok7_0, lok7_1, lok7_2, lok7_3, lok7_4, lok7_5, lok7_6, lok7_7, lok7_8, lok7_9, lok7_10, lok7_11, lok7_12, lok7_13, lok7_14, lok7_15, lok7_16, lok7_17, lok7_18, lok7_19, lok7_20, lok7_21, lok7_22, lok7_23, lok7_24, lok7_25, lok7_26, lok7_27, lok7_28, lok7_29, lok7_30, lok7_31, lok7_32, lok7_33, lok7_34, lok7_35, lok7_36, lok7_37, lok7_38, lok7_39, lok7_40, lok7_41, lok7_42, lok7_43, lok7_44, lok7_45, lok7_46, lok7_47, lok7_48, lok7_49, lok7_50, lok7_51, lok7_52, lok7_53, lok7_54, lok7_55, lok7_56, lok7_57, lok7_58, lok7_59, lok7_60, lok7_61, lok7_62, lok7_63, lok7_64, lok7_65, lok7_66, lok7_67, lok7_68, lok7_69, lok7_70, lok7_71, lok7_72, lok7_73, lok7_74, lok7_75, lok7_76, lok7_77, lok7_78, lok7_79, lok7_80, lok7_81, lok7_82, lok7_83, lok7_84, lok7_85, lok7_86, lok7_87, lok7_88, lok7_89, lok7_90, lok7_91, lok7_92, lok7_93, lok7_94, lok7_95, lok7_96, lok7_97, lok7_98, lok7_99, lok7_100, lok7_101, lok7_102, lok7_103, lok7_104, lok7_105, lok7_106, lok7_107, lok7_108, lok7_109, lok7_110, lok7_111, lok7_112, lok7_113, lok7_114, lok7_115, lok7_116, lok7_117, lok7_118, lok7_119, lok7_120, lok7_121, lok7_122, lok7_123, lok7_124, lok7_125, lok7_126, lok7_127, lok7_128, lok7_129, lok7_130, lok7_131, lok7_132, lok7_133, lok7_134, lok7_135, lok7_136, lok7_137, lok7_138, lok7_139, lok7_140, lok7_141, lok7_142, lok7_143, lok7_144, lok7_145, lok7_146, lok7_147, Bool.and_self]

theorem rays7_sound : ∀ g ∈ listed7, FanRay (ofZ 7 g) :=
  listed_fanRay H7 H7_eq listed7 lcerts7 lcerts7_fst lcerts7_ok


end FanO
