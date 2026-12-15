import FanTree5_0
import FanTree5_1
import FanTree5_2
import FanTree5_3
import FanTree5_4
import FanTree5_5
import FanTree5_6
import FanTree5_7
import FanTree5_8
import FanTree5_9
import FanTree5_10
import FanTree5_11
import FanTree5_12
import FanTree5_13
import FanTree5_14
import FanTree5_15
import FanTree5_16
import FanTree5_17
import FanTree5_18

/-! Completeness of the referee list for n = 5. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace FanO

theorem good5_root : Good 5 listed5 [] [] :=
  (good_split listed5 15 [] [] (good_split listed5 16 [15] [] (good_split listed5 17 [16, 15] [] (good_split listed5 18 [17, 16, 15] [] (good_split listed5 19 [18, 17, 16, 15] [] good5_0 good5_1) (good_split listed5 19 [17, 16, 15] [18] (good_split listed5 20 [19, 17, 16, 15] [18] good5_2 good5_3) (good_split listed5 20 [17, 16, 15] [19, 18] good5_4 (good_split listed5 21 [17, 16, 15] [20, 19, 18] good5_5 good5_6)))) (good_split listed5 18 [16, 15] [17] (good_split listed5 19 [18, 16, 15] [17] (good_split listed5 20 [19, 18, 16, 15] [17] good5_7 good5_8) (good_split listed5 20 [18, 16, 15] [19, 17] good5_9 (good_split listed5 21 [18, 16, 15] [20, 19, 17] good5_10 good5_11))) (good_split listed5 19 [16, 15] [18, 17] (good_split listed5 20 [19, 16, 15] [18, 17] good5_12 (good_split listed5 21 [19, 16, 15] [20, 18, 17] good5_13 good5_14)) (good_split listed5 20 [16, 15] [19, 18, 17] good5_15 (good_split listed5 21 [16, 15] [20, 19, 18, 17] (good_split listed5 22 [21, 16, 15] [20, 19, 18, 17] good5_16 good5_17) good5_18))))) (good_split listed5 17 [15] [16] (good_split listed5 18 [17, 15] [16] (good_split listed5 19 [18, 17, 15] [16] (good_split listed5 20 [19, 18, 17, 15] [16] good5_19 good5_20) (good_split listed5 20 [18, 17, 15] [19, 16] (good_split listed5 21 [20, 18, 17, 15] [19, 16] good5_21 (good_split listed5 22 [20, 18, 17, 15] [21, 19, 16] good5_22 good5_23)) (good_split listed5 21 [18, 17, 15] [20, 19, 16] good5_24 good5_25))) (good_split listed5 19 [17, 15] [18, 16] (good_split listed5 20 [19, 17, 15] [18, 16] good5_26 good5_27) (good_split listed5 20 [17, 15] [19, 18, 16] (good_split listed5 21 [20, 17, 15] [19, 18, 16] good5_28 (good_split listed5 22 [20, 17, 15] [21, 19, 18, 16] good5_29 good5_30)) (good_split listed5 21 [17, 15] [20, 19, 18, 16] good5_31 good5_32)))) (good_split listed5 18 [15] [17, 16] (good_split listed5 19 [18, 15] [17, 16] (good_split listed5 20 [19, 18, 15] [17, 16] good5_33 good5_34) (good_split listed5 20 [18, 15] [19, 17, 16] (good_split listed5 21 [20, 18, 15] [19, 17, 16] (good_split listed5 22 [21, 20, 18, 15] [19, 17, 16] good5_35 good5_36) (good_split listed5 22 [20, 18, 15] [21, 19, 17, 16] good5_37 good5_38)) (good_split listed5 21 [18, 15] [20, 19, 17, 16] (good_split listed5 22 [21, 18, 15] [20, 19, 17, 16] good5_39 good5_40) good5_41))) (good_split listed5 19 [15] [18, 17, 16] (good_split listed5 20 [19, 15] [18, 17, 16] good5_42 good5_43) (good_split listed5 20 [15] [19, 18, 17, 16] (good_split listed5 21 [20, 15] [19, 18, 17, 16] (good_split listed5 22 [21, 20, 15] [19, 18, 17, 16] good5_44 good5_45) (good_split listed5 22 [20, 15] [21, 19, 18, 17, 16] good5_46 good5_47)) (good_split listed5 21 [15] [20, 19, 18, 17, 16] good5_48 good5_49)))))) (good_split listed5 16 [] [15] (good_split listed5 17 [16] [15] (good_split listed5 18 [17, 16] [15] (good_split listed5 19 [18, 17, 16] [15] (good_split listed5 20 [19, 18, 17, 16] [15] good5_50 (good_split listed5 21 [19, 18, 17, 16] [20, 15] good5_51 good5_52)) (good_split listed5 20 [18, 17, 16] [19, 15] good5_53 (good_split listed5 21 [18, 17, 16] [20, 19, 15] good5_54 good5_55))) (good_split listed5 19 [17, 16] [18, 15] (good_split listed5 20 [19, 17, 16] [18, 15] good5_56 (good_split listed5 21 [19, 17, 16] [20, 18, 15] good5_57 (good_split listed5 22 [19, 17, 16] [21, 20, 18, 15] good5_58 good5_59))) (good_split listed5 20 [17, 16] [19, 18, 15] good5_60 (good_split listed5 21 [17, 16] [20, 19, 18, 15] good5_61 (good_split listed5 22 [17, 16] [21, 20, 19, 18, 15] good5_62 good5_63))))) (good_split listed5 18 [16] [17, 15] (good_split listed5 19 [18, 16] [17, 15] (good_split listed5 20 [19, 18, 16] [17, 15] good5_64 (good_split listed5 21 [19, 18, 16] [20, 17, 15] (good_split listed5 22 [21, 19, 18, 16] [20, 17, 15] good5_65 good5_66) (good_split listed5 22 [19, 18, 16] [21, 20, 17, 15] good5_67 good5_68))) (good_split listed5 20 [18, 16] [19, 17, 15] good5_69 (good_split listed5 21 [18, 16] [20, 19, 17, 15] (good_split listed5 22 [21, 18, 16] [20, 19, 17, 15] good5_70 (good_split listed5 0 [21, 18, 16] [22, 20, 19, 17, 15] good5_71 good5_72)) good5_73))) (good_split listed5 19 [16] [18, 17, 15] (good_split listed5 20 [19, 16] [18, 17, 15] good5_74 (good_split listed5 21 [19, 16] [20, 18, 17, 15] (good_split listed5 22 [21, 19, 16] [20, 18, 17, 15] good5_75 good5_76) (good_split listed5 22 [19, 16] [21, 20, 18, 17, 15] good5_77 good5_78))) (good_split listed5 20 [16] [19, 18, 17, 15] good5_79 (good_split listed5 21 [16] [20, 19, 18, 17, 15] (good_split listed5 22 [21, 16] [20, 19, 18, 17, 15] good5_80 good5_81) good5_82))))) (good_split listed5 17 [] [16, 15] (good_split listed5 18 [17] [16, 15] (good_split listed5 19 [18, 17] [16, 15] (good_split listed5 20 [19, 18, 17] [16, 15] (good_split listed5 21 [20, 19, 18, 17] [16, 15] good5_83 good5_84) (good_split listed5 21 [19, 18, 17] [20, 16, 15] good5_85 good5_86)) (good_split listed5 20 [18, 17] [19, 16, 15] (good_split listed5 21 [20, 18, 17] [19, 16, 15] good5_87 (good_split listed5 22 [20, 18, 17] [21, 19, 16, 15] good5_88 good5_89)) good5_90)) (good_split listed5 19 [17] [18, 16, 15] (good_split listed5 20 [19, 17] [18, 16, 15] (good_split listed5 21 [20, 19, 17] [18, 16, 15] good5_91 (good_split listed5 22 [20, 19, 17] [21, 18, 16, 15] good5_92 good5_93)) (good_split listed5 21 [19, 17] [20, 18, 16, 15] good5_94 (good_split listed5 22 [19, 17] [21, 20, 18, 16, 15] good5_95 good5_96))) (good_split listed5 20 [17] [19, 18, 16, 15] (good_split listed5 21 [20, 17] [19, 18, 16, 15] good5_97 (good_split listed5 22 [20, 17] [21, 19, 18, 16, 15] (good_split listed5 0 [22, 20, 17] [21, 19, 18, 16, 15] good5_98 good5_99) good5_100)) good5_101))) (good_split listed5 18 [] [17, 16, 15] (good_split listed5 19 [18] [17, 16, 15] (good_split listed5 20 [19, 18] [17, 16, 15] (good_split listed5 21 [20, 19, 18] [17, 16, 15] good5_102 good5_103) (good_split listed5 21 [19, 18] [20, 17, 16, 15] (good_split listed5 22 [21, 19, 18] [20, 17, 16, 15] good5_104 good5_105) good5_106)) (good_split listed5 20 [18] [19, 17, 16, 15] (good_split listed5 21 [20, 18] [19, 17, 16, 15] (good_split listed5 22 [21, 20, 18] [19, 17, 16, 15] good5_107 good5_108) good5_109) good5_110)) (good_split listed5 19 [] [18, 17, 16, 15] (good_split listed5 20 [19] [18, 17, 16, 15] good5_111 good5_112) (good_split listed5 20 [] [19, 18, 17, 16, 15] (good_split listed5 21 [20] [19, 18, 17, 16, 15] good5_113 good5_114) good5_115))))))

/-- **completeness** : every extreme ray of every cell is generated by a listed vector -/
theorem rays5_complete : ∀ p : Pt 5, FanRay p → ∃ g ∈ listed5, ∃ c : ℝ, 0 < c ∧ p = c • ofZ 5 g := by
  intro p hp
  exact good5_root p (fanRay_kerLine hp) (by simp) (by simp)

/-- the extreme rays of the fan for n = 5: exactly the 302 listed rays -/
theorem rays5_exact :
    (∀ p : Pt 5, FanRay p → ∃ g ∈ listed5, ∃ c : ℝ, 0 < c ∧ p = c • ofZ 5 g) ∧
    (∀ g ∈ listed5, FanRay (ofZ 5 g)) ∧
    listed5.Pairwise (fun g h => ¬ ∃ c : ℝ, 0 < c ∧ ofZ 5 g = c • ofZ 5 h) ∧
    listed5.length = 302 :=
  ⟨rays5_complete, rays5_sound, rays5_distinct, rays5_count⟩

/-- no extreme ray has a sum `Z = X + Y` of mixed sign -/
theorem rays5_zsign : ∀ p : Pt 5, FanRay p → (∀ i, 0 ≤ p.1 i + p.2 i) ∨ (∀ i, p.1 i + p.2 i ≤ 0) :=
  zsign_of listed5 listed5_z rays5_complete

end FanO

#print axioms FanO.rays5_exact
#print axioms FanO.rays5_zsign
