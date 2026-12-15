/-
rdu:ev (opus/ev) -- sanity check of the Choquet integral `choquet` against the exact values printed by the
script H12team/E5/t4_ceu_convexity.py (t4_ceu_convexity.out.txt, instances C4 and C4b).
C4 : W(singleton) = 0, W(pair) = 9/10; X = (0,0,-1), Y = (-1,0,0): CEU_X = CEU_Y = -1/10, CEU_mid = -1/2.
C4b: W(singleton) = W(pair) = 1/2;     X = (1,0,0), Y = (0,1,0):  CEU_X = CEU_Y = 1/2,   CEU_mid = 1/4.
-/
import EvChoq

namespace RduEv

def WC4 : Finset (Fin 3) → ℚ := fun A => if A.card ≤ 1 then 0 else if A.card = 2 then 9 / 10 else 1
def WC4b : Finset (Fin 3) → ℚ := fun A => if A.card = 0 then 0 else if A.card ≤ 2 then 1 / 2 else 1

theorem sanity_C4 :
    choquet WC4 ![0, 0, -1] = -1 / 10 ∧ choquet WC4 ![-1, 0, 0] = -1 / 10 ∧
      choquet WC4 ![-1 / 2, 0, -1 / 2] = -1 / 2 := by
  decide +kernel

theorem sanity_C4b :
    choquet WC4b ![1, 0, 0] = 1 / 2 ∧ choquet WC4b ![0, 1, 0] = 1 / 2 ∧
      choquet WC4b ![1 / 2, 1 / 2, 0] = 1 / 4 := by
  decide +kernel

end RduEv
