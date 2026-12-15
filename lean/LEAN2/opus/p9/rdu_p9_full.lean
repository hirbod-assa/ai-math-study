/-
rdu:p9 (Proposition "carry-over of two further items"), unconditional.
(1) Every double-cautious preference (Choquet expected utility with affine utility `U x = p x + q` and a
    capacity that is monotone, normalised, event-cautious and weight-cautious, on bounded measurable acts of an
    arbitrary measurable state space) is AC-convex -- the cited fact, proved in `P9Super.ceu_ACconvex` --
    hence T-convex for T = T_min, T_max, T_min ∪ T_max (`Tconvex_of_ACconvex` of `rduP9.lean`, no hypothesis left).
(2) The known example (`Ω = [0,1]`, `U x = x`, capacity `Wex`) is double-cautious, hence AC-convex and T-convex
    for the three classes, and it is not convex: `V(X) = V(Y) = 1/5 > V((X+Y)/2) = sqrt(8/25)/4`.
-/
import Mathlib
import P9Lebesgue

namespace P9

universe u

theorem ceu_Tconvex {Ω : Type u} [MeasurableSpace Ω] {W : Set Ω → ℝ}
    (hW : DoubleCautious W) (p q : ℝ) :
    TConvex (ceuPref W p q) Tmin ∧ TConvex (ceuPref W p q) Tmax ∧
    TConvex (ceuPref W p q) (fun X Y => Tmin X Y ∨ Tmax X Y) :=
  Tconvex_of_ACconvex _ (ceu_ACconvex hW p q)

theorem rdu_p9_full :
    (∀ {Ω : Type u} [MeasurableSpace Ω] (W : Set Ω → ℝ) (p q : ℝ), DoubleCautious W →
        TConvex (ceuPref W p q) AC ∧ TConvex (ceuPref W p q) Tmin ∧ TConvex (ceuPref W p q) Tmax ∧
        TConvex (ceuPref W p q) (fun X Y => Tmin X Y ∨ Tmax X Y)) ∧
    (DoubleCautious Wex ∧
        TConvex (ceuPref Wex 1 0) AC ∧ TConvex (ceuPref Wex 1 0) Tmin ∧ TConvex (ceuPref Wex 1 0) Tmax ∧
        TConvex (ceuPref Wex 1 0) (fun X Y => Tmin X Y ∨ Tmax X Y) ∧
        ¬ TConvex (ceuPref Wex 1 0) (fun _ _ => True) ∧
        choquet Wex Xo = 1/5 ∧ choquet Wex Yo = 1/5 ∧
        choquet Wex (fun ω => 1/2 * Xo ω + (1 - 1/2) * Yo ω) = Real.sqrt (8/25) / 4 ∧
        Real.sqrt (8/25) / 4 < 1/5) := by
  refine ⟨fun W p q hW => ?_, ?_⟩
  · have hAC := ceu_ACconvex hW p q
    exact ⟨hAC, ceu_Tconvex hW p q⟩
  · have hAC := ceu_ACconvex Wex_doubleCautious 1 0
    have htc := Tconvex_of_ACconvex (ceuPref Wex 1 0) hAC
    refine ⟨Wex_doubleCautious, hAC, htc.1, htc.2.1, htc.2.2, ex_not_convex, ex_V_X, ex_V_Y, ex_V_mid, ?_⟩
    have : Real.sqrt (8/25) < 4/5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- The example as stated, with completed Lebesgue events and nonnegative outcomes. -/
theorem rdu_p9_lebesgue_example :
    @DoubleCautious LebOm _ Wex ∧
    TConvex lebesguePref AC ∧ TConvex lebesguePref Tmin ∧ TConvex lebesguePref Tmax ∧
    TConvex lebesguePref (fun X Y => Tmin X Y ∨ Tmax X Y) ∧
    ¬ TConvex lebesguePref (fun _ _ => True) ∧
    choquet Wex Xo = 1/5 ∧ choquet Wex Yo = 1/5 ∧
    choquet Wex (fun ω => 1/2 * Xo ω + (1 - 1/2) * Yo ω) = Real.sqrt (8/25) / 4 ∧
    Real.sqrt (8/25) / 4 < 1/5 := by
  have hAC := lebesguePref_convexOn (ceu_ACconvex Wex_lebesgue_doubleCautious 1 0)
  have htc := Tconvex_of_ACconvex lebesguePref hAC
  refine ⟨Wex_lebesgue_doubleCautious, hAC, htc.1, htc.2.1, htc.2.2,
    ex_lebesgue_not_convex, ex_V_X, ex_V_Y, ex_V_mid, ?_⟩
  have : Real.sqrt (8/25) < 4/5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end P9

#print axioms P9.rdu_p9_full
#print axioms P9.ceu_ACconvex
#print axioms P9.choquet_concave_AC
#print axioms P9.choquet_superadd_AC
#print axioms P9.choquet_eq_bounds
#print axioms P9.choquet_smul
#print axioms P9.Wex_doubleCautious
#print axioms P9.ex_choquet
#print axioms P9.ex_not_convex
#print axioms P9.Tconvex_of_ACconvex
#print axioms P9.rdu_p9_lebesgue_example
#print axioms P9.Wex_lebesgue_doubleCautious
#print axioms P9.ex_lebesgue_not_convex
#print axioms P9.ceu_Tconvex
