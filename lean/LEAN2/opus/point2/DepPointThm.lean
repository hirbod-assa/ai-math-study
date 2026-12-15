/-
dep:point:thm (opus/point2), final module: dependency audit of the main theorems.

Setting of the claim: `Ω` a standard Borel space, `P` an atomless Borel probability measure
(`[StandardBorelSpace Ω] [IsProbabilityMeasure P] [NullSingletonClass P]`; in this Mathlib
`NoAtoms` is an alias of `NullSingletonClass`: every point has measure zero), `g` measurable,
essentially bounded, `∫ g dP = 0`.

Unconditional (part (i), law of g with finitely many atoms and no atomless part, sharp range):
  DepPoint.dep_point_thm_i_finite        (headline form, with `InvMP` = Definition defimp)
  DepPoint.model_finite_range(_ess), DepPoint.standard_finite_range(_ess, ')
Conditional on the single hypothesis `DepPoint.EpsRange` (Lemma depP:point:thmA, the ε-range
version on the model), part (i) for every bounded g, sharp range:
  DepPoint.dep_point_thm_i_of_eps        (headline form)
  DepPoint.sharp_of_eps(_ess), DepPoint.standard_sharp_of_eps
Fact (F1) (mod-0 isomorphism with ([0,1), Leb)) is proved: DepPoint.exists_mod0_iso.
Part (ii) of the theorem is not formalised.
-/
import PointSol
import CumMap
import Rotation
import Pairing
import Main
import Countable
import Level
import Piece
import Sharp
import Cdf
import StdSpace
import Remarks

#print axioms DepPoint.model_finite_range
#print axioms DepPoint.model_finite_range_ess
#print axioms DepPoint.standard_finite_range
#print axioms DepPoint.standard_finite_range_ess
#print axioms DepPoint.standard_finite_range'
#print axioms DepPoint.sol_two_valued
#print axioms DepPoint.Sol.glue_iUnion
#print axioms DepPoint.eps_piece
#print axioms DepPoint.sol_no_top
#print axioms DepPoint.sharp_of_eps
#print axioms DepPoint.sharp_of_eps_ess
#print axioms DepPoint.standard_sharp_of_eps
#print axioms DepPoint.exists_mod0_iso
#print axioms DepPoint.invMP_of_ae
#print axioms DepPoint.dep_point_thm_i_finite
#print axioms DepPoint.dep_point_thm_i_of_eps
#print axioms DepPoint.epsRange_of_epsFactor
#print axioms DepPoint.dep_point_thm_i_of_epsFactor
