/-
amb:rem:polygon — an equivalent polygon formula.

The threshold equals (1-t)/(1+t), where t is the smallest ratio of the
length of an antiparallel edge to the length of the given edge, with
missing antiparallel edges counted as zero.

This file factors out the geometric inputs. The first index runs over
oriented edges of the polygon, with original positive length e and
opposite length f (zero if missing). The second index runs over the edges
of the difference body, with lengths E and F of the two exposed faces
(vertices have length zero). The hypotheses identify the length data:
each original edge supplies a difference-body edge where it is the
minimising face, and each difference-body edge either has such an edge
as its minimising face or has a vertex there and an edge opposite. The
summand threshold theorem is supplied in its explicit finite maximum
form. The geometric identifications and summand theorem are not proved here.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

open Finset
namespace AmbPolygon

noncomputable def transform (t : ℝ) : ℝ := (1-t)/(1+t)

lemma antitone_transform {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    transform y ≤ transform x := by
  unfold transform
  have hy : 0 ≤ y := hx.trans hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1+y) (by linarith : 0 < 1+x)]
  nlinarith only [hxy]

lemma edge_formula {e f : ℝ} (he : 0 < e) (hf : 0 ≤ f) :
    (e-f)/(e+f) = transform (f/e) := by
  have hd : 0 < e+f := add_pos_of_pos_of_nonneg he hf
  have hd' : 0 < 1+f/e := by linarith [div_nonneg hf he.le]
  unfold transform
  rw [div_eq_div_iff hd.ne' hd'.ne']
  field_simp

/-- Finite minimum and maximum version, using positive and zero face lengths. -/
theorem polygon_formula {ι κι : Type*} (P : Finset ι) (D : Finset κι)
    (hP : P.Nonempty) (hD : D.Nonempty) (e f : ι → ℝ) (E F : κι → ℝ)
    (he : ∀ i ∈ P, 0 < e i) (hf : ∀ i ∈ P, 0 ≤ f i)
    (forward : ∀ i ∈ P, ∃ j ∈ D, F j = e i ∧ E j = f i)
    (backward : ∀ j ∈ D, (∃ i ∈ P, F j = e i ∧ E j = f i) ∨ (F j = 0 ∧ 0 < E j))
    (κ : ℝ)
    (threshold : κ = D.sup' hD (fun j => (F j-E j)/(F j+E j))) :
    κ = transform (P.inf' hP (fun i => f i/e i)) := by
  let t := P.inf' hP (fun i => f i/e i)
  have ht : 0 ≤ t := Finset.le_inf' _ _ (fun i hi => div_nonneg (hf i hi) (he i hi).le)
  rw [threshold]
  change D.sup' hD _ = transform t
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    rcases backward j hj with ⟨i,hi,hF,hE⟩ | ⟨hF,hE⟩
    · rw [hE, hF, edge_formula (he i hi) (hf i hi)]
      exact antitone_transform ht (Finset.inf'_le _ hi)
    · rw [hF, zero_sub, zero_add, neg_div, div_self hE.ne']
      unfold transform
      rw [le_div_iff₀ (by linarith : 0 < 1+t)]
      linarith
  · obtain ⟨i,hi,hit⟩ := Finset.exists_mem_eq_inf' hP (fun i => f i/e i)
    obtain ⟨j,hj,hF,hE⟩ := forward i hi
    have hj' := Finset.le_sup' (fun j => (F j-E j)/(F j+E j)) hj
    rw [hF, hE, edge_formula (he i hi) (hf i hi), ← hit] at hj'
    exact hj'

end AmbPolygon

#print axioms AmbPolygon.polygon_formula
