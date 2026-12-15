import amb_thm_dim_full

/-!
Non-vacuity of the hypotheses of (iv) (opus/dim, 12 Dec 2026): the triangle of `AmbIV`
(`q = (2/5,1/4,7/20)`, `r = (1/2,1/3,1/6)`, `s = (1/3,1/6,1/2)`) is a polygon in `Δ` with
nonempty relative interior (`¬ Collinear`) and `q` is a free vertex.  So `AmbPoly.dim_iv` applies
to at least one polygon (and gives a second element of `J(C, v)` there).
-/

set_option linter.all false
open Finset
open scoped Matrix
open Amb

namespace AmbWitness

/-- a strictly exposed point of `conv V` is an extreme point -/
lemma extreme_of_exposed {S : Type*} [Fintype S] [DecidableEq S] {V : Finset (S → ℝ)}
    {q φ : S → ℝ} (hq : q ∈ V) (h : ∀ w ∈ V, w ≠ q → q ⬝ᵥ φ < w ⬝ᵥ φ) :
    q ∈ (AmbPoly.polyC V).extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨AmbPoly.mem_polyC hq, fun x1 hx1 x2 hx2 hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, e⟩ := hseg
  have hle : ∀ p ∈ AmbPoly.polyC V, q ⬝ᵥ φ ≤ p ⬝ᵥ φ := fun p hp => by
    by_cases hpq : p = q
    · rw [hpq]
    · exact (AmbPoly.strict_uniq h hq p hp hpq).le
  have hq' : q ⬝ᵥ φ = a * (x1 ⬝ᵥ φ) + b * (x2 ⬝ᵥ φ) := by
    rw [← e, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have h1 := hle x1 hx1
  have h2 := hle x2 hx2
  have eq : q ⬝ᵥ φ = a * (q ⬝ᵥ φ) + b * (q ⬝ᵥ φ) := by rw [← add_mul, hab, one_mul]
  constructor
  · by_contra hne
    have := AmbPoly.strict_uniq h hq x1 hx1 hne
    nlinarith [mul_lt_mul_of_pos_left this ha, mul_le_mul_of_nonneg_left h2 hb.le]
  · by_contra hne
    have := AmbPoly.strict_uniq h hq x2 hx2 hne
    nlinarith [mul_lt_mul_of_pos_left this hb, mul_le_mul_of_nonneg_left h1 ha.le]

/-- the triangle's vertex set -/
noncomputable def V3 : Finset (Fin 3 → ℝ) := {AmbIV.qv, AmbIV.rv, AmbIV.sv}

lemma V3_coe : (V3 : Set (Fin 3 → ℝ)) = {AmbIV.qv, AmbIV.rv, AmbIV.sv} := by
  simp [V3]

lemma rv_ne_qv : AmbIV.rv ≠ AmbIV.qv := fun h => by
  have := congrFun h 0; norm_num [AmbIV.rv, AmbIV.qv] at this
lemma sv_ne_qv : AmbIV.sv ≠ AmbIV.qv := fun h => by
  have := congrFun h 0; norm_num [AmbIV.sv, AmbIV.qv] at this

theorem triangle_instance :
    (∀ v ∈ V3, v ∈ stdSimplex ℝ (Fin 3)) ∧ ¬ Collinear ℝ (V3 : Set (Fin 3 → ℝ)) ∧
    AmbIV.qv ∈ (AmbPoly.polyC V3).extremePoints ℝ ∧
    ¬ AmbPoly.Pinned (AmbPoly.polyC V3) AmbIV.qv := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    simp only [V3, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;>
      exact ⟨fun i => by fin_cases i <;> norm_num [AmbIV.qv, AmbIV.rv, AmbIV.sv],
        by simp [Fin.sum_univ_three, AmbIV.qv, AmbIV.rv, AmbIV.sv]; norm_num⟩
  · intro hcol
    rw [collinear_iff_of_mem (p₀ := AmbIV.qv) (by rw [V3_coe]; simp)] at hcol
    obtain ⟨w, hw⟩ := hcol
    obtain ⟨r1, h1⟩ := hw AmbIV.rv (by rw [V3_coe]; simp)
    obtain ⟨r2, h2⟩ := hw AmbIV.sv (by rw [V3_coe]; simp)
    rw [vadd_eq_add] at h1 h2
    have e1 : AmbIV.rv - AmbIV.qv = r1 • w := by rw [h1]; abel
    have e2 : AmbIV.sv - AmbIV.qv = r2 • w := by rw [h2]; abel
    have := AmbIV.tri_nondeg r2 (-r1) (by rw [e1, e2, smul_smul, smul_smul, neg_mul, mul_comm,
      neg_smul, add_neg_cancel])
    have hr1 : r1 = 0 := by linarith [this.2]
    apply rv_ne_qv
    rw [← sub_eq_zero, e1, hr1, zero_smul]
  · refine extreme_of_exposed (φ := AmbIV.ptQ) (by simp [V3]) (fun w hw hwq => ?_)
    simp only [V3, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact absurd rfl hwq
    · exact AmbIV.qv_lt_rv_ptQ
    · exact AmbIV.qv_lt_sv_ptQ
  · intro hp
    apply AmbIV.qv_not_pinned
    unfold AmbPoly.Pinned AmbPoly.polyC at hp
    rw [V3_coe] at hp
    exact hp

/-- hence (iv) produces a second element for this triangle -/
theorem triangle_second :
    ∃ I : (Fin 3 → ℝ) → ℝ, IB I ∧ convexHull ℝ (limSet I) = AmbPoly.polyC V3 ∧
      (∀ A : Finset (Fin 3), I (one A) = AmbPoly.minC (AmbPoly.polyC V3) (one A)) ∧
      I ≠ AmbPoly.minC (AmbPoly.polyC V3) := by
  obtain ⟨h1, h2, h3, h4⟩ := triangle_instance
  exact (AmbPoly.dim_iv V3 h1 h2 AmbIV.qv h3 h4).2

end AmbWitness

#print axioms AmbWitness.triangle_instance
#print axioms AmbWitness.triangle_second
