import amb_dim_poly

/-!
Claim `amb:thm:dim`, part (iv) for EVERY polygon with three states (opus/dim, 12 Dec 2026).

Geometry (`AmbPoly.setup_of_polygon`): `V` a finite set of probability vectors on three states with
`conv V` not contained in a line (`¬ Collinear ℝ V`, i.e. the polygon has nonempty interior relative
to the plane of `Δ`), and `q` a vertex (extreme point) of `conv V`.  Then there are `r, s ∈ V` with
`r - q`, `s - q` linearly independent and `conv V ⊆ q + cone(r - q, s - q)` (the two edges at `q`).
Method: a functional exposing `q`; the "slope" `m(v-q)/ℓ(v-q)` on the plane `Σ x = 0`; `r`, `s`
maximise and minimise it.

Main results:
* `AmbPoly.dim_iv`: for such `V` and a FREE vertex `q` (not pinned), `min_C` and a second functional
  `I ≠ min_C` both lie in `J(C, v)` with `v(A) = min_C p(A)` (invariant biseparable, revealed set
  `∂I(0) = conv{lim ∇I} = C`, same bets).
* `AmbPoly.dim_iv_iff`: `min_C` is the only element of `J(C, v)` iff every vertex of `C` is pinned
  (the backward direction is (iii), `AmbDim.dim_iii`).
-/

set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix
open Amb

namespace AmbPoly

lemma sum3 (x : Fin 3 → ℝ) : ∑ i, x i = x 0 + x 1 + x 2 := Fin.sum_univ_three x

lemma dot3' (w φ : Fin 3 → ℝ) : w ⬝ᵥ φ = w 0 * φ 0 + w 1 * φ 1 + w 2 * φ 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma simplex_sum {v : Fin 3 → ℝ} (hv : v ∈ stdSimplex ℝ (Fin 3)) : v 0 + v 1 + v 2 = 1 := by
  rw [← sum3]; exact hv.2

/-- two vectors of the plane `Σ x = 0` with the same values of the two forms are equal -/
lemma plane_ext {l0 l1 : ℝ} (hL : 0 < l0 ^ 2 + l1 ^ 2) {x y : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 0) (hy : y 0 + y 1 + y 2 = 0)
    (e1 : l0 * x 0 + l1 * x 1 = l0 * y 0 + l1 * y 1)
    (e2 : -l1 * x 0 + l0 * x 1 = -l1 * y 0 + l0 * y 1) : x = y := by
  have h0 : x 0 = y 0 := by
    have : (l0 ^ 2 + l1 ^ 2) * (x 0 - y 0) = 0 := by linear_combination l0 * e1 - l1 * e2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have h1 : x 1 = y 1 := by
    have : (l0 ^ 2 + l1 ^ 2) * (x 1 - y 1) = 0 := by linear_combination l1 * e1 + l0 * e2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · show x 2 = y 2
    linarith

/-- **geometry**: a vertex of a 2-dimensional polygon on three states has two edge points -/
theorem setup_of_polygon (V : Finset (Fin 3 → ℝ)) (hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ (Fin 3))
    (hnc : ¬ Collinear ℝ (V : Set (Fin 3 → ℝ))) {q : Fin 3 → ℝ}
    (hq : q ∈ (polyC V).extremePoints ℝ) : ∃ D : Setup (Fin 3), D.V = V ∧ D.q = q := by
  obtain ⟨hqV, ψ, hψ⟩ := exposed_of_extreme hq
  set l0 := ψ 0 - ψ 2 with hl0
  set l1 := ψ 1 - ψ 2 with hl1
  let Lf : (Fin 3 → ℝ) → ℝ := fun x => l0 * x 0 + l1 * x 1
  let Mf : (Fin 3 → ℝ) → ℝ := fun x => -l1 * x 0 + l0 * x 1
  have hsum : ∀ v ∈ V, (v - q) 0 + (v - q) 1 + (v - q) 2 = 0 := by
    intro v hv
    simp only [Pi.sub_apply]
    linarith [simplex_sum (hΔ v hv), simplex_sum (hΔ q hqV)]
  have hLpos : ∀ v ∈ V, v ≠ q → 0 < Lf (v - q) := by
    intro v hv hvq
    have h := hψ v hv hvq
    rw [dot3', dot3'] at h
    have hs := hsum v hv
    simp only [Pi.sub_apply] at hs
    simp only [Lf, Pi.sub_apply]
    rw [hl0, hl1]
    have e : (ψ 0 - ψ 2) * (v 0 - q 0) + (ψ 1 - ψ 2) * (v 1 - q 1) =
        (v 0 * ψ 0 + v 1 * ψ 1 + v 2 * ψ 2) - (q 0 * ψ 0 + q 1 * ψ 1 + q 2 * ψ 2) := by
      linear_combination (-ψ 2) * hs
    rw [e]; linarith
  -- `V` has a point other than `q`
  have hV' : (V.erase q).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    apply hnc
    rw [collinear_iff_of_mem (Finset.mem_coe.mpr hqV)]
    refine ⟨0, fun p hp => ⟨0, ?_⟩⟩
    have : p = q := by
      by_contra hpq
      have : p ∈ V.erase q := Finset.mem_erase.mpr ⟨hpq, Finset.mem_coe.mp hp⟩
      rw [hc] at this
      exact absurd this (Finset.notMem_empty p)
    rw [this]; simp
  have hL : 0 < l0 ^ 2 + l1 ^ 2 := by
    obtain ⟨v, hv⟩ := hV'
    have h := hLpos v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
    by_contra hc
    have a0 : l0 = 0 := by nlinarith [sq_nonneg l0, sq_nonneg l1]
    have a1 : l1 = 0 := by nlinarith [sq_nonneg l0, sq_nonneg l1]
    simp only [Lf, a0, a1] at h
    linarith
  let t : (Fin 3 → ℝ) → ℝ := fun v => Mf (v - q) / Lf (v - q)
  obtain ⟨r, hr, hrmax⟩ := exists_max_image (V.erase q) t hV'
  obtain ⟨s, hs, hsmin⟩ := exists_min_image (V.erase q) t hV'
  have hrV := Finset.mem_of_mem_erase hr
  have hsV := Finset.mem_of_mem_erase hs
  have lr := hLpos r hrV (Finset.ne_of_mem_erase hr)
  have ls := hLpos s hsV (Finset.ne_of_mem_erase hs)
  -- `M = t · L`
  have hMt : ∀ v ∈ V.erase q, Mf (v - q) = t v * Lf (v - q) := by
    intro v hv
    have := hLpos v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
    simp only [t]
    field_simp
  have Llin : ∀ (a b : ℝ) (x y : Fin 3 → ℝ), Lf (a • x + b • y) = a * Lf x + b * Lf y := by
    intro a b x y; simp only [Lf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have Mlin : ∀ (a b : ℝ) (x y : Fin 3 → ℝ), Mf (a • x + b • y) = a * Mf x + b * Mf y := by
    intro a b x y; simp only [Mf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have slin : ∀ (a b : ℝ) (x y : Fin 3 → ℝ), x 0 + x 1 + x 2 = 0 → y 0 + y 1 + y 2 = 0 →
      (a • x + b • y) 0 + (a • x + b • y) 1 + (a • x + b • y) 2 = 0 := by
    intro a b x y hx hy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hx + b * hy
  -- the slopes are not all equal
  have hts : t s < t r := by
    rcases lt_or_eq_of_le (hsmin r hr) with h | h
    · exact h
    exfalso
    apply hnc
    set T := t r with hT
    set w : Fin 3 → ℝ := ![(l0 - l1 * T) / (l0 ^ 2 + l1 ^ 2), (l1 + l0 * T) / (l0 ^ 2 + l1 ^ 2),
      -((l0 - l1 * T) / (l0 ^ 2 + l1 ^ 2)) - (l1 + l0 * T) / (l0 ^ 2 + l1 ^ 2)] with hw
    have hw0 : w 0 = (l0 - l1 * T) / (l0 ^ 2 + l1 ^ 2) := rfl
    have hw1 : w 1 = (l1 + l0 * T) / (l0 ^ 2 + l1 ^ 2) := rfl
    have hw2 : w 2 = -((l0 - l1 * T) / (l0 ^ 2 + l1 ^ 2)) - (l1 + l0 * T) / (l0 ^ 2 + l1 ^ 2) := rfl
    have hwsum : w 0 + w 1 + w 2 = 0 := by rw [hw0, hw1, hw2]; ring
    have hLw : Lf w = 1 := by
      simp only [Lf]; rw [hw0, hw1]; field_simp; ring
    have hMw : Mf w = T := by
      simp only [Mf]; rw [hw0, hw1]; field_simp; ring
    rw [collinear_iff_of_mem (Finset.mem_coe.mpr hqV)]
    refine ⟨w, fun p hp => ?_⟩
    have hpV := Finset.mem_coe.mp hp
    by_cases hpq : p = q
    · exact ⟨0, by rw [hpq]; simp⟩
    · refine ⟨Lf (p - q), ?_⟩
      have hpe : p ∈ V.erase q := Finset.mem_erase.mpr ⟨hpq, hpV⟩
      have htp : t p = T := le_antisymm (hrmax p hpe) (h ▸ hsmin p hpe)
      have key : p - q = Lf (p - q) • w := by
        refine plane_ext hL (hsum p hpV) ?_ ?_ ?_
        · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination Lf (p - q) * hwsum
        · have := Llin (Lf (p - q)) 0 w w
          simp only [zero_smul, add_zero, zero_mul] at this
          show Lf (p - q) = Lf (Lf (p - q) • w)
          rw [this, hLw, mul_one]
        · have := Mlin (Lf (p - q)) 0 w w
          simp only [zero_smul, add_zero, zero_mul] at this
          show Mf (p - q) = Mf (Lf (p - q) • w)
          rw [this, hMw, hMt p hpe, htp, mul_comm]
      rw [vadd_eq_add, ← key]; abel
  -- the cone property
  have hcone : ∀ v ∈ V, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ v - q = α • (r - q) + β • (s - q) := by
    intro v hv
    by_cases hvq : v = q
    · exact ⟨0, 0, le_rfl, le_rfl, by rw [hvq]; simp⟩
    have hve : v ∈ V.erase q := Finset.mem_erase.mpr ⟨hvq, hv⟩
    have lv := hLpos v hv hvq
    have h1 := hrmax v hve
    have h2 := hsmin v hve
    have hd : 0 < t r - t s := by linarith
    refine ⟨Lf (v - q) * (t v - t s) / (Lf (r - q) * (t r - t s)),
      Lf (v - q) * (t r - t v) / (Lf (s - q) * (t r - t s)), ?_, ?_, ?_⟩
    · apply div_nonneg <;> [exact mul_nonneg lv.le (by linarith); exact (mul_pos lr hd).le]
    · apply div_nonneg <;> [exact mul_nonneg lv.le (by linarith); exact (mul_pos ls hd).le]
    · refine plane_ext hL (hsum v hv) (slin _ _ _ _ (hsum r hrV) (hsum s hsV)) ?_ ?_
      · show Lf (v - q) = Lf (_ • (r - q) + _ • (s - q))
        rw [Llin]
        field_simp
        ring
      · show Mf (v - q) = Mf (_ • (r - q) + _ • (s - q))
        rw [Mlin, hMt v hve, hMt r hr, hMt s hs]
        field_simp
        ring
  have hind : ∀ α β : ℝ, α • (r - q) + β • (s - q) = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have e1 : α * Lf (r - q) + β * Lf (s - q) = 0 := by
      rw [← Llin, h]; simp [Lf]
    have e2 : α * Mf (r - q) + β * Mf (s - q) = 0 := by
      rw [← Mlin, h]; simp [Mf]
    rw [hMt r hr, hMt s hs] at e2
    have hb : β * Lf (s - q) * (t r - t s) = 0 := by linear_combination t r * e1 - e2
    have hβ : β = 0 := by
      rcases mul_eq_zero.mp hb with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact h''
        · linarith
      · linarith
    have hα : α = 0 := by
      rw [hβ, zero_mul, add_zero] at e1
      rcases mul_eq_zero.mp e1 with h' | h'
      · exact h'
      · linarith
    exact ⟨hα, hβ⟩
  exact ⟨⟨V, q, r, s, hqV, hrV, hsV, hΔ, hcone, hind⟩, rfl, rfl⟩

/-- **(iv)** (`n = 3`).  `C = conv V` a polygon in `Δ` with nonempty relative interior
(`V` not collinear), `v(A) = min_C p(A)`, `q` a free vertex.  Then `min_C ∈ J(C, v)` and there is a
second element `I ∈ J(C, v)`, `I ≠ min_C`.  The revealed set is the document's Clarke set
`conv{lim ∇I(φ_i)}` (`convexHull ℝ (limSet I)`). -/
theorem dim_iv (V : Finset (Fin 3 → ℝ)) (hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ (Fin 3))
    (hnc : ¬ Collinear ℝ (V : Set (Fin 3 → ℝ))) (q : Fin 3 → ℝ)
    (hq : q ∈ (polyC V).extremePoints ℝ) (hfree : ¬ Pinned (polyC V) q) :
    (IB (minC (polyC V)) ∧ convexHull ℝ (limSet (minC (polyC V))) = polyC V) ∧
    ∃ I : (Fin 3 → ℝ) → ℝ, IB I ∧ convexHull ℝ (limSet I) = polyC V ∧
      (∀ A : Finset (Fin 3), I (one A) = minC (polyC V) (one A)) ∧ I ≠ minC (polyC V) := by
  obtain ⟨D, hDV, hDq⟩ := setup_of_polygon V hΔ hnc hq
  subst hDV hDq
  obtain ⟨h1, h2⟩ := Cset_minC D.hV D.hΔ
  obtain ⟨g1, g2, g3, g4⟩ := D.iv_setup hfree
  refine ⟨⟨h1, by rw [h1.clarke_eq, h2]⟩, D.Fn, g1, by rw [g1.clarke_eq, g2], g3, g4⟩

/-- **(iv), the criterion** (`n = 3`): for a polygon with nonempty relative interior and
`v(A) = min_C p(A)`, `min_C` is the only element of `J(C, v)` iff every vertex is pinned. -/
theorem dim_iv_iff (V : Finset (Fin 3 → ℝ)) (hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ (Fin 3))
    (hnc : ¬ Collinear ℝ (V : Set (Fin 3 → ℝ))) :
    (∀ I : (Fin 3 → ℝ) → ℝ, IB I → convexHull ℝ (limSet I) = polyC V →
      (∀ A : Finset (Fin 3), I (one A) = minC (polyC V) (one A)) → I = minC (polyC V)) ↔
    ∀ q ∈ (polyC V).extremePoints ℝ, Pinned (polyC V) q := by
  classical
  constructor
  · intro huniq q hq
    by_contra hfree
    obtain ⟨-, I, h1, h2, h3, h4⟩ := dim_iv V hΔ hnc q hq hfree
    exact h4 (huniq I h1 h2 h3)
  · intro hpin I hI hC hb
    set E := V.filter (fun v => v ∈ (polyC V).extremePoints ℝ) with hE
    have hEC : convexHull ℝ (E : Set (Fin 3 → ℝ)) = polyC V := polyC_ext V
    have hVne : (polyC V).Nonempty := by
      by_contra h0
      apply hnc
      have : (V : Set (Fin 3 → ℝ)) = ∅ := by
        rw [Set.not_nonempty_iff_eq_empty] at h0
        exact Set.subset_empty_iff.mp (h0 ▸ (subset_convexHull ℝ _))
      rw [this]; exact collinear_empty ℝ _
    have hEne : E.Nonempty := by
      obtain ⟨e, he⟩ := (polyC_cpt V).extremePoints_nonempty hVne
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (extremePoints_convexHull_subset he), he⟩⟩
    have hCI : Cset I ⊆ convexHull ℝ (E : Set (Fin 3 → ℝ)) := by
      rw [hEC, ← hC, hI.clarke_eq]
    have hpinE : ∀ q ∈ E, ∃ A : Finset (Fin 3), A ≠ ∅ ∧ A ≠ univ ∧
        ∀ p ∈ convexHull ℝ (E : Set (Fin 3 → ℝ)), p ≠ q → q ⬝ᵥ one A < p ⬝ᵥ one A := by
      intro q hq
      rw [hEC]
      exact hpin q (Finset.mem_filter.mp hq).2
    have hv : ∀ A : Finset (Fin 3), I (one A) = -supp (convexHull ℝ (E : Set (Fin 3 → ℝ))) (-one A) := by
      intro A; rw [hEC]; exact hb A
    have := (AmbDim.dim_iii E hEne (by simp) hpinE hI hCI hv).1
    funext φ
    rw [this φ, hEC]
    rfl

end AmbPoly

#print axioms AmbPoly.setup_of_polygon
#print axioms AmbPoly.dim_iv
#print axioms AmbPoly.dim_iv_iff
