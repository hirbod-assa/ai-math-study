import amb_dim_v

/-!
# Claim `amb:thm:dim`, parts (i)-(v), bundled (opus/dim, 12 Dec 2026)

Document: APPROACH/claims/amb.tex, Theorem `amb:thm:dim` ("low-dimensional sets of priors, and a
converse that fails"); proof APPROACH/proofs/amb.tex, `ambP:dim`.

Definitions (all from `amb_thm_band.lean`, the band chain, namespace `Amb`):
* `IB I`: invariant biseparable = monotone, constant-additive `I(φ + t1) = I φ + t`, positively
  homogeneous `I(tφ) = t I φ` (`t ≥ 0`), on `ℝ^S`, `S` any finite type.
* revealed set: the document's Clarke differential at `0`,
  `∂I(0) = conv{lim ∇I(φ_i) : φ_i → 0, I differentiable at φ_i}` = `convexHull ℝ (limSet I)`.
  (`Cset I = closure conv ∇I`, equal to it by `IB.clarke_eq`; used inside proofs only.)
* bet capacity `v(A) = I(1_A)`, `one A` = indicator of `A`.
* `min_C φ` = `minC C φ := -supp C (-φ)`, `max_C φ` = `supp C φ`.
* polytope `polyC V = conv V`, `V` a finite set of probability vectors; vertex = extreme point
  (`(polyC V).extremePoints ℝ`); `Pinned C q`: some interior event `A` (`A ≠ ∅, A ≠ S`) has `q`
  as unique minimiser of `p ↦ p(A)` on `C`; free = vertex and not pinned.
* "polygon with nonempty relative interior" (`n = 3`): `¬ Collinear ℝ V` (the polygon is not
  contained in a line, i.e. it is 2-dimensional in the plane of `Δ`).
* `U`, `L` of `(C, v)`: the band functionals `Ub`, `Lb` of `amb_thm_band.lean`, built from the
  revealed set and the bets of a functional; for `min_C` (revealed set `C`, bets `v`) they are the
  document's `U^{(C,v)}`, `L^{(C,v)}`.
* "finitely many linear pieces": `FinPieces I` (finitely many affine functions, `I φ` equal to one
  of them at every `φ`); the weakest reading, so `¬ FinPieces` is the strongest conclusion.

Generality versus the document:
* (i), (iii), (v): any finite state space.  (ii): any nonempty `S`, plus `dim Δ = 2` for `n = 3`
  as `¬ Collinear ℝ Δ`.  (iv): `n = 3`, every polygon, as the document states.
* (i) "dim C ≤ 1": `C` is a segment `[p₀, p₁]` (a point when `p₀ = p₁`).
* (iii) every vertex pinned (only extreme points; `V` may contain other points).
* (v) "exactly one vertex free" is weakened to "every vertex other than `q` is pinned".
-/

set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix
open Amb

namespace AmbFull

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma dot_one_single (p : S → ℝ) (x : S) : p ⬝ᵥ one {x} = p x := by
  simp [one, dotProduct]

/-- (i), singleton -/
theorem dim_i_point {I : (S → ℝ) → ℝ} (h : IB I) (p : S → ℝ)
    (hC : convexHull ℝ (limSet I) = {p}) (φ : S → ℝ) : I φ = p ⬝ᵥ φ := by
  rw [h.clarke_eq] at hC
  have s : ∀ ξ, supp (Cset I) ξ = p ⬝ᵥ ξ := by
    intro ξ; rw [hC]; unfold supp; rw [Set.image_singleton, csSup_singleton]
  have u := h.mv_upper φ 0
  have l := h.mv_lower φ 0
  simp only [h.zero, sub_zero, zero_sub, s, dotProduct_neg] at u l
  linarith

lemma minC_seg (p0 p1 φ : S → ℝ) :
    AmbPoly.minC (segment ℝ p0 p1) φ = min (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ) := by
  unfold AmbPoly.minC
  rw [AmbDim.supp_seg, dotProduct_neg, dotProduct_neg]
  rcases le_total (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ) with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

/-- (i), segment: `I = min_C` or `I = max_C` -/
theorem dim_i_segment {I : (S → ℝ) → ℝ} (h : IB I) (p0 p1 : S → ℝ) (hne : p0 ≠ p1)
    (hC : convexHull ℝ (limSet I) = segment ℝ p0 p1) :
    I = AmbPoly.minC (segment ℝ p0 p1) ∨ I = supp (segment ℝ p0 p1) := by
  rw [h.clarke_eq] at hC
  rcases AmbDim.dim_segment h p0 p1 hne hC with e | e
  · left; funext φ; rw [e φ, minC_seg]
  · right; funext φ; rw [e φ, AmbDim.supp_seg]

/-- (i), "hence": if `dim C ≤ 1` (`C` a segment, possibly a point), `I` is determined by `C`
and `v` -/
theorem dim_i_determined {I J : (S → ℝ) → ℝ} (hI : IB I) (hJ : IB J) (p0 p1 : S → ℝ)
    (hCI : convexHull ℝ (limSet I) = segment ℝ p0 p1)
    (hCJ : convexHull ℝ (limSet J) = segment ℝ p0 p1)
    (hv : ∀ A : Finset S, I (one A) = J (one A)) : I = J := by
  by_cases e : p0 = p1
  · rw [e, segment_same] at hCI hCJ
    funext φ; rw [dim_i_point hI p1 hCI, dim_i_point hJ p1 hCJ]
  · obtain ⟨x, hx⟩ : ∃ x, p0 x ≠ p1 x := by
      by_contra c; push Not at c; exact e (funext c)
    have hlt : min (p0 x) (p1 x) < max (p0 x) (p1 x) := by
      rcases lt_or_gt_of_ne hx with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have vmin : AmbPoly.minC (segment ℝ p0 p1) (one {x}) = min (p0 x) (p1 x) := by
      rw [minC_seg, dot_one_single, dot_one_single]
    have vmax : supp (segment ℝ p0 p1) (one {x}) = max (p0 x) (p1 x) := by
      rw [AmbDim.supp_seg, dot_one_single, dot_one_single]
    have hvx := hv {x}
    rcases dim_i_segment hI p0 p1 e hCI with h1 | h1 <;>
      rcases dim_i_segment hJ p0 p1 e hCJ with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, vmin, vmax] at hvx; linarith
    · rw [h1, h2, vmin, vmax] at hvx; linarith
    · rw [h1, h2]

/-- for `n = 3` the simplex is 2-dimensional (not contained in a line) -/
theorem simplex3_not_collinear : ¬ Collinear ℝ (stdSimplex ℝ (Fin 3)) := by
  intro hcol
  have m : ∀ i : Fin 3, (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) :=
    fun i => single_mem_stdSimplex ℝ i
  rw [collinear_iff_of_mem (m 0)] at hcol
  obtain ⟨w, hw⟩ := hcol
  obtain ⟨r1, h1⟩ := hw _ (m 1)
  obtain ⟨r2, h2⟩ := hw _ (m 2)
  have a1 := congrFun h1 1
  have b1 := congrFun h2 1
  have b2 := congrFun h2 2
  rw [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0)] at a1
  rw [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0)] at b1
  rw [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)] at b2
  have hr2 : r2 = 0 := by linear_combination r2 * a1 - r1 * b1
  exact one_ne_zero (by linear_combination b2 + w 2 * hr2 : (1 : ℝ) = 0)

/-- (ii): `J(Δ, v) = {min_x φ_x}` for `v(A) = 0` (`A ≠ S`) -/
theorem dim_ii' [Nonempty S] :
    (IB (AmbDim.mn (S := S)) ∧ convexHull ℝ (limSet (AmbDim.mn (S := S))) = stdSimplex ℝ S ∧
      (∀ A : Finset S, A ≠ univ → AmbDim.mn (one A) = 0) ∧ AmbDim.mn (one (univ : Finset S)) = 1) ∧
    (∀ J : (S → ℝ) → ℝ, IB J → convexHull ℝ (limSet J) = stdSimplex ℝ S →
      (∀ A : Finset S, A ≠ univ → J (one A) = 0) → J = AmbDim.mn) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := AmbDim.dim_ii (S := S)
  refine ⟨⟨h1, by rw [h1.clarke_eq, h2], h3, h4⟩, fun J hJ hC hv => funext fun φ => ?_⟩
  exact h5 J hJ (by rw [← hJ.clarke_eq]; exact hC) hv φ

/-- (iii): every vertex pinned, `v = min_C`: `min_C ∈ J(C, v)`, it is the only invariant
biseparable functional with bets `v` and revealed set inside `C`, and `U = L = min_C` -/
theorem dim_iii' (V : Finset (S → ℝ)) (hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ S) (hV : V.Nonempty)
    (n2 : 2 ≤ Fintype.card S)
    (hpin : ∀ q ∈ (AmbPoly.polyC V).extremePoints ℝ, AmbPoly.Pinned (AmbPoly.polyC V) q) :
    (IB (AmbPoly.minC (AmbPoly.polyC V)) ∧
      convexHull ℝ (limSet (AmbPoly.minC (AmbPoly.polyC V))) = AmbPoly.polyC V) ∧
    (∀ I : (S → ℝ) → ℝ, IB I → convexHull ℝ (limSet I) ⊆ AmbPoly.polyC V →
      (∀ A : Finset S, I (one A) = AmbPoly.minC (AmbPoly.polyC V) (one A)) →
      I = AmbPoly.minC (AmbPoly.polyC V)) ∧
    Ub (AmbPoly.minC (AmbPoly.polyC V)) (Inter_ne n2) = AmbPoly.minC (AmbPoly.polyC V) ∧
    Lb (AmbPoly.minC (AmbPoly.polyC V)) (Inter_ne n2) = AmbPoly.minC (AmbPoly.polyC V) := by
  classical
  obtain ⟨hm1, hm2⟩ := AmbPoly.Cset_minC hV hΔ
  set E := V.filter (fun v => v ∈ (AmbPoly.polyC V).extremePoints ℝ) with hE
  have hEC : convexHull ℝ (E : Set (S → ℝ)) = AmbPoly.polyC V := AmbPoly.polyC_ext V
  have hEne : E.Nonempty := by
    obtain ⟨e, he⟩ := (AmbPoly.polyC_cpt V).extremePoints_nonempty
      ⟨_, AmbPoly.mem_polyC hV.choose_spec⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (extremePoints_convexHull_subset he), he⟩⟩
  have hpinE : ∀ q ∈ E, ∃ A : Finset S, A ≠ ∅ ∧ A ≠ univ ∧
      ∀ p ∈ convexHull ℝ (E : Set (S → ℝ)), p ≠ q → q ⬝ᵥ one A < p ⬝ᵥ one A := by
    intro q hq
    rw [hEC]
    exact hpin q (Finset.mem_filter.mp hq).2
  have key : ∀ I : (S → ℝ) → ℝ, IB I → Cset I ⊆ AmbPoly.polyC V →
      (∀ A : Finset S, I (one A) = AmbPoly.minC (AmbPoly.polyC V) (one A)) →
      (∀ φ, I φ = AmbPoly.minC (AmbPoly.polyC V) φ) ∧
      (∀ φ, Ub I (Inter_ne n2) φ = AmbPoly.minC (AmbPoly.polyC V) φ ∧
        Lb I (Inter_ne n2) φ = AmbPoly.minC (AmbPoly.polyC V) φ) := by
    intro I hI hCI hb
    have h := AmbDim.dim_iii E hEne n2 hpinE hI (by rw [hEC]; exact hCI)
      (fun A => by rw [hEC]; exact hb A)
    rw [hEC] at h
    exact h
  have hself := key _ hm1 hm2.le (fun A => rfl)
  refine ⟨⟨hm1, by rw [hm1.clarke_eq, hm2]⟩, fun I hI hC hb => funext ((key I hI
    (by rw [← hI.clarke_eq]; exact hC) hb).1), funext fun φ => (hself.2 φ).1,
    funext fun φ => (hself.2 φ).2⟩

/-- # `amb:thm:dim`, parts (i)-(v) -/
theorem amb_thm_dim_full :
    -- (i) a point
    (∀ (I : (S → ℝ) → ℝ), IB I → ∀ p : S → ℝ, convexHull ℝ (limSet I) = {p} →
      ∀ φ, I φ = p ⬝ᵥ φ) ∧
    -- (i) a segment: maxmin or maxmax
    (∀ (I : (S → ℝ) → ℝ), IB I → ∀ p0 p1 : S → ℝ, p0 ≠ p1 →
      convexHull ℝ (limSet I) = segment ℝ p0 p1 →
      I = AmbPoly.minC (segment ℝ p0 p1) ∨ I = supp (segment ℝ p0 p1)) ∧
    -- (i) hence `dim C ≤ 1` ⇒ `I` determined by `(C, v)`
    (∀ (I J : (S → ℝ) → ℝ), IB I → IB J → ∀ p0 p1 : S → ℝ,
      convexHull ℝ (limSet I) = segment ℝ p0 p1 → convexHull ℝ (limSet J) = segment ℝ p0 p1 →
      (∀ A : Finset S, I (one A) = J (one A)) → I = J) ∧
    -- (ii) `C = Δ`, `v = 0` off `S`: `J(Δ, v) = {min}`, and `dim Δ = 2` for `n = 3`
    (∀ [Nonempty S],
      (∀ J : (S → ℝ) → ℝ, IB J → convexHull ℝ (limSet J) = stdSimplex ℝ S →
        (∀ A : Finset S, A ≠ univ → J (one A) = 0) →
        ∀ φ, ∀ x, (∀ y, φ x ≤ φ y) → J φ = φ x) ∧
      (∀ φ : S → ℝ, ∀ x, (∀ y, φ x ≤ φ y) → AmbDim.mn φ = φ x) ∧
      IB (AmbDim.mn (S := S)) ∧ convexHull ℝ (limSet (AmbDim.mn (S := S))) = stdSimplex ℝ S ∧
      (∀ A : Finset S, A ≠ univ → AmbDim.mn (one A) = 0)) ∧
    ¬ Collinear ℝ (stdSimplex ℝ (Fin 3)) ∧
    -- (iii) every vertex pinned
    (∀ V : Finset (S → ℝ), (∀ v ∈ V, v ∈ stdSimplex ℝ S) → V.Nonempty →
      ∀ n2 : 2 ≤ Fintype.card S,
      (∀ q ∈ (AmbPoly.polyC V).extremePoints ℝ, AmbPoly.Pinned (AmbPoly.polyC V) q) →
      (IB (AmbPoly.minC (AmbPoly.polyC V)) ∧
        convexHull ℝ (limSet (AmbPoly.minC (AmbPoly.polyC V))) = AmbPoly.polyC V) ∧
      (∀ I : (S → ℝ) → ℝ, IB I → convexHull ℝ (limSet I) ⊆ AmbPoly.polyC V →
        (∀ A : Finset S, I (one A) = AmbPoly.minC (AmbPoly.polyC V) (one A)) →
        I = AmbPoly.minC (AmbPoly.polyC V)) ∧
      Ub (AmbPoly.minC (AmbPoly.polyC V)) (Inter_ne n2) = AmbPoly.minC (AmbPoly.polyC V) ∧
      Lb (AmbPoly.minC (AmbPoly.polyC V)) (Inter_ne n2) = AmbPoly.minC (AmbPoly.polyC V)) ∧
    -- (iv) `n = 3`, every polygon with nonempty relative interior, a free vertex
    (∀ V : Finset (Fin 3 → ℝ), (∀ v ∈ V, v ∈ stdSimplex ℝ (Fin 3)) →
      ¬ Collinear ℝ (V : Set (Fin 3 → ℝ)) →
      (∀ q ∈ (AmbPoly.polyC V).extremePoints ℝ, ¬ AmbPoly.Pinned (AmbPoly.polyC V) q →
        (IB (AmbPoly.minC (AmbPoly.polyC V)) ∧
          convexHull ℝ (limSet (AmbPoly.minC (AmbPoly.polyC V))) = AmbPoly.polyC V) ∧
        ∃ I : (Fin 3 → ℝ) → ℝ, IB I ∧ convexHull ℝ (limSet I) = AmbPoly.polyC V ∧
          (∀ A : Finset (Fin 3), I (one A) = AmbPoly.minC (AmbPoly.polyC V) (one A)) ∧
          I ≠ AmbPoly.minC (AmbPoly.polyC V)) ∧
      -- the criterion
      ((∀ I : (Fin 3 → ℝ) → ℝ, IB I → convexHull ℝ (limSet I) = AmbPoly.polyC V →
          (∀ A : Finset (Fin 3), I (one A) = AmbPoly.minC (AmbPoly.polyC V) (one A)) →
          I = AmbPoly.minC (AmbPoly.polyC V)) ↔
        ∀ q ∈ (AmbPoly.polyC V).extremePoints ℝ, AmbPoly.Pinned (AmbPoly.polyC V) q)) ∧
    -- (v) every vertex but `q` pinned: a second element has no finite linear-piece decomposition
    (∀ V : Finset (S → ℝ), (∀ v ∈ V, v ∈ stdSimplex ℝ S) → ∀ q : S → ℝ,
      (∀ u ∈ (AmbPoly.polyC V).extremePoints ℝ, u ≠ q → AmbPoly.Pinned (AmbPoly.polyC V) u) →
      ∀ I : (S → ℝ) → ℝ, IB I → convexHull ℝ (limSet I) = AmbPoly.polyC V →
        (∀ A : Finset S, I (one A) = AmbPoly.minC (AmbPoly.polyC V) (one A)) →
        I ≠ AmbPoly.minC (AmbPoly.polyC V) → ¬ AmbPoly.FinPieces I) ∧
    -- (v) the step "finitely many linear pieces ⇒ finitely many gradient values"
    (∀ I : (S → ℝ) → ℝ, Continuous I → AmbPoly.FinPieces I → AmbPoly.FinGrad I) := by
  refine ⟨fun I h p hC φ => dim_i_point h p hC φ, fun I h p0 p1 hne hC => dim_i_segment h p0 p1 hne hC,
    fun I J hI hJ p0 p1 hCI hCJ hv => dim_i_determined hI hJ p0 p1 hCI hCJ hv, ?_,
    simplex3_not_collinear,
    fun V hΔ hV n2 hpin => dim_iii' V hΔ hV n2 hpin,
    fun V hΔ hnc => ⟨fun q hq hfree => AmbPoly.dim_iv V hΔ hnc q hq hfree, AmbPoly.dim_iv_iff V hΔ hnc⟩,
    fun V hΔ q hpin I hI hC hb hne => AmbPoly.dim_v_not_fin V hΔ q hpin hI hC hb hne,
    fun I hc hf => AmbPoly.fingrad_of_pieces hc hf⟩
  intro hS
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := dim_ii' (S := S)
  refine ⟨fun J hJ hC hv φ x hx => ?_, fun φ x hx => ?_, h1, h2, h3⟩
  · rw [h5 J hJ hC hv]
    exact le_antisymm (AmbDim.mn_le φ x) (by
      obtain ⟨y, hy⟩ := AmbDim.mn_eq φ; rw [hy]; exact hx y)
  · exact le_antisymm (AmbDim.mn_le φ x) (by
      obtain ⟨y, hy⟩ := AmbDim.mn_eq φ; rw [hy]; exact hx y)

end AmbFull

#print axioms AmbFull.amb_thm_dim_full
