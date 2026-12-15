import amb_thm_band
set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix
namespace AmbDim
open Amb

variable {S : Type*} [Fintype S] [DecidableEq S] {I : (S → ℝ) → ℝ}

lemma hull_dot_le {V : Finset (S → ℝ)} {φ : S → ℝ} {r : ℝ} (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) :
    ∀ x ∈ convexHull ℝ (V : Set (S → ℝ)), x ⬝ᵥ φ ≤ r := by
  have := convexHull_min (s := (V : Set (S → ℝ))) (t := {x | x ⬝ᵥ φ ≤ r})
    (fun w hw => h w hw) (halfspace_convex φ r)
  exact fun x hx => this hx

lemma hull_ne {V : Finset (S → ℝ)} (ne : V.Nonempty) : (convexHull ℝ (V : Set (S → ℝ))).Nonempty :=
  (convexHull_nonempty_iff).2 (by exact_mod_cast ne)

lemma hull_cpt (V : Finset (S → ℝ)) : IsCompact (convexHull ℝ (V : Set (S → ℝ))) :=
  V.finite_toSet.isCompact_convexHull ℝ

lemma supp_hull_eq' {V : Finset (S → ℝ)} {φ : S → ℝ} {r : ℝ} {w0 : S → ℝ} (hw0 : w0 ∈ V)
    (h0 : w0 ⬝ᵥ φ = r) (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) : supp (convexHull ℝ (V : Set (S → ℝ))) φ = r := by
  refine le_antisymm (supp_le (hull_ne ⟨w0, hw0⟩) (hull_dot_le h)) ?_
  rw [← h0]
  exact le_supp (hull_cpt V) (subset_convexHull ℝ _ hw0) φ

/-- **(iii)**  `V` a finite set of probabilities, `C = conv V`, every point of `V` pinned (the
unique minimiser of `p ↦ p(A)` on `C` for some interior event `A`), `I` invariant biseparable with
revealed set inside `C` and bets `v(A) = min_C p(A)`.  Then `I = min_C`, and `U = L = min_C`.
(For a polytope `V` = its vertices; a pinned point is automatically a vertex.) -/
theorem dim_iii (V : Finset (S → ℝ)) (hV : V.Nonempty) (n2 : 2 ≤ Fintype.card S)
    (hpin : ∀ q ∈ V, ∃ A : Finset S, A ≠ ∅ ∧ A ≠ univ ∧
      ∀ p ∈ convexHull ℝ (V : Set (S → ℝ)), p ≠ q → q ⬝ᵥ one A < p ⬝ᵥ one A)
    (hI : IB I) (hCI : Cset I ⊆ convexHull ℝ (V : Set (S → ℝ)))
    (hv : ∀ A : Finset S, I (one A) = -supp (convexHull ℝ (V : Set (S → ℝ))) (-one A)) :
    (∀ φ, I φ = -supp (convexHull ℝ (V : Set (S → ℝ))) (-φ)) ∧
    (∀ φ, Ub I (Inter_ne n2) φ = -supp (convexHull ℝ (V : Set (S → ℝ))) (-φ) ∧
      Lb I (Inter_ne n2) φ = -supp (convexHull ℝ (V : Set (S → ℝ))) (-φ)) := by
  set C := convexHull ℝ (V : Set (S → ℝ)) with hCdef
  have hne := Inter_ne n2
  have cC : IsCompact C := hull_cpt V
  have lower : ∀ φ, -supp C (-φ) ≤ I φ := by
    intro φ
    have m := hI.mv_lower φ 0
    simp only [hI.zero, sub_zero, zero_sub] at m
    have : supp (Cset I) (-φ) ≤ supp C (-φ) :=
      supp_le hI.C_ne (fun p hp => le_supp cC (hCI hp) _)
    linarith
  have upper : ∀ φ, Ub I hne φ ≤ -supp C (-φ) := by
    intro φ
    obtain ⟨q, hq, hqm⟩ := exists_min_image V (fun w => w ⬝ᵥ φ) hV
    have e1 : supp C (-φ) = -(q ⬝ᵥ φ) :=
      supp_hull_eq' hq (by rw [dotProduct_neg]) (fun w hw => by
        rw [dotProduct_neg]; linarith [hqm w hw])
    obtain ⟨A, hA0, hA1, hAq⟩ := hpin q hq
    have qC : q ∈ C := subset_convexHull ℝ _ hq
    have e2 : supp C (-one A) = -(q ⬝ᵥ one A) := by
      refine le_antisymm (supp_le (hull_ne hV) (fun p hp => ?_)) ?_
      · rw [dotProduct_neg]
        by_cases e : p = q
        · rw [e]
        · linarith [hAq p hp e]
      · have := le_supp cC qC (-one A)
        rwa [dotProduct_neg] at this
    have memA : A ∈ Amb.Inter S := mem_filter.mpr ⟨mem_univ _, hA0, hA1⟩
    calc Ub I hne φ ≤ supp (Kle I A) φ := inf'_le (fun A => supp (Kle I A) φ) memA
      _ ≤ q ⬝ᵥ φ := by
        refine supp_le (Kle_prop hI A).2.2.1 (fun p hp => ?_)
        have hpC : p ∈ C := hCI hp.1
        have hp2 : p ⬝ᵥ one A ≤ I (one A) := hp.2
        rw [hv A, e2] at hp2
        have : p = q := by
          by_contra ne
          linarith [hAq p hpC ne]
        rw [this]
      _ = -supp C (-φ) := by rw [e1]; ring
  have eqI : ∀ φ, I φ = -supp C (-φ) := fun φ =>
    le_antisymm ((((band I hI n2).2.1 φ).2).trans (upper φ)) (lower φ)
  refine ⟨eqI, fun φ => ⟨?_, ?_⟩⟩
  · exact le_antisymm (upper φ) ((lower φ).trans (((band I hI n2).2.1 φ).2))
  · refine le_antisymm (((band I hI n2).2.1 φ).1.trans (eqI φ).le) ?_
    obtain ⟨A, hA⟩ := id hne
    have : -supp (Kge I A) (-φ) ≤ Lb I hne φ :=
      le_sup' (fun A => -supp (Kge I A) (-φ)) hA
    have h2 : supp (Kge I A) (-φ) ≤ supp C (-φ) :=
      supp_le (Kge_prop hI A).2.2.1 (fun p hp => le_supp cC (hCI hp.1) _)
    linarith

end AmbDim

#print axioms AmbDim.dim_iii
