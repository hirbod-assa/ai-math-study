import amb_thm_band
set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix
namespace AmbDim
open Amb

variable {S : Type*} [Fintype S] [DecidableEq S] {I : (S → ℝ) → ℝ}

/-! ### (ii) the minimum belongs to the class `J(Δ, v)`, and is the only element -/

/-- the coordinate minimum (`= min_Δ`) -/
noncomputable def mn [Nonempty S] (φ : S → ℝ) : ℝ := (univ : Finset S).inf' univ_nonempty φ

lemma mn_IB [Nonempty S] : IB (mn (S := S)) := by
  have := IB_inf' (S := S) (univ : Finset S) univ_nonempty (fun i φ => φ i) (fun i _ =>
    ⟨fun φ ψ h => h i, fun φ t => rfl, fun t ht φ => by simp⟩)
  exact this

lemma mn_le [Nonempty S] (φ : S → ℝ) (x : S) : mn φ ≤ φ x := inf'_le φ (mem_univ x)

lemma mn_eq [Nonempty S] (φ : S → ℝ) : ∃ x, mn φ = φ x := by
  obtain ⟨x, _, e⟩ := exists_mem_eq_inf' (univ_nonempty (α := S)) φ
  exact ⟨x, e⟩

lemma mn_one [Nonempty S] (A : Finset S) (hA : A ≠ univ) : mn (one A) = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
    by_contra c; push Not at c
    exact hA (eq_univ_iff_forall.2 c)
  refine le_antisymm ?_ (le_inf' _ _ (fun y _ => by unfold one; split_ifs <;> norm_num))
  exact (mn_le _ x).trans (by simp [one, hx])

lemma mn_univ [Nonempty S] : mn (one (univ : Finset S)) = 1 := by
  have : one (univ : Finset S) = fun _ => 1 := by funext x; simp [one]
  rw [this]; exact mn_IB.const 1

lemma mn_grad [Nonempty S] (x : S) : (fun y => if x = y then (1:ℝ) else 0) ∈ Gset (mn (S := S)) := by
  set ψ : S → ℝ := fun y => if y = x then 0 else 1 with hψ
  have ev : ∀ᶠ y in 𝓝 ψ, mn y = (Pi.single x 1 : S → ℝ) ⬝ᵥ y + 0 := by
    have : ∀ᶠ y in 𝓝 ψ, ∀ z : S, z ≠ x → y x < y z := by
      refine eventually_all.2 (fun z => ?_)
      by_cases hz : z = x
      · exact Eventually.of_forall (fun _ h => absurd hz h)
      · have h1 : ψ x < ψ z := by simp [hψ, hz]
        have := ((continuous_apply x).continuousAt (x := ψ)).eventually_lt
          ((continuous_apply z).continuousAt (x := ψ)) h1
        filter_upwards [this] with y hy _ using hy
    filter_upwards [this] with y hy
    rw [single_dotProduct, one_mul, add_zero]
    refine le_antisymm (mn_le y x) (le_inf' _ _ (fun z _ => ?_))
    by_cases hz : z = x
    · rw [hz]
    · exact (hy z hz).le
  obtain ⟨hd, hg⟩ := grad_of_eventually_dot (Pi.single x 1) ψ 0 ev
  refine ⟨ψ, hd, ?_⟩
  rw [hg]; funext y; by_cases h : x = y <;> simp [Pi.single_apply, h, eq_comm]

theorem Cset_mn [Nonempty S] : Cset (mn (S := S)) = stdSimplex ℝ S := by
  apply Set.Subset.antisymm mn_IB.C_sub
  rw [← convexHull_basis_eq_stdSimplex]
  have : closure (convexHull ℝ (Set.range fun (i j : S) => if i = j then (1:ℝ) else 0)) ⊆ Cset mn := by
    refine closure_mono (convexHull_mono ?_)
    rintro _ ⟨x, rfl⟩
    exact mn_grad x
  refine Set.Subset.trans ?_ this
  exact subset_closure

/-- the only invariant biseparable functional with zero bets on proper events is the minimum -/
theorem dim_min' [Nonempty S] (h : IB I) (hv : ∀ A : Finset S, A ≠ univ → I (one A) = 0)
    (φ : S → ℝ) : I φ = mn φ := by
  obtain ⟨x, hx⟩ := mn_eq φ
  have hxm : ∀ y, φ x ≤ φ y := fun y => hx ▸ mn_le φ y
  rw [hx]
  apply le_antisymm
  · set c := ∑ y, |φ y - φ x| with hc
    have c0 : 0 ≤ c := sum_nonneg (fun y _ => abs_nonneg _)
    have nu : (univ \ {x} : Finset S) ≠ univ := by
      intro e
      have h1 : x ∈ (univ : Finset S) := mem_univ x
      rw [← e] at h1
      simp at h1
    have le : φ ≤ fun y => φ x + c * one (univ \ {x}) y := by
      intro y
      by_cases hy : y = x
      · subst hy; simp [one]
      · have : |φ y - φ x| ≤ c :=
          single_le_sum (f := fun y => |φ y - φ x|) (fun _ _ => abs_nonneg _) (mem_univ y)
        have := le_abs_self (φ y - φ x)
        simp [one, hy]; linarith
    have e : (fun y => φ x + c * one (univ \ {x}) y) = c • one (univ \ {x}) + fun _ => φ x := by
      funext y; simp; ring
    calc I φ ≤ _ := h.mono le
      _ = φ x := by rw [e, h.cadd, h.hom c c0, hv _ nu]; ring
  · have := h.mono (show (fun _ => φ x) ≤ φ from hxm)
    rwa [h.const] at this

/-- (ii): `J(Δ, v) = {min}` for `v = 0` on proper events -/
theorem dim_ii [Nonempty S] :
    (IB (mn (S := S)) ∧ Cset (mn (S := S)) = stdSimplex ℝ S ∧
      (∀ A : Finset S, A ≠ univ → mn (one A) = 0) ∧ mn (one (univ : Finset S)) = 1) ∧
    (∀ J : (S → ℝ) → ℝ, IB J → Cset J = stdSimplex ℝ S → (∀ A : Finset S, A ≠ univ → J (one A) = 0) →
      ∀ φ, J φ = mn φ) :=
  ⟨⟨mn_IB, Cset_mn, mn_one, mn_univ⟩, fun J hJ _ hv φ => dim_min' hJ hv φ⟩

end AmbDim

#print axioms AmbDim.dim_ii
