import amb_thm_band

/-!
Claim `amb:thm:dim` (low-dimensional sets of priors), wave 3: new parts.  Imports the module
`amb_thm_band` (Clarke set `Cset`, `IB`, `supp`, band theorem `Amb.band`, `Ub`, `Lb`, `Kle`, `Kge`).
Earlier file `amb_thm_dim.lean` has `dim_singleton` ((i), singleton) and the forward half of (ii).

Done here, all with `#print axioms` = [propext, Classical.choice, Quot.sound]:
* (i) segment case: `AmbDim.dim_segment`.  `I` invariant biseparable with revealed set
  `Cset I = segment ℝ p0 p1`, `p0 ≠ p1`.  Then `I = min(p0·φ, p1·φ)` (= min over the segment) or
  `I = max(p0·φ, p1·φ)`.  (The document: "I = min_C or I = max_C"; same.)  Hence with the bet capacity
  `v` (they differ at `1_{x}` where `p0 x ≠ p1 x`) `I` is determined by `(C, v)` when dim C ≤ 1
  (singleton case: earlier file).
* (ii) the missing half: `AmbDim.dim_ii`.  `mn φ = min_x φ_x` (= `min_Δ`) is invariant biseparable,
  `Cset mn = stdSimplex` (gradients `e_x` occur), bets `mn(1_A) = 0` for A ≠ S, `mn(1_S) = 1`;
  and every invariant biseparable `J` with `Cset J = Δ` and zero bets on proper events equals `mn`
  (so `J(Δ,v) = {min}`; the remark "dim Δ = 2 for n = 3" is not restated).
* (iii): `AmbDim.dim_iii`.  `V` a finite set of probability vectors, `C = conv V`, every `q ∈ V` pinned
  (there is an interior event A with q the unique minimiser of p ↦ p(A) on C), `I` invariant
  biseparable with `Cset I ⊆ C` and bets `I(1_A) = min_C p(A)`.  Then `I = min_C` (the only such
  functional), and `Ub I = Lb I = min_C` (the band functionals `U`, `L`, built from `I`).
  Difference: the document says "every vertex of the polytope C is pinned"; here `V` is any finite
  generating set all of whose points are pinned (a pinned point is a vertex, so this is the same
  hypothesis with `V` = the vertex set).  The document's `U^{(C,v)}` is the band functional
  `Ub I` of any `I` with revealed set `C` and bets `v`; the second statement of (iii)
  (uniqueness among functionals with revealed set contained in C) is the first conclusion.
NOT done: (iv) (free vertex, n = 3, staircase construction) and (v).
-/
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


namespace AmbDim
open Amb

variable {S : Type*} [Fintype S] [DecidableEq S] {I : (S → ℝ) → ℝ}

noncomputable def dl (d : S → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ := ∑ i, d i • LinearMap.proj i

lemma dl_apply (d φ : S → ℝ) : dl d φ = d ⬝ᵥ φ := by
  simp [dl, dotProduct, LinearMap.sum_apply]

lemma ae_dot_ne (d : S → ℝ) (hd : d ≠ 0) : ∀ᵐ φ : S → ℝ, d ⬝ᵥ φ ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, d x ≠ 0 := by
    by_contra c; push Not at c; exact hd (funext c)
  set V : Submodule ℝ (S → ℝ) := LinearMap.ker (dl d) with hV
  have ne : V ≠ ⊤ := by
    intro c
    have : (Pi.single x 1 : S → ℝ) ∈ V := c ▸ Submodule.mem_top
    simp [hV, LinearMap.mem_ker, dl_apply, dotProduct_single, hx] at this
  have := Measure.addHaar_submodule volume V ne
  refine ae_iff.mpr (measure_mono_null (fun φ hφ => ?_) this)
  have e : d ⬝ᵥ φ = 0 := not_not.mp hφ
  simp [hV, LinearMap.mem_ker, dl_apply, e]

lemma supp_seg (p0 p1 φ : S → ℝ) :
    supp (segment ℝ p0 p1) φ = max (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ) := by
  have cpt : IsCompact (segment ℝ p0 p1) := by
    rw [← convexHull_pair]; exact (Set.toFinite {p0, p1}).isCompact_convexHull ℝ
  refine le_antisymm (supp_le ⟨p0, left_mem_segment ℝ p0 p1⟩ (fun p hp => ?_)) (max_le ?_ ?_)
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have h1 := le_max_left (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ)
    have h2 := le_max_right (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ)
    have hc : a * max (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ) + b * max (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ) =
      max (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ) := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · exact le_supp cpt (left_mem_segment ℝ p0 p1) φ
  · exact le_supp cpt (right_mem_segment ℝ p0 p1) φ

lemma mx_up (a D x : ℝ) (h : x ≤ max a (a + D)) : x - a ≤ max 0 D := by
  rcases le_total 0 D with c | c
  · rw [max_eq_right (by linarith)] at h; rw [max_eq_right c]; linarith
  · rw [max_eq_left (by linarith)] at h; rw [max_eq_left c]; linarith

lemma mx_lo (a D x : ℝ) (h : -max (-a) (-a + -D) ≤ x) : min 0 D ≤ x - a := by
  rcases le_total 0 D with c | c
  · rw [max_eq_left (by linarith)] at h; rw [min_eq_left c]; linarith
  · rw [max_eq_right (by linarith)] at h; rw [min_eq_right c]; linarith

theorem dim_segment (h : IB I) (p0 p1 : S → ℝ) (hne : p0 ≠ p1)
    (hC : Cset I = segment ℝ p0 p1) :
    (∀ φ, I φ = min (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ)) ∨ (∀ φ, I φ = max (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ)) := by
  have hp0 : p0 ∈ Cset I := hC ▸ left_mem_segment ℝ p0 p1
  have hp1 : p1 ∈ Cset I := hC ▸ right_mem_segment ℝ p0 p1
  have s0 := h.C_sub hp0
  have s1 := h.C_sub hp1
  set d := p1 - p0 with hd
  have dne : d ≠ 0 := fun e => hne (sub_eq_zero.1 e).symm
  have dsum : ∀ t : ℝ, d ⬝ᵥ (fun _ => t) = 0 := by
    intro t
    rw [hd, sub_dotProduct, dot_const p1 s1 t, dot_const p0 s0 t]; ring
  have p1d : ∀ ξ, p1 ⬝ᵥ ξ = p0 ⬝ᵥ ξ + d ⬝ᵥ ξ := fun ξ => by
    rw [hd, sub_dotProduct]; ring
  have sc : ∀ ξ, supp (Cset I) ξ = max (p0 ⬝ᵥ ξ) (p1 ⬝ᵥ ξ) := fun ξ => by rw [hC, supp_seg]
  set J : (S → ℝ) → ℝ := fun φ => I φ - p0 ⬝ᵥ φ with hJ
  have mvu : ∀ φ ψ, J φ - J ψ ≤ max 0 (d ⬝ᵥ (φ - ψ)) := by
    intro φ ψ
    have := h.mv_upper φ ψ
    rw [sc, p1d] at this
    have := mx_up _ _ _ this
    simp only [hJ, dotProduct_sub] at this ⊢
    linarith
  have mvl : ∀ φ ψ, min 0 (d ⬝ᵥ (φ - ψ)) ≤ J φ - J ψ := by
    intro φ ψ
    have := h.mv_lower φ ψ
    rw [sc, p1d] at this
    have e1 : d ⬝ᵥ (ψ - φ) = -(d ⬝ᵥ (φ - ψ)) := by rw [← dotProduct_neg]; congr 1; abel
    have e2 : p0 ⬝ᵥ (ψ - φ) = -(p0 ⬝ᵥ (φ - ψ)) := by rw [← dotProduct_neg]; congr 1; abel
    rw [e1, e2] at this
    have := mx_lo (p0 ⬝ᵥ (φ - ψ)) (d ⬝ᵥ (φ - ψ)) _ this
    simp only [hJ, dotProduct_sub] at this ⊢
    linarith
  have Jconst : ∀ t : ℝ, J (fun _ => t) = 0 := by
    intro t; simp only [hJ]; rw [h.const, dot_const p0 s0]; ring
  have Jeq : ∀ φ ψ, d ⬝ᵥ φ = d ⬝ᵥ ψ → J φ = J ψ := by
    intro φ ψ e
    have a := mvu φ ψ
    have b := mvl φ ψ
    rw [dotProduct_sub, e, sub_self] at a b
    simp at a b
    linarith
  have Jhom : ∀ t : ℝ, 0 ≤ t → ∀ φ, J (t • φ) = t * J φ := by
    intro t ht φ
    simp only [hJ]
    rw [h.hom t ht, dotProduct_smul, smul_eq_mul]; ring
  have dd : d ⬝ᵥ d ≠ 0 := fun e => dne (dotProduct_self_eq_zero.1 e)
  set φ0 : S → ℝ := (1 / (d ⬝ᵥ d)) • d with hφ0
  have dφ0 : d ⬝ᵥ φ0 = 1 := by
    rw [hφ0, dotProduct_smul, smul_eq_mul]; field_simp
  set γ := J φ0 with hγ
  set c := -J (-φ0) with hc
  have J0 : J 0 = 0 := by
    have := Jconst 0
    have e : (fun _ : S => (0:ℝ)) = 0 := rfl
    rwa [e] at this
  have γ0 : 0 ≤ γ := by
    have := mvl φ0 0
    rw [J0, sub_zero, dφ0] at this
    simpa using this
  have γ1 : γ ≤ 1 := by
    have := mvu φ0 0
    rw [J0, sub_zero, sub_zero, dφ0] at this
    simpa using this
  have c0 : 0 ≤ c := by
    have := mvu (-φ0) 0
    rw [J0, sub_zero, sub_zero, dotProduct_neg, dφ0] at this
    simp at this; rw [hc]; linarith
  have c1 : c ≤ 1 := by
    have := mvl (-φ0) 0
    rw [J0, sub_zero, sub_zero, dotProduct_neg, dφ0] at this
    simp at this; rw [hc]; linarith
  have Jpos : ∀ φ, 0 ≤ d ⬝ᵥ φ → J φ = γ * (d ⬝ᵥ φ) := by
    intro φ hφ
    have e : J φ = J ((d ⬝ᵥ φ) • φ0) := by
      refine Jeq _ _ ?_
      rw [dotProduct_smul, dφ0, smul_eq_mul, mul_one]
    rw [e, Jhom _ hφ]; ring
  have Jneg : ∀ φ, d ⬝ᵥ φ ≤ 0 → J φ = c * (d ⬝ᵥ φ) := by
    intro φ hφ
    have e : J φ = J ((-(d ⬝ᵥ φ)) • (-φ0)) := by
      refine Jeq _ _ ?_
      rw [dotProduct_smul, dotProduct_neg, dφ0, smul_eq_mul]; ring
    rw [e, Jhom _ (by linarith), hc]; ring
  have Iform : ∀ φ, I φ = p0 ⬝ᵥ φ + (if 0 ≤ d ⬝ᵥ φ then γ else c) * (d ⬝ᵥ φ) := by
    intro φ
    by_cases hφ : 0 ≤ d ⬝ᵥ φ
    · rw [if_pos hφ]; have := Jpos φ hφ; simp only [hJ] at this; linarith
    · rw [if_neg hφ]; have := Jneg φ (by linarith); simp only [hJ] at this; linarith
  set g1 : S → ℝ := p0 + γ • d with hg1
  set g2 : S → ℝ := p0 + c • d with hg2
  have dg1 : ∀ y, g1 ⬝ᵥ y = p0 ⬝ᵥ y + γ * (d ⬝ᵥ y) := fun y => by
    rw [hg1, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have dg2 : ∀ y, g2 ⬝ᵥ y = p0 ⬝ᵥ y + c * (d ⬝ᵥ y) := fun y => by
    rw [hg2, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have segc : IsCompact (segment ℝ g1 g2) := by
    rw [← convexHull_pair]; exact (Set.toFinite {g1, g2}).isCompact_convexHull ℝ
  have hae : ∀ᵐ x : S → ℝ, DifferentiableAt ℝ I x → grad I x ∈ segment ℝ g1 g2 := by
    filter_upwards [ae_dot_ne d dne] with x hx hdx
    rcases lt_or_gt_of_ne hx with neg | pos
    · have ev : ∀ᶠ y in 𝓝 x, I y = g2 ⬝ᵥ y + 0 := by
        have := (cont_dot' d).continuousAt (x := x) |>.eventually_lt continuousAt_const neg
        filter_upwards [this] with y hy
        rw [Iform y, if_neg (by linarith), dg2]; ring
      rw [(grad_of_eventually_dot g2 x 0 ev).2]
      exact right_mem_segment ℝ g1 g2
    · have ev : ∀ᶠ y in 𝓝 x, I y = g1 ⬝ᵥ y + 0 := by
        have := continuousAt_const.eventually_lt ((cont_dot' d).continuousAt (x := x)) pos
        filter_upwards [this] with y hy
        rw [Iform y, if_pos hy.le, dg1]; ring
      rw [(grad_of_eventually_dot g1 x 0 ev).2]
      exact left_mem_segment ℝ g1 g2
  have sub : Cset I ⊆ segment ℝ g1 g2 :=
    h.C_subset (convex_segment g1 g2) segc ⟨g1, left_mem_segment ℝ g1 g2⟩ hae
  obtain ⟨a, b, ha, hb, hab, e0⟩ := sub hp0
  obtain ⟨a', b', ha', hb', hab', e1⟩ := sub hp1
  have q0 : a * γ + b * c = 0 := by
    have := congrArg (fun p => p ⬝ᵥ φ0) e0
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dg1, dg2, dφ0] at this
    have hP : a * (p0 ⬝ᵥ φ0) + b * (p0 ⬝ᵥ φ0) = p0 ⬝ᵥ φ0 := by rw [← add_mul, hab, one_mul]
    linarith
  have q1 : a' * γ + b' * c = 1 := by
    have := congrArg (fun p => p ⬝ᵥ φ0) e1
    have h1 := p1d φ0
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dg1, dg2, dφ0] at this
    rw [dφ0] at h1
    have hP : a' * (p0 ⬝ᵥ φ0) + b' * (p0 ⬝ᵥ φ0) = p0 ⬝ᵥ φ0 := by rw [← add_mul, hab', one_mul]
    linarith
  have cases : (γ = 0 ∧ c = 1) ∨ (γ = 1 ∧ c = 0) := by
    have A1 : γ = 0 ∨ c = 0 := by
      by_cases ha0 : a = 0
      · have : b = 1 := by linarith
        subst this; right; nlinarith [mul_nonneg hb c0]
      · left
        have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [mul_nonneg hb c0, mul_nonneg ha γ0]
    have A2 : γ = 1 ∨ c = 1 := by
      by_cases ha0 : a' = 0
      · have : b' = 1 := by linarith
        subst this; right; nlinarith
      · left
        have : 0 < a' := lt_of_le_of_ne ha' (Ne.symm ha0)
        nlinarith [mul_nonneg hb' (sub_nonneg.2 c1), mul_nonneg ha' (sub_nonneg.2 γ1)]
    rcases A1 with h1 | h1 <;> rcases A2 with h2 | h2
    · rw [h1] at h2; norm_num at h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · rw [h1] at h2; norm_num at h2
  rcases cases with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left
    intro φ
    rw [Iform, e1, e2, p1d]
    rcases le_total 0 (d ⬝ᵥ φ) with k | k
    · rw [if_pos k, min_eq_left (by linarith)]; ring
    · by_cases k0 : 0 ≤ d ⬝ᵥ φ
      · have : d ⬝ᵥ φ = 0 := le_antisymm k k0
        rw [if_pos k0, min_eq_left (by linarith)]; ring
      · rw [if_neg k0, min_eq_right (by linarith)]; ring
  · right
    intro φ
    rw [Iform, e1, e2, p1d]
    rcases le_total 0 (d ⬝ᵥ φ) with k | k
    · rw [if_pos k, max_eq_right (by linarith)]; ring
    · by_cases k0 : 0 ≤ d ⬝ᵥ φ
      · have : d ⬝ᵥ φ = 0 := le_antisymm k k0
        rw [if_pos k0, max_eq_right (by linarith)]; ring
      · rw [if_neg k0, max_eq_left (by linarith)]; ring

end AmbDim


#print axioms AmbDim.dim_ii
#print axioms AmbDim.dim_iii
#print axioms AmbDim.dim_segment
