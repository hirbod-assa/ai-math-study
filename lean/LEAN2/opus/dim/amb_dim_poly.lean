import amb_thm_dim_iv_tri

/-!
Claim `amb:thm:dim`, part (iv), the construction for a GENERAL polygon (opus/dim, 12 Dec 2026).

Generic finite state space `S`.  A polytope is `polyC V = conv V` for a finite set `V` of
probability vectors.  `minC C φ = -max_C(-φ) = min_C φ`.

`Setup S` packages a polytope `conv V` with a point `q ∈ V` and two points `r, s ∈ V` such that
* `r - q`, `s - q` are linearly independent (`hind`), and
* every `v ∈ V` satisfies `v - q = α (r - q) + β (s - q)` with `α, β ≥ 0` (`hcone`),
i.e. `conv V ⊆ q + cone(r - q, s - q)`: `q` is a vertex and `r, s` lie on its two edges.
For `n = 3` every 2-dimensional polygon with vertex `q` gives such a setup
(`amb_dim_geom3.lean`, from non-collinearity and extremality only).

The second functional is the document's: `I' = min_C + ε β`, `β = Ψ(a⁺, c⁺)` with
`a = (s - q)·φ`, `c = (r - q)·φ`, the staircase `Ψ` of `AmbIV` (the document's
`(a+c) g(c/(a+c))`, same function, proved in `amb_thm_dim_iv_tri.lean`), `ε = 1/4`.

Main result `AmbPoly.Setup.iv_setup`: if `q` is free (not pinned) then `Fn` is invariant
biseparable, its revealed set is `conv V`, its bets are `min_C p(A)`, and `Fn ≠ min_C`.
Also `AmbPoly.Cset_minC`: `min_C` itself is invariant biseparable with revealed set `conv V`.
-/

set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix
open Amb

namespace AmbPoly

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ## Polytopes -/

/-- the polytope `conv V` -/
def polyC (V : Finset (S → ℝ)) : Set (S → ℝ) := convexHull ℝ (V : Set (S → ℝ))

/-- `min_C φ`, written `-max_C(-φ)` -/
noncomputable def minC (C : Set (S → ℝ)) (φ : S → ℝ) : ℝ := -supp C (-φ)

/-- the document's `pinned`: some interior event `A` has `q` as unique minimiser of
`p ↦ p(A)` on `C` -/
def Pinned (C : Set (S → ℝ)) (q : S → ℝ) : Prop :=
  ∃ A : Finset S, A ≠ ∅ ∧ A ≠ univ ∧ ∀ p ∈ C, p ≠ q → q ⬝ᵥ one A < p ⬝ᵥ one A

lemma polyC_cpt (V : Finset (S → ℝ)) : IsCompact (polyC V) := AmbDim.hull_cpt V

lemma polyC_convex (V : Finset (S → ℝ)) : Convex ℝ (polyC V) := convex_convexHull ℝ _

lemma mem_polyC {V : Finset (S → ℝ)} {v : S → ℝ} (hv : v ∈ V) : v ∈ polyC V :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)

lemma polyC_sub {V : Finset (S → ℝ)} (hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ S) :
    polyC V ⊆ stdSimplex ℝ S :=
  convexHull_min (fun v hv => hΔ v (Finset.mem_coe.mp hv)) (convex_stdSimplex ℝ S)

lemma cvx_ge (φ : S → ℝ) (r : ℝ) : Convex ℝ {p : S → ℝ | r ≤ p ⬝ᵥ φ} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have e : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

lemma hull_ge {V : Finset (S → ℝ)} {φ : S → ℝ} {r : ℝ} (h : ∀ w ∈ V, r ≤ w ⬝ᵥ φ) :
    ∀ p ∈ polyC V, r ≤ p ⬝ᵥ φ := fun p hp =>
  (convexHull_min (s := (V : Set (S → ℝ))) (t := {p | r ≤ p ⬝ᵥ φ})
    (fun w hw => h w (Finset.mem_coe.mp hw)) (cvx_ge φ r)) hp

/-- `min_C φ = u·φ` for a minimiser `u ∈ V` -/
lemma minC_eq {V : Finset (S → ℝ)} {φ u : S → ℝ} (hu : u ∈ V) (h : ∀ w ∈ V, u ⬝ᵥ φ ≤ w ⬝ᵥ φ) :
    minC (polyC V) φ = u ⬝ᵥ φ := by
  unfold minC polyC
  rw [AmbDim.supp_hull_eq' hu (r := -(u ⬝ᵥ φ)) (by rw [dotProduct_neg])
    (fun w hw => by rw [dotProduct_neg]; linarith [h w hw])]
  ring

lemma minC_le {V : Finset (S → ℝ)} {p : S → ℝ} (hp : p ∈ polyC V) (φ : S → ℝ) :
    minC (polyC V) φ ≤ p ⬝ᵥ φ := by
  have := le_supp (polyC_cpt V) hp (-φ)
  rw [dotProduct_neg] at this
  unfold minC; linarith

/-- if `q` is the strict minimiser over `V`, it is the strict minimiser over `conv V` -/
lemma strict_uniq {V : Finset (S → ℝ)} {q φ : S → ℝ}
    (h : ∀ w ∈ V, w ≠ q → q ⬝ᵥ φ < w ⬝ᵥ φ) (hq : q ∈ V) :
    ∀ p ∈ polyC V, p ≠ q → q ⬝ᵥ φ < p ⬝ᵥ φ := by
  have cv : Convex ℝ {p : S → ℝ | p = q ∨ q ⬝ᵥ φ < p ⬝ᵥ φ} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    have hx' : q ⬝ᵥ φ ≤ x ⬝ᵥ φ := by rcases hx with rfl | h <;> [exact le_rfl; exact h.le]
    have hy' : q ⬝ᵥ φ ≤ y ⬝ᵥ φ := by rcases hy with rfl | h <;> [exact le_rfl; exact h.le]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    by_cases hlt : q ⬝ᵥ φ < a * (x ⬝ᵥ φ) + b * (y ⬝ᵥ φ)
    · exact Or.inr hlt
    · left
      have e1 : a * (x ⬝ᵥ φ - q ⬝ᵥ φ) = 0 := by
        have : q ⬝ᵥ φ = a * (q ⬝ᵥ φ) + b * (q ⬝ᵥ φ) := by rw [← add_mul, hab, one_mul]
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hx'), mul_nonneg hb (sub_nonneg.mpr hy')]
      have e2 : b * (y ⬝ᵥ φ - q ⬝ᵥ φ) = 0 := by
        have : q ⬝ᵥ φ = a * (q ⬝ᵥ φ) + b * (q ⬝ᵥ φ) := by rw [← add_mul, hab, one_mul]
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hx'), mul_nonneg hb (sub_nonneg.mpr hy')]
      have xq : a = 0 ∨ x = q := by
        rcases mul_eq_zero.mp e1 with h | h
        · exact Or.inl h
        · rcases hx with h' | h'
          · exact Or.inr h'
          · exact absurd h (by linarith)
      have yq : b = 0 ∨ y = q := by
        rcases mul_eq_zero.mp e2 with h | h
        · exact Or.inl h
        · rcases hy with h' | h'
          · exact Or.inr h'
          · exact absurd h (by linarith)
      rcases xq with h1 | h1 <;> rcases yq with h2 | h2
      · exfalso; linarith
      · subst h1 h2; have : b = 1 := by linarith
        subst this; simp
      · subst h1 h2; have : a = 1 := by linarith
        subst this; simp
      · subst h1 h2; rw [← add_smul, hab, one_smul]
  intro p hp hpq
  have := (convexHull_min (s := (V : Set (S → ℝ))) (t := {p | p = q ∨ q ⬝ᵥ φ < p ⬝ᵥ φ})
    (fun w hw => by
      by_cases e : w = q
      · exact Or.inl e
      · exact Or.inr (h w (Finset.mem_coe.mp hw) e)) cv) hp
  rcases this with e | e
  · exact absurd e hpq
  · exact e

/-- an extreme point of `conv V` is a point of `V` exposed by a linear functional -/
lemma exposed_of_extreme {V : Finset (S → ℝ)} {q : S → ℝ} (hq : q ∈ (polyC V).extremePoints ℝ) :
    q ∈ V ∧ ∃ ψ : S → ℝ, ∀ w ∈ V, w ≠ q → q ⬝ᵥ ψ < w ⬝ᵥ ψ := by
  have hqV : q ∈ V := Finset.mem_coe.mp (extremePoints_convexHull_subset hq)
  refine ⟨hqV, ?_⟩
  set K := convexHull ℝ ((V : Set (S → ℝ)) \ {q}) with hK
  have hcl : IsClosed K := (((V.finite_toSet).subset Set.diff_subset).isCompact_convexHull ℝ).isClosed
  have hnot : q ∉ K := by
    have h1 := ((polyC_convex V).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).mp hq
    intro hk
    refine h1.2 (convexHull_mono ?_ hk)
    intro w hw
    exact ⟨subset_convexHull ℝ _ hw.1, hw.2⟩
  obtain ⟨f, u, hfq, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl hnot
  refine ⟨fun i => f (Pi.single i 1), fun w hw hwq => ?_⟩
  have hwK : w ∈ K := subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hw, hwq⟩
  have := hfK w hwK
  rw [functional_eq_dot f w] at this
  rw [functional_eq_dot f q] at hfq
  linarith

open scoped Classical in
/-- `conv V` is the convex hull of its extreme points, which lie in `V` -/
lemma polyC_ext (V : Finset (S → ℝ)) :
    polyC (V.filter (fun v => v ∈ (polyC V).extremePoints ℝ)) = polyC V := by
  apply Set.Subset.antisymm
  · exact convexHull_mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
  · have h := closure_convexHull_extremePoints (polyC_cpt V) (polyC_convex V)
    have hsub : (polyC V).extremePoints ℝ ⊆
        ((V.filter (fun v => v ∈ (polyC V).extremePoints ℝ) : Finset (S → ℝ)) : Set (S → ℝ)) := by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_coe.mp (extremePoints_convexHull_subset hx), hx⟩)
    calc polyC V = closure (convexHull ℝ ((polyC V).extremePoints ℝ)) := h.symm
      _ ⊆ closure (polyC (V.filter (fun v => v ∈ (polyC V).extremePoints ℝ))) :=
          closure_mono (convexHull_mono hsub)
      _ = _ := (polyC_cpt _).isClosed.closure_eq

/-! ## The minimum over `V` -/

/-- `min_{w ∈ V} w·φ` -/
noncomputable def mnV (V : Finset (S → ℝ)) (hV : V.Nonempty) (φ : S → ℝ) : ℝ :=
  V.inf' hV (fun w => w ⬝ᵥ φ)

lemma mnV_eq_minC (V : Finset (S → ℝ)) (hV : V.Nonempty) (φ : S → ℝ) :
    mnV V hV φ = minC (polyC V) φ := by
  obtain ⟨u, hu, e⟩ := exists_mem_eq_inf' hV (fun w => w ⬝ᵥ φ)
  rw [mnV, e, minC_eq hu (fun w hw => by rw [← e]; exact inf'_le _ hw)]

lemma dot_IB {p : S → ℝ} (hp : p ∈ stdSimplex ℝ S) : IB (fun φ => p ⬝ᵥ φ) where
  mono := fun φ ψ h => Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i))
  cadd := fun φ t => by rw [dotProduct_add, dot_const p hp]
  hom := fun t ht φ => by rw [dotProduct_smul, smul_eq_mul]

lemma mnV_IB {V : Finset (S → ℝ)} (hV : V.Nonempty) (hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ S) :
    IB (mnV V hV) :=
  IB_inf' V hV (fun w φ => w ⬝ᵥ φ) (fun w hw => dot_IB (hΔ w hw))

lemma ev_lt' {f g : (S → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) {x : S → ℝ}
    (h : f x < g x) : ∀ᶠ y in 𝓝 x, f y < g y :=
  (hf.tendsto x).eventually_lt (hg.tendsto x) h

/-- near a point with a unique minimiser `u`, the minimum is `u·y` -/
lemma mnV_loc {V : Finset (S → ℝ)} (hV : V.Nonempty) {u x : S → ℝ} (hu : u ∈ V)
    (h : ∀ w ∈ V, w ≠ u → u ⬝ᵥ x < w ⬝ᵥ x) : ∀ᶠ y in 𝓝 x, mnV V hV y = u ⬝ᵥ y := by
  have ev : ∀ᶠ y in 𝓝 x, ∀ w ∈ V, w ≠ u → u ⬝ᵥ y < w ⬝ᵥ y := by
    rw [Filter.eventually_all_finset]
    intro w hw
    by_cases e : w = u
    · exact Eventually.of_forall (fun y h => absurd e h)
    · filter_upwards [ev_lt' (cont_dot' u) (cont_dot' w) (h w hw e)] with y hy _ using hy
  filter_upwards [ev] with y hy
  refine le_antisymm (inf'_le _ hu) (le_inf' _ _ (fun w hw => ?_))
  by_cases e : w = u
  · rw [e]
  · exact (hy w hw e).le

/-- almost every act separates the values of distinct points of `V` -/
lemma ae_distinct (V : Finset (S → ℝ)) :
    ∀ᵐ x : S → ℝ, ∀ u ∈ V, ∀ w ∈ V, u ≠ w → u ⬝ᵥ x ≠ w ⬝ᵥ x := by
  rw [Filter.eventually_all_finset]
  intro u _
  rw [Filter.eventually_all_finset]
  intro w _
  by_cases e : u = w
  · exact Eventually.of_forall (fun x h => absurd e h)
  · filter_upwards [AmbDim.ae_dot_ne (u - w) (sub_ne_zero.mpr e)] with x hx _ h
    exact hx (by rw [sub_dotProduct, h, sub_self])

lemma unique_min_of_distinct {V : Finset (S → ℝ)} (hV : V.Nonempty) {x : S → ℝ}
    (h : ∀ u ∈ V, ∀ w ∈ V, u ≠ w → u ⬝ᵥ x ≠ w ⬝ᵥ x) :
    ∃ u ∈ V, ∀ w ∈ V, w ≠ u → u ⬝ᵥ x < w ⬝ᵥ x := by
  obtain ⟨u, hu, hmin⟩ := exists_min_image V (fun w => w ⬝ᵥ x) hV
  exact ⟨u, hu, fun w hw hwu => lt_of_le_of_ne (hmin w hw) (h u hu w hw (Ne.symm hwu))⟩

lemma gset_of_local' {I : (S → ℝ) → ℝ} {p x : S → ℝ}
    (h : ∀ᶠ y in 𝓝 x, I y = p ⬝ᵥ y) : p ∈ Gset I := by
  obtain ⟨hd, hg⟩ := grad_of_eventually_dot (I := I) p x 0 (h.mono fun y hy => by rw [hy, add_zero])
  exact ⟨x, hd, hg.symm⟩

lemma grad_local {I : (S → ℝ) → ℝ} {p x : S → ℝ}
    (h : ∀ᶠ y in 𝓝 x, I y = p ⬝ᵥ y) : grad I x = p :=
  (grad_of_eventually_dot (I := I) p x 0 (h.mono fun y hy => by rw [hy, add_zero])).2

/-- every extreme point of `conv V` is a gradient of `mnV` -/
lemma ext_mem_Gset_mnV {V : Finset (S → ℝ)} (hV : V.Nonempty) {e : S → ℝ}
    (he : e ∈ (polyC V).extremePoints ℝ) : e ∈ Gset (mnV V hV) := by
  obtain ⟨heV, ψ, hψ⟩ := exposed_of_extreme he
  exact gset_of_local' (mnV_loc hV heV hψ)

/-- if every extreme point of `conv V` lies in the revealed set, the revealed set contains `conv V` -/
lemma polyC_sub_Cset {I : (S → ℝ) → ℝ} {V : Finset (S → ℝ)}
    (h : ∀ e ∈ (polyC V).extremePoints ℝ, e ∈ Cset I) : polyC V ⊆ Cset I := by
  classical
  rw [← polyC_ext V]
  refine convexHull_min (fun x hx => h x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) C_convex

/-- `min_C` has revealed set `C` (any finite `V ⊆ Δ`) -/
theorem Cset_mnV {V : Finset (S → ℝ)} (hV : V.Nonempty) (hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ S) :
    Cset (mnV V hV) = polyC V := by
  apply Set.Subset.antisymm
  · refine (mnV_IB hV hΔ).C_subset (polyC_convex V) (polyC_cpt V) ⟨_, mem_polyC hV.choose_spec⟩ ?_
    filter_upwards [ae_distinct V] with x hx _
    obtain ⟨u, hu, hmin⟩ := unique_min_of_distinct hV hx
    rw [grad_local (mnV_loc hV hu hmin)]
    exact mem_polyC hu
  · exact polyC_sub_Cset (fun e he => G_sub_C (ext_mem_Gset_mnV hV he))

theorem Cset_minC {V : Finset (S → ℝ)} (hV : V.Nonempty) (hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ S) :
    IB (minC (polyC V)) ∧ Cset (minC (polyC V)) = polyC V := by
  have e : minC (polyC V) = mnV V hV := funext fun φ => (mnV_eq_minC V hV φ).symm
  rw [e]
  exact ⟨mnV_IB hV hΔ, Cset_mnV hV hΔ⟩


/-! ## Two independent linear forms are jointly onto `ℝ²` -/

lemma surj2 {a c : S → ℝ} (hind : ∀ α β : ℝ, α • a + β • c = 0 → α = 0 ∧ β = 0) (u w : ℝ) :
    ∃ x : S → ℝ, a ⬝ᵥ x = u ∧ c ⬝ᵥ x = w := by
  set A := a ⬝ᵥ a with hA
  set B := a ⬝ᵥ c with hB
  set K := c ⬝ᵥ c with hK
  have hc0 : c ≠ 0 := fun h => by
    have := hind 0 1 (by rw [h]; simp)
    norm_num at this
  have hKpos : 0 < K := by
    have h1 : c ⬝ᵥ c ≠ 0 := fun h => hc0 (dotProduct_self_eq_zero.mp h)
    have h2 : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg (fun i _ => mul_self_nonneg (c i))
    exact lt_of_le_of_ne h2 (Ne.symm h1)
  set z := K • a - B • c with hz
  have hz0 : z ≠ 0 := fun h => by
    have := hind K (-B) (by rw [neg_smul, ← sub_eq_add_neg]; exact h)
    linarith [this.1]
  have hzz : z ⬝ᵥ z = K * (A * K - B ^ 2) := by
    simp only [hz, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm c a]
    ring
  have hzpos : 0 < z ⬝ᵥ z := by
    have h1 : z ⬝ᵥ z ≠ 0 := fun h => hz0 (dotProduct_self_eq_zero.mp h)
    have h2 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
    exact lt_of_le_of_ne h2 (Ne.symm h1)
  have hdet : 0 < A * K - B ^ 2 := by
    rw [hzz] at hzpos
    exact (mul_pos_iff_of_pos_left hKpos).mp hzpos
  refine ⟨((u * K - w * B) / (A * K - B ^ 2)) • a + ((w * A - u * B) / (A * K - B ^ 2)) • c, ?_, ?_⟩
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [← hA, ← hB, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet.ne']
    ring
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm c a, ← hB, ← hK, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hdet.ne']
    ring

/-! ## The construction: a vertex `q` with edge points `r, s` -/

/-- a polytope `conv V ⊆ Δ`, a point `q ∈ V` and `r, s ∈ V` with `r - q`, `s - q` independent and
`conv V ⊆ q + cone(r - q, s - q)` -/
structure Setup (S : Type*) [Fintype S] [DecidableEq S] where
  V : Finset (S → ℝ)
  q : S → ℝ
  r : S → ℝ
  s : S → ℝ
  hq : q ∈ V
  hr : r ∈ V
  hs : s ∈ V
  hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ S
  hcone : ∀ v ∈ V, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ v - q = α • (r - q) + β • (s - q)
  hind : ∀ α β : ℝ, α • (r - q) + β • (s - q) = 0 → α = 0 ∧ β = 0

namespace Setup
variable (D : Setup S)

lemma hV : D.V.Nonempty := ⟨D.q, D.hq⟩

/-- `min_C` as a minimum over `V` -/
noncomputable def mn : (S → ℝ) → ℝ := mnV D.V D.hV
/-- `a(φ) = (s - q)·φ` -/
noncomputable def aF (φ : S → ℝ) : ℝ := (D.s - D.q) ⬝ᵥ φ
/-- `c(φ) = (r - q)·φ` -/
noncomputable def cF (φ : S → ℝ) : ℝ := (D.r - D.q) ⬝ᵥ φ
/-- the staircase correction `β = Ψ(a⁺, c⁺)` -/
noncomputable def Beta (φ : S → ℝ) : ℝ := AmbIV.Psi (max (D.aF φ) 0) (max (D.cF φ) 0)
/-- the second element `I' = min_C + ε β`, `ε = 1/4` -/
noncomputable def Fn (φ : S → ℝ) : ℝ := D.mn φ + (1 / 4 : ℝ) * D.Beta φ
/-- `q + u (r - q) + v (s - q)` -/
noncomputable def Gc (u v : ℝ) : S → ℝ := D.q + u • (D.r - D.q) + v • (D.s - D.q)

lemma r_ne_q : D.r ≠ D.q := fun h => by
  have := D.hind 1 0 (by rw [h]; simp)
  norm_num at this

lemma s_ne_q : D.s ≠ D.q := fun h => by
  have := D.hind 0 1 (by rw [h]; simp)
  norm_num at this

lemma cone_C : ∀ p ∈ polyC D.V, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
    p - D.q = α • (D.r - D.q) + β • (D.s - D.q) := by
  have cv : Convex ℝ {p : S → ℝ | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      p - D.q = α • (D.r - D.q) + β • (D.s - D.q)} := by
    intro x hx y hy a b ha hb hab
    obtain ⟨α1, β1, h1, h2, e1⟩ := hx
    obtain ⟨α2, β2, h3, h4, e2⟩ := hy
    refine ⟨a * α1 + b * α2, a * β1 + b * β2, by positivity, by positivity, ?_⟩
    funext i
    have E1 := congrFun e1 i
    have E2 := congrFun e2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at E1 E2 ⊢
    linear_combination a * E1 + b * E2 + D.q i * hab
  intro p hp
  exact (convexHull_min (s := (D.V : Set (S → ℝ))) (fun v hv => D.hcone v (Finset.mem_coe.mp hv)) cv) hp

lemma dot_of_cone {p : S → ℝ} {α β : ℝ} (h : p - D.q = α • (D.r - D.q) + β • (D.s - D.q))
    (φ : S → ℝ) : p ⬝ᵥ φ = D.q ⬝ᵥ φ + α * D.cF φ + β * D.aF φ := by
  have e : p = D.q + (α • (D.r - D.q) + β • (D.s - D.q)) := by rw [← h]; abel
  rw [e]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, aF, cF]
  ring

lemma mn_pos_eq {y : S → ℝ} (ha : 0 ≤ D.aF y) (hc : 0 ≤ D.cF y) : D.mn y = D.q ⬝ᵥ y := by
  unfold mn mnV
  refine le_antisymm (inf'_le (fun w => w ⬝ᵥ y) D.hq) (le_inf' _ _ fun w hw => ?_)
  obtain ⟨α, β, h1, h2, h⟩ := D.cone_C w (mem_polyC hw)
  rw [D.dot_of_cone h y]
  nlinarith [mul_nonneg h1 hc, mul_nonneg h2 ha]

lemma mn_IB : IB D.mn := mnV_IB D.hV D.hΔ

lemma mn_eq_minC : D.mn = minC (polyC D.V) := funext fun φ => mnV_eq_minC D.V D.hV φ

lemma aF_cont : Continuous D.aF := cont_dot' _
lemma cF_cont : Continuous D.cF := cont_dot' _

lemma diff_lip {u w : S → ℝ} (hu : u ∈ stdSimplex ℝ S) (hw : w ∈ stdSimplex ℝ S) (φ ψ : S → ℝ) :
    |(u - w) ⬝ᵥ φ - (u - w) ⬝ᵥ ψ| ≤ 2 * dist φ ψ := by
  have e : (u - w) ⬝ᵥ φ - (u - w) ⬝ᵥ ψ = u ⬝ᵥ (φ - ψ) - w ⬝ᵥ (φ - ψ) := by
    simp only [sub_dotProduct, dotProduct_sub]; ring
  rw [e, dist_eq_norm]
  have h1 := abs_dot_le u hu (φ - ψ)
  have h2 := abs_dot_le w hw (φ - ψ)
  have := abs_sub (u ⬝ᵥ (φ - ψ)) (w ⬝ᵥ (φ - ψ))
  linarith

lemma Beta_lip (φ ψ : S → ℝ) : |D.Beta φ - D.Beta ψ| ≤ 8 * dist φ ψ := by
  unfold Beta
  have hA : |max (D.aF φ) 0 - max (D.aF ψ) 0| ≤ 2 * dist φ ψ :=
    (abs_max_sub_max_le_abs _ _ _).trans (diff_lip (D.hΔ _ D.hs) (D.hΔ _ D.hq) φ ψ)
  have hC : |max (D.cF φ) 0 - max (D.cF ψ) 0| ≤ 2 * dist φ ψ :=
    (abs_max_sub_max_le_abs _ _ _).trans (diff_lip (D.hΔ _ D.hr) (D.hΔ _ D.hq) φ ψ)
  have := AmbIV.Psi_lip (max (D.aF φ) 0) (max (D.cF φ) 0) (max (D.aF ψ) 0) (max (D.cF ψ) 0)
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  linarith

lemma mn_lip (φ ψ : S → ℝ) : |D.mn φ - D.mn ψ| ≤ dist φ ψ := by
  have := D.mn_IB.lip.dist_le_mul φ ψ
  rw [Real.dist_eq] at this
  simpa using this

lemma Fn_lipschitz : LipschitzWith 3 D.Fn := by
  refine LipschitzWith.of_dist_le_mul fun φ ψ => ?_
  rw [Real.dist_eq]
  have e : D.Fn φ - D.Fn ψ = (D.mn φ - D.mn ψ) + (1 / 4) * (D.Beta φ - D.Beta ψ) := by
    unfold Fn; ring
  rw [e]
  have h1 := D.mn_lip φ ψ
  have h2 := D.Beta_lip φ ψ
  have h3 := abs_add_le (D.mn φ - D.mn ψ) ((1 / 4) * (D.Beta φ - D.Beta ψ))
  have h4 : |(1 / 4 : ℝ) * (D.Beta φ - D.Beta ψ)| = (1 / 4) * |D.Beta φ - D.Beta ψ| := by
    rw [abs_mul]; norm_num
  push_cast
  linarith

lemma Beta_hom {t : ℝ} (ht : 0 ≤ t) (φ : S → ℝ) : D.Beta (t • φ) = t * D.Beta φ := by
  have hmax : ∀ a : ℝ, max (t * a) 0 = t * max a 0 := fun a => by
    rw [mul_max_of_nonneg _ _ ht, mul_zero]
  unfold Beta aF cF
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hmax, hmax, AmbIV.Psi_hom ht]

lemma Fn_smul {t : ℝ} (ht : 0 ≤ t) (φ : S → ℝ) : D.Fn (t • φ) = t * D.Fn φ := by
  unfold Fn
  rw [D.mn_IB.hom t ht, D.Beta_hom ht]
  ring

lemma diff_const {u w : S → ℝ} (hu : u ∈ stdSimplex ℝ S) (hw : w ∈ stdSimplex ℝ S) (φ : S → ℝ)
    (t : ℝ) : (u - w) ⬝ᵥ (φ + fun _ => t) = (u - w) ⬝ᵥ φ := by
  rw [dotProduct_add, sub_dotProduct u w (fun _ => t), dot_const u hu, dot_const w hw]; ring

lemma Fn_const (φ : S → ℝ) (t : ℝ) : D.Fn (φ + fun _ => t) = D.Fn φ + t := by
  unfold Fn Beta aF cF
  rw [D.mn_IB.cadd, diff_const (D.hΔ _ D.hs) (D.hΔ _ D.hq),
    diff_const (D.hΔ _ D.hr) (D.hΔ _ D.hq)]
  ring

/-! ### local formulas -/

lemma Beta_zero_of_aF {x : S → ℝ} (h : D.aF x < 0) : ∀ᶠ y in 𝓝 x, D.Beta y = 0 := by
  filter_upwards [ev_lt' D.aF_cont continuous_const h] with y hy
  unfold Beta
  rw [max_eq_right hy.le]
  exact AmbIV.Psi_left0 (le_max_right _ _)

lemma Beta_zero_of_cF {x : S → ℝ} (h : D.cF x < 0) : ∀ᶠ y in 𝓝 x, D.Beta y = 0 := by
  filter_upwards [ev_lt' D.cF_cont continuous_const h] with y hy
  unfold Beta
  rw [max_eq_right hy.le]
  exact AmbIV.Psi_right0 (le_max_right _ _)

lemma Beta_eq_zero_of_le {φ : S → ℝ} (h : D.aF φ ≤ 0 ∨ D.cF φ ≤ 0) : D.Beta φ = 0 := by
  unfold Beta
  rcases h with h | h
  · rw [max_eq_right h]; exact AmbIV.Psi_left0 (le_max_right _ _)
  · rw [max_eq_right h]; exact AmbIV.Psi_right0 (le_max_right _ _)

lemma beta_flat_val {x : S → ℝ} (ha : 0 < D.aF x) (hc : 0 < D.cF x) (J : ℕ)
    (h1 : AmbIV.xs (J + 1) * (D.aF x + D.cF x) < D.cF x)
    (h2 : D.cF x < AmbIV.ys J * (D.aF x + D.cF x)) :
    D.Beta x = (D.aF x + D.cF x) * AmbIV.Bs J := by
  have hs : 0 < D.aF x + D.cF x := by linarith
  have hYX : D.cF x < D.aF x := by
    have : AmbIV.ys J ≤ 1 / 2 := (AmbIV.ys_lt_xs J).le.trans (AmbIV.xs_le_half J)
    nlinarith
  unfold Beta
  rw [max_eq_left ha.le, max_eq_left hc.le]
  rw [AmbIV.Psi_piece ha.le hc.le hYX J h1
    (le_of_lt (lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right (AmbIV.ys_lt_xs J).le hs.le)))]
  exact AmbIV.flat_max J hs.le hc.le h2.le

lemma flat_local {x : S → ℝ} (ha : 0 < D.aF x) (hc : 0 < D.cF x) (J : ℕ)
    (h1 : AmbIV.xs (J + 1) * (D.aF x + D.cF x) < D.cF x)
    (h2 : D.cF x < AmbIV.ys J * (D.aF x + D.cF x)) :
    ∀ᶠ y in 𝓝 x, D.Fn y = D.Gc ((1 / 4) * AmbIV.Bs J) ((1 / 4) * AmbIV.Bs J) ⬝ᵥ y := by
  have c1 : ∀ᶠ y in 𝓝 x, 0 < D.aF y := ev_lt' continuous_const D.aF_cont ha
  have c2 : ∀ᶠ y in 𝓝 x, 0 < D.cF y := ev_lt' continuous_const D.cF_cont hc
  have c3 : ∀ᶠ y in 𝓝 x, AmbIV.xs (J + 1) * (D.aF y + D.cF y) < D.cF y :=
    ev_lt' (continuous_const.mul (D.aF_cont.add D.cF_cont)) D.cF_cont h1
  have c4 : ∀ᶠ y in 𝓝 x, D.cF y < AmbIV.ys J * (D.aF y + D.cF y) :=
    ev_lt' D.cF_cont (continuous_const.mul (D.aF_cont.add D.cF_cont)) h2
  filter_upwards [c1, c2, c3, c4] with y hy1 hy2 hy3 hy4
  unfold Fn
  rw [D.mn_pos_eq hy1.le hy2.le, D.beta_flat_val hy1 hy2 J hy3 hy4]
  unfold Gc
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  unfold aF cF
  ring

lemma lin_local {x : S → ℝ} (ha : 0 < D.aF x) (hc : 0 < D.cF x) (J : ℕ)
    (h1 : AmbIV.xs (J + 1) * (D.aF x + D.cF x) < D.cF x)
    (h2 : AmbIV.ys J * (D.aF x + D.cF x) < D.cF x)
    (h3 : D.cF x < AmbIV.xs J * (D.aF x + D.cF x)) :
    ∀ᶠ y in 𝓝 x, D.Fn y = D.Gc ((1 / 4) * AmbIV.Ms J) 0 ⬝ᵥ y := by
  have c1 : ∀ᶠ y in 𝓝 x, 0 < D.aF y := ev_lt' continuous_const D.aF_cont ha
  have c2 : ∀ᶠ y in 𝓝 x, 0 < D.cF y := ev_lt' continuous_const D.cF_cont hc
  have c3 : ∀ᶠ y in 𝓝 x, AmbIV.xs (J + 1) * (D.aF y + D.cF y) < D.cF y :=
    ev_lt' (continuous_const.mul (D.aF_cont.add D.cF_cont)) D.cF_cont h1
  have c4 : ∀ᶠ y in 𝓝 x, AmbIV.ys J * (D.aF y + D.cF y) < D.cF y :=
    ev_lt' (continuous_const.mul (D.aF_cont.add D.cF_cont)) D.cF_cont h2
  have c5 : ∀ᶠ y in 𝓝 x, D.cF y < AmbIV.xs J * (D.aF y + D.cF y) :=
    ev_lt' D.cF_cont (continuous_const.mul (D.aF_cont.add D.cF_cont)) h3
  filter_upwards [c1, c2, c3, c4, c5] with y hy1 hy2 hy3 hy4 hy5
  have hs : 0 < D.aF y + D.cF y := by linarith
  have hYX : D.cF y < D.aF y := by
    have : AmbIV.xs J ≤ 1 / 2 := AmbIV.xs_le_half J
    nlinarith
  unfold Fn
  have hB : D.Beta y = AmbIV.Ms J * D.cF y := by
    unfold Beta
    rw [max_eq_left hy1.le, max_eq_left hy2.le]
    rw [AmbIV.Psi_piece hy1.le hy2.le hYX J hy3 (le_of_lt hy5)]
    exact AmbIV.lin_max J hs.le hy2.le hy4.le
  rw [D.mn_pos_eq hy1.le hy2.le, hB]
  unfold Gc
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_smul, zero_dotProduct, add_zero]
  unfold cF
  ring

lemma top_local {x : S → ℝ} (ha : 0 < D.aF x) (h : D.aF x < D.cF x) :
    ∀ᶠ y in 𝓝 x, D.Fn y = D.Gc 0 (1 / 4) ⬝ᵥ y := by
  filter_upwards [ev_lt' continuous_const D.aF_cont ha, ev_lt' D.aF_cont D.cF_cont h] with y hy1 hy2
  have hc : 0 < D.cF y := by linarith
  unfold Fn
  have hB : D.Beta y = D.aF y := by
    unfold Beta
    rw [max_eq_left hy1.le, max_eq_left hc.le]
    exact AmbIV.Psi_top hy1.le hc.le hy2.le
  rw [D.mn_pos_eq hy1.le hc.le, hB]
  unfold Gc
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_smul, zero_dotProduct, zero_add]
  unfold aF
  ring

lemma Gc_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) : D.Gc u v ∈ polyC D.V := by
  have hs := (polyC_convex D.V).sum_mem
    (t := (Finset.univ : Finset (Fin 3)))
    (w := fun i => ![1 - u - v, u, v] i) (z := fun i => ![D.q, D.r, D.s] i)
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (by
      intro i _
      fin_cases i
      · exact mem_polyC D.hq
      · exact mem_polyC D.hr
      · exact mem_polyC D.hs)
  have key : D.Gc u v = ∑ i : Fin 3, (![1 - u - v, u, v] i) • (![D.q, D.r, D.s] i) := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    unfold Gc
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [key]
  exact hs

lemma vertex_local {x u : S → ℝ} (hneg : D.aF x < 0 ∨ D.cF x < 0) (hu : u ∈ D.V)
    (hmin : ∀ w ∈ D.V, w ≠ u → u ⬝ᵥ x < w ⬝ᵥ x) : ∀ᶠ y in 𝓝 x, D.Fn y = u ⬝ᵥ y := by
  have hB0 : ∀ᶠ y in 𝓝 x, D.Beta y = 0 := hneg.elim D.Beta_zero_of_aF D.Beta_zero_of_cF
  filter_upwards [mnV_loc D.hV hu hmin, hB0] with y hy1 hy2
  unfold Fn mn
  rw [hy1, hy2, mul_zero, add_zero]

/-- the a.e. classification -/
lemma classify {x : S → ℝ} (ha : D.aF x ≠ 0) (hc : D.cF x ≠ 0)
    (hdist : ∀ u ∈ D.V, ∀ w ∈ D.V, u ≠ w → u ⬝ᵥ x ≠ w ⬝ᵥ x)
    (hB : ∀ J : ℕ, D.cF x ≠ AmbIV.xs J * (D.aF x + D.cF x) ∧
      D.cF x ≠ AmbIV.ys J * (D.aF x + D.cF x))
    (hh : D.cF x ≠ 1 / 2 * (D.aF x + D.cF x)) :
    ∃ g ∈ polyC D.V, ∀ᶠ y in 𝓝 x, D.Fn y = g ⬝ᵥ y := by
  by_cases hneg : D.aF x < 0 ∨ D.cF x < 0
  · obtain ⟨u, hu, hmin⟩ := unique_min_of_distinct D.hV hdist
    exact ⟨u, mem_polyC hu, D.vertex_local hneg hu hmin⟩
  · simp only [not_or, not_lt] at hneg
    obtain ⟨ha0, hc0⟩ := hneg
    have ha' : 0 < D.aF x := lt_of_le_of_ne ha0 (Ne.symm ha)
    have hc' : 0 < D.cF x := lt_of_le_of_ne hc0 (Ne.symm hc)
    by_cases hτ : D.cF x < D.aF x
    · have hs : 0 < D.aF x + D.cF x := by linarith
      obtain ⟨J, h1, h2⟩ := AmbIV.exists_piece hc' hs (by linarith) (fun J => (hB J).1)
      rcases lt_or_gt_of_ne (hB J).2 with hlt | hgt
      · refine ⟨_, D.Gc_mem ?_ ?_ ?_, D.flat_local ha' hc' J h1 hlt⟩
        · exact mul_nonneg (by norm_num) (AmbIV.Bs_nonneg J)
        · exact mul_nonneg (by norm_num) (AmbIV.Bs_nonneg J)
        · linarith [AmbIV.Bs_le_half J]
      · refine ⟨_, D.Gc_mem ?_ le_rfl ?_, D.lin_local ha' hc' J h1 hgt h2⟩
        · exact mul_nonneg (by norm_num) (by linarith [AmbIV.Ms_ge_one J])
        · linarith [AmbIV.Ms_le_three_half J]
    · have hτ' : D.aF x < D.cF x := by
        rcases lt_or_eq_of_le (not_lt.mp hτ) with h | h
        · exact h
        · exact absurd (by rw [← h]; ring) hh
      exact ⟨_, D.Gc_mem le_rfl (by norm_num) (by norm_num), D.top_local ha' hτ'⟩

lemma wB_dot (b : ℝ) (x : S → ℝ) :
    (((1 - b) • (D.r - D.q)) - (b • (D.s - D.q))) ⬝ᵥ x = (1 - b) * D.cF x - b * D.aF x := by
  unfold cF aF
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

lemma wB_ne {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    ((1 - b) • (D.r - D.q)) - (b • (D.s - D.q)) ≠ 0 := by
  intro h
  have := D.hind (1 - b) (-b) (by rw [neg_smul, ← sub_eq_add_neg]; exact h)
  linarith [this.1, this.2]

lemma ae_good : ∀ᵐ x : S → ℝ, D.aF x ≠ 0 ∧ D.cF x ≠ 0 ∧
    (∀ u ∈ D.V, ∀ w ∈ D.V, u ≠ w → u ⬝ᵥ x ≠ w ⬝ᵥ x) ∧
    (∀ J : ℕ, D.cF x ≠ AmbIV.xs J * (D.aF x + D.cF x) ∧ D.cF x ≠ AmbIV.ys J * (D.aF x + D.cF x)) ∧
    D.cF x ≠ 1 / 2 * (D.aF x + D.cF x) := by
  have ha : ∀ᵐ x : S → ℝ, D.aF x ≠ 0 := AmbDim.ae_dot_ne _ (sub_ne_zero.mpr D.s_ne_q)
  have hc : ∀ᵐ x : S → ℝ, D.cF x ≠ 0 := AmbDim.ae_dot_ne _ (sub_ne_zero.mpr D.r_ne_q)
  have key : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ᵐ x : S → ℝ, D.cF x ≠ b * (D.aF x + D.cF x) :=
    fun b h0 h1 => (AmbDim.ae_dot_ne _ (D.wB_ne h0 h1)).mono
      fun x hx h => hx (by rw [D.wB_dot]; linear_combination h)
  have hB : ∀ᵐ x : S → ℝ, ∀ J : ℕ,
      D.cF x ≠ AmbIV.xs J * (D.aF x + D.cF x) ∧ D.cF x ≠ AmbIV.ys J * (D.aF x + D.cF x) :=
    ae_all_iff.mpr fun J => (key _ (AmbIV.xs_pos J).le (AmbIV.xs_le_one J)).and
      (key _ (AmbIV.ys_pos J).le (AmbIV.ys_le_one J))
  have hh := key (1 / 2) (by norm_num) (by norm_num)
  filter_upwards [ha, hc, ae_distinct D.V, hB, hh] with x h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

lemma grad_ae : ∀ᵐ x : S → ℝ, DifferentiableAt ℝ D.Fn x → grad D.Fn x ∈ polyC D.V := by
  filter_upwards [D.ae_good] with x hx
  obtain ⟨ha, hc, h1, h2, h3⟩ := hx
  intro _
  obtain ⟨g, hg, hev⟩ := D.classify ha hc h1 h2 h3
  rw [grad_local hev]
  exact hg

lemma Fn_mono : Monotone D.Fn := by
  intro φ ψ hle
  have hd : ∀ᵐ x : S → ℝ, DifferentiableAt ℝ D.Fn x → fderiv ℝ D.Fn x (φ - ψ) ≤ 0 := by
    filter_upwards [D.grad_ae] with x hx
    intro hdx
    rw [fderiv_eq_dot]
    have hg := polyC_sub D.hΔ (hx hdx)
    unfold dotProduct
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (hg.1 i) (sub_nonpos.mpr (hle i))
  have := line_bound D.Fn_lipschitz (φ - ψ) 0 hd ψ
  have e : ψ + (φ - ψ) = φ := by abel
  rw [e] at this
  linarith

lemma IB_Fn : IB D.Fn := ⟨D.Fn_mono, fun φ t => D.Fn_const φ t, fun t ht φ => D.Fn_smul ht φ⟩

/-! ### the revealed set of `Fn` -/

/-- points on the flat pieces: `a = 1 - τ_J`, `c = τ_J` -/
noncomputable def ptFlat (J : ℕ) : S → ℝ :=
  (surj2 (a := D.s - D.q) (c := D.r - D.q) (fun α β h => (D.hind β α (by rw [add_comm]; exact h)).symm)
    (1 - AmbIV.tauJ J) (AmbIV.tauJ J)).choose

lemma ptFlat_spec (J : ℕ) : D.aF (D.ptFlat J) = 1 - AmbIV.tauJ J ∧ D.cF (D.ptFlat J) = AmbIV.tauJ J :=
  (surj2 (a := D.s - D.q) (c := D.r - D.q) (fun α β h => (D.hind β α (by rw [add_comm]; exact h)).symm)
    (1 - AmbIV.tauJ J) (AmbIV.tauJ J)).choose_spec

lemma ptFlat_props (J : ℕ) : 0 < D.aF (D.ptFlat J) ∧ 0 < D.cF (D.ptFlat J) ∧
    AmbIV.xs (J + 1) * (D.aF (D.ptFlat J) + D.cF (D.ptFlat J)) < D.cF (D.ptFlat J) ∧
    D.cF (D.ptFlat J) < AmbIV.ys J * (D.aF (D.ptFlat J) + D.cF (D.ptFlat J)) := by
  obtain ⟨ea, ec⟩ := D.ptFlat_spec J
  have hτ := AmbIV.tauJ_le J
  have hτ0 : 0 < AmbIV.tauJ J := by
    unfold AmbIV.tauJ; linarith [AmbIV.xs_pos (J + 1), AmbIV.ys_pos J]
  have hsum : D.aF (D.ptFlat J) + D.cF (D.ptFlat J) = 1 := by rw [ea, ec]; ring
  rw [hsum, ea, ec]
  have hlo : AmbIV.xs (J + 1) < AmbIV.tauJ J := by
    unfold AmbIV.tauJ; linarith [AmbIV.xs_succ_lt_ys J]
  have hhi : AmbIV.tauJ J < AmbIV.ys J := by
    unfold AmbIV.tauJ; linarith [AmbIV.xs_succ_lt_ys J]
  refine ⟨by linarith, hτ0, by rw [mul_one]; exact hlo, by rw [mul_one]; exact hhi⟩

lemma Fn_flat_mem (J : ℕ) : D.Gc ((1 / 4) * AmbIV.Bs J) ((1 / 4) * AmbIV.Bs J) ∈ Gset D.Fn := by
  obtain ⟨h1, h2, h3, h4⟩ := D.ptFlat_props J
  exact gset_of_local' (D.flat_local h1 h2 J h3 h4)

lemma Fn_q_mem : D.q ∈ closure (Gset D.Fn) := by
  have hu : Tendsto (fun J : ℕ => (1 / 4 : ℝ) * AmbIV.Bs J) atTop (𝓝 0) := by
    simpa using AmbIV.Bs_tendsto.const_mul (1 / 4 : ℝ)
  have ht : Tendsto (fun J : ℕ => D.Gc ((1 / 4) * AmbIV.Bs J) ((1 / 4) * AmbIV.Bs J)) atTop
      (𝓝 D.q) := by
    have h := ((tendsto_const_nhds (x := D.q)).add (hu.smul_const (D.r - D.q))).add
      (hu.smul_const (D.s - D.q))
    simpa [Gc] using h
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun J => D.Fn_flat_mem J)

lemma Cset_Fn_eq : Cset D.Fn = polyC D.V := by
  apply Set.Subset.antisymm
  · exact D.IB_Fn.C_subset (polyC_convex D.V) (polyC_cpt D.V) ⟨_, mem_polyC D.hq⟩ D.grad_ae
  · refine polyC_sub_Cset (fun e he => ?_)
    by_cases heq : e = D.q
    · rw [heq]
      exact closure_mono (subset_convexHull ℝ _) D.Fn_q_mem
    · obtain ⟨heV, ψ, hψ⟩ := exposed_of_extreme he
      have hlt : e ⬝ᵥ ψ < D.q ⬝ᵥ ψ := hψ D.q D.hq (Ne.symm heq)
      have hneg : D.aF ψ < 0 ∨ D.cF ψ < 0 := by
        by_contra hc
        simp only [not_or, not_lt] at hc
        have h1 := D.mn_pos_eq hc.1 hc.2
        have h2 : D.mn ψ ≤ e ⬝ᵥ ψ := inf'_le (fun w => w ⬝ᵥ ψ) heV
        linarith
      exact G_sub_C (gset_of_local' (D.vertex_local hneg heV hψ))

/-! ### bets and the second element -/

lemma Fn_one (hfree : ¬ Pinned (polyC D.V) D.q) (A : Finset S) :
    D.Fn (one A) = D.mn (one A) := by
  suffices h : D.Beta (one A) = 0 by unfold Fn; rw [h, mul_zero, add_zero]
  by_contra hne
  have hpos : 0 < D.aF (one A) ∧ 0 < D.cF (one A) := by
    by_contra hc
    apply hne
    apply D.Beta_eq_zero_of_le
    by_contra hc'
    simp only [not_or, not_le] at hc'
    exact hc hc'
  apply hfree
  refine ⟨A, ?_, ?_, ?_⟩
  · intro e
    rw [e, one_empty] at hpos
    have : D.aF 0 = 0 := by unfold aF; simp
    linarith [hpos.1]
  · intro e
    rw [e, one_univ] at hpos
    have : D.aF (fun _ => (1 : ℝ)) = 0 := by
      have := diff_const (D.hΔ _ D.hs) (D.hΔ _ D.hq) 0 1
      unfold aF
      rw [zero_add] at this
      rw [this, dotProduct_zero]
    linarith [hpos.1]
  · intro p hp hpq
    obtain ⟨α, β, h1, h2, h⟩ := D.cone_C p hp
    rw [D.dot_of_cone h (one A)]
    have hab : α ≠ 0 ∨ β ≠ 0 := by
      by_contra hc
      simp only [not_or, not_not] at hc
      apply hpq
      rw [hc.1, hc.2, zero_smul, zero_smul, add_zero] at h
      exact sub_eq_zero.mp h
    rcases hab with ha | hb
    · have : 0 < α := lt_of_le_of_ne h1 (Ne.symm ha)
      nlinarith [mul_pos this hpos.2, mul_nonneg h2 hpos.1.le]
    · have : 0 < β := lt_of_le_of_ne h2 (Ne.symm hb)
      nlinarith [mul_pos this hpos.1, mul_nonneg h1 hpos.2.le]

lemma Fn_ne : D.Fn ≠ minC (polyC D.V) := by
  rw [← D.mn_eq_minC]
  intro h
  have h0 := congrFun h (D.ptFlat 0)
  obtain ⟨h1, h2, h3, h4⟩ := D.ptFlat_props 0
  have hB := D.beta_flat_val h1 h2 0 h3 h4
  obtain ⟨ea, ec⟩ := D.ptFlat_spec 0
  have hsum : D.aF (D.ptFlat 0) + D.cF (D.ptFlat 0) = 1 := by rw [ea, ec]; ring
  have hpos : 0 < AmbIV.Bs 0 := by
    unfold AmbIV.Bs
    have : AmbIV.Ms 0 = 1 := rfl
    rw [this, one_mul]
    exact AmbIV.ys_pos 0
  unfold Fn at h0
  rw [hB, hsum, one_mul] at h0
  linarith

/-- **(iv), generic form.** A free vertex `q` with edge points `r, s` gives a second element of
`J(C, v)`, `v(A) = min_C p(A)`: `Fn` is invariant biseparable, has revealed set `C = conv V`,
has bets `min_C p(A)` and differs from `min_C`. -/
theorem iv_setup (hfree : ¬ Pinned (polyC D.V) D.q) :
    IB D.Fn ∧ Cset D.Fn = polyC D.V ∧
      (∀ A : Finset S, D.Fn (one A) = minC (polyC D.V) (one A)) ∧ D.Fn ≠ minC (polyC D.V) :=
  ⟨D.IB_Fn, D.Cset_Fn_eq, fun A => by rw [D.Fn_one hfree A, D.mn_eq_minC], D.Fn_ne⟩

end Setup

end AmbPoly

#print axioms AmbPoly.Cset_minC
#print axioms AmbPoly.exposed_of_extreme
#print axioms AmbPoly.strict_uniq
#print axioms AmbPoly.Setup.iv_setup
#print axioms AmbPoly.surj2
