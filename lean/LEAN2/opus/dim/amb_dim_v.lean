import amb_dim_geom3

/-!
Claim `amb:thm:dim`, part (v), for EVERY polytope and every finite state space (opus/dim, 12 Dec 2026).

Document (item (v)): if exactly one vertex is free (and `v(A) = min_C p(A)`), a second element of
`J(C, v)` needs infinitely many linear pieces.

`FinPieces I` ("finitely many linear pieces"): there are finitely many affine functions
`φ ↦ g_j·φ + c_j`, `j < m`, and at every act `φ` the value `I φ` equals one of them.  Any
decomposition of `ℝ^S` into finitely many pieces (of any shape) on each of which `I` is linear or
affine gives `FinPieces I`, so this is the weakest reading of the document's phrase, and the
conclusion `¬ FinPieces I` is the strongest.

`fingrad_of_pieces` closes the step "finitely many linear pieces ⇒ finitely many gradient values"
(`FinGrad`): at every differentiable point the gradient is one of the `g_j`.  Proof: for each
direction `ξ` one piece `j` contains points `x + tξ` with `t ↓ 0`; continuity gives
`I x = g_j·x + c_j`, so `∇I(x)·ξ = g_j·ξ`; a finite union of proper hyperplanes
`{ξ : (∇I(x) - g_j)·ξ = 0}` is null, so `∇I(x) = g_j` for some `j`.

Main theorem `AmbPoly.dim_v`: `V` finite, `V ⊆ Δ`, `C = conv V`, `q` any point, every vertex of `C`
other than `q` pinned, `I` invariant biseparable with revealed set `∂I(0) = C` and bets
`I(1_A) = min_C p(A)`, and `FinPieces I`.  Then `I = min_C`.  `AmbPoly.dim_v_not_fin`: a second
element (`I ≠ min_C`) has no finite piece decomposition.  Any `n` (the document's (v) does not fix
`n`); "exactly one free vertex" is weakened to "every vertex other than `q` is pinned".
-/

set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix
open Amb

namespace AmbPoly

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- finitely many linear (affine) pieces -/
def FinPieces (I : (S → ℝ) → ℝ) : Prop :=
  ∃ (m : ℕ) (g : Fin m → S → ℝ) (c : Fin m → ℝ), ∀ φ, ∃ j, I φ = g j ⬝ᵥ φ + c j

/-- finitely many gradient values -/
def FinGrad (I : (S → ℝ) → ℝ) : Prop :=
  ∃ G : Finset (S → ℝ), ∀ x, DifferentiableAt ℝ I x → grad I x ∈ G

/-- **pieces ⇒ finitely many gradients** -/
theorem fingrad_of_pieces {I : (S → ℝ) → ℝ} (hc : Continuous I) (h : FinPieces I) : FinGrad I := by
  obtain ⟨m, g, c, hg⟩ := h
  refine ⟨Finset.univ.image g, fun x hd => ?_⟩
  set γ := grad I x with hγ
  rw [Finset.mem_image]
  by_contra hne
  push Not at hne
  -- a direction off all the hyperplanes
  have hae : ∀ᵐ ξ : S → ℝ, ∀ j : Fin m, (γ - g j) ⬝ᵥ ξ ≠ 0 :=
    ae_all_iff.mpr fun j => AmbDim.ae_dot_ne _ (sub_ne_zero.mpr (fun e => hne j (mem_univ j) e.symm))
  obtain ⟨ξ, hξ⟩ := hae.exists
  -- the pieces along the ray
  set T : Fin m → Set ℝ := fun j => {t | 0 < t ∧ I (x + t • ξ) = g j ⬝ᵥ (x + t • ξ) + c j} with hT
  have hU : Set.Ioi (0 : ℝ) = ⋃ j, T j := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, hT, Set.mem_setOf_eq]
    constructor
    · intro ht
      obtain ⟨j, hj⟩ := hg (x + t • ξ)
      exact ⟨j, ht, hj⟩
    · rintro ⟨j, ht, -⟩; exact ht
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl
  rw [hU, closure_iUnion_of_finite, Set.mem_iUnion] at h0
  obtain ⟨j, hj⟩ := h0
  -- continuity: `I x = g_j·x + c_j`
  have hf : Continuous (fun t : ℝ => I (x + t • ξ) - (g j ⬝ᵥ (x + t • ξ) + c j)) := by
    refine (hc.comp (continuous_const.add (continuous_id.smul continuous_const))).sub ?_
    exact ((cont_dot' (g j)).comp (continuous_const.add (continuous_id.smul continuous_const))).add
      continuous_const
  have hzero : (fun t : ℝ => I (x + t • ξ) - (g j ⬝ᵥ (x + t • ξ) + c j)) 0 = 0 := by
    have hcl : IsClosed {t : ℝ | I (x + t • ξ) - (g j ⬝ᵥ (x + t • ξ) + c j) = 0} :=
      isClosed_eq hf continuous_const
    have hsub : T j ⊆ {t : ℝ | I (x + t • ξ) - (g j ⬝ᵥ (x + t • ξ) + c j) = 0} := by
      intro t ht; simp only [Set.mem_setOf_eq]; rw [ht.2]; ring
    exact (closure_minimal hsub hcl) hj
  simp only [zero_smul, add_zero] at hzero
  have hIx : I x = g j ⬝ᵥ x + c j := by linarith
  -- the slope along `T_j`
  have d := (line_deriv x ξ hd).tendsto_slope_zero_right
  haveI : (𝓝[T j] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hj
  have d2 : Tendsto (fun t : ℝ => t⁻¹ • ((fun s : ℝ => I (x + s • ξ)) (0 + t) -
      (fun s : ℝ => I (x + s • ξ)) 0)) (𝓝[T j] 0) (𝓝 (grad I x ⬝ᵥ ξ)) :=
    d.mono_left (nhdsWithin_mono _ (fun t ht => ht.1))
  have d3 : Tendsto (fun t : ℝ => t⁻¹ • ((fun s : ℝ => I (x + s • ξ)) (0 + t) -
      (fun s : ℝ => I (x + s • ξ)) 0)) (𝓝[T j] 0) (𝓝 (g j ⬝ᵥ ξ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [ht.2, hIx, dotProduct_add, dotProduct_smul, smul_eq_mul]
    field_simp [ht.1.ne']
    ring
  have := tendsto_nhds_unique d2 d3
  apply hξ j
  rw [sub_dotProduct, hγ, this, sub_self]

/-! ## Tools for (v) -/

/-- Euler's identity for a positively homogeneous function at a differentiable point -/
lemma euler' {I : (S → ℝ) → ℝ} (hI : IB I) {x : S → ℝ} (hd : DifferentiableAt ℝ I x) :
    grad I x ⬝ᵥ x = I x := by
  have h2 := line_deriv x x hd
  have h3 : HasDerivAt (fun t : ℝ => (1 + t) * I x) (I x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (I x)
  have h4 : (fun t : ℝ => I (x + t • x)) =ᶠ[𝓝 0] (fun t : ℝ => (1 + t) * I x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht' : |t| < 1 := by simpa [Real.dist_eq] using ht
    have hpos : 0 ≤ 1 + t := by linarith [neg_abs_le t]
    show I (x + t • x) = (1 + t) * I x
    have e : x + t • x = (1 + t) • x := by rw [add_smul, one_smul]
    rw [e, hI.hom (1 + t) hpos x]
  exact h2.unique (h3.congr_of_eventuallyEq h4)

/-- slope identity along a ray -/
lemma slope_eq' {I : (S → ℝ) → ℝ} {x ξ : S → ℝ} (hd : DifferentiableAt ℝ I x) {κ : ℝ}
    (h : ∀ t : ℝ, 0 < t → I (x + t • ξ) = I x + t * κ) : grad I x ⬝ᵥ ξ = κ := by
  have d := (line_deriv x ξ hd).tendsto_slope_zero_right
  have d2 : Tendsto (fun t : ℝ => t⁻¹ • ((fun s : ℝ => I (x + s • ξ)) (0 + t) -
      (fun s : ℝ => I (x + s • ξ)) 0)) (𝓝[>] 0) (𝓝 κ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show κ = t⁻¹ • (I (x + (0 + t) • ξ) - I (x + (0 : ℝ) • ξ))
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, h t ht]
    field_simp [ht.ne']
    ring
  exact tendsto_nhds_unique d d2

/-- the normal cone of `u` in `E` -/
def NC (E : Finset (S → ℝ)) (u : S → ℝ) : Set (S → ℝ) := {φ | ∀ w ∈ E, u ⬝ᵥ φ ≤ w ⬝ᵥ φ}

/-- the push into the normal cone: `t ξ₀ + ξ ∈ N_u` for `t = Σ_w |(w-u)·ξ| / (w-u)·ξ₀` -/
lemma push_mem {E : Finset (S → ℝ)} {u ξ0 : S → ℝ}
    (hs : ∀ w ∈ E, w ≠ u → u ⬝ᵥ ξ0 < w ⬝ᵥ ξ0) (ξ : S → ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t • ξ0 + ξ ∈ NC E u := by
  set t := ∑ w ∈ E, |(w - u) ⬝ᵥ ξ| / ((w - u) ⬝ᵥ ξ0) with ht
  have hnn : ∀ w ∈ E, 0 ≤ |(w - u) ⬝ᵥ ξ| / ((w - u) ⬝ᵥ ξ0) := by
    intro w hw
    by_cases e : w = u
    · rw [e, sub_self]; simp
    · exact div_nonneg (abs_nonneg _) (by rw [sub_dotProduct]; linarith [hs w hw e])
  refine ⟨t, Finset.sum_nonneg hnn, fun w hw => ?_⟩
  by_cases e : w = u
  · rw [e]
  · have hd : 0 < (w - u) ⬝ᵥ ξ0 := by rw [sub_dotProduct]; linarith [hs w hw e]
    have h1 : |(w - u) ⬝ᵥ ξ| / ((w - u) ⬝ᵥ ξ0) ≤ t :=
      Finset.single_le_sum (f := fun w => |(w - u) ⬝ᵥ ξ| / ((w - u) ⬝ᵥ ξ0)) hnn hw
    have h2 : |(w - u) ⬝ᵥ ξ| ≤ t * ((w - u) ⬝ᵥ ξ0) := by
      rwa [div_le_iff₀ hd] at h1
    have h3 := neg_abs_le ((w - u) ⬝ᵥ ξ)
    have e1 : (w - u) ⬝ᵥ (t • ξ0 + ξ) = t * ((w - u) ⬝ᵥ ξ0) + (w - u) ⬝ᵥ ξ := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have e2 : (w - u) ⬝ᵥ (t • ξ0 + ξ) = w ⬝ᵥ (t • ξ0 + ξ) - u ⬝ᵥ (t • ξ0 + ξ) := sub_dotProduct _ _ _
    linarith

lemma NC_add {E : Finset (S → ℝ)} {u x y : S → ℝ} (hx : x ∈ NC E u) (hy : y ∈ NC E u) :
    x + y ∈ NC E u := fun w hw => by
  rw [dotProduct_add, dotProduct_add]; linarith [hx w hw, hy w hw]

lemma NC_smul {E : Finset (S → ℝ)} {u x : S → ℝ} (hx : x ∈ NC E u) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ NC E u := fun w hw => by
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hx w hw) ht

section V
variable {V : Finset (S → ℝ)} {I : (S → ℝ) → ℝ}

/-- `min_C = u·` on the normal cone of `u` (vertices `E` with `conv E = C`) -/
lemma minC_NC {E : Finset (S → ℝ)} (hE : polyC E = polyC V) {u φ : S → ℝ} (hu : u ∈ E)
    (hφ : φ ∈ NC E u) : minC (polyC V) φ = u ⬝ᵥ φ := by
  rw [← hE]; exact minC_eq hu hφ

/-- **ray lemma**: if `ξ₀` is interior to `N_u` and `I ξ₀ = u·ξ₀`, then `I = u·` on `N_u` -/
lemma ray_lemma (hI : IB I) (hCset : Cset I = polyC V) {E : Finset (S → ℝ)} (hE : polyC E = polyC V)
    {u ξ0 : S → ℝ} (hu : u ∈ E) (hs : ∀ w ∈ E, w ≠ u → u ⬝ᵥ ξ0 < w ⬝ᵥ ξ0)
    (hval : I ξ0 = u ⬝ᵥ ξ0) : ∀ φ ∈ NC E u, I φ = u ⬝ᵥ φ := by
  have mvge : ∀ φ ψ, minC (polyC V) (φ - ψ) ≤ I φ - I ψ := by
    intro φ ψ
    have := hI.mv_lower φ ψ
    rw [hCset, ← neg_sub φ ψ] at this
    exact this
  intro φ hφ
  apply le_antisymm
  · obtain ⟨t, ht0, ht⟩ := push_mem hs (-φ)
    have h1 := mvge (t • ξ0) φ
    have e : t • ξ0 - φ = t • ξ0 + -φ := sub_eq_add_neg _ _
    rw [e, minC_NC hE hu ht, hI.hom t ht0, hval] at h1
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_neg] at h1
    linarith
  · have h1 := mvge φ 0
    rw [sub_zero, hI.zero, sub_zero, minC_NC hE hu hφ] at h1
    exact h1

/-- **gradient lemma**: if `I = u·` on `N_u` (with an interior point `ξ₀`), the gradient at any
differentiable point of `N_u` is `u` -/
lemma grad_NC {E : Finset (S → ℝ)} {u ξ0 x : S → ℝ} (hs : ∀ w ∈ E, w ≠ u → u ⬝ᵥ ξ0 < w ⬝ᵥ ξ0)
    (hlin : ∀ φ ∈ NC E u, I φ = u ⬝ᵥ φ) (hx : x ∈ NC E u) (hd : DifferentiableAt ℝ I x) :
    grad I x = u := by
  have dir : ∀ d ∈ NC E u, grad I x ⬝ᵥ d = u ⬝ᵥ d := by
    intro d hdN
    refine slope_eq' hd (fun t ht => ?_)
    rw [hlin _ (NC_add hx (NC_smul hdN ht.le)), hlin x hx, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have h0 : ξ0 ∈ NC E u := fun w hw => by
    by_cases e : w = u
    · rw [e]
    · exact (hs w hw e).le
  have all : ∀ ξ, grad I x ⬝ᵥ ξ = u ⬝ᵥ ξ := by
    intro ξ
    obtain ⟨t, ht0, ht⟩ := push_mem hs ξ
    have h1 := dir _ ht
    have h2 := dir _ h0
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, h2] at h1
    linarith
  funext i
  have := all (Pi.single i 1)
  rwa [dotProduct_single, dotProduct_single, mul_one, mul_one] at this

/-- finitely many gradients and an exposed point `q` of `C`: `q` is a gradient -/
lemma exposed_mem_Gset (hI : IB I) (hCset : Cset I = polyC V) (hfin : FinGrad I)
    {E : Finset (S → ℝ)} (hE : polyC E = polyC V) {q φ : S → ℝ} (hq : q ∈ E)
    (hs : ∀ w ∈ E, w ≠ q → q ⬝ᵥ φ < w ⬝ᵥ φ) : q ∈ Gset I := by
  obtain ⟨G, hG⟩ := hfin
  have hSfin : (Gset I).Finite :=
    G.finite_toSet.subset (by rintro g ⟨ψ, hψ, rfl⟩; exact Finset.mem_coe.mpr (hG ψ hψ))
  have hCG : Cset I = convexHull ℝ (Gset I) := by
    have hcl : IsClosed (convexHull ℝ (Gset I)) := (hSfin.isCompact_convexHull ℝ).isClosed
    show closure (convexHull ℝ (Gset I)) = _
    exact hcl.closure_eq
  obtain ⟨g0, hg0, hmin⟩ := Set.exists_min_image (Gset I) (fun p => p ⬝ᵥ φ) hSfin hI.G_ne
  have hqC : q ∈ Cset I := by rw [hCset, ← hE]; exact mem_polyC hq
  have hle : g0 ⬝ᵥ φ ≤ q ⬝ᵥ φ := by
    rw [hCG] at hqC
    exact (convexHull_min (s := Gset I) (t := {p | g0 ⬝ᵥ φ ≤ p ⬝ᵥ φ}) (fun g hg => hmin g hg)
      (cvx_ge φ _)) hqC
  have hg0C : g0 ∈ polyC E := by rw [hE, ← hCset]; exact G_sub_C hg0
  by_contra hne
  have hgq : g0 ≠ q := fun e => hne (e ▸ hg0)
  have := strict_uniq hs hq g0 hg0C hgq
  linarith

end V

/-- **(v)**  `C = conv V ⊆ Δ`; every vertex of `C` other than `q` is pinned; `I` invariant
biseparable with revealed set `∂I(0) = C` (the document's Clarke set `conv{lim ∇I}`), bets
`I(1_A) = min_C p(A)`, and finitely many linear pieces.  Then `I = min_C`. -/
theorem dim_v (V : Finset (S → ℝ)) (hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ S) (q : S → ℝ)
    (hpin : ∀ u ∈ (polyC V).extremePoints ℝ, u ≠ q → Pinned (polyC V) u)
    {I : (S → ℝ) → ℝ} (hI : IB I) (hC : convexHull ℝ (limSet I) = polyC V)
    (hb : ∀ A : Finset S, I (one A) = minC (polyC V) (one A)) (hfin : FinPieces I) :
    I = minC (polyC V) := by
  classical
  have hCset : Cset I = polyC V := by rw [← hI.clarke_eq]; exact hC
  have hfg : FinGrad I := fingrad_of_pieces hI.lip.continuous hfin
  set E := V.filter (fun v => v ∈ (polyC V).extremePoints ℝ) with hEdef
  have hE : polyC E = polyC V := polyC_ext V
  have hEext : ∀ u ∈ E, u ∈ (polyC V).extremePoints ℝ := fun u hu => (Finset.mem_filter.mp hu).2
  have hEC : ∀ u ∈ E, u ∈ polyC V := fun u hu => by rw [← hE]; exact mem_polyC hu
  have hEne : E.Nonempty := by
    obtain ⟨p, hp⟩ := hI.C_ne
    rw [hCset] at hp
    obtain ⟨e, he⟩ := (polyC_cpt V).extremePoints_nonempty ⟨p, hp⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (extremePoints_convexHull_subset he), he⟩⟩
  -- pinned vertices: an interior point of the normal cone, and `I = u·` there
  have pinned_lin : ∀ u ∈ E, u ≠ q → ∃ ξ0 : S → ℝ, (∀ w ∈ E, w ≠ u → u ⬝ᵥ ξ0 < w ⬝ᵥ ξ0) ∧
      ∀ φ ∈ NC E u, I φ = u ⬝ᵥ φ := by
    intro u hu huq
    obtain ⟨A, -, -, hA⟩ := hpin u (hEext u hu) huq
    have hs : ∀ w ∈ E, w ≠ u → u ⬝ᵥ one A < w ⬝ᵥ one A := fun w hw hwu => hA w (hEC w hw) hwu
    refine ⟨one A, hs, ray_lemma hI hCset hE hu hs ?_⟩
    rw [hb A, minC_NC hE hu (fun w hw => by
      by_cases e : w = u
      · rw [e]
      · exact (hs w hw e).le)]
  funext φ
  obtain ⟨u, hu, hmin⟩ := exists_min_image E (fun w => w ⬝ᵥ φ) hEne
  have hφu : φ ∈ NC E u := hmin
  rw [minC_NC hE hu hφu]
  by_cases hcase : ∃ u' ∈ E, u' ≠ q ∧ φ ∈ NC E u'
  · obtain ⟨u', hu', hu'q, hφ'⟩ := hcase
    obtain ⟨ξ0, -, hlin⟩ := pinned_lin u' hu' hu'q
    rw [hlin φ hφ', ← minC_NC hE hu' hφ', minC_NC hE hu hφu]
  · push Not at hcase
    -- every minimiser in `E` is `q`
    have huq : u = q := by
      by_contra h; exact hcase u hu h hφu
    rw [huq] at hu hmin hφu ⊢
    have hstrict : ∀ w ∈ E, w ≠ q → q ⬝ᵥ φ < w ⬝ᵥ φ := by
      intro w hw hwq
      by_contra hc
      push Not at hc
      exact hcase w hw hwq (fun w' hw' => by have := hmin w' hw'; linarith)
    -- `q` is a gradient
    obtain ⟨x, hxd, hxg⟩ := exposed_mem_Gset hI hCset hfg hE hu hstrict
    -- `x` is interior to the normal cone of `q`
    have not_other : ∀ w ∈ E, w ≠ q → x ∉ NC E w := by
      intro w hw hwq hxw
      obtain ⟨ξ0, hs0, hlin⟩ := pinned_lin w hw hwq
      have := grad_NC hs0 hlin hxw hxd
      exact hwq (by rw [← this, ← hxg])
    have hxs : ∀ w ∈ E, w ≠ q → q ⬝ᵥ x < w ⬝ᵥ x := by
      obtain ⟨u', hu', hmin'⟩ := exists_min_image E (fun w => w ⬝ᵥ x) hEne
      have hu'q : u' = q := by
        by_contra h; exact not_other u' hu' h hmin'
      rw [hu'q] at hmin'
      intro w hw hwq
      by_contra hc
      push Not at hc
      exact not_other w hw hwq (fun w' hw' => by have := hmin' w' hw'; linarith)
    have hval : I x = q ⬝ᵥ x := by
      have := euler' hI hxd
      rw [← hxg] at this
      exact this.symm
    exact ray_lemma hI hCset hE hu hxs hval φ hφu

/-- **(v)**, the document's form: a second element of `J(C, v)` (`I ≠ min_C`) needs infinitely
many linear pieces. -/
theorem dim_v_not_fin (V : Finset (S → ℝ)) (hΔ : ∀ v ∈ V, v ∈ stdSimplex ℝ S) (q : S → ℝ)
    (hpin : ∀ u ∈ (polyC V).extremePoints ℝ, u ≠ q → Pinned (polyC V) u)
    {I : (S → ℝ) → ℝ} (hI : IB I) (hC : convexHull ℝ (limSet I) = polyC V)
    (hb : ∀ A : Finset S, I (one A) = minC (polyC V) (one A)) (hne : I ≠ minC (polyC V)) :
    ¬ FinPieces I := fun hfin => hne (dim_v V hΔ q hpin hI hC hb hfin)

end AmbPoly

#print axioms AmbPoly.fingrad_of_pieces
#print axioms AmbPoly.dim_v
#print axioms AmbPoly.dim_v_not_fin
