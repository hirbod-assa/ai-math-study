import Mathlib

/-!
Claim `amb:thm:interval` (observational equivalence of α-maxmin: the exact interval).
`a ≠ 1/2`, `C ⊆ Δ` compact convex, not a singleton.
(1) `I_{a,C} = I_{b,E}` iff `b ≠ 1/2`, `κ = (1-2a)/(1-2b) > 0` and `h_E = h_κ`.
(2) the admissible `κ > 0` form `[max(|1-2a|, κ_min), κ_+]`, which contains 1; the pair is unique,
`b = 1/2 - (1-2a)/(2κ)`, `E = E_κ`.
(3) `E_κ` increases; `E_κ = C + ((κ-1)/2)(C-C)` for `κ ≥ 1`; `E_κ ⊆ C` for `κ ≤ 1`.
(4) `κ_+ > 1` iff every state has `min p_s > 0` or `max p_s = min p_s`.

Definitions.  `Priors C`: nonempty compact convex subset of the simplex.  `supp C` = `h_C`,
`Imm a C = I_{a,C}`, `Op`, `Wp`, `hk C κ` = `h_κ`, `Ek C κ` = `E_κ`, `plo`, `phi` the extreme
masses of a state, `kmin` = infimum (attained, `kmin_mem`) of the `κ ∈ [0,1]` with `h_κ` convex,
`kplus` as printed.  `Adm a C κ b E`: `(b,E)` is a representation with weight in `[0,1]` and ratio
`κ`.  No difference from the document.  The fact that a sublinear function is a support function
is proved (`sublinear_support`, by Hahn-Banach).
-/

set_option linter.all false
open Finset

open Matrix MeasureTheory Filter Topology
open scoped Pointwise

namespace Amb

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### support functions -/

noncomputable def supp (K : Set (S → ℝ)) (φ : S → ℝ) : ℝ := sSup ((fun p => p ⬝ᵥ φ) '' K)

lemma cont_dot (φ : S → ℝ) : Continuous (fun p : S → ℝ => p ⬝ᵥ φ) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

lemma cont_dot' (p : S → ℝ) : Continuous (fun φ : S → ℝ => p ⬝ᵥ φ) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

lemma le_supp {K : Set (S → ℝ)} (hK : IsCompact K) {p : S → ℝ} (hp : p ∈ K) (φ : S → ℝ) :
    p ⬝ᵥ φ ≤ supp K φ :=
  le_csSup (hK.image (cont_dot φ)).bddAbove ⟨p, hp, rfl⟩

lemma supp_le {K : Set (S → ℝ)} (ne : K.Nonempty) {φ : S → ℝ} {r : ℝ} (h : ∀ p ∈ K, p ⬝ᵥ φ ≤ r) :
    supp K φ ≤ r := csSup_le (ne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

lemma exists_max {K : Set (S → ℝ)} (hK : IsCompact K) (ne : K.Nonempty) (φ : S → ℝ) :
    ∃ p ∈ K, p ⬝ᵥ φ = supp K φ := by
  obtain ⟨p, hp, h⟩ := hK.exists_isMaxOn ne (cont_dot φ).continuousOn
  exact ⟨p, hp, le_antisymm (le_supp hK hp φ) (supp_le ne (fun q hq => h hq))⟩

lemma functional_eq_dot (f : (S → ℝ) →L[ℝ] ℝ) (x : S → ℝ) :
    f x = x ⬝ᵥ (fun i => f (Pi.single i 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])

lemma mem_of_le_supp {K : Set (S → ℝ)} (hc : Convex ℝ K) (hK : IsCompact K) (ne : K.Nonempty)
    {p : S → ℝ} (h : ∀ φ, p ⬝ᵥ φ ≤ supp K φ) : p ∈ K := by
  by_contra hp
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point hc hK.isClosed hp
  have : supp K (fun i => f (Pi.single i 1)) ≤ u :=
    supp_le ne (fun q hq => (functional_eq_dot f q) ▸ (h1 q hq).le)
  have h3 := h (fun i => f (Pi.single i 1))
  rw [← functional_eq_dot f p] at h3
  linarith

lemma subset_of_supp_le {K L : Set (S → ℝ)} (hKc : IsCompact K) (hc : Convex ℝ L)
    (hL : IsCompact L) (ne : L.Nonempty) (h : ∀ φ, supp K φ ≤ supp L φ) : K ⊆ L :=
  fun p hp => mem_of_le_supp hc hL ne (fun φ => (le_supp hKc hp φ).trans (h φ))

lemma eq_of_supp_eq {K L : Set (S → ℝ)} (hKc : Convex ℝ K) (hK : IsCompact K) (neK : K.Nonempty)
    (hc : Convex ℝ L) (hL : IsCompact L) (ne : L.Nonempty) (h : ∀ φ, supp K φ = supp L φ) :
    K = L :=
  Set.Subset.antisymm (subset_of_supp_le hK hc hL ne (fun φ => (h φ).le))
    (subset_of_supp_le hL hKc hK neK (fun φ => (h φ).ge))

/-- the convex hull of a compact set is compact -/
lemma isCompact_convexHull' {K : Set (S → ℝ)} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  set N := Fintype.card S + 1 with hN
  rcases K.eq_empty_or_nonempty with e | ⟨k0, hk0⟩
  · rw [e, convexHull_empty]; exact isCompact_empty
  set F : (Fin N → ℝ) × (Fin N → S → ℝ) → (S → ℝ) := fun q => ∑ i, q.1 i • q.2 i with hF
  have cF : Continuous F :=
    continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_fst).smul
      ((continuous_apply i).comp continuous_snd))
  have e : convexHull ℝ K = F '' (stdSimplex ℝ (Fin N) ×ˢ Set.univ.pi (fun _ => K)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, ai, hw, hw1, hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have card : Fintype.card ι ≤ N := by
        refine ai.card_le_finrank_succ.trans (Nat.succ_le_succ ?_)
        exact (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le
      obtain ⟨g⟩ : Nonempty (ι ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using card)
      set w' : Fin N → ℝ := Function.extend g w 0 with hw'
      set z' : Fin N → S → ℝ := Function.extend g z (fun _ => k0) with hz'
      have wg : ∀ i, w' (g i) = w i := fun i => g.injective.extend_apply _ _ i
      have zg : ∀ i, z' (g i) = z i := fun i => g.injective.extend_apply _ _ i
      have w0 : ∀ j, j ∉ univ.map g → w' j = 0 := by
        intro j hj
        rw [hw', Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hj (mem_map.mpr ⟨i, mem_univ i, hi⟩))]
        rfl
      have s1 : ∑ j, w' j = 1 := by
        rw [← sum_subset (subset_univ (univ.map g)) (fun j _ hj => w0 j hj), sum_map]
        simp only [wg]; exact hw1
      have s2 : ∑ j, w' j • z' j = x := by
        rw [← sum_subset (subset_univ (univ.map g)) (fun j _ hj => by rw [w0 j hj, zero_smul]),
          sum_map]
        simp only [wg, zg]; exact hx'
      refine ⟨(w', z'), ⟨⟨fun j => ?_, s1⟩, fun j _ => ?_⟩, s2⟩
      · by_cases hj : ∃ i, g i = j
        · obtain ⟨i, rfl⟩ := hj
          show 0 ≤ w' (g i)
          rw [wg]; exact (hw i).le
        · show 0 ≤ w' j
          rw [hw', Function.extend_apply' _ _ _ hj]; exact le_rfl
      · show z' j ∈ K
        by_cases hj : ∃ i, g i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [zg]; exact hz ⟨i, rfl⟩
        · rw [hz', Function.extend_apply' _ _ _ hj]; exact hk0
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ K (hz i (Set.mem_univ i)))
  rw [e]
  exact ((isCompact_stdSimplex ℝ (Fin N)).prod (isCompact_univ_pi (fun _ => hK))).image cF

/-! ### a line integral bound -/

lemma line_bound {f : (S → ℝ) → ℝ} {L : NNReal} (hf : LipschitzWith L f) (ξ : S → ℝ) (h : ℝ)
    (hd : ∀ᵐ x, DifferentiableAt ℝ f x → fderiv ℝ f x ξ ≤ h) (ψ : S → ℝ) :
    f (ψ + ξ) - f ψ ≤ h := by
  set N0 := {x : S → ℝ | ¬ (DifferentiableAt ℝ f x ∧ fderiv ℝ f x ξ ≤ h)} with hN0
  set N := toMeasurable volume N0 with hN
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have nN : volume N = 0 := by
    rw [hN, measure_toMeasurable]
    refine ae_iff.mp ?_
    filter_upwards [hd, hf.ae_differentiableAt (μ := volume)] with x h1 h2
    exact ⟨h2, h1 h2⟩
  have out : ∀ x, x ∉ N → DifferentiableAt ℝ f x ∧ fderiv ℝ f x ξ ≤ h :=
    fun x hx => not_not.mp (fun c => hx (subset_toMeasurable _ _ c))
  set T : Set ((S → ℝ) × ℝ) := {q | q.1 + q.2 • ξ ∈ N} with hT
  have cm : Continuous (fun q : (S → ℝ) × ℝ => q.1 + q.2 • ξ) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have mT : MeasurableSet T := mN.preimage cm.measurable
  have T0 : (volume.prod (volume.restrict (Set.Icc (0:ℝ) 1))) T = 0 := by
    rw [Measure.prod_apply_symm mT]
    have : ∀ t : ℝ, volume ((fun x : S → ℝ => (x, t)) ⁻¹' T) = 0 := by
      intro t
      have : (fun x : S → ℝ => (x, t)) ⁻¹' T = (fun x => x + t • ξ) ⁻¹' N := rfl
      rw [this, measure_preimage_add_right]; exact nN
    simp only [this, lintegral_zero]
  have good : ∀ᵐ x : S → ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) 1)),
      DifferentiableAt ℝ f (x + t • ξ) ∧ fderiv ℝ f (x + t • ξ) ξ ≤ h := by
    have : ∀ᵐ q ∂(volume.prod (volume.restrict (Set.Icc (0:ℝ) 1))), q ∉ T :=
      measure_eq_zero_iff_ae_notMem.mp T0
    filter_upwards [Measure.ae_ae_of_ae_prod this] with x hx
    filter_upwards [hx] with t ht
    exact out _ ht
  have at_good : ∀ x : S → ℝ, (∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) 1)),
      DifferentiableAt ℝ f (x + t • ξ) ∧ fderiv ℝ f (x + t • ξ) ξ ≤ h) → f (x + ξ) - f x ≤ h := by
    intro x hx
    set g : ℝ → ℝ := fun t => f (x + t • ξ) with hg
    have lg : LipschitzWith (L * ‖ξ‖₊) g := by
      refine hf.comp (LipschitzWith.of_dist_le_mul (fun a b => ?_))
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, coe_nnnorm, mul_comm, ← dist_eq_norm]
    have ac : AbsolutelyContinuousOnInterval g 0 1 :=
      (lg.lipschitzOnWith).absolutelyContinuousOnInterval
    have ftc := ac.integral_deriv_eq_sub
    have g1 : g 1 = f (x + ξ) := by simp [hg]
    have g0 : g 0 = f x := by simp [hg]
    rw [g1, g0] at ftc
    rw [← ftc]
    have le : ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) 1)), deriv g t ≤ h := by
      filter_upwards [hx] with t ht
      have l1 : HasDerivAt (fun s : ℝ => x + s • ξ) ξ t := by
        simpa using ((hasDerivAt_id t).smul_const ξ).const_add x
      have : HasDerivAt g (fderiv ℝ f (x + t • ξ) ξ) t := ht.1.hasFDerivAt.comp_hasDerivAt t l1
      rw [this.deriv]; exact ht.2
    have := intervalIntegral.integral_mono_ae_restrict zero_le_one ac.intervalIntegrable_deriv
      (intervalIntegrable_const (c := h)) le
    simpa using this
  have closed : IsClosed {x : S → ℝ | f (x + ξ) - f x ≤ h} :=
    isClosed_le ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous)
      continuous_const
  have dense : Dense {x : S → ℝ | f (x + ξ) - f x ≤ h} :=
    Measure.dense_of_ae (by filter_upwards [good] with x hx using at_good x hx)
  have := dense.closure_eq
  rw [closed.closure_eq] at this
  exact (this.symm ▸ Set.mem_univ ψ : ψ ∈ {x : S → ℝ | f (x + ξ) - f x ≤ h})

/-! ### invariant biseparable functionals -/

structure IB (I : (S → ℝ) → ℝ) : Prop where
  mono : Monotone I
  cadd : ∀ (φ : S → ℝ) (t : ℝ), I (φ + fun _ => t) = I φ + t
  hom : ∀ t : ℝ, 0 ≤ t → ∀ φ : S → ℝ, I (t • φ) = t * I φ

variable {I : (S → ℝ) → ℝ}

noncomputable def grad (I : (S → ℝ) → ℝ) (ψ : S → ℝ) : S → ℝ :=
  fun x => fderiv ℝ I ψ (Pi.single x 1)

lemma fderiv_eq_dot (ψ ξ : S → ℝ) : fderiv ℝ I ψ ξ = grad I ψ ⬝ᵥ ξ := by
  rw [functional_eq_dot (fderiv ℝ I ψ) ξ, dotProduct_comm]; rfl

def Gset (I : (S → ℝ) → ℝ) : Set (S → ℝ) :=
  {g | ∃ ψ, DifferentiableAt ℝ I ψ ∧ g = grad I ψ}

/-- the revealed set of priors (closed convex hull of the gradients; see `clarke_eq`) -/
def Cset (I : (S → ℝ) → ℝ) : Set (S → ℝ) := closure (convexHull ℝ (Gset I))

lemma IB.zero (h : IB I) : I 0 = 0 := by
  have := h.hom 0 le_rfl 0
  simpa using this

lemma IB.const (h : IB I) (t : ℝ) : I (fun _ => t) = t := by
  have := h.cadd 0 t
  rwa [zero_add, h.zero, zero_add] at this

lemma IB.lip (h : IB I) : LipschitzWith 1 I := by
  refine LipschitzWith.of_le_add (fun a b => ?_)
  have : a ≤ b + fun _ => dist a b := by
    intro x
    have h1 := dist_le_pi_dist a b x
    rw [Real.dist_eq] at h1
    show a x ≤ b x + dist a b
    linarith [le_abs_self (a x - b x)]
  exact (h.mono this).trans_eq (h.cadd _ _)

lemma line_deriv (ψ ξ : S → ℝ) (hd : DifferentiableAt ℝ I ψ) :
    HasDerivAt (fun t : ℝ => I (ψ + t • ξ)) (grad I ψ ⬝ᵥ ξ) 0 := by
  have l1 : HasDerivAt (fun s : ℝ => ψ + s • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add ψ
  have e : ψ + (0:ℝ) • ξ = ψ := by simp
  have := (e.symm ▸ hd.hasFDerivAt : HasFDerivAt I (fderiv ℝ I ψ) (ψ + (0:ℝ) • ξ)).comp_hasDerivAt
    (0:ℝ) l1
  rw [fderiv_eq_dot] at this
  exact this

lemma IB.grad_mem (h : IB I) (ψ : S → ℝ) (hd : DifferentiableAt ℝ I ψ) :
    grad I ψ ∈ stdSimplex ℝ S := by
  constructor
  · intro x
    have d := line_deriv ψ (Pi.single x 1) hd
    rw [dotProduct_single, mul_one] at d
    have m : Monotone (fun t : ℝ => I (ψ + t • Pi.single x 1)) := by
      intro a b hab
      refine h.mono (add_le_add le_rfl (fun y => ?_))
      refine mul_le_mul_of_nonneg_right hab ?_
      by_cases e : y = x
      · subst e; simp
      · simp [e]
    rw [← d.deriv]; exact m.deriv_nonneg
  · have d := line_deriv ψ (fun _ => 1) hd
    have e : (fun t : ℝ => I (ψ + t • fun _ => (1:ℝ))) = fun t => I ψ + t := by
      funext t
      have : (t • fun _ : S => (1:ℝ)) = fun _ => t := by funext x; simp
      rw [this, h.cadd]
    rw [e] at d
    have := d.unique ((hasDerivAt_id (0:ℝ)).const_add (I ψ))
    simpa [dotProduct] using this

lemma IB.G_sub (h : IB I) : Gset I ⊆ stdSimplex ℝ S := by
  rintro _ ⟨ψ, hd, rfl⟩; exact h.grad_mem ψ hd

lemma IB.G_ne (h : IB I) : (Gset I).Nonempty := by
  obtain ⟨ψ, hψ⟩ := (h.lip.ae_differentiableAt (μ := volume)).exists
  exact ⟨_, ψ, hψ, rfl⟩

lemma IB.C_sub (h : IB I) : Cset I ⊆ stdSimplex ℝ S :=
  closure_minimal (convexHull_min h.G_sub (convex_stdSimplex ℝ S)) (isClosed_stdSimplex ℝ S)

lemma IB.C_compact (h : IB I) : IsCompact (Cset I) :=
  (isCompact_stdSimplex ℝ S).of_isClosed_subset isClosed_closure h.C_sub

lemma C_convex : Convex ℝ (Cset I) := (convex_convexHull ℝ _).closure

lemma G_sub_C : Gset I ⊆ Cset I := (subset_convexHull ℝ _).trans subset_closure

lemma IB.C_ne (h : IB I) : (Cset I).Nonempty := h.G_ne.mono G_sub_C

lemma supp_hull_le {A : Set (S → ℝ)} (ne : A.Nonempty) {ξ : S → ℝ} {r : ℝ}
    (h : ∀ a ∈ A, a ⬝ᵥ ξ ≤ r) : supp (closure (convexHull ℝ A)) ξ ≤ r := by
  refine supp_le (ne.convexHull.closure) (fun p hp => ?_)
  have cv : Convex ℝ {p : S → ℝ | p ⬝ᵥ ξ ≤ r} := by
    refine convex_halfSpace_le (f := fun p : S → ℝ => p ⬝ᵥ ξ) ⟨fun a b => ?_, fun c a => ?_⟩ r
    · exact add_dotProduct _ _ _
    · exact smul_dotProduct _ _ _
  exact closure_minimal (convexHull_min h cv) (isClosed_le (cont_dot ξ) continuous_const) hp

/-- **mean value inequality** (N5) -/
theorem IB.mv_upper (h : IB I) (φ ψ : S → ℝ) : I φ - I ψ ≤ supp (Cset I) (φ - ψ) := by
  have := line_bound h.lip (φ - ψ) (supp (Cset I) (φ - ψ)) (Eventually.of_forall (fun x hx => by
    rw [fderiv_eq_dot]
    exact le_supp h.C_compact (G_sub_C ⟨x, hx, rfl⟩) _)) ψ
  rwa [add_sub_cancel] at this

theorem IB.mv_lower (h : IB I) (φ ψ : S → ℝ) : -supp (Cset I) (ψ - φ) ≤ I φ - I ψ := by
  have := h.mv_upper ψ φ; linarith

/-! ### the definition through limits of gradients (N3) -/

lemma IB.grad_scale (h : IB I) (ψ : S → ℝ) (hd : DifferentiableAt ℝ I ψ) (t : ℝ) (ht : 0 < t) :
    DifferentiableAt ℝ I (t • ψ) ∧ grad I (t • ψ) = grad I ψ := by
  have e : I = fun y => t * I (t⁻¹ • y) := by
    funext y
    rw [← h.hom t ht.le, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have p : t⁻¹ • (t • ψ) = ψ := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have d1 : HasFDerivAt (fun y : S → ℝ => t⁻¹ • y) (t⁻¹ • ContinuousLinearMap.id ℝ (S → ℝ))
      (t • ψ) := (hasFDerivAt_id (𝕜 := ℝ) (t • ψ)).const_smul t⁻¹
  have d2 : HasFDerivAt I (fderiv ℝ I ψ) (t⁻¹ • (t • ψ)) := by rw [p]; exact hd.hasFDerivAt
  have d3 := (d2.comp (t • ψ) d1).const_mul t
  have d4 : HasFDerivAt I (fderiv ℝ I ψ) (t • ψ) := by
    have eL : t • (fderiv ℝ I ψ).comp (t⁻¹ • ContinuousLinearMap.id ℝ (S → ℝ))
        = fderiv ℝ I ψ := by
      ext v
      simp [mul_inv_cancel_left₀ ht.ne']
    rw [eL] at d3
    have : (fun y : S → ℝ => t * (I ∘ fun y => t⁻¹ • y) y) = I := e.symm
    rwa [this] at d3
  refine ⟨d4.differentiableAt, ?_⟩
  funext x
  simp only [grad, d4.fderiv]

def limSet (I : (S → ℝ) → ℝ) : Set (S → ℝ) :=
  {g | ∃ φ : ℕ → S → ℝ, Tendsto φ atTop (𝓝 0) ∧ (∀ i, DifferentiableAt ℝ I (φ i)) ∧
    Tendsto (fun i => grad I (φ i)) atTop (𝓝 g)}

lemma IB.limSet_eq (h : IB I) : limSet I = closure (Gset I) := by
  apply Set.Subset.antisymm
  · rintro g ⟨φ, _, hd, hg⟩
    exact mem_closure_of_tendsto hg (Eventually.of_forall (fun i => ⟨_, hd i, rfl⟩))
  · intro g hg
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hg
    choose ψ hd he using hu
    set t : ℕ → ℝ := fun i => 1 / (((i:ℝ) + 1) * (‖ψ i‖ + 1)) with ht
    have tp : ∀ i, 0 < t i := fun i => by simp only [ht]; positivity
    refine ⟨fun i => t i • ψ i, ?_, fun i => (h.grad_scale _ (hd i) _ (tp i)).1, ?_⟩
    · refine squeeze_zero_norm (fun i => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tp i)]
      simp only [ht]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      nlinarith [norm_nonneg (ψ i), Nat.cast_nonneg (α := ℝ) i]
    · have : (fun i => grad I (t i • ψ i)) = u := by
        funext i
        rw [(h.grad_scale _ (hd i) _ (tp i)).2, he i]
      rw [this]; exact hlim

/-- the Clarke differential at `0` as in the document equals `Cset` -/
theorem IB.clarke_eq (h : IB I) : convexHull ℝ (limSet I) = Cset I := by
  rw [h.limSet_eq]
  have cpt : IsCompact (closure (Gset I)) :=
    (isCompact_stdSimplex ℝ S).of_isClosed_subset isClosed_closure
      (closure_minimal h.G_sub (isClosed_stdSimplex ℝ S))
  apply Set.Subset.antisymm
  · exact convexHull_min (closure_mono (subset_convexHull ℝ _)) C_convex
  · exact closure_minimal (convexHull_mono subset_closure) (isCompact_convexHull' cpt).isClosed

lemma supp_smul_le {K : Set (S → ℝ)} (hK : IsCompact K) (ne : K.Nonempty) (t : ℝ) (ht : 0 ≤ t)
    (φ : S → ℝ) : supp K (t • φ) ≤ t * supp K φ :=
  supp_le ne (fun p hp => by
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_supp hK hp φ) ht)

/-- if all increments of `I` are bounded by the support function of `K`, gradients lie in `K` -/
lemma grad_mem_of_increment {K : Set (S → ℝ)} (hc : Convex ℝ K) (hK : IsCompact K)
    (ne : K.Nonempty) (h : ∀ ψ ξ, I (ψ + ξ) - I ψ ≤ supp K ξ) (ψ : S → ℝ)
    (hd : DifferentiableAt ℝ I ψ) : grad I ψ ∈ K := by
  refine mem_of_le_supp hc hK ne (fun ξ => ?_)
  have d := (line_deriv ψ ξ hd).tendsto_slope_zero_right
  refine le_of_tendsto d ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, zero_smul, add_zero, smul_eq_mul]
  have := (h ψ (t • ξ)).trans (supp_smul_le hK ne t ht.le ξ)
  have := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr ht.le)
  rwa [inv_mul_cancel_left₀ ht.ne'] at this

/-- **gradient formula** (N2): gradients off a null set suffice -/
theorem IB.C_subset (h : IB I) {K : Set (S → ℝ)} (hc : Convex ℝ K) (hK : IsCompact K)
    (ne : K.Nonempty) (hae : ∀ᵐ x : S → ℝ, DifferentiableAt ℝ I x → grad I x ∈ K) :
    Cset I ⊆ K := by
  have inc : ∀ ψ ξ, I (ψ + ξ) - I ψ ≤ supp K ξ := by
    intro ψ ξ
    refine line_bound h.lip ξ _ ?_ ψ
    filter_upwards [hae] with x hx hd
    rw [fderiv_eq_dot]
    exact le_supp hK (hx hd) ξ
  refine closure_minimal (convexHull_min ?_ hc) hK.isClosed
  rintro _ ⟨ψ, hd, rfl⟩
  exact grad_mem_of_increment hc hK ne inc ψ hd

lemma C_eq_of_ae (h : IB I) {A : Set (S → ℝ)} (hA : A ⊆ Gset I) (ne : A.Nonempty)
    (hae : ∀ᵐ x : S → ℝ, DifferentiableAt ℝ I x → grad I x ∈ A) :
    Cset I = closure (convexHull ℝ A) := by
  apply Set.Subset.antisymm
  · have sub : closure (convexHull ℝ A) ⊆ stdSimplex ℝ S :=
      closure_minimal (convexHull_min (hA.trans h.G_sub) (convex_stdSimplex ℝ S))
        (isClosed_stdSimplex ℝ S)
    refine h.C_subset (convex_convexHull ℝ _).closure
      ((isCompact_stdSimplex ℝ S).of_isClosed_subset isClosed_closure sub) ne.convexHull.closure ?_
    filter_upwards [hae] with x hx hd
    exact subset_closure (subset_convexHull ℝ _ (hx hd))
  · exact closure_mono (convexHull_mono hA)

/-- almost every act has distinct coordinates -/
lemma ae_injective : ∀ᵐ φ : S → ℝ, Function.Injective φ := by
  have one : ∀ x y : S, x ≠ y → ∀ᵐ φ : S → ℝ, φ x ≠ φ y := by
    intro x y hxy
    set V : Submodule ℝ (S → ℝ) := LinearMap.ker
      ((LinearMap.proj x : (S → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj y) with hV
    have ne : V ≠ ⊤ := by
      intro c
      have : (Pi.single x 1 : S → ℝ) ∈ V := c ▸ Submodule.mem_top
      simp [hV, LinearMap.mem_ker, hxy, hxy.symm] at this
    have := Measure.addHaar_submodule volume V ne
    refine ae_iff.mpr (measure_mono_null (fun φ hφ => ?_) this)
    have e : φ x = φ y := not_not.mp hφ
    simp [hV, LinearMap.mem_ker, e]
  have all : ∀ᵐ φ : S → ℝ, ∀ x y : S, x ≠ y → φ x ≠ φ y := by
    refine ae_all_iff.mpr (fun x => ae_all_iff.mpr (fun y => ?_))
    by_cases h : x = y
    · exact Eventually.of_forall (fun _ c => absurd h c)
    · filter_upwards [one x y h] with φ hφ _ using hφ
  filter_upwards [all] with φ hφ x y e
  by_contra c
  exact hφ x y c e

lemma grad_of_eventually_dot (p ψ : S → ℝ) (c : ℝ) (h : ∀ᶠ y in 𝓝 ψ, I y = p ⬝ᵥ y + c) :
    DifferentiableAt ℝ I ψ ∧ grad I ψ = p := by
  set L : (S → ℝ) →L[ℝ] ℝ := ∑ i, p i • ContinuousLinearMap.proj i with hL
  have Lv : ∀ y, L y = p ⬝ᵥ y := by
    intro y; simp [hL, dotProduct, _root_.sum_apply]
  have d : HasFDerivAt I L ψ := by
    refine (L.hasFDerivAt.add_const c).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    rw [hy, Lv]
  refine ⟨d.differentiableAt, ?_⟩
  funext x
  rw [grad, d.fderiv, Lv, dotProduct_single, mul_one]

/-- indicator of an event -/
def one (A : Finset S) : S → ℝ := fun x => if x ∈ A then 1 else 0

end Amb

namespace Amb

variable {S : Type*} [Fintype S] [DecidableEq S] {C : Set (S → ℝ)}

/-- `a min_C + (1-a) max_C` -/
noncomputable def Imm (a : ℝ) (C : Set (S → ℝ)) (φ : S → ℝ) : ℝ :=
  (1 - a) * supp C φ - a * supp C (-φ)

lemma dot_const (q : S → ℝ) (hq : q ∈ stdSimplex ℝ S) (t : ℝ) : q ⬝ᵥ (fun _ => t) = t := by
  simp only [dotProduct, ← sum_mul, hq.2, one_mul]

lemma abs_dot_le (q : S → ℝ) (hq : q ∈ stdSimplex ℝ S) (ξ : S → ℝ) : |q ⬝ᵥ ξ| ≤ ‖ξ‖ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |q i * ξ i| ≤ ∑ i, q i * ‖ξ‖ := by
        refine sum_le_sum (fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hq.1 i), ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ξ i) (hq.1 i)
    _ = ‖ξ‖ := by rw [← sum_mul, hq.2, one_mul]

lemma supp_IB (hC : IsCompact C) (ne : C.Nonempty) (sub : C ⊆ stdSimplex ℝ S) : IB (supp C) where
  mono := fun φ ψ h => supp_le ne (fun p hp => le_trans
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) ((sub hp).1 i))) (le_supp hC hp ψ))
  cadd := fun φ t => by
    have e : ∀ p ∈ C, p ⬝ᵥ (φ + fun _ => t) = p ⬝ᵥ φ + t := fun p hp => by
      rw [dotProduct_add, dot_const p (sub hp)]
    apply le_antisymm
    · exact supp_le ne (fun p hp => by rw [e p hp]; linarith [le_supp hC hp φ])
    · obtain ⟨p, hp, h⟩ := exists_max hC ne φ
      rw [← h, ← e p hp]; exact le_supp hC hp _
  hom := fun t ht φ => by
    apply le_antisymm (supp_smul_le hC ne t ht φ)
    obtain ⟨p, hp, h⟩ := exists_max hC ne φ
    have := le_supp hC hp (t • φ)
    rwa [dotProduct_smul, smul_eq_mul, h] at this

lemma Imm_IB (hC : IsCompact C) (ne : C.Nonempty) (sub : C ⊆ stdSimplex ℝ S) (a : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) : IB (Imm a C) := by
  have h := supp_IB hC ne sub
  refine ⟨fun φ ψ le => ?_, fun φ t => ?_, fun t ht φ => ?_⟩
  · unfold Imm
    exact sub_le_sub (mul_le_mul_of_nonneg_left (h.mono le) (by linarith))
      (mul_le_mul_of_nonneg_left (h.mono (neg_le_neg le)) a0)
  · unfold Imm
    have : -(φ + fun _ : S => t) = -φ + fun _ => -t := by
      funext x; simp; ring
    rw [h.cadd, this, h.cadd]; ring
  · unfold Imm
    rw [← smul_neg, h.hom t ht, h.hom t ht]; ring

/-- `p` is the unique maximiser of `φ` on `C` -/
def UMax (C : Set (S → ℝ)) (φ p : S → ℝ) : Prop :=
  p ∈ C ∧ p ⬝ᵥ φ = supp C φ ∧ ∀ q ∈ C, q ⬝ᵥ φ = supp C φ → q = p

noncomputable def dotL (p : S → ℝ) : (S → ℝ) →L[ℝ] ℝ := ∑ i, p i • ContinuousLinearMap.proj i

lemma dotL_apply (p y : S → ℝ) : dotL p y = p ⬝ᵥ y := by
  simp [dotL, dotProduct, _root_.sum_apply]

lemma hasFDeriv_supp (hC : IsCompact C) (ne : C.Nonempty) (sub : C ⊆ stdSimplex ℝ S)
    (φ p : S → ℝ) (u : UMax C φ p) : HasFDerivAt (supp C) (dotL p) φ := by
  obtain ⟨pC, pv, uniq⟩ := u
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have cl : Continuous (fun q : S → ℝ => ∑ i, |q i - p i|) :=
    continuous_finsetSum _ (fun i _ => ((continuous_apply i).sub continuous_const).abs)
  set K := C ∩ {q | c ≤ ∑ i, |q i - p i|} with hK
  have Kc : IsCompact K := hC.inter_right (isClosed_le continuous_const cl)
  obtain ⟨γ, γ0, sep⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ q ∈ K, q ⬝ᵥ φ ≤ supp C φ - γ := by
    rcases K.eq_empty_or_nonempty with e | kne
    · exact ⟨1, one_pos, fun q hq => by rw [e] at hq; exact absurd hq (Set.notMem_empty q)⟩
    obtain ⟨m, hm, h⟩ := exists_max Kc kne φ
    have lt : m ⬝ᵥ φ < supp C φ := by
      refine lt_of_le_of_ne (le_supp hC hm.1 φ) (fun e => ?_)
      have := uniq m hm.1 e
      have z : c ≤ ∑ i, |m i - p i| := hm.2
      rw [this] at z; simp at z; linarith
    exact ⟨supp C φ - m ⬝ᵥ φ, by linarith, fun q hq => by
      have := le_supp Kc hq φ; rw [← h] at this; linarith⟩
  filter_upwards [Metric.ball_mem_nhds φ (half_pos γ0)] with ψ hψ
  rw [Metric.mem_ball, dist_eq_norm] at hψ
  obtain ⟨q, qC, qv⟩ := exists_max hC ne ψ
  have move : ∀ r ∈ C, |r ⬝ᵥ ψ - r ⬝ᵥ φ| ≤ ‖ψ - φ‖ := by
    intro r hr
    rw [← dotProduct_sub]; exact abs_dot_le r (sub hr) _
  have qK : q ∉ K := by
    intro h
    have h1 := sep q h
    have h2 := (abs_le.mp (move q qC)).2
    have h3 := (abs_le.mp (move p pC)).1
    have h4 := le_supp hC pC ψ
    rw [← qv] at h4
    linarith
  have small : ∑ i, |q i - p i| ≤ c := by
    by_contra h
    exact qK ⟨qC, (not_le.mp h).le⟩
  rw [dotL_apply, ← qv, ← pv]
  have lo : 0 ≤ q ⬝ᵥ ψ - p ⬝ᵥ φ - p ⬝ᵥ (ψ - φ) := by
    rw [dotProduct_sub]
    have := le_supp hC pC ψ
    rw [← qv] at this; linarith
  have hi : q ⬝ᵥ ψ - p ⬝ᵥ φ - p ⬝ᵥ (ψ - φ) ≤ (q - p) ⬝ᵥ (ψ - φ) := by
    have := le_supp hC qC φ
    rw [← pv] at this
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]; linarith
  have bnd : (q - p) ⬝ᵥ (ψ - φ) ≤ c * ‖ψ - φ‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small (norm_nonneg _))
    rw [sum_mul]
    refine sum_le_sum (fun i _ => (le_abs_self _).trans ?_)
    rw [abs_mul, ← Real.norm_eq_abs ((ψ - φ) i)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (ψ - φ) i) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg lo]
  exact hi.trans bnd

lemma umax_of_diff (hC : IsCompact C) (ne : C.Nonempty) (φ : S → ℝ)
    (hd : DifferentiableAt ℝ (supp C) φ) : ∃ p, UMax C φ p ∧ p = grad (supp C) φ := by
  have key : ∀ p ∈ C, p ⬝ᵥ φ = supp C φ → p = grad (supp C) φ := by
    intro p pC pv
    have ge : ∀ ξ, p ⬝ᵥ ξ ≤ grad (supp C) φ ⬝ᵥ ξ := by
      intro ξ
      have d := (line_deriv φ ξ hd).tendsto_slope_zero_right
      refine ge_of_tendsto d ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, zero_smul, add_zero, smul_eq_mul]
      have h := le_supp hC pC (φ + t • ξ)
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, pv] at h
      have := mul_le_mul_of_nonneg_left
        (show t * (p ⬝ᵥ ξ) ≤ supp C (φ + t • ξ) - supp C φ by linarith) (inv_nonneg.mpr ht.le)
      rwa [inv_mul_cancel_left₀ ht.ne'] at this
    funext i
    have h1 := ge (Pi.single i 1)
    have h2 := ge (-Pi.single i 1)
    rw [dotProduct_neg, dotProduct_neg] at h2
    rw [dotProduct_single, mul_one, dotProduct_single, mul_one] at h1 h2
    linarith
  obtain ⟨p, pC, pv⟩ := exists_max hC ne φ
  exact ⟨p, ⟨pC, pv, fun q qC qv => (key q qC qv).trans (key p pC pv).symm⟩, key p pC pv⟩

/-- generators of `D_a(C)` -/
def Ga (a : ℝ) (C : Set (S → ℝ)) : Set (S → ℝ) :=
  {g | ∃ φ pmin pmax, UMax C (-φ) pmin ∧ UMax C φ pmax ∧ g = a • pmin + (1 - a) • pmax}

def Da (a : ℝ) (C : Set (S → ℝ)) : Set (S → ℝ) := closure (convexHull ℝ (Ga a C))

lemma grad_Imm (hC : IsCompact C) (ne : C.Nonempty) (sub : C ⊆ stdSimplex ℝ S) (a : ℝ)
    (φ pmin pmax : S → ℝ) (u1 : UMax C (-φ) pmin) (u2 : UMax C φ pmax) :
    DifferentiableAt ℝ (Imm a C) φ ∧ grad (Imm a C) φ = a • pmin + (1 - a) • pmax := by
  have d2 := (hasFDeriv_supp hC ne sub φ pmax u2).const_mul (1 - a)
  have d1 := ((hasFDeriv_supp hC ne sub (-φ) pmin u1).comp φ
    (hasFDerivAt_id (𝕜 := ℝ) φ).neg).const_mul a
  have d : HasFDerivAt (Imm a C) ((1 - a) • dotL pmax
      - a • (dotL pmin).comp (-ContinuousLinearMap.id ℝ (S → ℝ))) φ := d2.sub d1
  refine ⟨d.differentiableAt, ?_⟩
  funext i
  rw [grad, d.fderiv]
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    _root_.neg_apply, ContinuousLinearMap.id_apply, dotL_apply, dotProduct_neg,
    dotProduct_single, mul_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  ring

lemma ae_unique (hC : IsCompact C) (ne : C.Nonempty) (sub : C ⊆ stdSimplex ℝ S) :
    ∀ᵐ φ : S → ℝ, (∃ p, UMax C (-φ) p) ∧ (∃ q, UMax C φ q) := by
  have h := (supp_IB hC ne sub).lip.ae_differentiableAt (μ := volume)
  have h' : ∀ᵐ φ : S → ℝ, DifferentiableAt ℝ (supp C) (-φ) :=
    (Measure.measurePreserving_neg (volume : Measure (S → ℝ))).quasiMeasurePreserving.ae h
  filter_upwards [h, h'] with φ h1 h2
  obtain ⟨p, up, _⟩ := umax_of_diff hC ne _ h2
  obtain ⟨q, uq, _⟩ := umax_of_diff hC ne _ h1
  exact ⟨⟨p, up⟩, q, uq⟩

lemma Ga_sub (hc : Convex ℝ C) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) : Ga a C ⊆ C := by
  rintro _ ⟨φ, p, q, u1, u2, rfl⟩
  exact hc u1.1 u2.1 a0 (by linarith) (by ring)

/-- **(1)** the revealed set of `a min_C + (1-a) max_C` is `D_a(C)`, a subset of `C` -/
theorem clarke_one (hC : IsCompact C) (ne : C.Nonempty) (hc : Convex ℝ C)
    (sub : C ⊆ stdSimplex ℝ S) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    Cset (Imm a C) = Da a C ∧ Da a C ⊆ C := by
  have h := Imm_IB hC ne sub a a0 a1
  have AG : Ga a C ⊆ Gset (Imm a C) := by
    rintro _ ⟨φ, p, q, u1, u2, rfl⟩
    obtain ⟨d, e⟩ := grad_Imm hC ne sub a φ p q u1 u2
    exact ⟨φ, d, e.symm⟩
  have au := ae_unique hC ne sub
  have Ane : (Ga a C).Nonempty := by
    obtain ⟨φ, ⟨p, u1⟩, q, u2⟩ := au.exists
    exact ⟨_, φ, p, q, u1, u2, rfl⟩
  refine ⟨C_eq_of_ae h AG Ane ?_,
    closure_minimal (convexHull_min (Ga_sub hc a a0 a1) hc) hC.isClosed⟩
  filter_upwards [au] with φ ⟨⟨p, u1⟩, q, u2⟩ _
  exact ⟨φ, p, q, u1, u2, (grad_Imm hC ne sub a φ p q u1 u2).2⟩

/-- strictly antipodal pair of points of `V` for the polytope `conv V` -/
def Antipodal (V : Finset (S → ℝ)) (p q : S → ℝ) : Prop :=
  p ∈ V ∧ q ∈ V ∧ ∃ φ, UMax (convexHull ℝ (V : Set (S → ℝ))) (-φ) p ∧
    UMax (convexHull ℝ (V : Set (S → ℝ))) φ q

lemma umax_mem_vertex (V : Finset (S → ℝ)) (φ p : S → ℝ)
    (u : UMax (convexHull ℝ (V : Set (S → ℝ))) φ p) : p ∈ V := by
  obtain ⟨pC, pv, uniq⟩ := u
  have cpt := V.finite_toSet.isCompact_convexHull ℝ
  by_contra h
  have lt : ∀ v ∈ (V : Set (S → ℝ)), v ⬝ᵥ φ < supp (convexHull ℝ (V : Set (S → ℝ))) φ := by
    intro v hv
    refine lt_of_le_of_ne (le_supp cpt (subset_convexHull ℝ _ hv) φ) (fun e => h ?_)
    rw [← uniq v (subset_convexHull ℝ _ hv) e]; exact hv
  have cv : Convex ℝ {x : S → ℝ | x ⬝ᵥ φ < supp (convexHull ℝ (V : Set (S → ℝ))) φ} :=
    convex_halfSpace_lt (f := fun p : S → ℝ => p ⬝ᵥ φ)
      ⟨fun a b => add_dotProduct _ _ _, fun c a => smul_dotProduct _ _ _⟩ _
  have := convexHull_min lt cv pC
  exact absurd pv (ne_of_lt this)

/-- **(2)** for a polytope `D_a(C)` is the hull of the mixtures over strictly antipodal pairs -/
theorem clarke_two (V : Finset (S → ℝ)) (a : ℝ) :
    Da a (convexHull ℝ (V : Set (S → ℝ)))
      = convexHull ℝ {g | ∃ p q, Antipodal V p q ∧ g = a • p + (1 - a) • q} := by
  have e : Ga a (convexHull ℝ (V : Set (S → ℝ)))
      = {g | ∃ p q, Antipodal V p q ∧ g = a • p + (1 - a) • q} := by
    ext g
    constructor
    · rintro ⟨φ, p, q, u1, u2, rfl⟩
      exact ⟨p, q, ⟨umax_mem_vertex V _ p u1, umax_mem_vertex V _ q u2, φ, u1, u2⟩, rfl⟩
    · rintro ⟨p, q, ⟨_, _, φ, u1, u2⟩, rfl⟩
      exact ⟨φ, p, q, u1, u2, rfl⟩
  have fin : {g | ∃ p q, Antipodal V p q ∧ g = a • p + (1 - a) • q}.Finite := by
    refine Set.Finite.subset ((V.finite_toSet.prod V.finite_toSet).image
      (fun x : (S → ℝ) × (S → ℝ) => a • x.1 + (1 - a) • x.2)) ?_
    rintro _ ⟨p, q, ⟨hp, hq, _⟩, rfl⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  unfold Da
  rw [e, (fin.isClosed_convexHull ℝ).closure_eq]

/-- **(3)** for `0 < a < 1` and `C` not a singleton, `D_a(C)` contains no extreme point of `C` -/
theorem clarke_three (hC : IsCompact C) (hc : Convex ℝ C) (nt : C.Nontrivial)
    (a : ℝ) (a0 : 0 < a) (a1 : a < 1) (e : S → ℝ) (he : e ∈ C.extremePoints ℝ) : e ∉ Da a C := by
  intro heD
  have eC : e ∈ C := he.1
  have GC := Ga_sub hc a a0.le a1.le
  have clG : closure (Ga a C) ⊆ C := closure_minimal GC hC.isClosed
  have cpt : IsCompact (closure (Ga a C)) := hC.of_isClosed_subset isClosed_closure clG
  have sub1 : Da a C ⊆ convexHull ℝ (closure (Ga a C)) :=
    closure_minimal (convexHull_mono subset_closure) (isCompact_convexHull' cpt).isClosed
  have sub2 : convexHull ℝ (closure (Ga a C)) ⊆ C := convexHull_min clG hc
  have ext : e ∈ (convexHull ℝ (closure (Ga a C))).extremePoints ℝ :=
    ⟨sub1 heD, fun x hx y hy h => he.2 (sub2 hx) (sub2 hy) h⟩
  have ecl := extremePoints_convexHull_subset ext
  obtain ⟨u, hu, ulim⟩ := mem_closure_iff_seq_limit.mp ecl
  choose φ p q u1 u2 hg using hu
  obtain ⟨⟨p0, q0⟩, ⟨hp0, hq0⟩, σ, σm, lim⟩ :=
    (hC.prod hC).tendsto_subseq (x := fun k => (p k, q k)) (fun k => ⟨(u1 k).1, (u2 k).1⟩)
  have lp : Tendsto (fun k => p (σ k)) atTop (𝓝 p0) := (continuous_fst.tendsto _).comp lim
  have lq : Tendsto (fun k => q (σ k)) atTop (𝓝 q0) := (continuous_snd.tendsto _).comp lim
  have mix : a • p0 + (1 - a) • q0 = e := by
    have l1 := (lp.const_smul a).add (lq.const_smul (1 - a))
    have l2 : Tendsto (fun k => a • p (σ k) + (1 - a) • q (σ k)) atTop (𝓝 e) := by
      refine (ulim.comp σm.tendsto_atTop).congr (fun k => ?_)
      exact hg (σ k)
    exact tendsto_nhds_unique l1 l2
  have seg : e ∈ openSegment ℝ p0 q0 := ⟨a, 1 - a, a0, by linarith, by ring, mix⟩
  have pe : p0 = e := he.2 hp0 hq0 seg
  have qe : q0 = e := by
    have seg' : e ∈ openSegment ℝ q0 p0 := by rw [openSegment_symm]; exact seg
    exact he.2 hq0 hp0 seg'
  rw [pe] at lp; rw [qe] at lq
  set V := Submodule.span ℝ ((fun c => c - e) '' C) with hV
  have memV : ∀ c ∈ C, c - e ∈ V := fun c hcC => Submodule.subset_span ⟨c, hcC, rfl⟩
  set d : C → V := fun c => ⟨c.1 - e, memV c.1 c.2⟩ with hd
  set ℓ : ℕ → (V →L[ℝ] ℝ) := fun k => (dotL (φ k)).comp V.subtypeL with hℓ
  have ℓv : ∀ k (v : V), ℓ k v = (v : S → ℝ) ⬝ᵥ φ k := by
    intro k v
    show dotL (φ k) (v : S → ℝ) = _
    rw [dotL_apply, dotProduct_comm]
  have ℓne : ∀ k, ℓ k ≠ 0 := by
    intro k h0
    have flat : ∀ c ∈ C, c ⬝ᵥ φ k = e ⬝ᵥ φ k := by
      intro c hcC
      have := ℓv k (d ⟨c, hcC⟩)
      rw [h0] at this
      simp only [_root_.zero_apply, hd, sub_dotProduct] at this
      linarith
    have all : ∀ c ∈ C, c = q k := by
      intro c hcC
      refine (u2 k).2.2 c hcC ?_
      rw [flat c hcC, ← (u2 k).2.1, flat _ (u2 k).1]
    obtain ⟨x, hx, y, hy, ne⟩ := nt
    exact ne ((all x hx).trans (all y hy).symm)
  set bs := Module.finBasis ℝ V with hbs
  set w : ℕ → (Fin (Module.finrank ℝ V) → ℝ) := fun k i => ℓ (σ k) (bs i) with hw
  have rep : ∀ k (v : V), ℓ (σ k) v = ∑ i, bs.coord i v * w k i := by
    intro k v
    conv_lhs => rw [← bs.sum_repr v]
    rw [map_sum]
    exact sum_congr rfl (fun i _ => by rw [map_smul]; rfl)
  have wne : ∀ k, w k ≠ 0 := by
    intro k h0
    refine ℓne (σ k) (ContinuousLinearMap.ext (fun v => ?_))
    rw [rep, h0]; simp
  set u0 : ℕ → (Fin (Module.finrank ℝ V) → ℝ) := fun k => ‖w k‖⁻¹ • w k with hu0
  have msph : ∀ k, u0 k ∈ Metric.sphere (0 : Fin (Module.finrank ℝ V) → ℝ) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, hu0]
    simp only
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (wne _))]
  obtain ⟨w0, hw0, τ, τm, mlim⟩ := (isCompact_sphere _ 1).tendsto_subseq msph
  set m : ℕ → V → ℝ := fun k v => ∑ i, bs.coord i v * u0 k i with hm
  set m0 : V →ₗ[ℝ] ℝ := ∑ i, w0 i • bs.coord i with hm0def
  have m0v : ∀ v, m0 v = ∑ i, bs.coord i v * w0 i := by
    intro v
    rw [hm0def, LinearMap.sum_apply]
    exact sum_congr rfl (fun i _ => by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm])
  have pos : ∀ k (v : V), 0 ≤ (v : S → ℝ) ⬝ᵥ φ (σ k) → 0 ≤ m k v := by
    intro k v h
    have e : m k v = ‖w k‖⁻¹ * ℓ (σ k) v := by
      rw [rep, mul_sum]
      exact sum_congr rfl (fun i _ => by simp only [hu0, Pi.smul_apply, smul_eq_mul]; ring)
    rw [e, ℓv]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) h
  have evlim : ∀ (v : ℕ → V) (v0 : V), Tendsto v atTop (𝓝 v0) →
      Tendsto (fun k => m (τ k) (v k)) atTop (𝓝 (m0 v0)) := by
    intro v v0 hv
    rw [m0v]
    refine tendsto_finsetSum _ (fun i _ => Tendsto.mul ?_ ?_)
    · exact ((bs.coord i).continuous_of_finiteDimensional.tendsto _).comp hv
    · exact (tendsto_pi_nhds.mp mlim) i
  have vlim : ∀ (r : ℕ → S → ℝ) (hr : ∀ k, r k ∈ C), Tendsto r atTop (𝓝 e) →
      Tendsto (fun k => d ⟨r k, hr k⟩) atTop (𝓝 (d ⟨e, eC⟩)) := by
    intro r hr h
    exact tendsto_subtype_rng.mpr (h.sub_const e)
  have d0 : d ⟨e, eC⟩ = 0 := Subtype.ext (sub_self e)
  have zero : ∀ c : C, m0 (d c) = 0 := by
    intro c
    have h1 : 0 ≤ m0 (d c) := by
      have l := evlim (fun k => d c - d ⟨p (σ (τ k)), (u1 _).1⟩) (d c - d ⟨e, eC⟩)
        (tendsto_const_nhds.sub (vlim _ (fun k => (u1 _).1) (lp.comp τm.tendsto_atTop)))
      rw [d0, sub_zero] at l
      refine ge_of_tendsto l (Eventually.of_forall (fun k => pos (τ k) _ ?_))
      have h := le_supp hC c.2 (-φ (σ (τ k)))
      rw [← (u1 _).2.1, dotProduct_neg, dotProduct_neg] at h
      show 0 ≤ ((c.1 - e) - (p (σ (τ k)) - e)) ⬝ᵥ φ (σ (τ k))
      rw [sub_sub_sub_cancel_right, sub_dotProduct]; linarith
    have h2 : m0 (d c) ≤ 0 := by
      have l := evlim (fun k => d ⟨q (σ (τ k)), (u2 _).1⟩ - d c) (d ⟨e, eC⟩ - d c)
        ((vlim _ (fun k => (u2 _).1) (lq.comp τm.tendsto_atTop)).sub tendsto_const_nhds)
      rw [d0, zero_sub, map_neg] at l
      -- limit of nonnegative numbers
      have : 0 ≤ -(m0 (d c)) := by
        refine ge_of_tendsto l (Eventually.of_forall (fun k => pos (τ k) _ ?_))
        have h := le_supp hC c.2 (φ (σ (τ k)))
        rw [← (u2 _).2.1] at h
        show 0 ≤ ((q (σ (τ k)) - e) - (c.1 - e)) ⬝ᵥ φ (σ (τ k))
        rw [sub_sub_sub_cancel_right, sub_dotProduct]; linarith
      linarith
    exact le_antisymm h2 h1
  have all0 : ∀ v : V, m0 v = 0 := by
    rintro ⟨v, hv⟩
    refine Submodule.span_induction (p := fun v hv => m0 ⟨v, hv⟩ = 0) ?_ ?_ ?_ ?_ hv
    · rintro x ⟨c, hcC, rfl⟩
      exact zero ⟨c, hcC⟩
    · exact map_zero m0
    · intro x y hx hy px py
      have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : V) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, px, py, add_zero]
    · intro c x hx px
      have : (⟨c • x, Submodule.smul_mem _ c hx⟩ : V) = c • ⟨x, hx⟩ := rfl
      rw [this, map_smul, px, smul_zero]
  have z0 : w0 = 0 := by
    funext i
    have h := all0 (bs i)
    rw [m0v] at h
    simpa [Module.Basis.coord_apply, bs.repr_self, Finsupp.single_apply] using h
  rw [z0, mem_sphere_zero_iff_norm, norm_zero] at hw0
  exact one_ne_zero hw0.symm

end Amb


namespace Amb

variable {S : Type*} [Fintype S] [DecidableEq S] {C E : Set (S → ℝ)}

noncomputable def Op (C : Set (S → ℝ)) (φ : S → ℝ) : ℝ := (supp C φ - supp C (-φ)) / 2
noncomputable def Wp (C : Set (S → ℝ)) (φ : S → ℝ) : ℝ := (supp C φ + supp C (-φ)) / 2
noncomputable def hk (C : Set (S → ℝ)) (κ : ℝ) (φ : S → ℝ) : ℝ := Op C φ + κ * Wp C φ
def Ek (C : Set (S → ℝ)) (κ : ℝ) : Set (S → ℝ) := {p | ∀ φ, p ⬝ᵥ φ ≤ hk C κ φ}

/-- the hypotheses on a set of priors -/
structure Priors (C : Set (S → ℝ)) : Prop where
  cpt : IsCompact C
  cvx : Convex ℝ C
  ne : C.Nonempty
  sub : C ⊆ stdSimplex ℝ S

lemma Op_neg (φ : S → ℝ) : Op C (-φ) = -Op C φ := by unfold Op; rw [neg_neg]; ring
lemma Wp_neg (φ : S → ℝ) : Wp C (-φ) = Wp C φ := by unfold Wp; rw [neg_neg]; ring
lemma Imm_OW (a : ℝ) (φ : S → ℝ) : Imm a C φ = Op C φ + (1 - 2 * a) * Wp C φ := by
  unfold Imm Op Wp; ring
lemma supp_OW (φ : S → ℝ) : supp C φ = Op C φ + Wp C φ := by unfold Op Wp; ring

lemma Wp_nonneg (hC : Priors C) (φ : S → ℝ) : 0 ≤ Wp C φ := by
  obtain ⟨p, hp⟩ := hC.ne
  have a := le_supp hC.cpt hp φ
  have b := le_supp hC.cpt hp (-φ)
  rw [dotProduct_neg] at b
  unfold Wp; linarith

lemma Wp_pos (hC : Priors C) (nt : C.Nontrivial) : ∃ φ, 0 < Wp C φ := by
  obtain ⟨x, hx, y, hy, ne⟩ := nt
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp ne
  refine ⟨Pi.single i 1, ?_⟩
  have a := le_supp hC.cpt hx (Pi.single i 1)
  have b := le_supp hC.cpt hy (Pi.single i 1)
  have c := le_supp hC.cpt hx (-Pi.single i 1)
  have d := le_supp hC.cpt hy (-Pi.single i 1)
  rw [dotProduct_single, mul_one] at a b
  rw [dotProduct_neg, dotProduct_single, mul_one] at c d
  unfold Wp
  rcases lt_or_gt_of_ne hi with h | h <;> linarith

/-- **(1)** -/
theorem equiv_iff (hC : Priors C) (nt : C.Nontrivial) (hE : Priors E) (a b : ℝ) (ha : a ≠ 1/2) :
    Imm a C = Imm b E ↔ b ≠ 1/2 ∧ 0 < (1 - 2 * a) / (1 - 2 * b) ∧
      supp E = hk C ((1 - 2 * a) / (1 - 2 * b)) := by
  have a2 : (1 - 2 * a) ≠ 0 := fun h => ha (by linarith)
  constructor
  · intro h
    have parts : ∀ φ, Op C φ = Op E φ ∧ (1 - 2 * a) * Wp C φ = (1 - 2 * b) * Wp E φ := by
      intro φ
      have h1 := congrFun h φ
      have h2 := congrFun h (-φ)
      rw [Imm_OW, Imm_OW] at h1 h2
      rw [Op_neg, Op_neg, Wp_neg, Wp_neg] at h2
      constructor <;> linarith
    obtain ⟨φ0, h0⟩ := Wp_pos hC nt
    have bne : (1 - 2 * b) ≠ 0 := by
      intro c
      have := (parts φ0).2
      rw [c, zero_mul] at this
      rcases mul_eq_zero.mp this with k | k
      · exact a2 k
      · exact h0.ne' k
    have WE : ∀ φ, Wp E φ = (1 - 2 * a) / (1 - 2 * b) * Wp C φ := by
      intro φ
      rw [div_mul_eq_mul_div, (parts φ).2, mul_div_cancel_left₀ _ bne]
    refine ⟨fun c => bne (by linarith), ?_, funext fun φ => ?_⟩
    · have k0 : (1 - 2 * a) / (1 - 2 * b) ≠ 0 := div_ne_zero a2 bne
      refine lt_of_le_of_ne ?_ k0.symm
      by_contra c
      have := Wp_nonneg hE φ0
      rw [WE] at this
      nlinarith [mul_neg_of_neg_of_pos (not_le.mp c) h0]
    · rw [supp_OW, hk, ← (parts φ).1, WE]
  · rintro ⟨hb, _, h⟩
    have bne : (1 - 2 * b) ≠ 0 := fun c => hb (by linarith)
    funext φ
    rw [Imm_OW]
    unfold Imm
    rw [h]
    unfold hk
    rw [Op_neg, Wp_neg]
    field_simp
    ring

/-! ### sublinear functions are support functions -/

lemma sublinear_support (h : (S → ℝ) → ℝ) (cv : ConvexOn ℝ Set.univ h)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ φ, h (t • φ) = t * h φ) (nz : ∃ φ : S → ℝ, φ ≠ 0) :
    ∃ E : Set (S → ℝ), E = {p | ∀ φ, p ⬝ᵥ φ ≤ h φ} ∧ IsCompact E ∧ Convex ℝ E ∧ E.Nonempty ∧
      supp E = h := by
  set E := {p : S → ℝ | ∀ φ, p ⬝ᵥ φ ≤ h φ} with hE
  have h0 : h 0 = 0 := by simpa using hom 0 le_rfl 0
  have add : ∀ x y, h (x + y) ≤ h x + h y := by
    intro x y
    have := cv.2 (Set.mem_univ x) (Set.mem_univ y) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) + 1/2 = 1 by norm_num)
    have e : x + y = (2:ℝ) • ((1/2:ℝ) • x + (1/2:ℝ) • y) := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    rw [e, hom 2 (by norm_num)]
    simp only [smul_eq_mul] at this
    linarith
  have attain : ∀ φ0 : S → ℝ, φ0 ≠ 0 → ∃ p ∈ E, p ⬝ᵥ φ0 = h φ0 := by
    intro φ0 ne
    set f : (S → ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton φ0 (h φ0) ne with hf
    have le : ∀ x : f.domain, f x ≤ h x := by
      rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have v : f ⟨c • φ0, hx⟩ = c • h φ0 := LinearPMap.mkSpanSingleton'_apply _ _ _ _ _
      rw [v, smul_eq_mul]
      show c * h φ0 ≤ h (c • φ0)
      rcases le_total 0 c with k | k
      · rw [hom c k]
      · have e : c • φ0 = (-c) • (-φ0) := by rw [neg_smul_neg]
        have s := add φ0 (-φ0)
        rw [add_neg_cancel, h0] at s
        rw [e, hom (-c) (by linarith)]
        nlinarith [mul_nonneg (show 0 ≤ -c by linarith) s]
    obtain ⟨g, g1, g2⟩ := exists_extension_of_le_sublinear f h
      (fun c hc x => hom c hc.le x) add le
    set p : S → ℝ := fun i => g (Pi.single i 1) with hp
    have gv : ∀ x, g x = p ⬝ᵥ x := by
      intro x
      rw [dotProduct_comm]
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]
      exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
    refine ⟨p, fun φ => (gv φ) ▸ g2 φ, ?_⟩
    have mem : φ0 ∈ f.domain := Submodule.mem_span_singleton_self φ0
    have := g1 ⟨φ0, mem⟩
    have v : f ⟨φ0, mem⟩ = h φ0 := LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
    rw [v] at this
    rw [← gv]; exact this
  have Ene : E.Nonempty := by
    obtain ⟨φ, hφ⟩ := nz
    obtain ⟨p, hp, _⟩ := attain φ hφ
    exact ⟨p, hp⟩
  have closed : IsClosed E := by
    have : E = ⋂ φ, {p : S → ℝ | p ⬝ᵥ φ ≤ h φ} := by
      ext p; simp [hE]
    rw [this]
    exact isClosed_iInter (fun φ => isClosed_le (cont_dot φ) continuous_const)
  have cpt : IsCompact E := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi (fun i : S =>
      isCompact_Icc (a := -h (-Pi.single i 1)) (b := h (Pi.single i 1)))) closed ?_
    intro p hp i _
    have a := hp (Pi.single i 1)
    have b := hp (-Pi.single i 1)
    rw [dotProduct_single, mul_one] at a
    rw [dotProduct_neg, dotProduct_single, mul_one] at b
    exact ⟨by linarith, a⟩
  have cvx : Convex ℝ E := by
    intro x hx y hy s t hs ht hst φ
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have := add_le_add (mul_le_mul_of_nonneg_left (hx φ) hs) (mul_le_mul_of_nonneg_left (hy φ) ht)
    rwa [← add_mul, hst, one_mul] at this
  refine ⟨E, rfl, cpt, cvx, Ene, funext fun φ => ?_⟩
  refine le_antisymm (supp_le Ene (fun p hp => hp φ)) ?_
  by_cases z : φ = 0
  · obtain ⟨p, hp⟩ := Ene
    have := le_supp cpt hp φ
    rw [z, h0] at *; simpa using this
  · obtain ⟨p, hp, e⟩ := attain φ z
    rw [← e]; exact le_supp cpt hp φ

lemma supp_convexOn (hK : IsCompact E) (ne : E.Nonempty) : ConvexOn ℝ Set.univ (supp E) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => supp_le ne (fun p hp => ?_)⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_supp hK hp x) ha)
    (mul_le_mul_of_nonneg_left (le_supp hK hp y) hb)

lemma self_eq_of_supp (hE : Priors E) : E = {p | ∀ φ, p ⬝ᵥ φ ≤ supp E φ} :=
  Set.Subset.antisymm (fun p hp φ => le_supp hE.cpt hp φ)
    (fun p hp => mem_of_le_supp hE.cvx hE.cpt hE.ne hp)

lemma hk_hom (hC : Priors C) (κ t : ℝ) (ht : 0 ≤ t) (φ : S → ℝ) :
    hk C κ (t • φ) = t * hk C κ φ := by
  have h := supp_IB hC.cpt hC.ne hC.sub
  unfold hk Op Wp
  rw [← smul_neg, h.hom t ht, h.hom t ht]; ring

lemma hk_one (C : Set (S → ℝ)) : hk C 1 = supp C := by
  funext φ; unfold hk; rw [one_mul, ← supp_OW]

/-! ### the threshold of convexity -/

def Kset (C : Set (S → ℝ)) : Set ℝ := {κ | κ ∈ Set.Icc (0:ℝ) 1 ∧ ConvexOn ℝ Set.univ (hk C κ)}
noncomputable def kmin (C : Set (S → ℝ)) : ℝ := sInf (Kset C)

lemma one_mem_K (hC : Priors C) : (1:ℝ) ∈ Kset C :=
  ⟨⟨zero_le_one, le_rfl⟩, by rw [hk_one]; exact supp_convexOn hC.cpt hC.ne⟩

lemma K_closed : IsClosed (Kset C) := by
  have e : Kset C = Set.Icc (0:ℝ) 1 ∩ ⋂ x : S → ℝ, ⋂ y : S → ℝ, ⋂ a : ℝ, ⋂ b : ℝ,
      ⋂ _ : 0 ≤ a, ⋂ _ : 0 ≤ b, ⋂ _ : a + b = 1,
      {κ | hk C κ (a • x + b • y) ≤ a * hk C κ x + b * hk C κ y} := by
    ext κ
    simp only [Kset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun x y a b ha hb hab => h2.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, convex_univ, fun x _ y _ a b ha hb hab => h2 x y a b ha hb hab⟩
  rw [e]
  refine isClosed_Icc.inter ?_
  refine isClosed_iInter (fun x => isClosed_iInter (fun y => isClosed_iInter (fun a =>
    isClosed_iInter (fun b => isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
    isClosed_iInter (fun _ => ?_)))))))
  have c : ∀ z : S → ℝ, Continuous (fun κ => hk C κ z) := fun z =>
    continuous_const.add (continuous_id.mul continuous_const)
  exact isClosed_le (c _) ((continuous_const.mul (c x)).add (continuous_const.mul (c y)))

lemma kmin_mem (hC : Priors C) : kmin C ∈ Kset C :=
  K_closed.csInf_mem ⟨1, one_mem_K hC⟩ ⟨0, fun _ h => h.1.1⟩

lemma hk_convex_ge_one (hC : Priors C) (κ : ℝ) (hκ : 1 ≤ κ) :
    ConvexOn ℝ Set.univ (hk C κ) := by
  have c1 := supp_convexOn hC.cpt hC.ne
  have c2 : ConvexOn ℝ Set.univ (fun φ => supp C (-φ)) :=
    c1.comp_linearMap (-LinearMap.id : (S → ℝ) →ₗ[ℝ] (S → ℝ))
  have e : hk C κ = ((1 + κ) / 2) • supp C + ((κ - 1) / 2) • (fun φ => supp C (-φ)) := by
    funext φ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk, Op, Wp]; ring
  rw [e]
  exact (c1.smul (by linarith)).add (c2.smul (by linarith))

lemma hk_convex_iff (hC : Priors C) (κ : ℝ) (hκ : 0 ≤ κ) :
    ConvexOn ℝ Set.univ (hk C κ) ↔ kmin C ≤ κ := by
  have bdd : BddBelow (Kset C) := ⟨0, fun _ h => h.1.1⟩
  have m := kmin_mem hC
  rcases le_or_gt 1 κ with k | k
  · exact ⟨fun _ => m.1.2.trans k, fun _ => hk_convex_ge_one hC κ k⟩
  constructor
  · intro h; exact csInf_le bdd ⟨⟨hκ, k.le⟩, h⟩
  · intro h
    rcases h.eq_or_lt with e | lt
    · rw [← e]; exact m.2
    have m1 : kmin C < 1 := lt.trans k
    set t := (1 - κ) / (1 - kmin C) with ht
    have t0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have t1 : 0 ≤ 1 - t := by
      rw [sub_nonneg, ht, div_le_one (by linarith)]; linarith
    have e : hk C κ = t • hk C (kmin C) + (1 - t) • hk C 1 := by
      funext φ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk]
      have : t * (1 - kmin C) = 1 - κ := by
        rw [ht]; exact div_mul_cancel₀ _ (by linarith)
      linear_combination (Wp C φ) * this
    rw [e]
    exact (m.2.smul t0).add ((one_mem_K hC).2.smul t1)

/-! ### the upper threshold -/

noncomputable def plo (C : Set (S → ℝ)) (s : S) : ℝ := -supp C (-Pi.single s 1)
noncomputable def phi (C : Set (S → ℝ)) (s : S) : ℝ := supp C (Pi.single s 1)

lemma plo_nonneg (hC : Priors C) (s : S) : 0 ≤ plo C s := by
  unfold plo
  have : supp C (-Pi.single s 1) ≤ 0 := supp_le hC.ne (fun p hp => by
    rw [dotProduct_neg, dotProduct_single, mul_one]
    linarith [(hC.sub hp).1 s])
  linarith

lemma plo_le_phi (hC : Priors C) (s : S) : plo C s ≤ phi C s := by
  obtain ⟨p, hp⟩ := hC.ne
  have a := le_supp hC.cpt hp (Pi.single s 1)
  have b := le_supp hC.cpt hp (-Pi.single s 1)
  rw [dotProduct_single, mul_one] at a
  rw [dotProduct_neg, dotProduct_single, mul_one] at b
  unfold plo phi; linarith

lemma spread_ne (hC : Priors C) (nt : C.Nontrivial) :
    (univ.filter (fun s => plo C s < phi C s)).Nonempty := by
  obtain ⟨x, hx, y, hy, ne⟩ := nt
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp ne
  refine ⟨i, mem_filter.mpr ⟨mem_univ i, ?_⟩⟩
  have a := le_supp hC.cpt hx (Pi.single i 1)
  have b := le_supp hC.cpt hy (Pi.single i 1)
  have c := le_supp hC.cpt hx (-Pi.single i 1)
  have d := le_supp hC.cpt hy (-Pi.single i 1)
  rw [dotProduct_single, mul_one] at a b
  rw [dotProduct_neg, dotProduct_single, mul_one] at c d
  unfold plo phi
  rcases lt_or_gt_of_ne hi with h | h <;> linarith

noncomputable def kplus (C : Set (S → ℝ))
    (h : (univ.filter (fun s => plo C s < phi C s)).Nonempty) : ℝ :=
  (univ.filter (fun s => plo C s < phi C s)).inf' h
    (fun s => (plo C s + phi C s) / (phi C s - plo C s))

lemma le_kplus_iff (hC : Priors C) (h : (univ.filter (fun s => plo C s < phi C s)).Nonempty)
    (κ : ℝ) : κ ≤ kplus C h ↔ ∀ s, κ * (phi C s - plo C s) ≤ plo C s + phi C s := by
  unfold kplus
  rw [le_inf'_iff]
  constructor
  · intro k s
    rcases (plo_le_phi hC s).lt_or_eq with lt | e
    · have := k s (mem_filter.mpr ⟨mem_univ s, lt⟩)
      rwa [le_div_iff₀ (by linarith)] at this
    · rw [e, sub_self, mul_zero]
      have := plo_nonneg hC s
      linarith
  · intro k s hs
    have lt := (mem_filter.mp hs).2
    rw [le_div_iff₀ (by linarith)]
    exact k s

lemma one_le_kplus (hC : Priors C) (h : (univ.filter (fun s => plo C s < phi C s)).Nonempty) :
    1 ≤ kplus C h := by
  rw [le_kplus_iff hC]
  intro s
  have := plo_nonneg hC s
  linarith

/-- when `hk κ` is convex, `E_κ ⊆ Δ` iff the single-state inequalities hold -/
lemma Ek_priors (hC : Priors C) (nt : C.Nontrivial) (κ : ℝ) (cv : ConvexOn ℝ Set.univ (hk C κ)) :
    IsCompact (Ek C κ) ∧ Convex ℝ (Ek C κ) ∧ (Ek C κ).Nonempty ∧ supp (Ek C κ) = hk C κ ∧
    (Ek C κ ⊆ stdSimplex ℝ S ↔ ∀ s, κ * (phi C s - plo C s) ≤ plo C s + phi C s) := by
  have nz : ∃ φ : S → ℝ, φ ≠ 0 := by
    obtain ⟨φ, h⟩ := Wp_pos hC nt
    refine ⟨φ, fun e => ?_⟩
    have s0 : supp C (0 : S → ℝ) = 0 := (supp_IB hC.cpt hC.ne hC.sub).zero
    rw [e, Wp, neg_zero, s0] at h; simp at h
  obtain ⟨E, e, cpt, cvx, ne, se⟩ := sublinear_support (hk C κ) cv (hk_hom hC κ) nz
  have e' : E = Ek C κ := e
  rw [e'] at cpt cvx ne se
  refine ⟨cpt, cvx, ne, se, ?_⟩
  have v : ∀ s, hk C κ (-Pi.single s 1) = (κ * (phi C s - plo C s) - (plo C s + phi C s)) / 2 := by
    intro s
    unfold hk Op Wp plo phi
    rw [neg_neg]; ring
  have one1 : supp C (fun _ => (1:ℝ)) = 1 := (supp_IB hC.cpt hC.ne hC.sub).const 1
  have onem : supp C (-fun _ : S => (1:ℝ)) = -1 := (supp_IB hC.cpt hC.ne hC.sub).const (-1)
  have tot : ∀ p ∈ Ek C κ, ∑ i, p i = 1 := by
    intro p hp
    have a := hp (fun _ => 1)
    have b := hp (-fun _ => 1)
    have d : p ⬝ᵥ (fun _ => (1:ℝ)) = ∑ i, p i := by simp [dotProduct]
    rw [dotProduct_neg, d] at b
    rw [d] at a
    unfold hk Op Wp at a b
    rw [neg_neg, one1, onem] at b
    rw [one1, onem] at a
    linarith
  constructor
  · intro sub s
    have : supp (Ek C κ) (-Pi.single s 1) ≤ 0 := supp_le ne (fun p hp => by
      rw [dotProduct_neg, dotProduct_single, mul_one]
      linarith [(sub hp).1 s])
    rw [se, v] at this; linarith
  · intro h p hp
    refine ⟨fun s => ?_, tot p hp⟩
    have a := hp (-Pi.single s 1)
    rw [dotProduct_neg, dotProduct_single, mul_one, v] at a
    linarith [h s]

/-- `κ > 0` is admissible: some `(b, E)` represents the same functional -/
def Adm (a : ℝ) (C : Set (S → ℝ)) (κ b : ℝ) (E : Set (S → ℝ)) : Prop :=
  b ∈ Set.Icc (0:ℝ) 1 ∧ Priors E ∧ b ≠ 1/2 ∧ κ = (1 - 2 * a) / (1 - 2 * b) ∧ Imm a C = Imm b E

/-- **(2), uniqueness**: for admissible `κ` the pair is `b = 1/2 - (1-2a)/(2κ)`, `E = E_κ` -/
theorem adm_unique (hC : Priors C) (nt : C.Nontrivial) (a : ℝ) (ha : a ≠ 1/2) (κ b : ℝ)
    (h : Adm a C κ b E) : b = 1/2 - (1 - 2 * a) / (2 * κ) ∧ E = Ek C κ := by
  obtain ⟨_, hE, bne, ke, eq⟩ := h
  have a2 : (1 - 2 * a) ≠ 0 := fun k => ha (by linarith)
  have b2 : (1 - 2 * b) ≠ 0 := fun k => bne (by linarith)
  obtain ⟨_, _, se⟩ := (equiv_iff hC nt hE a b ha).mp eq
  rw [← ke] at se
  constructor
  · rw [ke]; field_simp; ring
  · rw [self_eq_of_supp hE, se]; rfl

/-- **(2), the interval** -/
theorem admissible_interval (hC : Priors C) (nt : C.Nontrivial) (a : ℝ)
    (a01 : a ∈ Set.Icc (0:ℝ) 1) (ha : a ≠ 1/2) :
    {κ : ℝ | 0 < κ ∧ ∃ b E, Adm a C κ b E}
      = Set.Icc (max |1 - 2 * a| (kmin C)) (kplus C (spread_ne hC nt)) := by
  have a2 : (1 - 2 * a) ≠ 0 := fun k => ha (by linarith)
  have ap : 0 < |1 - 2 * a| := abs_pos.mpr a2
  ext κ
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff]
  constructor
  · rintro ⟨k0, b, E, h⟩
    obtain ⟨bu, Eu⟩ := adm_unique hC nt a ha κ b h
    obtain ⟨b01, hE, bne, ke, eq⟩ := h
    obtain ⟨_, _, se⟩ := (equiv_iff hC nt hE a b ha).mp eq
    rw [← ke] at se
    have cv : ConvexOn ℝ Set.univ (hk C κ) := se ▸ supp_convexOn hE.cpt hE.ne
    refine ⟨⟨?_, (hk_convex_iff hC κ k0.le).mp cv⟩, ?_⟩
    · have : 1 - 2 * a = κ * (1 - 2 * b) := by
        rw [ke]; exact (div_mul_cancel₀ _ (fun k => bne (by linarith))).symm
      rw [this, abs_mul, abs_of_pos k0]
      have : |1 - 2 * b| ≤ 1 := abs_le.mpr ⟨by linarith [b01.2], by linarith [b01.1]⟩
      nlinarith
    · rw [le_kplus_iff hC]
      exact (Ek_priors hC nt κ cv).2.2.2.2.mp (Eu ▸ hE.sub)
  · rintro ⟨⟨k1, k2⟩, k3⟩
    have k0 : 0 < κ := lt_of_lt_of_le ap k1
    have cv := (hk_convex_iff hC κ k0.le).mpr k2
    obtain ⟨cpt, cvx, ne, se, sub⟩ := Ek_priors hC nt κ cv
    have hE : Priors (Ek C κ) := ⟨cpt, cvx, ne, sub.mpr ((le_kplus_iff hC _ κ).mp k3)⟩
    set b := 1/2 - (1 - 2 * a) / (2 * κ) with hb
    have b2 : 1 - 2 * b = (1 - 2 * a) / κ := by rw [hb]; field_simp; ring
    have bne : b ≠ 1/2 := by
      intro k
      rw [k] at b2
      have : (1 - 2 * a) / κ = 0 := by rw [← b2]; norm_num
      exact div_ne_zero a2 k0.ne' this
    have ke : κ = (1 - 2 * a) / (1 - 2 * b) := by
      rw [b2]; field_simp
    have q : |(1 - 2 * a) / κ| ≤ 1 := by
      rw [abs_div, abs_of_pos k0, div_le_one k0]; exact k1
    have b01 : b ∈ Set.Icc (0:ℝ) 1 := by
      obtain ⟨q1, q2⟩ := abs_le.mp q
      constructor <;> linarith
    refine ⟨k0, b, Ek C κ, b01, hE, bne, ke, ?_⟩
    refine (equiv_iff hC nt hE a b ha).mpr ⟨bne, ?_, ?_⟩
    · rw [← ke]; exact k0
    · rw [← ke]; exact se

theorem bounds (hC : Priors C) (nt : C.Nontrivial) (a : ℝ) (a01 : a ∈ Set.Icc (0:ℝ) 1) :
    max |1 - 2 * a| (kmin C) ≤ 1 ∧ 1 ≤ kplus C (spread_ne hC nt) :=
  ⟨max_le (abs_le.mpr ⟨by linarith [a01.2], by linarith [a01.1]⟩) (kmin_mem hC).1.2,
    one_le_kplus hC _⟩

/-! ### (3) and (4) -/

lemma Ek_mono (hC : Priors C) {κ κ' : ℝ} (h : κ ≤ κ') : Ek C κ ⊆ Ek C κ' :=
  fun p hp φ => (hp φ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (Wp_nonneg hC φ)))

lemma Ek_sub_C (hC : Priors C) {κ : ℝ} (h : κ ≤ 1) : Ek C κ ⊆ C := by
  intro p hp
  have := Ek_mono hC h hp
  refine mem_of_le_supp hC.cvx hC.cpt hC.ne (fun φ => ?_)
  rw [← hk_one C]; exact this φ

lemma supp_add (A B : Set (S → ℝ)) (hA : IsCompact A) (hB : IsCompact B) (nA : A.Nonempty)
    (nB : B.Nonempty) (φ : S → ℝ) : supp (A + B) φ = supp A φ + supp B φ := by
  refine le_antisymm (supp_le (nA.add nB) ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [add_dotProduct]
    exact add_le_add (le_supp hA hx φ) (le_supp hB hy φ)
  · obtain ⟨x, hx, ex⟩ := exists_max hA nA φ
    obtain ⟨y, hy, ey⟩ := exists_max hB nB φ
    rw [← ex, ← ey, ← add_dotProduct]
    exact le_supp (hA.add hB) (Set.add_mem_add hx hy) φ

lemma supp_neg (A : Set (S → ℝ)) (φ : S → ℝ) : supp (-A) φ = supp A (-φ) := by
  unfold supp
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, hx, by simp [neg_dotProduct, dotProduct_neg]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, Set.neg_mem_neg.mpr hx, by simp [neg_dotProduct, dotProduct_neg]⟩

lemma supp_smul_set (A : Set (S → ℝ)) (hA : IsCompact A) (nA : A.Nonempty) (t : ℝ) (ht : 0 ≤ t)
    (φ : S → ℝ) : supp (t • A) φ = t * supp A φ := by
  refine le_antisymm (supp_le (nA.smul_set) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_supp hA hx φ) ht
  · obtain ⟨x, hx, ex⟩ := exists_max hA nA φ
    rw [← ex, ← smul_eq_mul, ← smul_dotProduct]
    exact le_supp (hA.smul t) (Set.smul_mem_smul_set hx) φ

/-- **(3)**: for `κ ≥ 1`, `E_κ = C + ((κ-1)/2)(C - C)` -/
theorem Ek_eq (hC : Priors C) (nt : C.Nontrivial) (κ : ℝ) (hκ : 1 ≤ κ) :
    Ek C κ = C + ((κ - 1) / 2) • (C - C) := by
  obtain ⟨cpt, cvx, ne, se, _⟩ := Ek_priors hC nt κ (hk_convex_ge_one hC κ hκ)
  have t0 : 0 ≤ (κ - 1) / 2 := by linarith
  have Dc : IsCompact (C - C) := by rw [sub_eq_add_neg]; exact hC.cpt.add hC.cpt.neg
  have Dne : (C - C).Nonempty := hC.ne.sub hC.ne
  have Dcv : Convex ℝ (C - C) := hC.cvx.sub hC.cvx
  have Rc : IsCompact (C + ((κ - 1) / 2) • (C - C)) := hC.cpt.add (Dc.smul _)
  refine eq_of_supp_eq cvx cpt ne (hC.cvx.add (Dcv.smul _)) Rc (hC.ne.add Dne.smul_set)
    (fun φ => ?_)
  have d : supp (C - C) φ = supp C φ + supp C (-φ) := by
    rw [sub_eq_add_neg, supp_add C (-C) hC.cpt hC.cpt.neg hC.ne hC.ne.neg, supp_neg]
  rw [se, supp_add C _ hC.cpt (Dc.smul _) hC.ne Dne.smul_set, supp_smul_set _ Dc Dne _ t0, d]
  unfold hk Op Wp; ring

/-- **(4)** -/
theorem kplus_gt_one_iff (hC : Priors C) (nt : C.Nontrivial) :
    1 < kplus C (spread_ne hC nt) ↔ ∀ s, 0 < plo C s ∨ phi C s = plo C s := by
  unfold kplus
  rw [lt_inf'_iff]
  constructor
  · intro h s
    rcases (plo_le_phi hC s).lt_or_eq with lt | e
    · have := h s (mem_filter.mpr ⟨mem_univ s, lt⟩)
      rw [lt_div_iff₀ (by linarith)] at this
      exact Or.inl (by linarith)
    · exact Or.inr e.symm
  · intro h s hs
    have lt := (mem_filter.mp hs).2
    rw [lt_div_iff₀ (by linarith)]
    rcases h s with k | k
    · linarith
    · linarith

end Amb

#print axioms Amb.equiv_iff
#print axioms Amb.admissible_interval
#print axioms Amb.adm_unique
#print axioms Amb.bounds
#print axioms Amb.Ek_mono
#print axioms Amb.Ek_sub_C
#print axioms Amb.Ek_eq
#print axioms Amb.kplus_gt_one_iff
#print axioms Amb.hk_convex_iff

