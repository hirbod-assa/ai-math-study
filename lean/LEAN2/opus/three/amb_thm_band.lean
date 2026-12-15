import Mathlib

/-!
Claim `amb:thm:band` (the band), all assertions except the pentagon counterexample.
`n ≥ 2`, `I` invariant biseparable (`IB`: monotone, constant-additive, positively homogeneous).
For every interior `A` some `p ∈ C` has `p(A) = v(A)`; `L ≤ I ≤ U`; `U(1_B) = L(1_B) = v(B)` for
every event `B`; `U`, `L` are invariant biseparable (bet capacity `v` by the previous item);
`∂U(0), ∂L(0) ⊆ C`.

Definitions.  `Cset I` = closed convex hull of the gradients of `I` = the revealed set `∂I(0)`
(`Amb.IB.clarke_eq`: equals the printed convex hull of limits of gradients at points tending to 0).
`v A = I (one A)`.  `Kle I A = {p ∈ C | p(A) ≤ v(A)}` (`K_A^-`), `Kge I A = {p ∈ C | p(A) ≥ v(A)}`
written as `p·(-1_A) ≤ -v(A)`.  `Ub I = min over interior A of max_{K_A^-}` (`supp` = max of a linear
form); `Lb I = max over interior A of min_{K_A^+}` with `min_K φ = -max_K(-φ)`.  `Inter S` = interior
events.  The duality lemma `dual_exists` (Hahn-Banach in the plane) and the mean value inequality
`IB.mv_upper/mv_lower` (Rademacher + Fubini, from Mathlib) are proved, not assumed.
Theorem: `Amb.band`.

NOT DONE here: the pentagon counterexample (two vertices of `C` not in `∂U(0)`), which the document
obtains by an exact piecewise-linear computation of `U`.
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

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Lagrangian duality for a linear constraint on a compact convex set (Hahn-Banach in `ℝ²`) -/
lemma dual_exists {K : Set (S → ℝ)} (hc : Convex ℝ K) (hK : IsCompact K) (a φ : S → ℝ) (r ε : ℝ)
    (hε : 0 < ε) (p0 : S → ℝ) (hp0 : p0 ∈ K) (h0 : p0 ⬝ᵥ a ≤ r) :
    ∃ t : ℝ, 0 ≤ t ∧ supp K (φ - t • a) + t * r ≤ supp (K ∩ {p | p ⬝ᵥ a ≤ r}) φ + ε := by
  set Kl := K ∩ {p : S → ℝ | p ⬝ᵥ a ≤ r} with hKl
  have Klc : IsCompact Kl := hK.inter_right (isClosed_le (cont_dot a) continuous_const)
  have Kln : Kl.Nonempty := ⟨p0, hp0, h0⟩
  set M := supp Kl φ with hM
  set ℓ : (S → ℝ) →L[ℝ] ℝ × ℝ := (dotL a).prod (dotL φ) with hℓ
  have ℓv : ∀ p, ℓ p = (p ⬝ᵥ a, p ⬝ᵥ φ) := fun p => by refine Prod.ext ?_ ?_ <;> simp [hℓ, dotL_apply, dotProduct_comm]
  set Z : Set (ℝ × ℝ) := ℓ '' K with hZ
  have Zc : Convex ℝ Z := hc.linear_image (ℓ : (S → ℝ) →ₗ[ℝ] ℝ × ℝ)
  have Zk : IsCompact Z := hK.image ℓ.continuous
  set W : Set (ℝ × ℝ) := {q | q.1 ≤ r ∧ M + ε ≤ q.2} with hW
  have Wc : Convex ℝ W := by
    rintro ⟨x1, y1⟩ ⟨hx1, hy1⟩ ⟨x2, y2⟩ ⟨hx2, hy2⟩ s t hs ht hst
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_setOf_eq] at hx1 hy1 hx2 hy2 ⊢
    have a1 := mul_le_mul_of_nonneg_left hx1 hs
    have a2 := mul_le_mul_of_nonneg_left hx2 ht
    have b1 := mul_le_mul_of_nonneg_left hy1 hs
    have b2 := mul_le_mul_of_nonneg_left hy2 ht
    have e1 : s * r + t * r = r := by rw [← add_mul, hst, one_mul]
    have e2 : s * (M + ε) + t * (M + ε) = M + ε := by rw [← add_mul, hst, one_mul]
    constructor
    · show s * x1 + t * x2 ≤ r
      linarith
    · show M + ε ≤ s * y1 + t * y2
      linarith
  have Wcl : IsClosed W :=
    (isClosed_le continuous_fst continuous_const).inter (isClosed_le continuous_const continuous_snd)
  have disj : Disjoint Z W := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨h1, h2⟩
    rw [ℓv] at h1 h2
    have := le_supp Klc ⟨hp, h1⟩ φ
    simp only at h2
    linarith
  obtain ⟨f, u, v, h1, huv, h2⟩ := geometric_hahn_banach_compact_closed Zc Zk Wc Wcl disj
  set α := f (1, 0) with hα
  set β := f (0, 1) with hβ
  have fv : ∀ x y, f (x, y) = α * x + β * y := by
    intro x y
    have : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by simp
    rw [this, map_add, map_smul, map_smul]; simp [hα, hβ]; ring
  have Wp : ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' → v < α * (r - s) + β * (M + ε + s') := by
    intro s s' hs hs'
    have := h2 (r - s, M + ε + s') ⟨by simp; linarith, by simp; linarith⟩
    rwa [fv] at this
  have βn : 0 ≤ β := by
    by_contra c; push Not at c
    have bne : β ≠ 0 := c.ne
    set N := (v - α * r - β * (M + ε)) / β
    have e : β * N = v - α * r - β * (M + ε) := by simp only [N]; field_simp
    have : β * max 0 N ≤ β * N := mul_le_mul_of_nonpos_left (le_max_right _ _) c.le
    have := Wp 0 (max 0 N) le_rfl (le_max_left _ _)
    nlinarith
  have αn : α ≤ 0 := by
    by_contra c; push Not at c
    have bne : α ≠ 0 := c.ne'
    set N := (α * r + β * (M + ε) - v) / α
    have e : α * N = α * r + β * (M + ε) - v := by simp only [N]; field_simp
    have : α * N ≤ α * max 0 N := mul_le_mul_of_nonneg_left (le_max_right _ _) c.le
    have := Wp (max 0 N) 0 (le_max_left _ _) le_rfl
    nlinarith
  have Zp : ∀ p ∈ K, α * (p ⬝ᵥ a) + β * (p ⬝ᵥ φ) < u := fun p hp => by
    have := h1 _ ⟨p, hp, rfl⟩
    rwa [ℓv, fv] at this
  have βp : 0 < β := by
    rcases βn.lt_or_eq with k | k
    · exact k
    · exfalso
      have a1 := Wp 0 0 le_rfl le_rfl
      have a2 := Zp p0 hp0
      rw [← k] at a1 a2
      nlinarith [mul_nonneg (neg_nonneg.mpr αn) (sub_nonneg.mpr h0)]
  have key : ∀ p ∈ K, p ⬝ᵥ (φ - (-α / β) • a) ≤ M + ε - (-α / β) * r := by
    intro p hp
    have z := Zp p hp
    have w := Wp 0 0 le_rfl le_rfl
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have e : β * (p ⬝ᵥ φ - (-α / β) * (p ⬝ᵥ a)) = α * (p ⬝ᵥ a) + β * (p ⬝ᵥ φ) := by
      field_simp; ring
    have e2 : β * (M + ε - (-α / β) * r) = α * r + β * (M + ε) := by
      field_simp; ring
    by_contra c
    push Not at c
    nlinarith [mul_lt_mul_of_pos_left c βp]
  refine ⟨-α / β, div_nonneg (neg_nonneg.mpr αn) βn, ?_⟩
  have := supp_le ⟨p0, hp0⟩ key
  linarith



section Fam
variable {ι : Type*}

lemma IB_inf' (s : Finset ι) (hs : s.Nonempty) (F : ι → (S → ℝ) → ℝ) (hF : ∀ i ∈ s, IB (F i)) :
    IB (fun φ => s.inf' hs (fun i => F i φ)) where
  mono := fun φ ψ h => le_inf' _ _ (fun i hi => (inf'_le _ hi).trans ((hF i hi).mono h))
  cadd := fun φ t => by
    apply le_antisymm
    · obtain ⟨i, hi, e⟩ := exists_mem_eq_inf' hs (fun i => F i φ)
      calc _ ≤ F i (φ + fun _ => t) := inf'_le (fun i => F i (φ + fun _ => t)) hi
        _ = _ := by rw [(hF i hi).cadd, ← e]
    · refine le_inf' _ _ (fun i hi => ?_)
      rw [(hF i hi).cadd]
      linarith [inf'_le (fun i => F i φ) hi]
  hom := fun t ht φ => by
    apply le_antisymm
    · obtain ⟨i, hi, e⟩ := exists_mem_eq_inf' hs (fun i => F i φ)
      calc _ ≤ F i (t • φ) := inf'_le (fun i => F i (t • φ)) hi
        _ = _ := by rw [(hF i hi).hom t ht, ← e]
    · obtain ⟨i, hi, e⟩ := exists_mem_eq_inf' hs (fun i => F i (t • φ))
      rw [e, (hF i hi).hom t ht]
      exact mul_le_mul_of_nonneg_left (inf'_le (fun i => F i φ) hi) ht

lemma IB_sup' (s : Finset ι) (hs : s.Nonempty) (F : ι → (S → ℝ) → ℝ) (hF : ∀ i ∈ s, IB (F i)) :
    IB (fun φ => s.sup' hs (fun i => F i φ)) where
  mono := fun φ ψ h => sup'_le _ _ (fun i hi => ((hF i hi).mono h).trans (le_sup' (fun i => F i ψ) hi))
  cadd := fun φ t => by
    apply le_antisymm
    · refine sup'_le _ _ (fun i hi => ?_)
      rw [(hF i hi).cadd]
      linarith [le_sup' (fun i => F i φ) hi]
    · obtain ⟨i, hi, e⟩ := exists_mem_eq_sup' hs (fun i => F i φ)
      calc _ = F i (φ + fun _ => t) := by rw [(hF i hi).cadd, ← e]
        _ ≤ _ := le_sup' (fun i => F i (φ + fun _ => t)) hi
  hom := fun t ht φ => by
    apply le_antisymm
    · obtain ⟨i, hi, e⟩ := exists_mem_eq_sup' hs (fun i => F i (t • φ))
      rw [e, (hF i hi).hom t ht]
      exact mul_le_mul_of_nonneg_left (le_sup' (fun i => F i φ) hi) ht
    · obtain ⟨i, hi, e⟩ := exists_mem_eq_sup' hs (fun i => F i φ)
      calc _ = F i (t • φ) := by rw [(hF i hi).hom t ht, ← e]
        _ ≤ _ := le_sup' (fun i => F i (t • φ)) hi

end Fam

lemma slope_le {I : (S → ℝ) → ℝ} {ψ : S → ℝ} (hd : DifferentiableAt ℝ I ψ) (ξ : S → ℝ) (c : ℝ)
    (h : ∀ t : ℝ, 0 < t → I (ψ + t • ξ) - I ψ ≤ t * c) : grad I ψ ⬝ᵥ ξ ≤ c := by
  have d := (line_deriv ψ ξ hd).tendsto_slope_zero_right
  refine le_of_tendsto d ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, zero_smul, add_zero, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left (h t ht) (inv_nonneg.mpr ht.le)
  rwa [inv_mul_cancel_left₀ ht.ne'] at this

lemma slope_ge {I : (S → ℝ) → ℝ} {ψ : S → ℝ} (hd : DifferentiableAt ℝ I ψ) (ξ : S → ℝ) (c : ℝ)
    (h : ∀ t : ℝ, 0 < t → t * c ≤ I (ψ + t • ξ) - I ψ) : c ≤ grad I ψ ⬝ᵥ ξ := by
  have d := (line_deriv ψ ξ hd).tendsto_slope_zero_right
  refine ge_of_tendsto d ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, zero_smul, add_zero, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left (h t ht) (inv_nonneg.mpr ht.le)
  rwa [inv_mul_cancel_left₀ ht.ne'] at this

lemma supp_add_le {K : Set (S → ℝ)} (hK : IsCompact K) (ne : K.Nonempty) (x y : S → ℝ) :
    supp K (x + y) ≤ supp K x + supp K y :=
  supp_le ne (fun p hp => by
    rw [dotProduct_add]; exact add_le_add (le_supp hK hp x) (le_supp hK hp y))

/-! ### the band -/

section Band
variable {I : (S → ℝ) → ℝ}

def Kle (I : (S → ℝ) → ℝ) (A : Finset S) : Set (S → ℝ) :=
  Cset I ∩ {p | p ⬝ᵥ one A ≤ I (one A)}
def Kge (I : (S → ℝ) → ℝ) (A : Finset S) : Set (S → ℝ) :=
  Cset I ∩ {p | p ⬝ᵥ (-one A) ≤ -I (one A)}

def Inter (S : Type*) [Fintype S] [DecidableEq S] : Finset (Finset S) :=
  univ.filter (fun A => A ≠ ∅ ∧ A ≠ univ)

lemma Inter_ne (n2 : 2 ≤ Fintype.card S) : (Inter S).Nonempty := by
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card S by omega)
  refine ⟨{x}, mem_filter.mpr ⟨mem_univ _, singleton_ne_empty x, fun e => ?_⟩⟩
  have : y ∈ ({x} : Finset S) := e ▸ mem_univ y
  exact hxy (mem_singleton.mp this).symm

/-- upper functional `U = min_A max_{K_A^-}` -/
noncomputable def Ub (I : (S → ℝ) → ℝ) (hne : (Inter S).Nonempty) (φ : S → ℝ) : ℝ :=
  (Inter S).inf' hne (fun A => supp (Kle I A) φ)
/-- lower functional `L = max_A min_{K_A^+}` (`min_K φ = - max_K (-φ)`) -/
noncomputable def Lb (I : (S → ℝ) → ℝ) (hne : (Inter S).Nonempty) (φ : S → ℝ) : ℝ :=
  (Inter S).sup' hne (fun A => - supp (Kge I A) (-φ))

lemma exists_eq (h : IB I) (A : Finset S) : ∃ p ∈ Cset I, p ⬝ᵥ one A = I (one A) := by
  have hc := h.C_compact
  obtain ⟨p2, hp2, e2⟩ := exists_max hc h.C_ne (one A)
  obtain ⟨p1, hp1, e1⟩ := exists_max hc h.C_ne (-one A)
  have u := h.mv_upper (one A) 0
  have l := h.mv_lower (one A) 0
  simp only [h.zero, sub_zero, zero_sub] at u l
  rw [dotProduct_neg] at e1
  set v := I (one A)
  -- p1 · 1_A ≤ v ≤ p2 · 1_A
  have a1 : p1 ⬝ᵥ one A ≤ v := by linarith
  have a2 : v ≤ p2 ⬝ᵥ one A := by linarith
  rcases (sub_nonneg.mpr (a1.trans a2)).eq_or_lt with z | z
  · refine ⟨p1, hp1, le_antisymm a1 ?_⟩
    have : p2 ⬝ᵥ one A = p1 ⬝ᵥ one A := by linarith
    linarith
  · set s := (v - p1 ⬝ᵥ one A) / (p2 ⬝ᵥ one A - p1 ⬝ᵥ one A)
    have s0 : 0 ≤ s := div_nonneg (by linarith) z.le
    have s1 : s ≤ 1 := (div_le_one z).mpr (by linarith)
    refine ⟨(1 - s) • p1 + s • p2, C_convex hp1 hp2 (by linarith) s0 (by ring), ?_⟩
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have : s * (p2 ⬝ᵥ one A - p1 ⬝ᵥ one A) = v - p1 ⬝ᵥ one A := by
      simp only [s]; field_simp
    linarith

end Band
end Amb


namespace Amb
variable {S : Type*} [Fintype S] [DecidableEq S] {I : (S → ℝ) → ℝ}

lemma halfspace_convex (a : S → ℝ) (r : ℝ) : Convex ℝ {p : S → ℝ | p ⬝ᵥ a ≤ r} :=
  convex_halfSpace_le (f := fun p : S → ℝ => p ⬝ᵥ a)
    ⟨fun x y => add_dotProduct _ _ _, fun c x => smul_dotProduct _ _ _⟩ r

lemma Kle_prop (h : IB I) (A : Finset S) :
    IsCompact (Kle I A) ∧ Convex ℝ (Kle I A) ∧ (Kle I A).Nonempty ∧ Kle I A ⊆ stdSimplex ℝ S := by
  refine ⟨h.C_compact.inter_right (isClosed_le (cont_dot _) continuous_const),
    C_convex.inter (halfspace_convex _ _), ?_, fun p hp => h.C_sub hp.1⟩
  obtain ⟨p, hp, e⟩ := exists_eq h A
  exact ⟨p, hp, e.le⟩

lemma Kge_prop (h : IB I) (A : Finset S) :
    IsCompact (Kge I A) ∧ Convex ℝ (Kge I A) ∧ (Kge I A).Nonempty ∧ Kge I A ⊆ stdSimplex ℝ S := by
  refine ⟨h.C_compact.inter_right (isClosed_le (cont_dot _) continuous_const),
    C_convex.inter (halfspace_convex _ _), ?_, fun p hp => h.C_sub hp.1⟩
  obtain ⟨p, hp, e⟩ := exists_eq h A
  exact ⟨p, hp, by show p ⬝ᵥ -one A ≤ -I (one A); rw [dotProduct_neg, e]⟩

lemma I_le_supp_Kle (h : IB I) (A : Finset S) (φ : S → ℝ) : I φ ≤ supp (Kle I A) φ := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨p0, hp0, e0⟩ := exists_eq h A
  obtain ⟨t, t0, ht⟩ := dual_exists C_convex h.C_compact (one A) φ (I (one A)) ε hε p0 hp0 e0.le
  have m := h.mv_upper φ (t • one A)
  have hm : I (t • one A) = t * I (one A) := h.hom t t0 _
  have : φ - t • one A = φ - t • one A := rfl
  change I φ ≤ supp (Cset I ∩ {p | p ⬝ᵥ one A ≤ I (one A)}) φ + ε
  linarith

lemma supp_Kge_le_I (h : IB I) (A : Finset S) (φ : S → ℝ) : -supp (Kge I A) (-φ) ≤ I φ := by
  have : ∀ ε > 0, -supp (Kge I A) (-φ) - ε ≤ I φ := by
    intro ε hε
    obtain ⟨p0, hp0, e0⟩ := exists_eq h A
    obtain ⟨t, t0, ht⟩ := dual_exists C_convex h.C_compact (-one A) (-φ) (-I (one A)) ε hε p0 hp0
      (by rw [dotProduct_neg, e0])
    have m := h.mv_lower φ (t • one A)
    have hm : I (t • one A) = t * I (one A) := h.hom t t0 _
    have e : t • one A - φ = -φ - t • (-one A) := by funext x; simp; ring
    rw [e] at m
    change supp (Cset I) (-φ - t • -one A) + t * -I (one A) ≤
      supp (Cset I ∩ {p | p ⬝ᵥ (-one A) ≤ -I (one A)}) (-φ) + ε at ht
    have K : supp (Kge I A) (-φ) = supp (Cset I ∩ {p | p ⬝ᵥ (-one A) ≤ -I (one A)}) (-φ) := rfl
    linarith
  by_contra c; push Not at c
  have := this ((-supp (Kge I A) (-φ) - I φ) / 2) (by linarith)
  linarith

lemma one_empty : one (∅ : Finset S) = 0 := by funext x; simp [one]
lemma one_univ : one (univ : Finset S) = fun _ => 1 := by funext x; simp [one]

variable (I)

theorem band (h : IB I) (n2 : 2 ≤ Fintype.card S) :
    (∀ A : Finset S, A ≠ ∅ → A ≠ univ → ∃ p ∈ Cset I, p ⬝ᵥ one A = I (one A)) ∧
    (∀ φ, Lb I (Inter_ne n2) φ ≤ I φ ∧ I φ ≤ Ub I (Inter_ne n2) φ) ∧
    (∀ B : Finset S, Ub I (Inter_ne n2) (one B) = I (one B) ∧ Lb I (Inter_ne n2) (one B) = I (one B)) ∧
    IB (Ub I (Inter_ne n2)) ∧ IB (Lb I (Inter_ne n2)) ∧
    Cset (Ub I (Inter_ne n2)) ⊆ Cset I ∧ Cset (Lb I (Inter_ne n2)) ⊆ Cset I := by
  have hne := Inter_ne n2
  have hU : IB (Ub I hne) := IB_inf' (Inter S) hne (fun A φ => supp (Kle I A) φ) (fun A _ =>
    supp_IB (Kle_prop h A).1 (Kle_prop h A).2.2.1 (Kle_prop h A).2.2.2)
  have hL : IB (Lb I hne) := IB_sup' (Inter S) hne (fun A φ => -supp (Kge I A) (-φ)) (fun A _ => by
    have g := supp_IB (Kge_prop h A).1 (Kge_prop h A).2.2.1 (Kge_prop h A).2.2.2
    exact ⟨fun φ ψ le => neg_le_neg (g.mono (neg_le_neg le)), fun φ t => by
      have e : -(φ + fun _ : S => t) = -φ + fun _ => -t := by funext x; simp; ring
      show -supp _ (-(φ + fun _ => t)) = -supp _ (-φ) + t
      rw [e, g.cadd]; ring, fun t ht φ => by
      show -supp _ (-(t • φ)) = t * -supp _ (-φ)
      rw [← smul_neg, g.hom t ht]; ring⟩)
  have bnd : ∀ φ, Lb I hne φ ≤ I φ ∧ I φ ≤ Ub I hne φ := fun φ =>
    ⟨sup'_le _ _ (fun A _ => supp_Kge_le_I h A φ), le_inf' _ _ (fun A _ => I_le_supp_Kle h A φ)⟩
  have bets : ∀ B : Finset S, Ub I hne (one B) = I (one B) ∧ Lb I hne (one B) = I (one B) := by
    intro B
    by_cases b0 : B = ∅
    · subst b0
      rw [one_empty, hU.zero, hL.zero, h.zero]; exact ⟨rfl, rfl⟩
    by_cases b1 : B = univ
    · subst b1
      rw [one_univ, hU.const, hL.const, h.const]; exact ⟨rfl, rfl⟩
    have mem : B ∈ Inter S := mem_filter.mpr ⟨mem_univ _, b0, b1⟩
    constructor
    · refine le_antisymm ?_ (bnd _).2
      refine (inf'_le _ mem).trans (supp_le (Kle_prop h B).2.2.1 (fun p hp => hp.2))
    · refine le_antisymm (bnd _).1 ?_
      have a : supp (Kge I B) (-one B) ≤ -I (one B) :=
        supp_le (Kge_prop h B).2.2.1 (fun p hp => hp.2)
      have b : -supp (Kge I B) (-one B) ≤ Lb I hne (one B) :=
        le_sup' (fun A => -supp (Kge I A) (-one B)) mem
      linarith
  have sub : ∀ (J : (S → ℝ) → ℝ), (∀ ψ, DifferentiableAt ℝ J ψ → grad J ψ ∈ Cset I) →
      Cset J ⊆ Cset I := by
    intro J hJ
    exact closure_minimal (convexHull_min (fun g ⟨ψ, hd, e⟩ => e ▸ hJ ψ hd) C_convex)
      h.C_compact.isClosed
  refine ⟨fun A _ _ => exists_eq h A, bnd, bets, hU, hL, sub _ (fun ψ hd => ?_), sub _ (fun ψ hd => ?_)⟩
  · obtain ⟨A, hA, e⟩ := exists_mem_eq_inf' hne (fun A => supp (Kle I A) ψ)
    obtain ⟨cp, cv, ne, sb⟩ := Kle_prop h A
    have key : ∀ ξ, grad (Ub I hne) ψ ⬝ᵥ ξ ≤ supp (Kle I A) ξ := by
      intro ξ
      refine slope_le hd ξ _ (fun t ht => ?_)
      have h1 : Ub I hne (ψ + t • ξ) ≤ supp (Kle I A) (ψ + t • ξ) :=
        inf'_le (fun A => supp (Kle I A) (ψ + t • ξ)) hA
      have h2 := supp_add_le cp ne ψ (t • ξ)
      have h3 := supp_smul_le cp ne t ht.le ξ
      have h4 : Ub I hne ψ = supp (Kle I A) ψ := e
      linarith
    exact (mem_of_le_supp cv cp ne key).1
  · obtain ⟨A, hA, e⟩ := exists_mem_eq_sup' hne (fun A => -supp (Kge I A) (-ψ))
    obtain ⟨cp, cv, ne, sb⟩ := Kge_prop h A
    have key : ∀ η, grad (Lb I hne) ψ ⬝ᵥ η ≤ supp (Kge I A) η := by
      intro η
      have := slope_ge hd (-η) (-supp (Kge I A) (-(-η))) (fun t ht => by
        have h1 : -supp (Kge I A) (-(ψ + t • -η)) ≤ Lb I hne (ψ + t • -η) :=
          le_sup' (fun A => -supp (Kge I A) (-(ψ + t • -η))) hA
        have e1 : -(ψ + t • -η) = -ψ + t • η := by funext x; simp; ring
        have h2 := supp_add_le cp ne (-ψ) (t • η)
        have h3 := supp_smul_le cp ne t ht.le η
        have h4 : Lb I hne ψ = -supp (Kge I A) (-ψ) := e
        rw [e1] at h1
        rw [neg_neg]
        linarith)
      rw [dotProduct_neg, neg_neg] at this
      linarith
    exact (mem_of_le_supp cv cp ne key).1

end Amb

#print axioms Amb.band
#print axioms Amb.dual_exists

