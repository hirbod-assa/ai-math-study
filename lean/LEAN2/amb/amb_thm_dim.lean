import Mathlib

/-!
Claim `amb:thm:dim`, PARTIAL: only (i) for a singleton set of priors and the forward half of (ii).
(i) `C = {p}` implies `I φ = p·φ` (`dim_singleton`).
(ii) for `v(A) = 0` on every proper event, every invariant biseparable `I` equals the minimum
(`dim_min`).  Not done: the segment case of (i), that `min` belongs to the class `J(Δ, v)` (that its
revealed set is the whole simplex), and (iii)-(v).  Definitions as in `amb_thm_clarke.lean`.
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
variable {S : Type*} [Fintype S] [DecidableEq S] {I : (S → ℝ) → ℝ}

/-- (i), singleton case: if `C = {p}` then `I φ = p·φ` -/
theorem dim_singleton (h : IB I) (p : S → ℝ) (hC : Cset I = {p}) (φ : S → ℝ) : I φ = p ⬝ᵥ φ := by
  have s : ∀ ξ, supp (Cset I) ξ = p ⬝ᵥ ξ := by
    intro ξ; rw [hC]; unfold supp; rw [Set.image_singleton, csSup_singleton]
  have u := h.mv_upper φ 0
  have l := h.mv_lower φ 0
  simp only [h.zero, sub_zero, zero_sub, s, dotProduct_neg] at u l
  linarith

lemma I_const_mul_one (h : IB I) (c : ℝ) (hc : 0 ≤ c) (A : Finset S) (d : ℝ) :
    I (fun x => d + c * one A x) = d + c * I (one A) := by
  have e : (fun x => d + c * one A x) = c • one A + fun _ => d := by
    funext x; simp; ring
  rw [e, h.cadd, h.hom c hc]; ring

/-- (ii): if every proper event has bet `0`, then `I φ = min φ` (`x` a minimiser) -/
theorem dim_min (h : IB I) (hv : ∀ A : Finset S, A ≠ univ → I (one A) = 0)
    (φ : S → ℝ) (x : S) (hx : ∀ y, φ x ≤ φ y) : I φ = φ x := by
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
      · have : |φ y - φ x| ≤ c := single_le_sum (f := fun y => |φ y - φ x|) (fun _ _ => abs_nonneg _) (mem_univ y)
        have := le_abs_self (φ y - φ x)
        simp [one, hy]; linarith
    calc I φ ≤ _ := h.mono le
      _ = φ x := by rw [I_const_mul_one h c c0, hv _ nu]; ring
  · have := h.mono (show (fun _ => φ x) ≤ φ from hx)
    rwa [h.const] at this

end Amb

#print axioms Amb.dim_singleton
#print axioms Amb.dim_min
