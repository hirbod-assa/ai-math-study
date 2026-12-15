import RmMainSep

/-!
# rm:prud:main, (a) ⇒ (c): `≤_3`-consistency gives a non-negative, non-decreasing, convex profile

Proof (differs from rm.tex in two places, both simplifications):
* `f_X(v) = ρ(X + v(X))` on `ℝ^{range X}` is convex and 1-Lipschitz; by consistency it is minimal
  at `0` on the cone `D* = {d : Σ_x P(X=x) u'(x) d(x) ≥ 0 for all u ∈ U_3}` (because
  `X ≤_3 X + d(X)` by the tangent inequality of `u`).  `separation` gives a linear `g ≤ f_X - f_X(0)`
  with `g ≥ 0` on `D*`; no directional-derivative formula and no compactness of `K(X)` is needed.
* `g/p` is a subgradient of `ρ` at `X` on all of `L^∞`: for `Y ∈ L^∞`, `Ŷ = E[Y | σ(X)]` satisfies
  `Ŷ ≤_3 Y` (conditional Jensen on the finitely many atoms, via the tangent inequality), so
  `ρ(Ŷ) ≤ ρ(Y)` by consistency itself; dilatation monotonicity (and atomlessness) is not needed.
* testing `g ≥ 0` on three explicit elements of `D*` gives `φ ≥ 0`, non-decreasing and convex
  on `supp X` (for all triples, in particular for consecutive atoms).
Law invariance is used only to see that coordinates of null atoms do not matter.
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmMain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section ext
variable (R : Finset ℝ)

def ext (v : R → ℝ) (x : ℝ) : ℝ := if h : x ∈ R then v ⟨x, h⟩ else 0

def pert (X : Ω → ℝ) (v : R → ℝ) : Ω → ℝ := fun ω => X ω + ext R v (X ω)

def dv (a : ℝ → ℝ) : R → ℝ := fun i => a i

variable {R}

theorem ext_mem (v : R → ℝ) {x : ℝ} (hx : x ∈ R) : ext R v x = v ⟨x, hx⟩ := by
  unfold ext; rw [dif_pos hx]

theorem ext_add (v v' : R → ℝ) (x : ℝ) : ext R (v + v') x = ext R v x + ext R v' x := by
  unfold ext; split_ifs <;> simp

theorem ext_smul (a : ℝ) (v : R → ℝ) (x : ℝ) : ext R (a • v) x = a * ext R v x := by
  unfold ext; split_ifs <;> simp

theorem ext_zero (x : ℝ) : ext R 0 x = 0 := by unfold ext; split_ifs <;> simp

theorem ext_dv (a : ℝ → ℝ) {x : ℝ} (hx : x ∈ R) : ext R (dv R a) x = a x := by
  rw [ext_mem _ hx]; rfl

theorem dv_ext (v : R → ℝ) : dv R (ext R v) = v := by
  funext i; simp only [dv]; rw [ext_mem v i.2]

end ext

def Dstar (P : Measure Ω) (X : Ω → ℝ) (R : Finset ℝ) : Set (R → ℝ) :=
  {d | ∀ u : ℝ → ℝ, U3 u → 0 ≤ ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R d x)}

theorem sum_delta {R : Finset ℝ} {x : ℝ} (hx : x ∈ R) (G : ℝ → ℝ) (k : ℝ) :
    ∑ y ∈ R, G y * (k * (if y = x then 1 else 0)) = k * G x := by
  rw [Finset.sum_eq_single x]
  · simp; ring
  · intro b _ hb; simp [hb]
  · intro h; exact absurd hx h

theorem sum_delta3 {R : Finset ℝ} {x1 x2 x3 : ℝ} (h1 : x1 ∈ R) (h2 : x2 ∈ R) (h3 : x3 ∈ R)
    (G : ℝ → ℝ) (k1 k2 k3 : ℝ) :
    ∑ y ∈ R, G y * (k1 * (if y = x1 then 1 else 0) + k2 * (if y = x2 then 1 else 0) +
      k3 * (if y = x3 then 1 else 0)) = k1 * G x1 + k2 * G x2 + k3 * G x3 := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_delta h1, sum_delta h2, sum_delta h3]

section main
variable {ρ : (Ω → ℝ) → ℝ} {X : Ω → ℝ} {R : Finset ℝ}

theorem bdd_pert (hX : Bdd X) (hR : ∀ ω, X ω ∈ R) (v : R → ℝ) : Bdd (pert R X v) :=
  bdd_add hX (bdd_comp_fin hX.1 hR (ext R v))

theorem pert_zero : pert R X 0 = X := by funext ω; simp [pert, ext_zero]

theorem F_le (hm : MonoRM ρ) (hc : CashRM ρ) (hX : Bdd X) (hR : ∀ ω, X ω ∈ R) (v v' : R → ℝ) :
    ρ (pert R X v) ≤ ρ (pert R X v') + ‖v - v'‖ := by
  apply lip hm hc (bdd_pert hX hR v) (bdd_pert hX hR v')
  intro ω
  simp only [pert, ext_mem _ (hR ω)]
  have := norm_le_pi_norm (v - v') ⟨X ω, hR ω⟩
  rw [Pi.sub_apply, Real.norm_eq_abs] at this
  linarith [le_abs_self (v ⟨X ω, hR ω⟩ - v' ⟨X ω, hR ω⟩)]

theorem F_cont (hm : MonoRM ρ) (hc : CashRM ρ) (hX : Bdd X) (hR : ∀ ω, X ω ∈ R) :
    Continuous (fun v : R → ℝ => ρ (pert R X v)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun v v' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  have h1 := F_le hm hc hX hR v v'
  have h2 := F_le hm hc hX hR v' v
  rw [norm_sub_rev] at h2
  constructor <;> linarith

theorem F_convex (hcv : ConvexRM ρ) (hX : Bdd X) (hR : ∀ ω, X ω ∈ R) (v v' : R → ℝ) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ρ (pert R X (a • v + (1 - a) • v')) ≤ a * ρ (pert R X v) + (1 - a) * ρ (pert R X v') := by
  have e : pert R X (a • v + (1 - a) • v') =
      fun ω => a * pert R X v ω + (1 - a) * pert R X v' ω := by
    funext ω; simp only [pert, ext_add, ext_smul]; ring
  rw [e]; exact hcv _ _ (bdd_pert hX hR v) (bdd_pert hX hR v') a ha0 ha1

theorem le3U_pert (hX : Bdd X) (hR : ∀ ω, X ω ∈ R) {d : R → ℝ} (hd : d ∈ Dstar P X R) :
    Le3U P X (pert R X d) := by
  intro u hu
  have hY := bdd_pert hX hR d
  have i1 : Integrable (fun ω => u (X ω) + deriv u (X ω) * ext R d (X ω)) P :=
    bdd_int (bdd_comp_fin hX.1 hR (fun x => u x + deriv u x * ext R d x))
  have i2 : Integrable (fun ω => u (pert R X d ω)) P := intg1 hY u hu.1.continuous
  have h1 : ∫ ω, (u (X ω) + deriv u (X ω) * ext R d (X ω)) ∂P ≤ ∫ ω, u (pert R X d ω) ∂P :=
    integral_mono i1 i2 fun ω => by
      have := u3_tangent hu (X ω) (pert R X d ω)
      have e : pert R X d ω - X ω = ext R d (X ω) := by simp [pert]
      rw [e] at this; exact this
  have e1 := int_fin (P := P) hX.1 hR (fun x => u x + deriv u x * ext R d x)
  have e2 := int_fin (P := P) hX.1 hR u
  rw [e1] at h1
  rw [e2]
  have e3 : ∑ x ∈ R, P.real (X ⁻¹' {x}) * (u x + deriv u x * ext R d x) =
      ∑ x ∈ R, P.real (X ⁻¹' {x}) * u x +
        ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R d x) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  have := hd u hu
  linarith

theorem dstar_convex : Convex ℝ (Dstar P X R) := by
  intro d1 h1 d2 h2 a b ha hb hab u hu
  have e : ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R (a • d1 + b • d2) x) =
      a * ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R d1 x) +
        b * ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R d2 x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [ext_add, ext_smul, ext_smul]; ring
  rw [e]
  exact add_nonneg (mul_nonneg ha (h1 u hu)) (mul_nonneg hb (h2 u hu))

theorem dstar_zero : (0 : R → ℝ) ∈ Dstar P X R := by
  intro u hu
  apply le_of_eq; symm; apply Finset.sum_eq_zero; intro x _; rw [ext_zero]; ring

theorem dstar_smul {d : R → ℝ} (hd : d ∈ Dstar P X R) (t : ℝ) (ht : 0 < t) :
    t • d ∈ Dstar P X R := by
  intro u hu
  have e : ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R (t • d) x) =
      t * ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R d x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [ext_smul]; ring
  rw [e]; exact mul_nonneg ht.le (hd u hu)

theorem dstar_dv {a : ℝ → ℝ}
    (h : ∀ u : ℝ → ℝ, U3 u → 0 ≤ ∑ x ∈ R, (P.real (X ⁻¹' {x}) * deriv u x) * a x) :
    dv R a ∈ Dstar P X R := by
  intro u hu
  have e : ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R (dv R a) x) =
      ∑ x ∈ R, (P.real (X ⁻¹' {x}) * deriv u x) * a x :=
    Finset.sum_congr rfl fun x hx => by rw [ext_dv a hx]; ring
  rw [e]; exact h u hu

theorem lin_expand (g : (R → ℝ) →ₗ[ℝ] ℝ) (v : R → ℝ) :
    g v = ∑ x ∈ R, ext R v x * g (dv R (fun y => if y = x then 1 else 0)) := by
  classical
  have hv : v = ∑ x ∈ R, ext R v x • dv R (fun y => if y = x then 1 else 0) := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, dv, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq R (i : ℝ) (fun x => ext R v x), if_pos i.2, ext_mem v i.2]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul]

/-- **(a) ⇒ (c) at one simple variable.** -/
theorem onlyif_profile (hS : CondS P ρ) (hcons : Cons3 P ρ) (hXs : IsSimple X) :
    ∃ φ : ℝ → ℝ, (∀ x ∈ supp P X, 0 ≤ φ x) ∧
      (∀ x ∈ supp P X, ∀ y ∈ supp P X, x ≤ y → φ x ≤ φ y) ∧
      ConvexOnSupp (supp P X) φ ∧ Subgrad P ρ X (fun ω => φ (X ω)) := by
  classical
  obtain ⟨hl, hcv, hm, hc⟩ := hS
  obtain ⟨hX, hfin⟩ := hXs
  set R := hfin.toFinset
  have hR : ∀ ω, X ω ∈ R := fun ω => by simp [R]
  have hsuppR : ∀ x ∈ supp P X, x ∈ R := by
    intro x hx
    by_contra hn
    have he : X ⁻¹' {x} = ∅ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h; exact hn (h ▸ hR ω)
    have : (0:ℝ) < P.real (X ⁻¹' {x}) := hx
    rw [he] at this; simp at this
  set F : (R → ℝ) → ℝ := fun v => ρ (pert R X v)
  obtain ⟨g, hgF, hgD⟩ := separation F (F_cont hm hc hX hR)
    (fun v v' a ha0 ha1 => F_convex hcv hX hR v v' a ha0 ha1) (Dstar P X R) dstar_convex
    dstar_zero (fun d hd t ht => dstar_smul hd t ht)
    (fun d hd => by
      show ρ (pert R X 0) ≤ ρ (pert R X d)
      rw [pert_zero]; exact hcons X _ hX (bdd_pert hX hR d) (le3U_pert hX hR hd))
  have hF0 : F 0 = ρ X := by show ρ (pert R X 0) = ρ X; rw [pert_zero]
  set px : ℝ → ℝ := fun x => P.real (X ⁻¹' {x})
  set cx : ℝ → ℝ := fun x => g (dv R (fun y => if y = x then 1 else 0))
  set φ : ℝ → ℝ := fun x => cx x / px x
  have hgv : ∀ v, g v = ∑ x ∈ R, ext R v x * cx x := lin_expand g
  -- coordinates of null atoms do not matter
  have hnull : ∀ x ∈ R, px x = 0 → cx x = 0 := by
    intro x hx hp0
    have hP0 : P (X ⁻¹' {x}) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hp0
    have hae : ∀ᵐ ω ∂P, X ω ≠ x := by
      rw [ae_iff]; convert hP0 using 2; ext ω; simp
    have hz : ∀ t : ℝ, F (t • dv R (fun y => if y = x then 1 else 0)) = F 0 := by
      intro t
      show ρ (pert R X _) = ρ (pert R X 0)
      rw [pert_zero]
      refine hl _ _ (bdd_pert hX hR _) hX (map_eq_of_ae ?_)
      filter_upwards [hae] with ω hω
      simp only [pert, ext_smul, ext_dv _ (hR ω), if_neg hω, mul_zero, add_zero]
    have h1 := hgF ((1 : ℝ) • dv R (fun y => if y = x then 1 else 0))
    have h2 := hgF ((-1 : ℝ) • dv R (fun y => if y = x then 1 else 0))
    rw [hz] at h1 h2
    rw [map_smul, smul_eq_mul] at h1 h2
    simp only [cx]
    linarith
  -- the key identity c_x = φ x * p_x
  have hcφ : ∀ x ∈ R, cx x = φ x * px x := by
    intro x hx
    by_cases h0 : px x = 0
    · rw [hnull x hx h0, h0, mul_zero]
    · simp only [φ]; field_simp
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · -- non-negativity
    intro x hx
    have hp : 0 < px x := hx
    have hd : dv R (fun y => (px x)⁻¹ * (if y = x then 1 else 0) + 0 * (if y = x then 1 else 0) +
        0 * (if y = x then 1 else 0)) ∈ Dstar P X R := by
      refine dstar_dv fun u hu => ?_
      rw [sum_delta3 (hsuppR x hx) (hsuppR x hx) (hsuppR x hx)]
      have : (px x)⁻¹ * (px x * deriv u x) = deriv u x := by field_simp
      simp only [px] at this ⊢
      rw [this]; simpa using (hu.2.2.2 x).1
    have := hgD _ hd
    rw [hgv] at this
    have e : ∑ y ∈ R, ext R (dv R (fun y => (px x)⁻¹ * (if y = x then 1 else 0) +
        0 * (if y = x then 1 else 0) + 0 * (if y = x then 1 else 0))) y * cx y =
        ∑ y ∈ R, cx y * ((px x)⁻¹ * (if y = x then 1 else 0) + 0 * (if y = x then 1 else 0) +
        0 * (if y = x then 1 else 0)) :=
      Finset.sum_congr rfl fun y hy => by rw [ext_dv _ hy, mul_comm]
    rw [e, sum_delta3 (hsuppR x hx) (hsuppR x hx) (hsuppR x hx)] at this
    have : (px x)⁻¹ * cx x = φ x := by simp only [φ]; ring
    linarith
  · -- monotonicity
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have hpx : 0 < px x := hx
    have hpy : 0 < px y := hy
    set a : ℝ → ℝ := fun z => (px y)⁻¹ * (if z = y then 1 else 0) +
        (-(px x)⁻¹) * (if z = x then 1 else 0) + 0 * (if z = x then 1 else 0)
    have hd : dv R a ∈ Dstar P X R := by
      refine dstar_dv fun u hu => ?_
      simp only [a]
      rw [sum_delta3 (hsuppR y hy) (hsuppR x hx) (hsuppR x hx)]
      have e1 : (px y)⁻¹ * (px y * deriv u y) = deriv u y := by field_simp
      have e2 : -(px x)⁻¹ * (px x * deriv u x) = -deriv u x := by field_simp
      simp only [px] at e1 e2 ⊢
      rw [e1, e2]
      have := u3_mono hu hxy
      linarith
    have := hgD _ hd
    rw [hgv] at this
    have e : ∑ z ∈ R, ext R (dv R a) z * cx z = ∑ z ∈ R, cx z * a z :=
      Finset.sum_congr rfl fun z hz => by rw [ext_dv _ hz, mul_comm]
    rw [e] at this
    simp only [a] at this
    rw [sum_delta3 (hsuppR y hy) (hsuppR x hx) (hsuppR x hx)] at this
    have ey : (px y)⁻¹ * cx y = φ y := by simp only [φ]; ring
    have ex : -(px x)⁻¹ * cx x = -φ x := by simp only [φ]; ring
    linarith
  · -- convexity (for every triple of atoms, in particular consecutive ones)
    intro x y z hx hy hz hxy hyz _ _
    have hpx : 0 < px x := hx
    have hpy : 0 < px y := hy
    have hpz : 0 < px z := hz
    have h1 : 0 < y - x := sub_pos.mpr hxy
    have h2 : 0 < z - y := sub_pos.mpr hyz
    set a : ℝ → ℝ := fun w => ((px z)⁻¹ / (z - y)) * (if w = z then 1 else 0) +
        (-((px y)⁻¹ / (z - y) + (px y)⁻¹ / (y - x))) * (if w = y then 1 else 0) +
        ((px x)⁻¹ / (y - x)) * (if w = x then 1 else 0)
    have hd : dv R a ∈ Dstar P X R := by
      refine dstar_dv fun u hu => ?_
      simp only [a]
      rw [sum_delta3 (hsuppR z hz) (hsuppR y hy) (hsuppR x hx)]
      have hs := (u3_deriv_convex hu).slope_mono_adjacent (mem_univ x) (mem_univ z) hxy hyz
      have e : (px z)⁻¹ / (z - y) * (px z * deriv u z) +
          -((px y)⁻¹ / (z - y) + (px y)⁻¹ / (y - x)) * (px y * deriv u y) +
          (px x)⁻¹ / (y - x) * (px x * deriv u x) =
          (deriv u z - deriv u y) / (z - y) - (deriv u y - deriv u x) / (y - x) := by
        field_simp; ring
      simp only [px] at e ⊢
      rw [e]; linarith
    have := hgD _ hd
    rw [hgv] at this
    have e : ∑ w ∈ R, ext R (dv R a) w * cx w = ∑ w ∈ R, cx w * a w :=
      Finset.sum_congr rfl fun w hw => by rw [ext_dv _ hw, mul_comm]
    rw [e] at this
    simp only [a] at this
    rw [sum_delta3 (hsuppR z hz) (hsuppR y hy) (hsuppR x hx)] at this
    have e2 : (px z)⁻¹ / (z - y) * cx z + -((px y)⁻¹ / (z - y) + (px y)⁻¹ / (y - x)) * cx y +
        (px x)⁻¹ / (y - x) * cx x = (φ z - φ y) / (z - y) - (φ y - φ x) / (y - x) := by
      simp only [φ]; field_simp; ring
    rw [e2] at this
    linarith
  · -- subgradient
    have hφb : Bdd (fun ω => φ (X ω)) := bdd_comp_fin hX.1 hR φ
    refine ⟨bdd_int hφb, fun Y hY => ?_⟩
    set m : ℝ → ℝ := fun x => (∫ ω in X ⁻¹' {x}, Y ω ∂P) / px x
    set vY : R → ℝ := dv R (fun x => m x - x)
    set Yh := pert R X vY
    have hYh : Bdd Yh := bdd_pert hX hR vY
    have hYhe : ∀ ω, Yh ω = m (X ω) := fun ω => by
      simp only [Yh, pert, vY, ext_dv _ (hR ω)]; ring
    have hmx : ∀ x ∈ R, px x * m x = ∫ ω in X ⁻¹' {x}, Y ω ∂P := by
      intro x hx
      by_cases h0 : px x = 0
      · rw [h0, zero_mul]
        have hP0 : P (X ⁻¹' {x}) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
        rw [setIntegral_measure_zero _ hP0]
      · simp only [m]; field_simp
    -- (i) Ŷ ≤_3 Y (conditional Jensen)
    have hle3 : Le3U P Yh Y := by
      intro u hu
      have i2 : Integrable (fun ω => u (Y ω)) P := intg1 hY u hu.1.continuous
      have hgb : Bdd (fun ω => deriv u (m (X ω)) * (Y ω - m (X ω))) :=
        bdd_mul (bdd_comp_fin hX.1 hR (fun x => deriv u (m x)))
          (bdd_sub hY (bdd_comp_fin hX.1 hR m))
      have i1 : Integrable (fun ω => u (m (X ω)) + deriv u (m (X ω)) * (Y ω - m (X ω))) P :=
        (bdd_int (bdd_comp_fin hX.1 hR (fun x => u (m x)))).add (bdd_int hgb)
      have hmono := integral_mono i1 i2 fun ω => u3_tangent hu (m (X ω)) (Y ω)
      rw [integral_add (bdd_int (bdd_comp_fin hX.1 hR (fun x => u (m x)))) (bdd_int hgb)] at hmono
      have hzero : ∫ ω, deriv u (m (X ω)) * (Y ω - m (X ω)) ∂P = 0 := by
        rw [int_split hX.1 hR (bdd_int hgb)]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hmeas : MeasurableSet (X ⁻¹' {x}) := hX.1 (measurableSet_singleton x)
        rw [setIntegral_congr_fun hmeas (g := fun ω => deriv u (m x) * (Y ω - m x))
          (fun ω hω => by
            simp only [mem_preimage, mem_singleton_iff] at hω; simp only [hω])]
        rw [integral_const_mul, integral_sub (bdd_int hY).integrableOn (integrable_const _),
          setIntegral_const, ← hmx x hx]
        simp only [px, smul_eq_mul]; ring
      rw [hzero, add_zero] at hmono
      have e : (fun ω => u (Yh ω)) = fun ω => u (m (X ω)) := by funext ω; rw [hYhe]
      rw [e]; exact hmono
    have hYle : ρ Yh ≤ ρ Y := hcons Yh Y hYh hY hle3
    -- (ii) the linear minorant at vY
    have hlow := hgF vY
    rw [hF0, hgv] at hlow
    -- (iii) identification of the sum with E[φ(X)(Y-X)]
    have hint : ∫ ω, φ (X ω) * (Y ω - X ω) ∂P = ∑ x ∈ R, ext R vY x * cx x := by
      have hb : Bdd (fun ω => φ (X ω) * (Y ω - X ω)) := bdd_mul hφb (bdd_sub hY hX)
      rw [int_split hX.1 hR (bdd_int hb)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hmeas : MeasurableSet (X ⁻¹' {x}) := hX.1 (measurableSet_singleton x)
      rw [setIntegral_congr_fun hmeas (g := fun ω => φ x * (Y ω - x))
        (fun ω hω => by
          simp only [mem_preimage, mem_singleton_iff] at hω; simp only [hω])]
      rw [integral_const_mul, integral_sub (bdd_int hY).integrableOn (integrable_const _),
        setIntegral_const, ← hmx x hx, ext_dv _ hx, hcφ x hx]
      simp only [px, smul_eq_mul]; ring
    show ρ X + ∫ ω, φ (X ω) * (Y ω - X ω) ∂P ≤ ρ Y
    rw [hint]
    have : F vY = ρ Yh := rfl
    linarith

/-- **(a) ⇒ (c)** -/
theorem cons_to_C (hS : CondS P ρ) (hcons : Cons3 P ρ) : CondC P ρ :=
  fun _ hX => onlyif_profile hS hcons hX

end main

end RmMain
end

#print axioms RmMain.onlyif_profile
#print axioms RmMain.cons_to_C
