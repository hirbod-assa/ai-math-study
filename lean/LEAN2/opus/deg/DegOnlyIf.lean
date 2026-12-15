import DegU

/-!
# rm:prud:deg, "only if": `≤_n`-consistency gives, at every simple `X`, a subgradient profile with
# non-negative divided differences of all orders `2,…,n-1` on `supp X` (every `n ≥ 3`)

Same route as `RmMain.onlyif_profile` (opus/rm_main, rm:prud:main, n = 3), with `U_3` replaced by
`U_n`:
* `f_X(v) = ρ(X + v(X))` on `ℝ^{range X}` is convex and 1-Lipschitz; by consistency it is minimal
  at `0` on the cone `D*_n = {d : Σ_x P(X=x) u'(x) d(x) ≥ 0 for all u ∈ U_n}` (because
  `X ≤_n X + d(X)` by the tangent inequality of `u`, `u'' ≥ 0`).  `separation` gives a linear
  `g ≤ f_X - f_X(0)` with `g ≥ 0` on `D*_n`.
* `φ = g(e_x)/P(X=x)` is a subgradient profile (conditional Jensen: `E[Y|σ(X)] ≤_n Y`).
* testing `g ≥ 0` on `d_z = [y_0,…,y_k](δ_z)/P(X=z)` (an element of `D*_n` because
  `Σ_z u'(z)[y](δ_z) = [y] u' ≥ 0`, `un_dd_deriv`) gives `[y_0,…,y_k] φ ≥ 0` at consecutive atoms.
This is rm.tex Proposition rmP:prud:onlyifprop (separation from the cone of `u'|_T`), written with
the dual cone; atomlessness is not used.
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ RmMain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def DstarN (P : Measure Ω) (n : ℕ) (X : Ω → ℝ) (R : Finset ℝ) : Set (R → ℝ) :=
  {d | ∀ u : ℝ → ℝ, UN n u → 0 ≤ ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R d x)}

section main
variable {n : ℕ} {ρ : (Ω → ℝ) → ℝ} {X : Ω → ℝ} {R : Finset ℝ}

theorem leNU_pert (hn : 2 ≤ n) (hX : Bdd X) (hR : ∀ ω, X ω ∈ R) {d : R → ℝ} (hd : d ∈ DstarN P n X R) :
    LeNU P n X (pert R X d) := by
  intro u hu
  have hY := bdd_pert hX hR d
  have i1 : Integrable (fun ω => u (X ω) + deriv u (X ω) * ext R d (X ω)) P :=
    bdd_int (bdd_comp_fin hX.1 hR (fun x => u x + deriv u x * ext R d x))
  have i2 : Integrable (fun ω => u (pert R X d ω)) P := intg1 hY u (un_differentiable (by omega) hu).continuous
  have h1 : ∫ ω, (u (X ω) + deriv u (X ω) * ext R d (X ω)) ∂P ≤ ∫ ω, u (pert R X d ω) ∂P :=
    integral_mono i1 i2 fun ω => by
      have := un_tangent (by omega) hu (X ω) (pert R X d ω)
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

theorem dstarN_convex : Convex ℝ (DstarN P n X R) := by
  intro d1 h1 d2 h2 a b ha hb hab u hu
  have e : ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R (a • d1 + b • d2) x) =
      a * ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R d1 x) +
        b * ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R d2 x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [ext_add, ext_smul, ext_smul]; ring
  rw [e]
  exact add_nonneg (mul_nonneg ha (h1 u hu)) (mul_nonneg hb (h2 u hu))

theorem dstarN_zero : (0 : R → ℝ) ∈ DstarN P n X R := by
  intro u hu
  apply le_of_eq; symm; apply Finset.sum_eq_zero; intro x _; rw [ext_zero]; ring

theorem dstarN_smul {d : R → ℝ} (hd : d ∈ DstarN P n X R) (t : ℝ) (ht : 0 < t) :
    t • d ∈ DstarN P n X R := by
  intro u hu
  have e : ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R (t • d) x) =
      t * ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R d x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [ext_smul]; ring
  rw [e]; exact mul_nonneg ht.le (hd u hu)

theorem dstarN_dv {a : ℝ → ℝ}
    (h : ∀ u : ℝ → ℝ, UN n u → 0 ≤ ∑ x ∈ R, (P.real (X ⁻¹' {x}) * deriv u x) * a x) :
    dv R a ∈ DstarN P n X R := by
  intro u hu
  have e : ∑ x ∈ R, P.real (X ⁻¹' {x}) * (deriv u x * ext R (dv R a) x) =
      ∑ x ∈ R, (P.real (X ⁻¹' {x}) * deriv u x) * a x :=
    Finset.sum_congr rfl fun x hx => by rw [ext_dv a hx]; ring
  rw [e]; exact h u hu

theorem onlyif_profile_n (hn : 3 ≤ n) (hS : CondS P ρ) (hcons : ConsN P n ρ) (hXs : IsSimple X) :
    ∃ φ : ℝ → ℝ, Subgrad P ρ X (fun ω => φ (X ω)) ∧ DDNonneg n (supp P X) φ := by
  classical
  obtain ⟨hl, hcv, hm, hc⟩ := hS
  obtain ⟨hX, hfin⟩ := hXs
  set R := hfin.toFinset
  have hR : ∀ ω, X ω ∈ R := fun ω => by simp [R]
  have hsuppR : ∀ x ∈ supp P X, x ∈ R := by
    intro x hx
    by_contra hn'
    have he : X ⁻¹' {x} = ∅ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h; exact hn' (h ▸ hR ω)
    have : (0:ℝ) < P.real (X ⁻¹' {x}) := hx
    rw [he] at this; simp at this
  set F : (R → ℝ) → ℝ := fun v => ρ (pert R X v)
  obtain ⟨g, hgF, hgD⟩ := separation F (F_cont hm hc hX hR)
    (fun v v' a ha0 ha1 => F_convex hcv hX hR v v' a ha0 ha1) (DstarN P n X R) dstarN_convex
    dstarN_zero (fun d hd t ht => dstarN_smul hd t ht)
    (fun d hd => by
      show ρ (pert R X 0) ≤ ρ (pert R X d)
      rw [pert_zero]; exact hcons X _ hX (bdd_pert hX hR d) (leNU_pert (by omega) hX hR hd))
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

  refine ⟨φ, ?_, ?_⟩
  swap
  · -- divided differences of orders 2,…,n-1 at consecutive atoms
    intro k hk2 hkn y hy
    obtain ⟨hym, hyS, -⟩ := hy
    have hyR : ∀ j, y j ∈ R := fun j => hsuppR _ (hyS j)
    have hyp : ∀ j, 0 < px (y j) := fun j => hyS j
    -- divided differences of a Kronecker delta
    set δ : ℝ → ℝ → ℝ := fun z t => if t = z then 1 else 0
    have hδ0 : ∀ z ∈ R, px z = 0 → dd k y (δ z) = 0 := by
      intro z hz hz0
      have : ∀ j, δ z (y j) = 0 := fun j => by
        simp only [δ]; rw [if_neg]; intro h; have := hyp j; rw [h, hz0] at this; exact lt_irrefl _ this
      rw [dd_congr k y (δ z) (fun _ => 0) this]; exact dd_const (by omega) y 0
    have hexp : ∀ G : ℝ → ℝ, ∑ z ∈ R, G z * dd k y (δ z) = dd k y G := by
      intro G
      have h1 : ∑ z ∈ R, G z * dd k y (δ z) = ∑ z ∈ R, dd k y (fun t => G z * δ z t) :=
        Finset.sum_congr rfl fun z _ => (dd_smul k y (G z) (δ z)).symm
      rw [h1, ← dd_sum R (fun z t => G z * δ z t) k y]
      refine dd_congr k y _ G fun j => ?_
      simp only [δ, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq R (y j) G, if_pos (hyR j)]
    set a : ℝ → ℝ := fun z => dd k y (δ z) / px z
    have hterm : ∀ G : ℝ → ℝ, ∀ z ∈ R, (px z * G z) * a z = G z * dd k y (δ z) := by
      intro G z hz
      by_cases h0 : px z = 0
      · simp only [a]; rw [hδ0 z hz h0, h0]; simp
      · simp only [a]; field_simp
    have hd : dv R a ∈ DstarN P n X R := by
      refine dstarN_dv fun u hu => ?_
      have h := Finset.sum_congr (s₁ := R) rfl (hterm (deriv u))
      simp only [px] at h
      rw [h, hexp]
      exact un_dd_deriv hu hk2 (by omega) y hym
    have := hgD _ hd
    rw [hgv] at this
    have e : ∑ z ∈ R, ext R (dv R a) z * cx z = ∑ z ∈ R, φ z * dd k y (δ z) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [ext_dv _ hz]
      by_cases h0 : px z = 0
      · simp only [a]; rw [hδ0 z hz h0]; simp
      · simp only [a, φ]; field_simp
    rw [e, hexp] at this
    exact this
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
    have hle3 : LeNU P n Yh Y := by
      intro u hu
      have i2 : Integrable (fun ω => u (Y ω)) P := intg1 hY u (un_differentiable (by omega) hu).continuous
      have hgb : Bdd (fun ω => deriv u (m (X ω)) * (Y ω - m (X ω))) :=
        bdd_mul (bdd_comp_fin hX.1 hR (fun x => deriv u (m x)))
          (bdd_sub hY (bdd_comp_fin hX.1 hR m))
      have i1 : Integrable (fun ω => u (m (X ω)) + deriv u (m (X ω)) * (Y ω - m (X ω))) P :=
        (bdd_int (bdd_comp_fin hX.1 hR (fun x => u (m x)))).add (bdd_int hgb)
      have hmono := integral_mono i1 i2 fun ω => un_tangent (by omega) hu (m (X ω)) (Y ω)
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

end main

end RmDeg
end

#print axioms RmDeg.onlyif_profile_n
