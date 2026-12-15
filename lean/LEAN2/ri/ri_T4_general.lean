import Mathlib

/-!
# ri:T4(i)–(ii) — contact and boundary arguments

`achievable D f` is the set of (prior, expected net payoff) pairs of
finite-support policies with finite-cost posteriors in `D`. The convex hull
here is the ordinary convex hull, so it only uses finite convex combinations.
`SubgradientOn D T l x` says the affine payoff `l` lies below the generator
on its finite domain and touches it at `x`.

The contact-transfer theorem checks (i) given a maximizing policy for the
hull, an affine bound on its net payoff, and a maximizing action at every
posterior. The nonattainment theorem checks the two-action necessity
argument in (ii). It takes the effective-domain properties of the hull and
the two supporting payoffs as hypotheses, and proves both recovery of the
supremum and failure of attainment.
-/

open Set Filter
open scoped BigOperators Topology

namespace DeferredRI.Closedness.General

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def achievable (D : Set E) (f : E → ℝ) : Set (E × ℝ) :=
  convexHull ℝ ((fun x => (x, f x)) '' D)

def SubgradientOn (D : Set E) (T : E → ℝ) (l : E →ᵃ[ℝ] ℝ) (x : E) : Prop :=
  x ∈ D ∧ (∀ z ∈ D, l z ≤ T z) ∧ l x = T x

private theorem affine_sum {I : Type*} [Fintype I] (l : E →ᵃ[ℝ] ℝ)
    (w : I → ℝ) (x : I → E) (hw : ∑ i, w i = 1) :
    l (∑ i, w i • x i) = ∑ i, w i * l (x i) := by
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hw, Function.comp_apply,
    smul_eq_mul] using Finset.univ.map_affineCombination x w hw l

private theorem achievable_of_sum {I : Type*} [Fintype I] {D : Set E} {f : E → ℝ}
    (w : I → ℝ) (x : I → E) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ D) :
    (∑ i, w i • x i, ∑ i, w i * f (x i)) ∈ achievable D f := by
  apply mem_convexHull_of_exists_fintype w (fun i => (x i, f (x i))) hw hs
    (fun i => mem_image_of_mem _ (hx i))
  refine Prod.ext ?_ ?_
  · change LinearMap.fst ℝ E ℝ (∑ i, w i • (x i, f (x i))) = _
    rw [map_sum]
    rfl
  · change LinearMap.snd ℝ E ℝ (∑ i, w i • (x i, f (x i))) = _
    rw [map_sum]
    rfl

private theorem achievable_positive {D : Set E} {f : E → ℝ} {μ : E} {v : ℝ}
    (h : (μ, v) ∈ achievable D f) :
    ∃ (I : Type u) (_ : Fintype I) (w : I → ℝ) (x : I → E),
        (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, x i ∈ D) ∧
        (∑ i, w i • x i) = μ ∧ ∑ i, w i * f (x i) = v := by
  obtain ⟨I, inst, z, w, hz, -, hw, hsum, hpair⟩ :=
    eq_pos_convex_span_of_mem_convexHull h
  have hz' (i : I) : (z i).1 ∈ D ∧ (z i).2 = f (z i).1 := by
    obtain ⟨p, hp, he⟩ := hz (mem_range_self i)
    rw [← he]
    exact ⟨hp, rfl⟩
  refine ⟨I, inst, w, fun i => (z i).1, hw, hsum, fun i => (hz' i).1, ?_, ?_⟩
  · have hh := congrArg (LinearMap.fst ℝ E ℝ) hpair
    rw [map_sum] at hh
    exact hh
  · have hh := congrArg (LinearMap.snd ℝ E ℝ) hpair
    rw [map_sum] at hh
    change (∑ i, w i * (z i).2) = v at hh
    simpa only [show ∀ i, (z i).2 = f (z i).1 from fun i => (hz' i).2] using hh

/-- An affine upper bound controls all finite-support policies. -/
theorem affine_bound {D : Set E} {f : E → ℝ} {μ : E} {v : ℝ}
    (l : E →ᵃ[ℝ] ℝ) (h : ∀ x ∈ D, f x ≤ l x)
    (hv : (μ, v) ∈ achievable D f) : v ≤ l μ := by
  obtain ⟨I, inst, w, x, hw, hsum, hx, hmean, hval⟩ := achievable_positive hv
  rw [← hmean, ← hval, affine_sum l w x hsum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (hx i)) (hw i).le

theorem closed_hull_contact_transfer {D C : Set E} {T barT g : E → ℝ}
    {μ : E} {v : ℝ} (hD : D ⊆ C) (hminor : ∀ z ∈ D, barT z ≤ T z)
    (hcontact : ∀ z l, SubgradientOn C barT l z → z ∈ D ∧ T z = barT z)
    (hmenu : ∀ z ∈ C, ∃ action : E →ᵃ[ℝ] ℝ,
      action z = g z ∧ ∀ x ∈ C, action x ≤ g x)
    (hopt : (μ, v) ∈ achievable C (fun x => g x - barT x))
    (theta : E →ᵃ[ℝ] ℝ) (hbound : ∀ z ∈ C, g z - barT z ≤ theta z)
    (htouch : theta μ = v) :
    (μ, v) ∈ achievable D (fun x => g x - T x) ∧
      ∀ value, (μ, value) ∈ achievable D (fun x => g x - T x) → value ≤ v := by
  constructor
  · obtain ⟨I, inst, w, x, hw, hsum, hx, hmean, hval⟩ := achievable_positive hopt
    have hzero : (∑ i, w i * (theta (x i) - (g (x i) - barT (x i)))) = 0 := by
      calc
        _ = (∑ i, w i * theta (x i)) - ∑ i, w i * (g (x i) - barT (x i)) := by
          simp only [← Finset.sum_sub_distrib, ← mul_sub]
        _ = 0 := by rw [← affine_sum theta w _ hsum, hmean, htouch, hval, sub_self]
    have hsame (i : I) : x i ∈ D ∧ T (x i) = barT (x i) := by
      have hn (j : I) : 0 ≤ w j * (theta (x j) - (g (x j) - barT (x j))) :=
        mul_nonneg (hw j).le (sub_nonneg.mpr (hbound _ (hx j)))
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp
        hzero i (Finset.mem_univ _)
      have htheta := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne')
      obtain ⟨action, ha, hag⟩ := hmenu _ (hx i)
      refine hcontact _ (action - theta) ⟨hx i, fun p hp => ?_, ?_⟩
      · change action p - theta p ≤ barT p
        linarith [hag p hp, hbound p hp]
      · change action (x i) - theta (x i) = barT (x i)
        rw [ha, htheta]
        ring
    have hav := achievable_of_sum (f := fun z => g z - T z) w x (fun i => (hw i).le)
      hsum (fun i => (hsame i).1)
    rwa [hmean, show (∑ i, w i * (g (x i) - T (x i))) = v by
      simpa only [show ∀ i, T (x i) = barT (x i) from fun i => (hsame i).2] using hval] at hav
  · intro value hvalue
    rw [← htouch]
    exact affine_bound theta (fun p hp => (sub_le_sub_left (hminor p hp) _).trans
      (hbound p (hD hp))) hvalue

private theorem combo_interior {C : Set E} (hC : Convex ℝ C)
    {x y : E} (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ C)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    AffineMap.lineMap x y t ∈ intrinsicInterior ℝ C :=
  hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hx (subset_intrinsicClosure hy) (lineMap_mem_openSegment ℝ x y ht)

private theorem boundary_midpoint_excluded {C Z : Set E} {x₀ y : E}
    (hC : Convex ℝ C) (hZ : Convex ℝ Z) (hZC : Z ⊆ C)
    (hy : y ∈ intrinsicInterior ℝ C) (hx₀ : x₀ ∈ C)
    (hx : x₀ ∉ intrinsicInterior ℝ C) (hxZ : x₀ ∉ Z)
    (hZI : ∀ z ∈ Z, z ∉ intrinsicInterior ℝ C) :
    AffineMap.lineMap y x₀ (1 / 2 : ℝ) ∉ convexHull ℝ (insert y Z) := by
  intro h
  have hxy : y ≠ x₀ := fun he => hx (he ▸ hy)
  by_cases hempty : Z = ∅
  · have hm : AffineMap.lineMap y x₀ (1 / 2 : ℝ) = y := by simpa [hempty] using h
    have hh := AffineMap.lineMap_injective ℝ hxy (hm.trans (AffineMap.lineMap_apply_zero _ _).symm)
    norm_num at hh
  have hne : Z.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  rw [convexHull_insert hne, hZ.convexHull_eq] at h
  obtain ⟨p, hp, z, hz, hseg⟩ := mem_convexJoin.mp h
  rw [mem_singleton_iff.mp hp] at hseg
  rw [segment_eq_image_lineMap] at hseg
  obtain ⟨b, hb, hm⟩ := hseg
  have hdiff : b • (z - y) = (1 / 2 : ℝ) • (x₀ - y) := by
    simpa only [AffineMap.lineMap_apply_module', add_left_inj] using hm
  rcases lt_trichotomy b (1 / 2 : ℝ) with hlt | heq | hgt
  · have hb' : 0 < b := by
      by_contra! h
      have hb₀ : b = 0 := le_antisymm h hb.1
      rw [hb₀, AffineMap.lineMap_apply_zero] at hm
      have hh := AffineMap.lineMap_injective ℝ hxy (hm.symm.trans (AffineMap.lineMap_apply_zero y x₀).symm)
      norm_num at hh
    have he : AffineMap.lineMap y z (2 * b) = x₀ := by
      rw [AffineMap.lineMap_apply_module', mul_smul, hdiff, ← mul_smul]
      norm_num
    exact hx (he ▸ combo_interior hC hy (hZC hz) ⟨mul_pos (by norm_num) hb', by linarith⟩)
  · rw [heq] at hdiff
    have hz' := (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)) hdiff
    have he : z = x₀ := sub_left_inj.mp hz'
    exact hxZ (he ▸ hz)
  · have hb' : 0 < b := by linarith
    have he : AffineMap.lineMap y x₀ ((1 / 2 : ℝ) / b) = z := by
      rw [AffineMap.lineMap_apply_module']
      apply (smul_right_injective E hb'.ne')
      change b • (((1 / 2 : ℝ) / b) • (x₀ - y) + y) = b • z
      rw [smul_add, smul_smul, show b * ((1 / 2 : ℝ) / b) = 1 / 2 by field_simp [hb'.ne'], ← hdiff, ← smul_add,
        sub_add_cancel]
    exact hZI z hz (he ▸ combo_interior hC hy hx₀
      ⟨by positivity, (div_lt_one hb').mpr hgt⟩)

/-- The zero contacts of a two-action menu cannot carry the midpoint prior
when its non-interior contact set misses the boundary point. Under the radial
recovery hypothesis, the midpoint problem therefore has no optimum. -/
theorem boundary_menu_no_optimum {C D Z : Set E} {x₀ y : E} {net : E → ℝ}
    (hC : Convex ℝ C) (hZ : Convex ℝ Z) (hZC : Z ⊆ C)
    (hy : y ∈ intrinsicInterior ℝ C) (hx₀ : x₀ ∈ C) (hx : x₀ ∉ intrinsicInterior ℝ C)
    (hxZ : x₀ ∉ Z) (hZI : ∀ z ∈ Z, z ∉ intrinsicInterior ℝ C)
    (hID : intrinsicInterior ℝ C ⊆ D)
    (hbound : ∀ x ∈ D, net x ≤ 0) (hy0 : net y = 0)
    (hcontact : ∀ x ∈ D, net x = 0 → x ∈ insert y Z)
    (hrecover : ∀ r < 0, ∃ t ∈ Ioo (0 : ℝ) (1 / 2), r < net (AffineMap.lineMap x₀ y t)) :
    let μ := AffineMap.lineMap y x₀ (1 / 2 : ℝ)
    IsLUB {v | (μ, v) ∈ achievable D net} 0 ∧
      (μ, 0) ∉ achievable D net := by
  intro μ
  have hvle {v : ℝ} (hv : (μ, v) ∈ achievable D net) : v ≤ 0 :=
    affine_bound (AffineMap.const ℝ E 0) hbound hv
  constructor
  · refine ⟨fun _ h => hvle h, ?_⟩
    intro b hb
    by_contra! hbneg
    obtain ⟨t, ht, hnet⟩ := hrecover b hbneg
    let x := AffineMap.lineMap x₀ y t
    have hxD : x ∈ D := by
      have he : x = AffineMap.lineMap y x₀ (1 - t) := by
        dsimp [x]
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
        simp [add_comm]
      rw [he]
      exact hID (combo_interior hC hy hx₀ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    let w : ℝ := (1 / 2) / (1 - t)
    have hden : 0 < 1 - t := by linarith [ht.2]
    have hw : w ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hden).mpr (by linarith [ht.2])⟩
    have hm : w • x + (1 - w) • y = μ := by
      have hprod : w * (1 - t) = 1 / 2 := div_mul_cancel₀ _ hden.ne'
      dsimp [x, μ]
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_add, smul_smul,
        smul_smul, hprod]
      have hcoef : w * t + (1 - w) = 1 - 1 / 2 := by nlinarith
      rw [add_assoc, ← add_smul, hcoef, add_comm]
    have hz : (μ, w * net x) ∈ achievable D net := by
      have hav := achievable_of_sum (f := net) (![w, 1 - w] : Fin 2 → ℝ)
        (![x, y] : Fin 2 → E)
        (by intro i; fin_cases i; exact hw.1; exact sub_nonneg.mpr hw.2)
        (by simp [Fin.sum_univ_two])
        (by intro i; fin_cases i; exact hxD; exact hID hy)
      simpa [Fin.sum_univ_two, hm, hy0] using hav
    have hb' := hb hz
    have hmul := mul_nonneg (sub_nonneg.mpr hw.2) (neg_nonneg.mpr (hbound x hxD))
    change b < net x at hnet
    linarith
  · intro hn
    obtain ⟨I, inst, w, x, hw, hsum, hxD, hmean, hval⟩ := achievable_positive hn
    have hzero (i : I) : net (x i) = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hw j).le (hbound _ (hxD j)))).mp
        hval i (Finset.mem_univ _)
      exact (mul_eq_zero.mp hi).resolve_left (hw i).ne'
    have hμ : μ ∈ convexHull ℝ (insert y Z) := by
      exact mem_convexHull_of_exists_fintype w x (fun i => (hw i).le) hsum
        (fun i => hcontact _ (hxD i) (hzero i)) hmean
    exact boundary_midpoint_excluded hC hZ hZC hy hx₀ hx hxZ hZI hμ

private theorem affine_combo (l : E →ᵃ[ℝ] ℝ) (x y : E) {a b : ℝ} (hab : a + b = 1) :
    l (a • x + b • y) = a * l x + b * l y := by
  have hl (z : E) : l z = l.linear z + l 0 := congrFun l.decomp z
  rw [hl (a • x + b • y), hl x, hl y, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  linear_combination -(l 0) * hab

private theorem contact_convex {D : Set E} {T : E → ℝ} {l : E →ᵃ[ℝ] ℝ}
    (hT : ConvexOn ℝ D T) (hl : ∀ x ∈ D, l x ≤ T x) :
    Convex ℝ {x ∈ D | T x = l x} := by
  intro x hx y hy a b ha hb hab
  have hm := hT.1 hx.1 hy.1 ha hb hab
  refine ⟨hm, le_antisymm ?_ (hl _ hm)⟩
  simpa only [smul_eq_mul, hx.2, hy.2, affine_combo l x y hab] using
    hT.2 hx.1 hy.1 ha hb hab

private theorem support_unique {D : Set E} {T : E → ℝ} {l : E →ᵃ[ℝ] ℝ}
    (hT : StrictConvexOn ℝ D T) (hl : ∀ x ∈ D, l x ≤ T x)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (hxe : T x = l x) (hye : T y = l y) :
    x = y := by
  by_contra hne
  have hs : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hp := hT.1 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) hs
  have hlt := hT.2 hx hy hne (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) hs
  rw [hxe, hye] at hlt
  exact (not_lt_of_ge (hl _ hp)) (by simpa only [smul_eq_mul, affine_combo l x y hs] using hlt)

/-- The necessity argument of (ii) in effective-domain form. The convex
hull function is supplied in these coordinates together with the
minorant and interior agreement properties. A supporting affine payoff at
an interior point is also supplied. A failed contact at the boundary then
produces the paper's two-action problem with no maximizing policy. -/
theorem failed_hull_contact_no_optimum {C D B : Set E} {T barT : E → ℝ}
    {x₀ y : E} {la lb : E →ᵃ[ℝ] ℝ}
    (hC : Convex ℝ C) (hT : StrictConvexOn ℝ D T) (hbar : ConvexOn ℝ B barT)
    (hDB : D ⊆ B) (hBC : B ⊆ C) (hID : intrinsicInterior ℝ C ⊆ D)
    (hminor : ∀ x ∈ D, barT x ≤ T x)
    (hagree : ∀ x ∈ intrinsicInterior ℝ C, T x = barT x)
    (ha : SubgradientOn B barT la x₀) (hb : SubgradientOn B barT lb y)
    (hy : y ∈ intrinsicInterior ℝ C) (hfail : x₀ ∉ D ∨ la x₀ < T x₀) :
    let prior := AffineMap.lineMap y x₀ (1 / 2 : ℝ)
    let net := fun x => max (la x) (lb x) - T x
    IsLUB {v | (prior, v) ∈ achievable D net} 0 ∧
      (prior, 0) ∉ achievable D net := by
  let Z := {x ∈ D | T x = la x}
  have ham (x : E) (hx : x ∈ D) : la x ≤ T x := (ha.2.1 _ (hDB hx)).trans (hminor _ hx)
  have hbm (x : E) (hx : x ∈ D) : lb x ≤ T x := (hb.2.1 _ (hDB hx)).trans (hminor _ hx)
  have hxZ : x₀ ∉ Z := by
    rintro ⟨hxD, hxE⟩
    exact hfail.elim (fun h => h hxD) (fun h => h.ne hxE.symm)
  have hxI : x₀ ∉ intrinsicInterior ℝ C := fun hx =>
    hxZ ⟨hID hx, (hagree _ hx).trans ha.2.2.symm⟩
  have hZI (z : E) (hz : z ∈ Z) : z ∉ intrinsicInterior ℝ C := by
    intro hzI
    let m := AffineMap.lineMap z x₀ (1 / 2 : ℝ)
    have hmI : m ∈ intrinsicInterior ℝ C :=
      combo_interior hC hzI (hBC ha.1) (by norm_num)
    have hzB : z ∈ B := hDB hz.1
    have hzE : barT z = la z := (hagree _ hzI).symm.trans hz.2
    have hm' := contact_convex hbar ha.2.1 ⟨hzB, hzE⟩ ⟨ha.1, ha.2.2.symm⟩
      (a := 1 - 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by ring)
    have hmE : barT m = la m := by
      simpa only [m, AffineMap.lineMap_apply_module] using hm'.2
    have hzm : z = m :=
      support_unique hT ham hz.1 (hID hmI) hz.2 ((hagree _ hmI).trans hmE)
    have hz₀ : z ≠ x₀ := fun he => hxI (he ▸ hzI)
    have ht := AffineMap.lineMap_injective ℝ hz₀
      ((AffineMap.lineMap_apply_zero z x₀).trans hzm)
    norm_num at ht
  have hyE : T y = lb y := (hagree _ hy).trans hb.2.2.symm
  let net (x : E) := max (la x) (lb x) - T x
  have hbound (x : E) (hxD : x ∈ D) : net x ≤ 0 :=
    sub_nonpos.mpr (max_le (ham _ hxD) (hbm _ hxD))
  have hy0 : net y = 0 := by
    have hh := ham y (hID hy)
    rw [hyE] at hh
    simp [net, max_eq_right hh, hyE]
  have hcontact (x : E) (hxD : x ∈ D) (hx0 : net x = 0) : x ∈ insert y Z := by
    have hm := sub_eq_zero.mp hx0
    rcases le_total (la x) (lb x) with h | h
    · rw [max_eq_right h] at hm
      exact mem_insert_iff.mpr (Or.inl (support_unique hT hbm hxD (hID hy) hm.symm hyE))
    · rw [max_eq_left h] at hm
      exact mem_insert_of_mem _ ⟨hxD, hm.symm⟩
  have hrecover (r : ℝ) (hr : r < 0) :
      ∃ t ∈ Ioo (0 : ℝ) (1 / 2), r < net (AffineMap.lineMap x₀ y t) := by
    let scale := 1 + |la y - barT y|
    have hs : 0 < scale := by dsimp [scale]; positivity
    let t := min (1 / 4) (-r / (2 * scale))
    have ht : t ∈ Ioo (0 : ℝ) (1 / 2) :=
      ⟨lt_min (by norm_num) (div_pos (neg_pos.mpr hr) (by positivity)),
        (min_le_left _ _).trans_lt (by norm_num)⟩
    let p := AffineMap.lineMap x₀ y t
    have hpI : p ∈ intrinsicInterior ℝ C := by
      have he : p = AffineMap.lineMap y x₀ (1 - t) := by
        dsimp [p]
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
        simp [add_comm]
      rw [he]
      exact combo_interior hC hy (hBC ha.1) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hchord : barT p ≤ (1 - t) * barT x₀ + t * barT y := by
      have hconv := hbar.2 ha.1 hb.1
      have hc := hconv (a := (1 : ℝ) - t) (b := t)
        (by linarith [ht.2]) ht.1.le (by ring)
      simpa only [p, AffineMap.lineMap_apply_module, smul_eq_mul] using hc
    have hl : la p = (1 - t) * la x₀ + t * la y := by
      dsimp only [p]
      rw [AffineMap.lineMap_apply_module, affine_combo la x₀ y (by ring)]
    have hsmall : t * scale ≤ -r / 2 := by
      have h := (le_div_iff₀ (show 0 < 2 * scale by positivity)).mp
        (show t ≤ -r / (2 * scale) from min_le_right _ _)
      linarith
    have hlow : t * (-scale) ≤ t * (la y - barT y) := by
      apply mul_le_mul_of_nonneg_left _ ht.1.le
      dsimp [scale]
      linarith [neg_abs_le (la y - barT y)]
    have hval : r < la p - T p := by
      rw [hagree _ hpI, hl, ha.2.2]
      nlinarith
    exact ⟨t, ht, hval.trans_le (sub_le_sub_right (le_max_left _ _) _)⟩
  exact boundary_menu_no_optimum hC (contact_convex hT.convexOn ham)
    (fun _ hx => hBC (hDB hx.1)) hy (hBC ha.1) hxI hxZ hZI hID hbound hy0 hcontact hrecover

#print axioms closed_hull_contact_transfer
#print axioms boundary_menu_no_optimum
#print axioms failed_hull_contact_no_optimum

end DeferredRI.Closedness.General
