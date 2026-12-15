import RmMainBasic

/-!
# Separation lemma and finite-range helpers (rm:prud:main, "only if" direction)

`separation`: a finite convex continuous `F` on a normed space that is minimal at `0` on a convex
cone `D` has a linear minorant `g ≤ F - F 0` with `g ≥ 0` on `D` (geometric Hahn–Banach, open
form, applied to the strict epigraph and `D × (-∞, 0]`).
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmMain

theorem separation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ)
    (hFc : Continuous F)
    (hFconv : ∀ v v' : E, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      F (a • v + (1 - a) • v') ≤ a * F v + (1 - a) * F v')
    (D : Set E) (hD : Convex ℝ D) (hD0 : (0:E) ∈ D) (hDc : ∀ d ∈ D, ∀ t : ℝ, 0 < t → t • d ∈ D)
    (hmin : ∀ d ∈ D, F 0 ≤ F d) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ v, g v ≤ F v - F 0) ∧ ∀ d ∈ D, 0 ≤ g d := by
  set A : Set (E × ℝ) := {p | F p.1 - F 0 < p.2}
  set B : Set (E × ℝ) := {p | p.1 ∈ D ∧ p.2 ≤ 0}
  have hAo : IsOpen A := isOpen_lt ((hFc.comp continuous_fst).sub continuous_const) continuous_snd
  have hAc : Convex ℝ A := by
    intro p hp q hq a b ha hb hab
    have hp' : F p.1 - F 0 < p.2 := hp
    have hq' : F q.1 - F 0 < q.2 := hq
    show F (a • p + b • q).1 - F 0 < (a • p + b • q).2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    have hc := hFconv p.1 q.1 a ha (by linarith)
    rcases eq_or_lt_of_le ha with h0 | h0
    · subst h0; simp only [zero_smul, zero_add, sub_zero, one_smul, zero_mul, one_mul] at hc ⊢
      linarith
    · nlinarith [mul_lt_mul_of_pos_left hp' h0, mul_le_mul_of_nonneg_left hq'.le hb]
  have hBc : Convex ℝ B := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst]; exact hD hp.1 hq.1 ha hb hab
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hp.2, mul_nonpos_of_nonneg_of_nonpos hb hq.2]
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun p hpA hpB => by
    have h1 : F p.1 - F 0 < p.2 := hpA
    have h2 := hmin p.1 hpB.1
    linarith [hpB.2]
  obtain ⟨f, s, hfA, hfB⟩ := geometric_hahn_banach_open hAc hAo hBc hdisj
  set lam := f (0, 1)
  have key : ∀ (v : E) (r : ℝ), f (v, r) = f (v, 0) + r * lam := by
    intro v r
    have : ((v, r) : E × ℝ) = (v, 0) + r • ((0:E), (1:ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have hs0 : s ≤ 0 := by
    have := hfB (0, 0) ⟨hD0, le_rfl⟩
    rwa [Prod.mk_zero_zero, map_zero] at this
  have hlam : lam < 0 := by
    have := hfA (0, 1) (by show F 0 - F 0 < 1; simp)
    linarith
  have hnl : 0 < -lam := neg_pos.2 hlam
  let g : E →ₗ[ℝ] ℝ := (-lam)⁻¹ • (f.toLinearMap.comp (LinearMap.inl ℝ E ℝ))
  have hg : ∀ v, g v = (-lam)⁻¹ * f (v, 0) := fun v => rfl
  refine ⟨g, fun v => ?_, fun d hd => ?_⟩
  · rw [hg, inv_mul_le_iff₀ hnl]
    by_contra hcon
    push Not at hcon
    set c := f (v, 0) + lam * (F v - F 0)
    have hcpos : 0 < c := by simp only [c]; linarith
    set ε := c / (-lam)
    have hε : 0 < ε := div_pos hcpos hnl
    have hel : ε * lam = -c := by
      simp only [ε]; rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self (ne_of_lt hlam), mul_one]
    have h := hfA (v, F v - F 0 + ε) (by show F v - F 0 < F v - F 0 + ε; linarith)
    rw [key] at h
    nlinarith
  · rw [hg]
    refine mul_nonneg (inv_nonneg.2 hnl.le) ?_
    by_contra hneg
    push Not at hneg
    set t := (s - 1) / f (d, 0)
    have ht : 0 < t := div_pos_of_neg_of_neg (by linarith) hneg
    have h := hfB (t • d, 0) ⟨hDc d hd t ht, le_rfl⟩
    have e : ((t • d, (0:ℝ)) : E × ℝ) = t • (d, 0) := by ext <;> simp
    rw [e, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_lt hneg)] at h
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### finite-range variables -/

section fin
variable {X : Ω → ℝ} {R : Finset ℝ}

theorem fun_fin_eq (hR : ∀ ω, X ω ∈ R) (g : ℝ → ℝ) :
    (fun ω => g (X ω)) = fun ω => ∑ x ∈ R, g x * (X ⁻¹' {x}).indicator 1 ω := by
  classical
  funext ω
  rw [Finset.sum_eq_single (X ω)]
  · simp [Set.indicator]
  · intro b _ hb; simp [Set.indicator, Ne.symm hb]
  · intro hn; exact absurd (hR ω) hn

theorem meas_comp_fin (hX : Measurable X) (hR : ∀ ω, X ω ∈ R) (g : ℝ → ℝ) :
    Measurable (fun ω => g (X ω)) := by
  rw [fun_fin_eq hR g]
  exact Finset.measurable_sum R fun x _ =>
    (measurable_one.indicator (hX (measurableSet_singleton x))).const_mul (g x)

theorem bdd_comp_fin (hX : Measurable X) (hR : ∀ ω, X ω ∈ R) (g : ℝ → ℝ) :
    Bdd (fun ω => g (X ω)) :=
  ⟨meas_comp_fin hX hR g, ∑ x ∈ R, |g x|, fun ω =>
    Finset.single_le_sum (f := fun x => |g x|) (fun x _ => abs_nonneg _) (hR ω)⟩

end fin

theorem bdd_int {X : Ω → ℝ} (hX : Bdd X) : Integrable X P := intg1 hX id continuous_id

theorem bdd_mul {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) : Bdd (fun ω => X ω * Y ω) := by
  obtain ⟨hXm, K, hK⟩ := hX
  obtain ⟨hYm, L, hL⟩ := hY
  refine ⟨hXm.mul hYm, |K| * |L|, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hK ω).trans (le_abs_self K)) ((hL ω).trans (le_abs_self L)) (abs_nonneg _)
    (abs_nonneg _)

theorem bdd_sub {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) : Bdd (fun ω => X ω - Y ω) := by
  have := bdd_add hX (bdd_smul hY (-1))
  convert this using 2; ring

/-! ### facts on the utility class -/

theorem u3_mono {u : ℝ → ℝ} (hu : U3 u) : Monotone (deriv u) :=
  monotone_of_deriv_nonneg hu.2.1 (fun x => (hu.2.2.2 x).2.1)

theorem u3_deriv_convex {u : ℝ → ℝ} (hu : U3 u) : ConvexOn ℝ univ (deriv u) :=
  Monotone.convexOn_univ_of_deriv hu.2.1
    (monotone_of_deriv_nonneg hu.2.2.1 (fun x => (hu.2.2.2 x).2.2))

theorem u3_tangent {u : ℝ → ℝ} (hu : U3 u) (x y : ℝ) : u x + deriv u x * (y - x) ≤ u y := by
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope u h hu.1.continuous.continuousOn
      hu.1.differentiableOn
    have hm := u3_mono hu hc.1.le
    rw [hd, le_div_iff₀ (sub_pos.mpr h)] at hm
    linarith
  · simp
  · obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope u h hu.1.continuous.continuousOn
      hu.1.differentiableOn
    have hm := u3_mono hu hc.2.le
    rw [hd, div_le_iff₀ (sub_pos.mpr h)] at hm
    have e : deriv u x * (y - x) = -(deriv u x * (x - y)) := by ring
    linarith

end RmMain
end

#print axioms RmMain.separation
#print axioms RmMain.u3_tangent
