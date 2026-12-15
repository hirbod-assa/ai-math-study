/-
# rm:spec:thm -- the topological input of the lower bound, proved from Brouwer.

`NoInjLowerDim`: there is no continuous injective map from a nonempty open subset of
`ℝ^{n+1}` into `ℝ^n`.  This is all the lower bound of rm:spec:thm needs (it is a
consequence of, and weaker than, invariance of domain).

Proof (from Brouwer's fixed-point theorem, `brouwer_fixed_point` of ext/fpt-src):
let `f` be continuous and injective on a closed sup-norm ball `X = B̄(c,r) ⊆ U`.
* Stone–Weierstrass on the compact space `X`, applied to the subalgebra of functions
  `F ∘ f` with `F : ℝ^n → ℝ` differentiable (it separates points as `f` is injective),
  gives a differentiable `P : ℝ^n → ℝ^{n+1}` with `|P(f x) - (x - c)|_∞ < r/2` on `X`.
* `range P` is the image of the hyperplane `{w_{n+1} = 0}` (a null set) under the
  differentiable map `w ↦ P(init w)` of `ℝ^{n+1}`, hence Lebesgue-null; pick `v`,
  `|v|_∞ < r/2`, with `v ∉ range P`.
* `x ↦ x - (P(f x) - v)` maps `X` into `X`; a Brouwer fixed point gives `P(f x) = v`,
  a contradiction.
-/

import Mathlib
import FixedPointTheorems.brouwer

open Set MeasureTheory Metric

namespace RMC

/-- No continuous injection from a nonempty open subset of `ℝ^{n+1}` into `ℝ^n`. -/
def NoInjLowerDim : Prop :=
  ∀ {n : ℕ} {U : Set (Fin (n+1) → ℝ)} {f : (Fin (n+1) → ℝ) → (Fin n → ℝ)},
    IsOpen U → U.Nonempty → ContinuousOn f U → ¬ Set.InjOn f U

/-- The range of a differentiable map `ℝ^n → ℝ^{n+1}` is Lebesgue-null. -/
lemma range_null {n : ℕ} {P : (Fin n → ℝ) → (Fin (n+1) → ℝ)} (hP : Differentiable ℝ P) :
    volume (range P) = 0 := by
  let S : Submodule ℝ (Fin (n+1) → ℝ) := LinearMap.ker (LinearMap.proj (Fin.last n))
  have hS : S ≠ ⊤ := by
    intro h
    have hmem : (Pi.single (Fin.last n) (1:ℝ) : Fin (n+1) → ℝ) ∈ S := by rw [h]; trivial
    have : (Pi.single (Fin.last n) (1:ℝ) : Fin (n+1) → ℝ) (Fin.last n) = 0 := hmem
    simp at this
  have hS0 : volume (S : Set (Fin (n+1) → ℝ)) = 0 := Measure.addHaar_submodule volume S hS
  let Q : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) := fun w => P (Fin.init w)
  have hinit : Differentiable ℝ (fun w : Fin (n+1) → ℝ => Fin.init w) := by
    refine differentiable_pi.2 (fun i => ?_)
    exact differentiable_apply (Fin.castSucc i)
  have hQ : Differentiable ℝ Q := hP.comp hinit
  have h0 : volume (Q '' (S : Set (Fin (n+1) → ℝ))) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hQ.differentiableOn hS0
  refine measure_mono_null ?_ h0
  rintro _ ⟨z, rfl⟩
  refine ⟨Fin.snoc (α := fun _ => ℝ) z 0, ?_, ?_⟩
  · show (Fin.snoc (α := fun _ => ℝ) z (0:ℝ)) (Fin.last n) = 0
    simp
  · show P (Fin.init (Fin.snoc (α := fun _ => ℝ) z (0:ℝ))) = P z
    rw [Fin.init_snoc]

theorem noInjLowerDim : NoInjLowerDim := by
  intro n U f hU hne hf hinj
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU c hc
  -- work on a closed ball of radius `r/2`
  set R := r / 2 with hR
  have hR0 : 0 < R := by positivity
  have hsub : closedBall c R ⊆ U := fun x hx =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (by linarith))
  let X := closedBall c R
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall c R)
  let fX : X → (Fin n → ℝ) := fun x => f x.1
  have hfX : Continuous fX := (hf.mono hsub).domRestrict
  -- the subalgebra of functions `F ∘ fX`, `F` differentiable
  let A : Subalgebra ℝ C(X, ℝ) :=
    { carrier := {h | ∃ F : (Fin n → ℝ) → ℝ, Differentiable ℝ F ∧ ∀ x, h x = F (fX x)}
      mul_mem' := by
        rintro a b ⟨F, hF, hFa⟩ ⟨G, hG, hGb⟩
        exact ⟨fun z => F z * G z, hF.mul hG, fun x => by simp [hFa x, hGb x]⟩
      add_mem' := by
        rintro a b ⟨F, hF, hFa⟩ ⟨G, hG, hGb⟩
        exact ⟨fun z => F z + G z, hF.add hG, fun x => by simp [hFa x, hGb x]⟩
      algebraMap_mem' := by
        intro s
        exact ⟨fun _ => s, differentiable_const s, fun x => by simp⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : fX x ≠ fX y := by
      intro h
      exact hxy (Subtype.ext (hinj (hsub x.2) (hsub y.2) h))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    let h : C(X, ℝ) := ⟨fun x => fX x j, (continuous_apply j).comp hfX⟩
    refine ⟨h, ⟨h, ⟨fun z => z j, differentiable_apply j, fun x => rfl⟩, rfl⟩, hj⟩
  have happrox : ∀ i : Fin (n+1), ∃ F : (Fin n → ℝ) → ℝ, Differentiable ℝ F ∧
      ∀ x : X, |F (fX x) - (x.1 i - c i)| < R / 2 := by
    intro i
    obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      A hsep (fun x : X => x.1 i - c i)
      (((continuous_apply i).comp continuous_subtype_val).sub continuous_const) (R / 2)
      (by positivity)
    obtain ⟨F, hF, hFg⟩ := g.2
    refine ⟨F, hF, fun x => ?_⟩
    have := hg x
    rw [Real.norm_eq_abs] at this
    rwa [← hFg x]
  choose F hF hFa using happrox
  let P : (Fin n → ℝ) → (Fin (n+1) → ℝ) := fun z i => F i z
  have hP : Differentiable ℝ P := differentiable_pi.2 hF
  -- a small vector outside the range of `P`
  have hnull := range_null hP
  obtain ⟨v, hv, hvP⟩ : ∃ v, v ∈ ball (0 : Fin (n+1) → ℝ) (R / 2) ∧ v ∉ range P := by
    by_contra hcon
    push Not at hcon
    have hle : volume (ball (0 : Fin (n+1) → ℝ) (R / 2)) ≤ volume (range P) :=
      measure_mono hcon
    rw [hnull] at hle
    exact (Metric.measure_ball_pos volume (0 : Fin (n+1) → ℝ) (by positivity : (0:ℝ) < R / 2)).ne'
      (le_antisymm hle bot_le)
  have hvi : ∀ i, |v i| < R / 2 := by
    intro i
    have h1 : ‖v‖ < R / 2 := by simpa using hv
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) h1
  -- the self-map of `X`
  have hmaps : ∀ x : X, x.1 - (P (fX x) - v) ∈ closedBall c R := by
    intro x
    rw [Metric.mem_closedBall, dist_pi_le_iff hR0.le]
    intro i
    rw [Real.dist_eq]
    have h1 := hFa i x
    have h2 := hvi i
    have e : (x.1 - (P (fX x) - v)) i - c i = -(F i (fX x) - (x.1 i - c i)) + v i := by
      simp [P]; ring
    rw [e]
    calc |-(F i (fX x) - (x.1 i - c i)) + v i|
        ≤ |-(F i (fX x) - (x.1 i - c i))| + |v i| := abs_add_le _ _
      _ = |F i (fX x) - (x.1 i - c i)| + |v i| := by rw [abs_neg]
      _ ≤ R := by linarith
  have hTc : Continuous (fun x : X => x.1 - (P (fX x) - v)) :=
    continuous_subtype_val.sub ((hP.continuous.comp hfX).sub continuous_const)
  let T : C(X, X) := ⟨fun x => ⟨x.1 - (P (fX x) - v), hmaps x⟩, hTc.subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point (closedBall c R) (convex_closedBall c R)
    (isCompact_closedBall c R) ⟨c, Metric.mem_closedBall_self hR0.le⟩ T
  have hx' : x.1 - (P (fX x) - v) = x.1 := congrArg Subtype.val hx
  have : P (fX x) = v := by
    have := congrArg (fun w => x.1 - w) hx'
    simp at this
    exact sub_eq_zero.1 this
  exact hvP ⟨fX x, this⟩

/-- The form used in the lower bound: no continuous injection from a nonempty open subset of
`ℝ^{n+1} × ℝ` into `ℝ^{n+1}`. -/
theorem noInj_prod {n : ℕ} {V : Set ((Fin (n+1) → ℝ) × ℝ)}
    {Ψ : (Fin (n+1) → ℝ) × ℝ → (Fin (n+1) → ℝ)} (hV : IsOpen V) (hne : V.Nonempty)
    (hΨ : ContinuousOn Ψ V) : ¬ Set.InjOn Ψ V := by
  intro hinj
  let e : (Fin (n+1+1) → ℝ) → (Fin (n+1) → ℝ) × ℝ := fun w => (Fin.init w, w (Fin.last _))
  have he : Continuous e := by
    refine Continuous.prodMk ?_ (continuous_apply _)
    exact continuous_pi (fun i => continuous_apply _)
  obtain ⟨⟨θ, t⟩, hp⟩ := hne
  refine noInjLowerDim (n := n+1) (U := e ⁻¹' V) (f := fun w => Ψ (e w)) (hV.preimage he)
    ⟨Fin.snoc θ t, ?_⟩ (hΨ.comp he.continuousOn (fun w hw => hw)) ?_
  · show (Fin.init (Fin.snoc θ t : Fin (n+1+1) → ℝ), (Fin.snoc θ t : Fin (n+1+1) → ℝ) (Fin.last _)) ∈ V
    rw [Fin.init_snoc, Fin.snoc_last]
    exact hp
  · intro w hw w' hw' h
    have h1 : e w = e w' := hinj hw hw' h
    have hi : Fin.init w = Fin.init w' := congrArg Prod.fst h1
    have hl : w (Fin.last _) = w' (Fin.last _) := congrArg Prod.snd h1
    calc w = Fin.snoc (Fin.init w) (w (Fin.last _)) := (Fin.snoc_init_self w).symm
      _ = Fin.snoc (Fin.init w') (w' (Fin.last _)) := by rw [hi, hl]
      _ = w' := Fin.snoc_init_self w'

end RMC

#print axioms RMC.noInjLowerDim
#print axioms RMC.noInj_prod
