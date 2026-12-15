import RiT4Lib
import Mathlib.Topology.Order.Lattice

/-!
# ri:T4 (the closedness conjecture), parts (i) and (ii), with a formal model of decision problems

Source: APPROACH/claims/ri.tex (Setting, lines 20-30; Definitions of Section "Existence of
optimal strategies and closedness", lines 170-180) and APPROACH/proofs/ri.tex, section riP:T4.

## The model (faithfulness notes)

* States `Fin n`; beliefs `simplex n = {γ | γ ≥ 0, ∑ γ = 1}` (the document's `Δ`); the relative
  interior is `riSet n = {γ | γ > 0, ∑ γ = 1}` (the document's `Δ°`, all `γ_w > 0`).
* Generator `T : (Fin n → ℝ) → EReal`, only its values on `Δ` matter.
  Standing assumptions (ri.tex, Definitions): `T` convex on `Δ` with values in `(-∞, ∞]`
  and finite on `Δ°`. In Lean: `Standing n T` = `2 ≤ n`, convexity in epigraph form
  (`EpiConvexOn`), `T ≠ ⊥` on `Δ`, `T ≠ ⊤` on `Δ°`.
* A decision problem is `(μ, A, u)` with `μ ∈ Δ°`, `A` a finite nonempty type, `u : A → ℝ^n`.
  The payoff of `a` at belief `γ` is `dot γ (u a) = ∑_w γ_w u(a,w)`.
* A policy `Policy n A μ` is a finite family of (posterior, action) pairs with positive weights
  summing to one, posteriors in `Δ`, and mean `μ`. This is the same data as a finite-support
  `π ∈ R(μ)` with an action rule `σ(·|γ)`: `π(γ)σ(a|γ)` = total weight of the pairs `(γ, a)`
  (mixed action rules are represented by repeating a posterior). `Policy.payoff_eq_choiceRule`
  checks that the expected payoff equals the document's `∑_w μ_w ∑_a P(a|w) u(a,w)` with the
  document's choice rule `P(a|w) = μ_w⁻¹ ∑ π(γ)σ(a|γ)γ_w`.
* The cost is `K(π) = ∑ π(γ) T(γ) - T(μ) ∈ (-∞, ∞]`, and `Policy.value` is
  expected payoff minus cost in `EReal`: a real number if every posterior has `T < ∞`, and `⊥`
  (= -∞) otherwise (then `K(π) = +∞`; `T(μ)` is finite because `μ ∈ Δ°`).
  `IsOptimal` = maximal value among all policies with the same prior and problem.
* (E) `PropE`: every problem with `μ ∈ Δ°` has an optimal policy.
  (C) `PropC`: `T = cl T` on `Δ`, with `cl T γ = liminf_{γ' → γ, γ' ∈ Δ} T γ'` (`ricl`).
  (C*) `PropCstar`: `T γ = cl T γ` at every `γ ∈ Δ` where `cl T` has a subgradient, i.e. an
  affine `ℓ` with `ℓ ≤ cl T` on `Δ` and `ℓ γ = cl T γ ∈ ℝ`.
* "Strictly convex on its domain": `StrictConvexOn ℝ {x ∈ Δ | T x ≠ ⊤} (T ·).toReal`.

No hypothesis assumes (E), (C), (C*), existence of optimal policies or supporting hyperplanes.
-/

open Set Filter Topology
open scoped BigOperators

namespace RiT4

open DeferredRI.Ricl

/-! ## Definitions -/

/-- Expected payoff of the action with payoff vector `v` at belief `γ`. -/
def dot {n : ℕ} (γ v : Fin n → ℝ) : ℝ := ∑ w, γ w * v w

/-- Standing assumptions of ri.tex, Definitions of the closedness section. -/
structure Standing (n : ℕ) (T : (Fin n → ℝ) → EReal) : Prop where
  two_le : 2 ≤ n
  convex : EpiConvexOn (simplex n) T
  ne_bot : ∀ γ ∈ simplex n, T γ ≠ ⊥
  fin_int : ∀ γ ∈ riSet n, T γ ≠ ⊤

/-- A policy for prior `μ`: finitely many (posterior, action) pairs with positive weights,
summing to one, posteriors in the simplex, mean `μ` (Bayes plausibility). -/
structure Policy (n : ℕ) (A : Type) (μ : Fin n → ℝ) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  w : ι → ℝ
  post : ι → Fin n → ℝ
  act : ι → A
  w_pos : ∀ i, 0 < w i
  w_sum : ∑ i, w i = 1
  post_mem : ∀ i, post i ∈ simplex n
  mean : ∑ i, w i • post i = μ

attribute [instance] Policy.fin

open Classical in
/-- Value of a policy: expected payoff minus the cost `∑ π(γ) T(γ) - T(μ)`, in `EReal`
(`⊥` when the cost is `+∞`). -/
noncomputable def Policy.value {n : ℕ} {A : Type} {μ : Fin n → ℝ}
    (T : (Fin n → ℝ) → EReal) (u : A → Fin n → ℝ) (π : Policy n A μ) : EReal :=
  if ∀ i, T (π.post i) ≠ ⊤ then
    (((∑ i, π.w i * dot (π.post i) (u (π.act i))) -
      ((∑ i, π.w i * (T (π.post i)).toReal) - (T μ).toReal) : ℝ) : EReal)
  else ⊥

/-- Optimal policy: no policy for the same problem has a larger value. -/
def IsOptimal {n : ℕ} {A : Type} {μ : Fin n → ℝ} (T : (Fin n → ℝ) → EReal)
    (u : A → Fin n → ℝ) (π : Policy n A μ) : Prop :=
  ∀ π' : Policy n A μ, π'.value T u ≤ π.value T u

/-- (E): every decision problem with interior prior has an optimal policy. -/
def PropE {n : ℕ} (T : (Fin n → ℝ) → EReal) : Prop :=
  ∀ μ ∈ riSet n, ∀ (A : Type) [Fintype A] [Nonempty A] (u : A → Fin n → ℝ),
    ∃ π : Policy n A μ, IsOptimal T u π

/-- Subgradient of `f` at `γ`: an affine `ℓ ≤ f` on the simplex with `ℓ γ = f γ` (real). -/
def IsSubgradient {n : ℕ} (f : (Fin n → ℝ) → EReal) (ℓ : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (γ : Fin n → ℝ) : Prop :=
  γ ∈ simplex n ∧ (∀ x ∈ simplex n, ((ℓ x : ℝ) : EReal) ≤ f x) ∧ ((ℓ γ : ℝ) : EReal) = f γ

/-- (C): closedness, `T = cl T` on the simplex. -/
def PropC {n : ℕ} (T : (Fin n → ℝ) → EReal) : Prop :=
  ∀ γ ∈ simplex n, T γ = ricl (simplex n) T γ

/-- (C*): `T = cl T` wherever `cl T` has a subgradient. -/
def PropCstar {n : ℕ} (T : (Fin n → ℝ) → EReal) : Prop :=
  ∀ γ ∈ simplex n, (∃ ℓ, IsSubgradient (ricl (simplex n) T) ℓ γ) →
    T γ = ricl (simplex n) T γ

/-- Strict convexity of `T` on its (effective) domain in the simplex. -/
def StrictOnDomain {n : ℕ} (T : (Fin n → ℝ) → EReal) : Prop :=
  StrictConvexOn ℝ {x | x ∈ simplex n ∧ T x ≠ ⊤} (fun x => (T x).toReal)

/-! ## Faithfulness check: expected payoff through the choice rule -/

/-- The document's choice rule `P(a|w) = μ_w⁻¹ ∑_γ π(γ)σ(a|γ)γ_w`. -/
noncomputable def Policy.choice {n : ℕ} {A : Type} [DecidableEq A] {μ : Fin n → ℝ}
    (π : Policy n A μ) (a : A) (w : Fin n) : ℝ :=
  (μ w)⁻¹ * ∑ i, if π.act i = a then π.w i * π.post i w else 0

theorem Policy.payoff_eq_choiceRule {n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    {μ : Fin n → ℝ} (hμ : μ ∈ riSet n) (π : Policy n A μ) (u : A → Fin n → ℝ) :
    ∑ w, μ w * ∑ a, π.choice a w * u a w = ∑ i, π.w i * dot (π.post i) (u (π.act i)) := by
  have h1 : ∀ w, μ w * ∑ a, π.choice a w * u a w =
      ∑ a, ∑ i, if π.act i = a then π.w i * π.post i w * u a w else 0 := by
    intro w
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Policy.choice]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hμ.1 w).ne', one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have h2 : ∀ w, (∑ a, ∑ i, if π.act i = a then π.w i * π.post i w * u a w else 0) =
      ∑ i, π.w i * π.post i w * u (π.act i) w := by
    intro w
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  simp only [h1, h2, dot]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-! ## Geometry of the simplex -/

/-- The `w`-th vertex `e_w`. -/
def bv {n : ℕ} (w : Fin n) : Fin n → ℝ := fun j => if w = j then 1 else 0

theorem bv_mem {n : ℕ} (w : Fin n) : bv w ∈ simplex n := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [bv]; split_ifs <;> norm_num
  · simp [bv]

theorem coord_le_one {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ simplex n) (w : Fin n) : x w ≤ 1 :=
  (Finset.single_le_sum (fun v _ => hx.1 v) (Finset.mem_univ w)).trans_eq hx.2

theorem simplex_isCompact (n : ℕ) : IsCompact (simplex n) := by
  have hcl : IsClosed (simplex n) := by
    have : simplex n = (⋂ w, {γ : Fin n → ℝ | 0 ≤ γ w}) ∩ {γ | ∑ w, γ w = 1} := by
      ext γ; simp [simplex]
    rw [this]
    exact (isClosed_iInter fun w => isClosed_le continuous_const (continuous_apply w)).inter
      (isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const)
  refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hcl ?_
  intro γ hγ w _
  exact ⟨hγ.1 w, coord_le_one hγ w⟩

theorem sum_of_mem_affineSpan {n : ℕ} {z : Fin n → ℝ} (hz : z ∈ affineSpan ℝ (simplex n)) :
    ∑ w, z w = 1 := by
  refine affineSpan_induction (p := fun z : Fin n → ℝ => ∑ w, z w = 1) hz (fun x hx => hx.2) ?_
  intro c u v w hu hv hw
  simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hu, hv, hw]
  ring

theorem riSet_subset_intrinsicInterior {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ riSet n) :
    x ∈ intrinsicInterior ℝ (simplex n) := by
  have hxA : x ∈ affineSpan ℝ (simplex n) := subset_affineSpan ℝ _ (riSet_subset n hx)
  refine mem_intrinsicInterior.2 ⟨⟨x, hxA⟩, ?_, rfl⟩
  rw [mem_interior]
  refine ⟨(fun z : affineSpan ℝ (simplex n) => (z : Fin n → ℝ)) ⁻¹' {y | ∀ w, 0 < y w},
    ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨fun w => (hz w).le, sum_of_mem_affineSpan z.2⟩
  · apply IsOpen.preimage continuous_subtype_val
    have : {y : Fin n → ℝ | ∀ w, 0 < y w} = ⋂ w, {y | 0 < y w} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (continuous_apply w)
  · exact hx.1

theorem intrinsicInterior_subset_riSet {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ intrinsicInterior ℝ (simplex n)) : x ∈ riSet n := by
  have hxΔ : x ∈ simplex n := intrinsicInterior_subset hx
  refine ⟨fun w => ?_, hxΔ.2⟩
  by_contra hneg
  have hx0 : x w = 0 := le_antisymm (not_lt.1 hneg) (hxΔ.1 w)
  obtain ⟨O, hO, hxO, hkey⟩ := DeferredRI.RIT4c.relint_nbhd hx
  let z : ℝ → (Fin n → ℝ) := fun t => t • (x - bv w) + x
  have hzc : Continuous z := by fun_prop
  have hz0 : z 0 = x := by simp [z]
  have hev : z ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    hzc.continuousAt.preimage_mem_nhds (by rw [hz0]; exact hO.mem_nhds hxO)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  have htO : z (ε / 2) ∈ O := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have hzA : z (ε / 2) ∈ affineSpan ℝ (simplex n) :=
    (affineSpan ℝ (simplex n)).smul_vsub_vadd_mem (ε / 2)
      (subset_affineSpan ℝ _ hxΔ) (subset_affineSpan ℝ _ (bv_mem w)) (subset_affineSpan ℝ _ hxΔ)
  have hzΔ := intrinsicInterior_subset (hkey _ hzA htO)
  have hneg' := hzΔ.1 w
  simp [z, bv, hx0] at hneg'
  linarith

theorem intrinsicInterior_simplex (n : ℕ) : intrinsicInterior ℝ (simplex n) = riSet n :=
  Set.Subset.antisymm (fun _ hx => intrinsicInterior_subset_riSet hx)
    (fun _ hx => riSet_subset_intrinsicInterior hx)

/-! ## Affine and linear helpers -/

theorem affine_sum' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*} [Fintype I]
    (l : E →ᵃ[ℝ] ℝ) (w : I → ℝ) (x : I → E) (hw : ∑ i, w i = 1) :
    l (∑ i, w i • x i) = ∑ i, w i * l (x i) := by
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hw, Function.comp_apply,
    smul_eq_mul] using Finset.univ.map_affineCombination x w hw l

/-- On the simplex an affine function is the payoff of the action `w ↦ ℓ(e_w)`. -/
theorem aff_eq_dot {n : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] ℝ) {x : Fin n → ℝ} (hx : x ∈ simplex n) :
    l x = dot x (fun w => l (bv w)) := by
  have h := affine_sum' l (fun w => x w) bv hx.2
  have hx' : (∑ w, x w • bv w) = x := (pi_eq_sum_univ x).symm
  rw [hx'] at h
  rw [h]
  rfl

theorem dot_le_abs {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ simplex n) (v : Fin n → ℝ) :
    |dot x v| ≤ ∑ w, |v w| := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [abs_mul, abs_of_nonneg (hx.1 w)]
  exact mul_le_of_le_one_left (abs_nonneg _) (coord_le_one hx w)

/-- The linear map `γ ↦ dot γ v`. -/
def dotL {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun γ := dot γ v
  map_add' x y := by simp [dot, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [dot, Finset.mul_sum, mul_assoc]

theorem dotL_apply {n : ℕ} (v γ : Fin n → ℝ) : dotL v γ = dot γ v := rfl

/-- The affine map `x ↦ q x + c`. -/
def affOf {n : ℕ} (q : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  q.toAffineMap + AffineMap.const ℝ (Fin n → ℝ) c

theorem affOf_apply {n : ℕ} (q : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (x : Fin n → ℝ) :
    affOf q c x = q x + c := rfl

theorem hconv_of_epi {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {T : E → EReal}
    (hT : EpiConvexOn C T) :
    ∀ x ∈ C, ∀ z ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ α β : ℝ, T x ≤ (α : EReal) → T z ≤ (β : EReal) →
        T (a • x + b • z) ≤ ((a * α + b * β : ℝ) : EReal) := by
  intro x hx z hz a b ha hb hab α β hα hβ
  obtain rfl : a = 1 - b := by linarith
  exact hT hx hz hb (by linarith) hα hβ

/-- Convexity of `toReal ∘ f` on the effective domain. -/
theorem convexOn_toReal_of_epi {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    {f : E → EReal} (hC : Convex ℝ C) (hf : EpiConvexOn C f) (hbot : ∀ x ∈ C, f x ≠ ⊥) :
    ConvexOn ℝ {x | x ∈ C ∧ f x ≠ ⊤} (fun x => (f x).toReal) := by
  have hco : ∀ x, x ∈ C → f x ≠ ⊤ → f x = (((f x).toReal : ℝ) : EReal) := fun x hx ht =>
    (EReal.coe_toReal ht (hbot x hx)).symm
  have key : ∀ x ∈ {x | x ∈ C ∧ f x ≠ ⊤}, ∀ z ∈ {x | x ∈ C ∧ f x ≠ ⊤}, ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • z) ≤ ((a * (f x).toReal + b * (f z).toReal : ℝ) : EReal) := by
    intro x hx z hz a b ha hb hab
    exact hconv_of_epi hf x hx.1 z hz.1 a b ha hb hab _ _ (hco x hx.1 hx.2).le
      (hco z hz.1 hz.2).le
  refine ⟨?_, ?_⟩
  · intro x hx z hz a b ha hb hab
    refine ⟨hC hx.1 hz.1 ha hb hab, ?_⟩
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (key x hx z hz a b ha hb hab)
  · intro x hx z hz a b ha hb hab
    have hm := key x hx z hz a b ha hb hab
    have hmC : a • x + b • z ∈ C := hC hx.1 hz.1 ha hb hab
    have hmt : f (a • x + b • z) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hm
    rw [hco _ hmC hmt] at hm
    simpa only [smul_eq_mul] using EReal.coe_le_coe_iff.1 hm

/-- An affine minorant of `T` on the simplex is a minorant of `cl T`. -/
theorem ricl_ge_of_minorant {n : ℕ} {T : (Fin n → ℝ) → EReal} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (h : ∀ x ∈ simplex n, ((f x : ℝ) : EReal) ≤ T x) (x : Fin n → ℝ) :
    ((f x : ℝ) : EReal) ≤ ricl (simplex n) T x := by
  have hlow : ∀ r : ℝ, r < f x → ((r : ℝ) : EReal) ≤ ricl (simplex n) T x := by
    intro r hr
    have h1 : ∀ᶠ y in 𝓝 x, r < f y := (tendsto_order.1 (hf.tendsto x)).1 r hr
    have h2 : ∀ᶠ y in 𝓝[simplex n] x, (r : EReal) ≤ T y := by
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hyS
      exact (EReal.coe_le_coe_iff.2 hy.le).trans (h y hyS)
    unfold ricl
    exact le_liminf_of_le (by isBoundedDefault) h2
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  exact lt_of_lt_of_le hc1 (hlow c' (EReal.coe_lt_coe_iff.1 hc2))

/-! ## Finite-support policies as convex-hull points -/

open DeferredRI.Closedness.General in
theorem achievable_mk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
    {D : Set E} {f : E → ℝ}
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

open DeferredRI.Closedness.General in
theorem achievable_decomp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {f : E → ℝ} {μ : E} {v : ℝ}
    (h : (μ, v) ∈ achievable D f) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (x : I → E),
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

/-! ## Values of policies -/

theorem value_of_fin {n : ℕ} {A : Type} {μ : Fin n → ℝ} {T : (Fin n → ℝ) → EReal}
    {u : A → Fin n → ℝ} (π : Policy n A μ) (h : ∀ i, T (π.post i) ≠ ⊤) :
    π.value T u = (((∑ i, π.w i * dot (π.post i) (u (π.act i))) -
      ((∑ i, π.w i * (T (π.post i)).toReal) - (T μ).toReal) : ℝ) : EReal) := by
  unfold Policy.value
  rw [if_pos h]

theorem value_of_not_fin {n : ℕ} {A : Type} {μ : Fin n → ℝ} {T : (Fin n → ℝ) → EReal}
    {u : A → Fin n → ℝ} (π : Policy n A μ) (h : ¬ ∀ i, T (π.post i) ≠ ⊤) :
    π.value T u = ⊥ := by
  unfold Policy.value
  rw [if_neg h]

/-- The no-information policy `δ_μ` with action `a`. -/
def Policy.trivial {n : ℕ} {A : Type} {μ : Fin n → ℝ} (hμ : μ ∈ simplex n) (a : A) :
    Policy n A μ where
  ι := Unit
  w := fun _ => 1
  post := fun _ => μ
  act := fun _ => a
  w_pos := fun _ => one_pos
  w_sum := by simp
  post_mem := fun _ => hμ
  mean := by simp

/-- An optimal policy has finite cost when `T μ < ∞`. -/
theorem optimal_fin {n : ℕ} {A : Type} [Nonempty A] {μ : Fin n → ℝ} {T : (Fin n → ℝ) → EReal}
    {u : A → Fin n → ℝ} (hμ : μ ∈ simplex n) (hTμ : T μ ≠ ⊤) {π : Policy n A μ}
    (hπ : IsOptimal T u π) : ∀ i, T (π.post i) ≠ ⊤ := by
  by_contra h
  have h1 := hπ (Policy.trivial hμ (Classical.arbitrary A))
  rw [value_of_not_fin π h, value_of_fin _ (fun _ => hTμ)] at h1
  exact EReal.coe_ne_bot _ (le_bot_iff.1 h1)

/-! ## (C) implies (C*) -/

theorem C_imp_Cstar {n : ℕ} {T : (Fin n → ℝ) → EReal} (h : PropC T) : PropCstar T :=
  fun γ hγ _ => h γ hγ

theorem mix_riSet {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ riSet n) (hy : y ∈ simplex n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) : a • x + b • y ∈ riSet n := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · have : ∑ j, (a • x + b • y) j = a * ∑ j, x j + b * ∑ j, y j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [this, hx.2, hy.2]
    linarith

/-! ## (C*) implies (E) -/

theorem Cstar_imp_E {n : ℕ} {T : (Fin n → ℝ) → EReal} (hS : Standing n T)
    (hCs : PropCstar T) : PropE T := by
  intro μ hμ A _ _ u
  classical
  have hμΔ : μ ∈ simplex n := riSet_subset n hμ
  have hfin_ri : ∀ x ∈ intrinsicInterior ℝ (simplex n), T x ≠ ⊥ ∧ T x ≠ ⊤ := by
    intro x hx
    have hx' := intrinsicInterior_subset_riSet hx
    exact ⟨hS.ne_bot x (riSet_subset n hx'), hS.fin_int x hx'⟩
  -- the lower semicontinuous hull and its standard properties
  have hbar_le : ∀ x ∈ simplex n, ricl (simplex n) T x ≤ T x := fun x hx => ricl_le_self hx
  have hbar_lsc : LowerSemicontinuous (ricl (simplex n) T) := ricl_lsc _ _
  have hTco : ∀ x ∈ simplex n, T x ≠ ⊤ → T x = (((T x).toReal : ℝ) : EReal) :=
    fun x hx ht => (EReal.coe_toReal ht (hS.ne_bot x hx)).symm
  -- an affine minorant of T, hence of its hull
  obtain ⟨p0, c0, hle0, -⟩ := DeferredRI.RIT4c.subgrad_ext_convex (simplex_convex n)
    (hconv_of_epi hS.convex) hfin_ri (riSet_subset_intrinsicInterior hμ)
  have hbar_ge : ∀ x, ((c0 + p0 x : ℝ) : EReal) ≤ ricl (simplex n) T x :=
    ricl_ge_of_minorant (continuous_const.add p0.continuous) hle0
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ w, |p0 (bv w) + c0| := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL_le : ∀ x ∈ simplex n, -L ≤ c0 + p0 x := by
    intro x hx
    have h := aff_eq_dot (affOf p0.toLinearMap c0) hx
    simp only [affOf_apply, ContinuousLinearMap.coe_coe] at h
    have h2 := (abs_le.1 (dot_le_abs hx (fun w => p0 (bv w) + c0))).1
    rw [← hL] at h2
    linarith
  -- the gross value function g
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑ a, ∑ w, |u a w| := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdotG : ∀ x ∈ simplex n, ∀ a, |dot x (u a)| ≤ G := fun x hx a =>
    (dot_le_abs hx (u a)).trans (hG ▸ Finset.single_le_sum (f := fun a => ∑ w, |u a w|)
      (fun a _ => Finset.sum_nonneg fun w _ => abs_nonneg _) (Finset.mem_univ a))
  obtain ⟨g, hgdef⟩ : ∃ g : (Fin n → ℝ) → ℝ,
      g = fun x => Finset.univ.sup' Finset.univ_nonempty (fun a => dot x (u a)) := ⟨_, rfl⟩
  have hg_ge : ∀ x a, dot x (u a) ≤ g x := fun x a => by
    rw [hgdef]; exact Finset.le_sup' (fun a => dot x (u a)) (Finset.mem_univ a)
  have hg_eq : ∀ x, ∃ a, g x = dot x (u a) := fun x => by
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a => dot x (u a))
    exact ⟨a, by rw [hgdef]; exact ha⟩
  have hgG : ∀ x ∈ simplex n, |g x| ≤ G := by
    intro x hx
    obtain ⟨a, ha⟩ := hg_eq x
    rw [ha]
    exact hdotG x hx a
  have hg_cont : Continuous g := by
    rw [hgdef]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun a _ => by unfold dot; fun_prop)
  -- the interior points q_w = (μ + e_w)/2 and the bound B for T there
  obtain ⟨q, hqdef⟩ : ∃ q : Fin n → (Fin n → ℝ), q = fun w => (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • bv w :=
    ⟨_, rfl⟩
  have hq : ∀ w, q w ∈ riSet n := fun w => by
    rw [hqdef]; exact mix_riSet hμ (bv_mem w) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ w, |(T (q w)).toReal| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hTq : ∀ w, (T (q w)).toReal ≤ B := fun w => (le_abs_self _).trans
    (hB ▸ Finset.single_le_sum (f := fun w => |(T (q w)).toReal|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ w))
  -- truncation level and truncated hull S = min (cl T) M
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * G + 2 * B + L + 1 := ⟨_, rfl⟩
  have hm_ne_top : ∀ x, min (ricl (simplex n) T x) (M : EReal) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top (EReal.coe_ne_top M) (min_le_right _ _)
  have hm_ne_bot : ∀ x, min (ricl (simplex n) T x) (M : EReal) ≠ ⊥ := by
    intro x h
    have h1 : min ((c0 + p0 x : ℝ) : EReal) (M : EReal) ≤ min (ricl (simplex n) T x) (M : EReal) :=
      min_le_min (hbar_ge x) le_rfl
    rw [h, le_bot_iff] at h1
    rcases min_choice ((c0 + p0 x : ℝ) : EReal) (M : EReal) with h' | h' <;> rw [h'] at h1 <;>
      exact EReal.coe_ne_bot _ h1
  obtain ⟨S, hSdef⟩ : ∃ S : (Fin n → ℝ) → ℝ,
      S = fun x => (min (ricl (simplex n) T x) (M : EReal)).toReal := ⟨_, rfl⟩
  have hSm : ∀ x, ((S x : ℝ) : EReal) = min (ricl (simplex n) T x) (M : EReal) := fun x => by
    rw [hSdef]; exact EReal.coe_toReal (hm_ne_top x) (hm_ne_bot x)
  have hS_le_bar : ∀ x, ((S x : ℝ) : EReal) ≤ ricl (simplex n) T x := fun x =>
    (hSm x).trans_le (min_le_left _ _)
  have hS_eq : ∀ x, ricl (simplex n) T x ≤ (M : EReal) →
      ((S x : ℝ) : EReal) = ricl (simplex n) T x := fun x h => (hSm x).trans (min_eq_left h)
  have hS_M : ∀ x, ¬ ricl (simplex n) T x ≤ (M : EReal) → S x = M := by
    intro x h
    have h1 : ((S x : ℝ) : EReal) = (M : EReal) := (hSm x).trans (min_eq_right (not_le.1 h).le)
    exact EReal.coe_injective h1
  have hS_ge : ∀ x ∈ simplex n, -L ≤ S x := by
    intro x hx
    have := hL_le x hx
    by_cases h : ricl (simplex n) T x ≤ (M : EReal)
    · have h1 := EReal.coe_le_coe_iff.1 ((hbar_ge x).trans_eq (hS_eq x h).symm)
      linarith
    · rw [hS_M x h]
      linarith
  have hS_le_T : ∀ x ∈ simplex n, T x ≠ ⊤ → S x ≤ (T x).toReal := fun x hx ht =>
    EReal.coe_le_coe_iff.1 ((hS_le_bar x).trans ((hbar_le x hx).trans (hTco x hx ht).le))
  have hS_lsc : LowerSemicontinuousOn S (simplex n) := by
    intro x _ y hy
    have hy' : (y : EReal) < min (ricl (simplex n) T x) (M : EReal) := by
      rw [← hSm x]; exact EReal.coe_lt_coe_iff.2 hy
    have h1 : (y : EReal) < ricl (simplex n) T x := lt_of_lt_of_le hy' (min_le_left _ _)
    have h2 : (y : EReal) < (M : EReal) := lt_of_lt_of_le hy' (min_le_right _ _)
    have h3 : ∀ᶠ x' in 𝓝 x, (y : EReal) < ricl (simplex n) T x' := hbar_lsc x y h1
    filter_upwards [nhdsWithin_le_nhds h3] with x' hx'
    have : (y : EReal) < ((S x' : ℝ) : EReal) := by rw [hSm x']; exact lt_min hx' h2
    exact EReal.coe_lt_coe_iff.1 this
  -- the net payoff and an optimal policy for the truncated problem
  obtain ⟨N, hN⟩ : ∃ N : (Fin n → ℝ) → ℝ, ∀ x, N x = g x - S x := ⟨fun x => g x - S x, fun _ => rfl⟩
  have hN_le : ∀ x ∈ simplex n, N x ≤ G + L := fun x hx => by
    have := (abs_le.1 (hgG x hx)).2
    have := hS_ge x hx
    rw [hN]
    linarith
  have hNfun : N = fun x => g x - S x := funext hN
  obtain ⟨V, hVach, hVmax⟩ := DeferredRI.Closedness.Finite.exists_optimum_of_lsc_hull
    (simplex_isCompact n) hg_cont.continuousOn hS_lsc
    (by rw [(simplex_convex n).convexHull_eq]; exact hμΔ)
  rw [← hNfun] at hVach hVmax
  have hVach' : (μ, V) ∈ DeferredRI.Closedness.General.achievable (simplex n) N := hVach
  have hAch_le : ∀ {x : Fin n → ℝ} {v : ℝ},
      (x, v) ∈ DeferredRI.Closedness.General.achievable (simplex n) N → v ≤ G + L := by
    intro x v hv
    simpa using DeferredRI.Closedness.General.affine_bound
      (AffineMap.const ℝ (Fin n → ℝ) (G + L)) (fun y hy => by simpa using hN_le y hy) hv
  -- the concave envelope and its supergradient at μ
  have hAch_bdd : ∀ x, BddAbove {v | (x, v) ∈ DeferredRI.Closedness.General.achievable (simplex n) N} :=
    fun x => ⟨G + L, fun v hv => hAch_le hv⟩
  have hAch_self : ∀ x ∈ simplex n,
      (x, N x) ∈ DeferredRI.Closedness.General.achievable (simplex n) N :=
    fun x hx => subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  obtain ⟨cav, hcav⟩ : ∃ cav : (Fin n → ℝ) → ℝ, ∀ x,
      cav x = sSup {v | (x, v) ∈ DeferredRI.Closedness.General.achievable (simplex n) N} :=
    ⟨_, fun _ => rfl⟩
  have hN_cav : ∀ x ∈ simplex n, N x ≤ cav x := fun x hx => by
    rw [hcav]; exact le_csSup (hAch_bdd x) (hAch_self x hx)
  have hcav_conc : ConcaveOn ℝ (simplex n) cav := by
    refine ⟨simplex_convex n, ?_⟩
    intro x hx z hz a b ha hb hab
    simp only [smul_eq_mul]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hex : ∀ y ∈ simplex n, ∀ r < cav y, ∃ v,
        (y, v) ∈ DeferredRI.Closedness.General.achievable (simplex n) N ∧ r < v := by
      intro y hy r hr
      rw [hcav] at hr
      obtain ⟨v, hv, hv'⟩ := exists_lt_of_lt_csSup
        (s := {v | (y, v) ∈ DeferredRI.Closedness.General.achievable (simplex n) N})
        ⟨N y, hAch_self y hy⟩ hr
      exact ⟨v, hv, hv'⟩
    obtain ⟨v1, hv1, hv1'⟩ := hex x hx (cav x - ε) (by linarith)
    obtain ⟨v2, hv2, hv2'⟩ := hex z hz (cav z - ε) (by linarith)
    have hmem : (a • x + b • z, a * v1 + b * v2) ∈
        DeferredRI.Closedness.General.achievable (simplex n) N := by
      have := convex_convexHull ℝ _ hv1 hv2 ha hb hab
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
      exact this
    have hle : a * v1 + b * v2 ≤ cav (a • x + b • z) := by
      rw [hcav]; exact le_csSup (hAch_bdd _) hmem
    have h1 : a * (cav x - ε) ≤ a * v1 := mul_le_mul_of_nonneg_left hv1'.le ha
    have h2 : b * (cav z - ε) ≤ b * v2 := mul_le_mul_of_nonneg_left hv2'.le hb
    have h3 : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    nlinarith
  obtain ⟨p, c, hcav_le, hcav_eq⟩ := DeferredRI.RIT4c.supgrad_relint (simplex_convex n) hcav_conc
    (riSet_subset_intrinsicInterior hμ)
  have hcavμ : cav μ = V := by
    rw [hcav]
    exact le_antisymm (csSup_le ⟨V, hVach'⟩ fun v hv => hVmax v hv) (le_csSup (hAch_bdd μ) hVach')
  obtain ⟨θ, hθ⟩ : ∃ θ : (Fin n → ℝ) → ℝ, ∀ x, θ x = c + p x := ⟨_, fun _ => rfl⟩
  have hθN : ∀ x ∈ simplex n, N x ≤ θ x := fun x hx => by
    rw [hθ]; exact (hN_cav x hx).trans (hcav_le x hx)
  have hθμ : θ μ = V := by rw [hθ, hcav_eq, hcavμ]
  have hV_le : V ≤ G + L := hAch_le hVach'
  -- a lower bound for θ on the simplex that does not depend on M
  have hθ_low : ∀ x ∈ simplex n, -(3 * G + 2 * B + L) ≤ θ x := by
    intro x hx
    have hθw : ∀ w, -(3 * G + 2 * B + L) ≤ c + p (bv w) := by
      intro w
      have hqΔ : q w ∈ simplex n := riSet_subset n (hq w)
      have h1 := hθN (q w) hqΔ
      have h2 : S (q w) ≤ (T (q w)).toReal := hS_le_T _ hqΔ (hS.fin_int _ (hq w))
      have h3 := (abs_le.1 (hgG _ hqΔ)).1
      have h4 := hTq w
      have h5 : θ (q w) = (θ μ + (c + p (bv w))) / 2 := by
        rw [hθ, hθ, hqdef]
        simp only [map_add, map_smul, smul_eq_mul]
        ring
      rw [hN] at h1
      linarith
    have hx' := aff_eq_dot (affOf p.toLinearMap c) hx
    simp only [affOf_apply, ContinuousLinearMap.coe_coe] at hx'
    have hsum : dot x (fun _ => -(3 * G + 2 * B + L)) ≤ dot x (fun w => p (bv w) + c) := by
      unfold dot
      exact Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (by have := hθw w; linarith) (hx.1 w)
    have hconst : dot x (fun _ => -(3 * G + 2 * B + L)) = -(3 * G + 2 * B + L) := by
      unfold dot; rw [← Finset.sum_mul, hx.2, one_mul]
    rw [hθ]
    linarith
  -- decompose the optimal truncated policy
  obtain ⟨I, hIfin, wt, x, hwpos, hwsum, hxΔ, hxmean, hxval⟩ := achievable_decomp hVach'
  have hcontact : ∀ i, θ (x i) = N (x i) := by
    have hp : ∑ i, wt i * p (x i) = p μ := by
      rw [← hxmean, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    have hsumθ : ∑ i, wt i * θ (x i) = V := by
      have : ∑ i, wt i * θ (x i) = (∑ i, wt i) * c + ∑ i, wt i * p (x i) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hθ]; ring
      rw [this, hwsum, hp, one_mul, ← hθμ, hθ]
    have hzero : ∑ i, wt i * (θ (x i) - N (x i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsumθ, hxval, sub_self]
    intro i
    have hn : ∀ j ∈ Finset.univ, 0 ≤ wt j * (θ (x j) - N (x j)) := fun j _ =>
      mul_nonneg (hwpos j).le (sub_nonneg.2 (hθN _ (hxΔ j)))
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).1 hzero i (Finset.mem_univ i)
    have := (mul_eq_zero.1 hi).resolve_left (hwpos i).ne'
    linarith
  -- the truncation is inactive on the support
  have hbarM : ∀ i, ricl (simplex n) T (x i) ≤ (M : EReal) := by
    intro i
    by_contra h
    have h1 := hS_M (x i) h
    have h2 := hcontact i
    have h3 := hθ_low (x i) (hxΔ i)
    have h4 := (abs_le.1 (hgG _ (hxΔ i))).2
    rw [hN, h1] at h2
    linarith
  -- each posterior is a point where cl T has a subgradient, so T = cl T there by (C*)
  have hTx : ∀ i, T (x i) = ((S (x i) : ℝ) : EReal) := by
    intro i
    obtain ⟨a, ha⟩ := hg_eq (x i)
    have hℓ : ∀ y, affOf (dotL (u a) - p.toLinearMap) (-c) y = dot y (u a) - θ y := fun y => by
      rw [affOf_apply, LinearMap.sub_apply, dotL_apply, ContinuousLinearMap.coe_coe, hθ]
      ring
    have hsub : IsSubgradient (ricl (simplex n) T) (affOf (dotL (u a) - p.toLinearMap) (-c)) (x i) := by
      refine ⟨hxΔ i, fun y hy => ?_, ?_⟩
      · have h1 : affOf (dotL (u a) - p.toLinearMap) (-c) y ≤ S y := by
          rw [hℓ]
          have := hg_ge y a
          have := hθN y hy
          rw [hN] at this
          linarith
        exact (EReal.coe_le_coe_iff.2 h1).trans (hS_le_bar y)
      · have h1 : affOf (dotL (u a) - p.toLinearMap) (-c) (x i) = S (x i) := by
          rw [hℓ, ← ha]
          have := hcontact i
          rw [hN] at this
          linarith
        rw [h1]
        exact hS_eq _ (hbarM i)
    rw [hCs (x i) (hxΔ i) ⟨_, hsub⟩]
    exact (hS_eq _ (hbarM i)).symm
  -- the policy and its value
  let act : I → A := fun i => Classical.choose (hg_eq (x i))
  have hact : ∀ i, dot (x i) (u (act i)) = g (x i) := fun i =>
    (Classical.choose_spec (hg_eq (x i))).symm
  let π : Policy n A μ :=
    { ι := I, fin := hIfin, w := wt, post := x, act := act, w_pos := hwpos, w_sum := hwsum,
      post_mem := hxΔ, mean := hxmean }
  have hfinπ : ∀ i, T (π.post i) ≠ ⊤ := fun i => by
    change T (x i) ≠ ⊤
    rw [hTx i]
    exact EReal.coe_ne_top _
  have hval : π.value T u = ((V + (T μ).toReal : ℝ) : EReal) := by
    rw [value_of_fin π hfinπ]
    congr 1
    have h2 : ∀ i, (T (x i)).toReal = S (x i) := fun i => by rw [hTx i, EReal.toReal_coe]
    change (∑ i, wt i * dot (x i) (u (act i))) - ((∑ i, wt i * (T (x i)).toReal) - (T μ).toReal) = _
    simp only [hact, h2]
    rw [← hxval]
    simp only [hN, mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨π, fun π' => ?_⟩
  rw [hval]
  by_cases hf : ∀ i, T (π'.post i) ≠ ⊤
  · rw [value_of_fin π' hf, EReal.coe_le_coe_iff]
    have hach : (μ, ∑ i, π'.w i * N (π'.post i)) ∈
        DeferredRI.Closedness.General.achievable (simplex n) N := by
      have := achievable_mk (D := simplex n) (f := N) π'.w π'.post (fun i => (π'.w_pos i).le)
        π'.w_sum π'.post_mem
      rwa [π'.mean] at this
    have hle := hVmax _ hach
    have hterm : ∀ i, π'.w i * dot (π'.post i) (u (π'.act i)) -
        π'.w i * (T (π'.post i)).toReal ≤ π'.w i * N (π'.post i) := by
      intro i
      have h1 := hg_ge (π'.post i) (π'.act i)
      have h2 := hS_le_T _ (π'.post_mem i) (hf i)
      rw [hN (π'.post i), ← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) (π'.w_pos i).le
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib] at hsum
    linarith
  · rw [value_of_not_fin π' hf]
    exact bot_le

/-- **ri:T4 (i)**: (C) ⇒ (C*) ⇒ (E), for every `n ≥ 2`, under the standing assumptions. -/
theorem ri_T4_i {n : ℕ} {T : (Fin n → ℝ) → EReal} (hS : Standing n T) :
    (PropC T → PropCstar T) ∧ (PropCstar T → PropE T) :=
  ⟨C_imp_Cstar, Cstar_imp_E hS⟩

/-! ## (E) implies (C*) under strict convexity -/

theorem E_imp_Cstar {n : ℕ} {T : (Fin n → ℝ) → EReal} (hS : Standing n T)
    (hstrict : StrictOnDomain T) (hE : PropE T) : PropCstar T := by
  classical
  intro γ0 hγ0 hsg
  obtain ⟨la, hla⟩ := hsg
  by_contra hne
  -- an interior point (the barycentre)
  have hn : 0 < n := by have := hS.two_le; omega
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  obtain ⟨y, hydef⟩ : ∃ y : Fin n → ℝ, y = fun _ => 1 / (n : ℝ) := ⟨_, rfl⟩
  have hy : y ∈ riSet n := by
    refine ⟨fun _ => by rw [hydef]; positivity, ?_⟩
    rw [hydef, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- the hull
  have hbar_epi : EpiConvexOn (simplex n) (ricl (simplex n) T) :=
    ricl_epiConvex (simplex_convex n) hS.convex
  have hbar_eq : ∀ x ∈ riSet n, ricl (simplex n) T x = T x := fun x hx =>
    ricl_eq_on_riint n T hS.convex (fun γ hγ => hS.ne_bot γ (riSet_subset n hγ)) hS.fin_int hx
  have hbar_le : ∀ x ∈ simplex n, ricl (simplex n) T x ≤ T x := fun x hx => ricl_le_self hx
  have hfin_bar : ∀ x ∈ intrinsicInterior ℝ (simplex n),
      ricl (simplex n) T x ≠ ⊥ ∧ ricl (simplex n) T x ≠ ⊤ := by
    intro x hx
    have hx' := intrinsicInterior_subset_riSet hx
    rw [hbar_eq x hx']
    exact ⟨hS.ne_bot x (riSet_subset n hx'), hS.fin_int x hx'⟩
  -- a subgradient of the hull at the interior point y
  obtain ⟨p1, c1, hle1, heq1⟩ := DeferredRI.RIT4c.subgrad_ext_convex (simplex_convex n)
    (hconv_of_epi hbar_epi) hfin_bar (riSet_subset_intrinsicInterior hy)
  have hlb : ∀ x, affOf p1.toLinearMap c1 x = c1 + p1 x := fun x => by
    rw [affOf_apply, ContinuousLinearMap.coe_coe]; ring
  have hbar_ne_bot : ∀ x ∈ simplex n, ricl (simplex n) T x ≠ ⊥ := fun x hx h => by
    have := hle1 x hx
    rw [h, le_bot_iff] at this
    exact EReal.coe_ne_bot _ this
  have hTco : ∀ x ∈ simplex n, T x ≠ ⊤ → T x = (((T x).toReal : ℝ) : EReal) :=
    fun x hx ht => (EReal.coe_toReal ht (hS.ne_bot x hx)).symm
  have hbco : ∀ x ∈ simplex n, ricl (simplex n) T x ≠ ⊤ →
      ricl (simplex n) T x = (((ricl (simplex n) T x).toReal : ℝ) : EReal) :=
    fun x hx ht => (EReal.coe_toReal ht (hbar_ne_bot x hx)).symm
  -- the data of the two-action argument
  have hI : ∀ x ∈ riSet n, ∀ z ∈ simplex n, ∀ t ∈ Ioo (0 : ℝ) 1,
      AffineMap.lineMap x z t ∈ riSet n := by
    intro x hx z hz t ht
    rw [AffineMap.lineMap_apply_module]
    exact mix_riSet hx hz (by linarith [ht.2]) ht.1.le (by ring)
  have hbar : ConvexOn ℝ {x | x ∈ simplex n ∧ ricl (simplex n) T x ≠ ⊤}
      (fun x => (ricl (simplex n) T x).toReal) :=
    convexOn_toReal_of_epi (simplex_convex n) hbar_epi hbar_ne_bot
  have hDB : {x | x ∈ simplex n ∧ T x ≠ ⊤} ⊆ {x | x ∈ simplex n ∧ ricl (simplex n) T x ≠ ⊤} :=
    fun x hx => ⟨hx.1, ne_top_of_le_ne_top hx.2 (hbar_le x hx.1)⟩
  have hBC : {x | x ∈ simplex n ∧ ricl (simplex n) T x ≠ ⊤} ⊆ simplex n := fun x hx => hx.1
  have hID : riSet n ⊆ {x | x ∈ simplex n ∧ T x ≠ ⊤} :=
    fun x hx => ⟨riSet_subset n hx, hS.fin_int x hx⟩
  have hminor : ∀ x ∈ {x | x ∈ simplex n ∧ T x ≠ ⊤},
      (ricl (simplex n) T x).toReal ≤ (T x).toReal :=
    fun x hx => EReal.toReal_le_toReal (hbar_le x hx.1) (hbar_ne_bot x hx.1) hx.2
  have hagree : ∀ x ∈ riSet n, (T x).toReal = (ricl (simplex n) T x).toReal := fun x hx => by
    rw [hbar_eq x hx]
  have ha : DeferredRI.Closedness.General.SubgradientOn
      {x | x ∈ simplex n ∧ ricl (simplex n) T x ≠ ⊤} (fun x => (ricl (simplex n) T x).toReal)
      la γ0 := by
    obtain ⟨-, hla1, hla2⟩ := hla
    have hγB : ricl (simplex n) T γ0 ≠ ⊤ := by rw [← hla2]; exact EReal.coe_ne_top _
    refine ⟨⟨hγ0, hγB⟩, fun z hz => ?_, ?_⟩
    · have := hla1 z hz.1
      rw [hbco z hz.1 hz.2] at this
      exact EReal.coe_le_coe_iff.1 this
    · have := hla2
      rw [hbco γ0 hγ0 hγB] at this
      exact EReal.coe_injective this
  have hb : DeferredRI.Closedness.General.SubgradientOn
      {x | x ∈ simplex n ∧ ricl (simplex n) T x ≠ ⊤} (fun x => (ricl (simplex n) T x).toReal)
      (affOf p1.toLinearMap c1) y := by
    have hyB : ricl (simplex n) T y ≠ ⊤ := by rw [heq1]; exact EReal.coe_ne_top _
    refine ⟨⟨riSet_subset n hy, hyB⟩, fun z hz => ?_, ?_⟩
    · have := hle1 z hz.1
      rw [hbco z hz.1 hz.2] at this
      rw [hlb]
      exact EReal.coe_le_coe_iff.1 this
    · have := heq1
      rw [hbco y (riSet_subset n hy) hyB] at this
      rw [hlb]
      exact (EReal.coe_injective this).symm
  have hfail : γ0 ∉ {x | x ∈ simplex n ∧ T x ≠ ⊤} ∨ la γ0 < (T γ0).toReal := by
    by_cases ht : T γ0 = ⊤
    · exact Or.inl fun h => h.2 ht
    · right
      have h1 : ricl (simplex n) T γ0 ≤ T γ0 := hbar_le γ0 hγ0
      have h2 : ((la γ0 : ℝ) : EReal) = ricl (simplex n) T γ0 := hla.2.2
      have h3 : ((la γ0 : ℝ) : EReal) < T γ0 := by
        rw [h2]
        exact lt_of_le_of_ne h1 (fun h => hne h.symm)
      rw [hTco γ0 hγ0 ht] at h3
      exact EReal.coe_lt_coe_iff.1 h3
  have hmain := DeferredRI.Closedness.GeneralI.failed_hull_contact_no_optimum
    (C := simplex n) (D := {x | x ∈ simplex n ∧ T x ≠ ⊤})
    (B := {x | x ∈ simplex n ∧ ricl (simplex n) T x ≠ ⊤}) (I := riSet n)
    (T := fun x => (T x).toReal) (barT := fun x => (ricl (simplex n) T x).toReal)
    hI (simplex_convex n) hstrict hbar hDB hBC hID hminor hagree ha hb hy hfail
  obtain ⟨hlub, hnot⟩ := hmain
  -- the decision problem with the two actions la, lb at the prior (y + γ0)/2
  set prior := AffineMap.lineMap y γ0 (1 / 2 : ℝ) with hprior
  set lb := affOf p1.toLinearMap c1 with hlbdef
  set net : (Fin n → ℝ) → ℝ := fun x => max (la x) (lb x) - (T x).toReal with hnet
  have hpri : prior ∈ riSet n := hI y hy γ0 hγ0 (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨u, hudef⟩ : ∃ u : Bool → Fin n → ℝ,
      u = fun b => if b then (fun w => la (bv w)) else (fun w => lb (bv w)) := ⟨_, rfl⟩
  have hu_le : ∀ x ∈ simplex n, ∀ b, dot x (u b) ≤ max (la x) (lb x) := by
    intro x hx b
    cases b
    · simp only [hudef, Bool.false_eq_true, if_false]
      rw [← aff_eq_dot lb hx]
      exact le_max_right _ _
    · simp only [hudef, if_true]
      rw [← aff_eq_dot la hx]
      exact le_max_left _ _
  have hu_eq : ∀ x ∈ simplex n, dot x (u (decide (lb x ≤ la x))) = max (la x) (lb x) := by
    intro x hx
    by_cases h : lb x ≤ la x
    · simp only [hudef, h, decide_true, if_true]
      rw [← aff_eq_dot la hx, max_eq_left h]
    · simp only [hudef, h, decide_false, Bool.false_eq_true, if_false]
      rw [← aff_eq_dot lb hx, max_eq_right (le_of_lt (not_le.1 h))]
  obtain ⟨π, hπ⟩ := hE prior hpri Bool u
  have hfinπ := optimal_fin (riSet_subset n hpri) (hS.fin_int _ hpri) hπ
  have hpostD : ∀ i, π.post i ∈ {x | x ∈ simplex n ∧ T x ≠ ⊤} :=
    fun i => ⟨π.post_mem i, hfinπ i⟩
  have hsach : (prior, ∑ i, π.w i * net (π.post i)) ∈
      DeferredRI.Closedness.General.achievable {x | x ∈ simplex n ∧ T x ≠ ⊤} net := by
    have := achievable_mk (D := {x | x ∈ simplex n ∧ T x ≠ ⊤}) (f := net) π.w π.post
      (fun i => (π.w_pos i).le) π.w_sum hpostD
    rwa [π.mean] at this
  have hs_le : ∑ i, π.w i * net (π.post i) ≤ 0 := hlub.1 hsach
  have hs_ne : ∑ i, π.w i * net (π.post i) ≠ 0 := fun h => hnot (h ▸ hsach)
  have hs_lt : ∑ i, π.w i * net (π.post i) < 0 := lt_of_le_of_ne hs_le hs_ne
  have hvalπ : π.value T u ≤ ((∑ i, π.w i * net (π.post i) + (T prior).toReal : ℝ) : EReal) := by
    rw [value_of_fin π hfinπ, EReal.coe_le_coe_iff]
    have hterm : ∀ i, π.w i * dot (π.post i) (u (π.act i)) - π.w i * (T (π.post i)).toReal ≤
        π.w i * net (π.post i) := by
      intro i
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (π.w_pos i).le
      have := hu_le _ (π.post_mem i) (π.act i)
      simp only [hnet]
      linarith
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib] at this
    linarith
  -- a better policy from the supremum
  obtain ⟨v, hv, hsv⟩ : ∃ v ∈ {v | (prior, v) ∈
      DeferredRI.Closedness.General.achievable {x | x ∈ simplex n ∧ T x ≠ ⊤} net},
      ∑ i, π.w i * net (π.post i) < v := by
    by_contra hcon
    push_neg at hcon
    have := hlub.2 (fun v hv => hcon v hv)
    linarith
  obtain ⟨I', hI'fin, w', x', hw'pos, hw'sum, hx'D, hx'mean, hx'val⟩ := achievable_decomp hv
  let π' : Policy n Bool prior :=
    { ι := I', fin := hI'fin, w := w', post := x', act := fun i => decide (lb (x' i) ≤ la (x' i)),
      w_pos := hw'pos, w_sum := hw'sum, post_mem := fun i => (hx'D i).1, mean := hx'mean }
  have hfin' : ∀ i, T (π'.post i) ≠ ⊤ := fun i => (hx'D i).2
  have hval' : π'.value T u = ((v + (T prior).toReal : ℝ) : EReal) := by
    rw [value_of_fin π' hfin']
    congr 1
    change (∑ i, w' i * dot (x' i) (u (decide (lb (x' i) ≤ la (x' i))))) -
      ((∑ i, w' i * (T (x' i)).toReal) - (T prior).toReal) = _
    simp only [fun i => hu_eq _ (hx'D i).1]
    rw [← hx'val]
    simp only [hnet, mul_sub, Finset.sum_sub_distrib]
    ring
  have h1 := hπ π'
  rw [hval'] at h1
  have h2 := h1.trans hvalπ
  rw [EReal.coe_le_coe_iff] at h2
  linarith

/-- **ri:T4 (ii)**: if `T` is strictly convex on its domain, (E) ⇔ (C*). -/
theorem ri_T4_ii {n : ℕ} {T : (Fin n → ℝ) → EReal} (hS : Standing n T)
    (hstrict : StrictOnDomain T) : PropE T ↔ PropCstar T :=
  ⟨E_imp_Cstar hS hstrict, Cstar_imp_E hS⟩

end RiT4

#print axioms RiT4.Policy.payoff_eq_choiceRule
#print axioms RiT4.Cstar_imp_E
#print axioms RiT4.E_imp_Cstar
#print axioms RiT4.ri_T4_i
#print axioms RiT4.ri_T4_ii
