import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Continuous
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Group.Abs

/-!
# ri:T4, the lower semicontinuous hull `ricl T`: definition and basic properties

## Statement in words

Let `n >= 2` (the states are `Fin n`), let `Delta` be the simplex of beliefs
`{gamma in R^n : gamma_w >= 0, sum_w gamma_w = 1}`, and let `T : Delta -> (-infty, infty]`
be convex. The document (APPROACH/claims/ri.tex, Definitions in the proof of
ri:T4; APPROACH/proofs/ri.tex, section "Closedness") defines the
lower semicontinuous hull as
  `ricl T(gamma) = liminf_{gamma' -> gamma} T(gamma')`, gamma' in Delta.
The document uses the standard facts that `ricl T` is convex, `ricl T <= T`,
and `ricl T = T` on the relative interior (the strictly positive beliefs).

Proved here (all with the document's definition of `ricl`):
* `ricl_le_simplex`: `ricl T gamma <= T gamma` for every `gamma` in `Delta`.
* `ricl_convex_simplex`: `ricl T` is convex on `Delta` (epigraph form, see below).
* `ricl_lsc_simplex`: `ricl T` is lower semicontinuous on all of `R^n`
  (hence on `Delta`).
* `ricl_eq_on_riint`: for `T` convex on `Delta` and finite on the relative
  interior `riSet n` (all `gamma_w > 0`), `ricl T gamma = T gamma` for every
  `gamma` in `riSet n`. The proof: on `riSet n`, `g = (T .).toReal` is convex
  (Jensen, `ConvexOn.map_sum_le`); near `gamma` it is bounded above by a Jensen
  bound on an inner simplex; the reflection `2 gamma - y` then gives
  `g y >= g gamma - (rho/r)(M - g gamma)`, which yields the liminf bound.

## Lean definitions against the document

* `simplex n : Set (Fin n -> R)` = `{gamma | (forall w, 0 <= gamma w) and sum_w gamma w = 1}`.
  This is the document's `Delta` (with `Omega = Fin n`). Mathlib's `stdSimplex` is
  deprecated in this Mathlib version, so it is not used.
* `ricl D T x` = `Filter.liminf T (nhdsWithin x D)` (values in `EReal`).
  This is the document's `liminf_{gamma' -> gamma} T(gamma')` with `gamma'` ranging
  over `D`: the neighbourhood filter of `x` within `D` contains `x` itself, so the
  value is the usual lower semicontinuous envelope, and `ricl T x <= T x` on `D`.
  The general version takes any topological space `E` and any set `D`; the
  simplex is the instance `D = simplex n`, `E = Fin n -> R`.
* `EpiConvexOn D T` (convexity of `T : E -> EReal` on `D`): for `x, z` in `D`,
  `0 <= t <= 1`, reals `a, b` with `T x <= a` and `T z <= b`, we have
  `T ((1-t) x + t z) <= (1-t) a + t b`. This is convexity of the epigraph
  `{(x, a) : x in D, a real, T x <= a}`, which is the standard definition of
  convexity for functions with values in `(-infty, infty]`. The usual inequality
  `T((1-t)x + tz) <= (1-t)T x + t T z` in `EReal` is equivalent when `T` takes no
  value `-infty`; the epigraph form avoids `EReal` arithmetic with infinities.
* `LowerSemicontinuous` is Mathlib's definition (for every `x` and `y < f x`,
  `y < f x'` eventually near `x`).

## Differences from the document

1. Convexity is stated in epigraph form (see above), not as the displayed
   inequality. For `T` with values in `(-infty, infty]` the two are equivalent.
2. The simplex statements `ricl_le_simplex`, `ricl_convex_simplex`, `ricl_lsc_simplex`
   take a hypothesis `hbot : T x != -infty` on the simplex (the document's range) that
   is not used; they hold without it. `ricl_eq_on_riint` uses `T != -infty` and
   `T != +infty` on the relative interior only (the document assumes `T` finite there).
3. `lsc` is proved on all of `R^n` (`ricl` is defined by the liminf over `Delta`,
   and is `+infty` off the closure of `Delta`). This implies the statement on `Delta`.
4. Step 4 uses the relative interior `riSet n` (all coordinates `> 0`), which is
   the document's `riint` (its stated definition in APPROACH/claims/ri.tex).
-/

open Set Filter Topology

namespace DeferredRI.Ricl

/-- The simplex of beliefs on `Fin n` (the document's `Delta`). -/
def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {γ | (∀ w, 0 ≤ γ w) ∧ ∑ w, γ w = 1}

/-- The lower semicontinuous hull `ricl T(x) = liminf_{x' -> x, x' in D} T(x')`. -/
noncomputable def ricl {E : Type*} [TopologicalSpace E] (D : Set E) (T : E → EReal)
    (x : E) : EReal :=
  Filter.liminf T (𝓝[D] x)

/-- Convexity of `T : E -> EReal` on `D`, in epigraph form. -/
def EpiConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Set E) (T : E → EReal) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ∀ ⦃z⦄, z ∈ D → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    ∀ ⦃a b : ℝ⦄, T x ≤ (a : EReal) → T z ≤ (b : EReal) →
      T ((1 - t) • x + t • z) ≤ (((1 - t) * a + t * b : ℝ) : EReal)

theorem simplex_convex (n : ℕ) : Convex ℝ (simplex n) := by
  intro x hx y hy s r hs hr hsr
  refine ⟨fun w => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hx.1 w)) (mul_nonneg hr (hy.1 w))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, hsr]

/-- `ricl T <= T` at every point of `D`. -/
theorem ricl_le_self {E : Type*} [TopologicalSpace E] {D : Set E} {T : E → EReal} {x : E}
    (hx : x ∈ D) : ricl D T x ≤ T x := by
  unfold ricl
  apply liminf_le_of_frequently_le'
  rw [frequently_iff]
  intro U hU
  exact ⟨x, mem_of_mem_nhdsWithin hx hU, le_rfl⟩

/-- `ricl T` is lower semicontinuous. -/
theorem ricl_lsc {E : Type*} [TopologicalSpace E] (D : Set E) (T : E → EReal) :
    LowerSemicontinuous (ricl D T) := by
  intro x y hy
  unfold ricl at hy ⊢
  obtain ⟨y', hy1, hy2⟩ := exists_between hy
  have h1 : ∀ᶠ a in 𝓝[D] x, y' < T a := eventually_lt_of_lt_liminf hy2
  have h2 : ∀ᶠ a in 𝓝 x, a ∈ D → y' < T a := eventually_nhdsWithin_iff.1 h1
  have h3 : ∀ᶠ x' in 𝓝 x, ∀ᶠ a in 𝓝 x', a ∈ D → y' < T a := h2.eventually_nhds
  filter_upwards [h3] with x' hx'
  have h4 : ∀ᶠ a in 𝓝[D] x', y' < T a := eventually_nhdsWithin_iff.2 hx'
  exact lt_of_lt_of_le hy1 (Filter.le_liminf_of_le (by isBoundedDefault) (h4.mono fun a ha => ha.le))

/-- Convexity of `ricl T` on a convex set `D`. -/
theorem ricl_epiConvex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {D : Set E} (hD : Convex ℝ D)
    {T : E → EReal} (hT : EpiConvexOn D T) : EpiConvexOn D (ricl D T) := by
  intro x hx z hz t ht0 ht1 a b hxa hzb
  unfold ricl at hxa hzb ⊢
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨c, hcγ, hcw⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
  have hγc : (1 - t) * a + t * b < c := EReal.coe_lt_coe_iff.1 hcγ
  set δ : ℝ := (c - ((1 - t) * a + t * b)) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  -- points of D near x and z with small value
  have hxlt : liminf T (𝓝[D] x) < ((a + δ : ℝ) : EReal) :=
    lt_of_le_of_lt hxa (EReal.coe_lt_coe_iff.2 (by linarith))
  have hzlt : liminf T (𝓝[D] z) < ((b + δ : ℝ) : EReal) :=
    lt_of_le_of_lt hzb (EReal.coe_lt_coe_iff.2 (by linarith))
  have hfx : ∃ᶠ p in 𝓝[D] x, T p < ((a + δ : ℝ) : EReal) ∧ p ∈ D :=
    (frequently_lt_of_liminf_lt (f := 𝓝[D] x) (h := hxlt)).and_eventually eventually_mem_nhdsWithin
  have hfz : ∃ᶠ p in 𝓝[D] z, T p < ((b + δ : ℝ) : EReal) ∧ p ∈ D :=
    (frequently_lt_of_liminf_lt (f := 𝓝[D] z) (h := hzlt)).and_eventually eventually_mem_nhdsWithin
  -- the neighbourhood of the mixed point where T exceeds c
  have hev : ∀ᶠ p in 𝓝[D] ((1 - t) • x + t • z), (c : EReal) < T p :=
    eventually_lt_of_lt_liminf hcw
  have hs : {p | p ∈ D → (c : EReal) < T p} ∈ 𝓝 ((1 - t) • x + t • z) :=
    eventually_nhdsWithin_iff.1 hev
  have hm : Continuous (fun p : E × E => (1 - t) • p.1 + t • p.2) :=
    (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
  have hpre := (hm.continuousAt (x := (x, z))).preimage_mem_nhds hs
  rw [nhds_prod_eq] at hpre
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 hpre
  obtain ⟨p1, hp1U, hp1T, hp1D⟩ := (frequently_iff.1 hfx) (mem_nhdsWithin_of_mem_nhds hU)
  obtain ⟨p2, hp2V, hp2T, hp2D⟩ := (frequently_iff.1 hfz) (mem_nhdsWithin_of_mem_nhds hV)
  have hmix : (1 - t) • p1 + t • p2 ∈ D := hD hp1D hp2D (by linarith) ht0 (by ring)
  have hlt : (c : EReal) < T ((1 - t) • p1 + t • p2) :=
    (hUV (show (p1, p2) ∈ U ×ˢ V from ⟨hp1U, hp2V⟩)) hmix
  have hle : T ((1 - t) • p1 + t • p2) ≤ (((1 - t) * (a + δ) + t * (b + δ) : ℝ) : EReal) :=
    hT hp1D hp2D ht0 ht1 hp1T.le hp2T.le
  have hval : (((1 - t) * (a + δ) + t * (b + δ) : ℝ) : EReal) < (c : EReal) := by
    apply EReal.coe_lt_coe_iff.2
    have : (1 - t) * (a + δ) + t * (b + δ) = (1 - t) * a + t * b + δ := by ring
    rw [this, hδ]
    linarith
  exact lt_asymm (hlt.trans_le hle) hval

/-- `ricl T <= T` on `Delta` (step 2). -/
theorem ricl_le_simplex (n : ℕ) (T : (Fin n → ℝ) → EReal) (_hbot : ∀ x ∈ simplex n, T x ≠ ⊥)
    {x : Fin n → ℝ} (hx : x ∈ simplex n) : ricl (simplex n) T x ≤ T x :=
  ricl_le_self hx

/-- `ricl T` is convex on `Delta` (epigraph form, see the docstring). -/
theorem ricl_convex_simplex (n : ℕ) (T : (Fin n → ℝ) → EReal)
    (_hbot : ∀ x ∈ simplex n, T x ≠ ⊥) (hT : EpiConvexOn (simplex n) T) :
    EpiConvexOn (simplex n) (ricl (simplex n) T) :=
  ricl_epiConvex (simplex_convex n) hT

/-- `ricl T` is lower semicontinuous on `R^n` (hence on `Delta`). -/
theorem ricl_lsc_simplex (n : ℕ) (T : (Fin n → ℝ) → EReal)
    (_hbot : ∀ x ∈ simplex n, T x ≠ ⊥) :
    LowerSemicontinuous (ricl (simplex n) T) :=
  ricl_lsc (simplex n) T

/-! ## Step 4: `ricl T = T` on the relative interior

Relative interior of the simplex: `riSet n` = all coordinates strictly positive
(the document's `riint`, which it defines as the set with all `gamma_w > 0`).
The proof: on `riSet`, `g = (T ·).toReal` is convex (Jensen from the epigraph
convexity). Near `x`, `g` is bounded above by Jensen on a fixed inner simplex;
the reflection `y' = 2x - y` then gives `g y >= g x - (rho/r)(M - g x)`.
This yields `liminf >= T x`. -/

/-- The relative interior of the simplex (all coordinates strictly positive). -/
def riSet (n : ℕ) : Set (Fin n → ℝ) :=
  {γ | (∀ w, 0 < γ w) ∧ ∑ w, γ w = 1}

theorem riSet_subset (n : ℕ) : riSet n ⊆ simplex n :=
  fun _ hγ => ⟨fun w => (hγ.1 w).le, hγ.2⟩

theorem riSet_convex (n : ℕ) : Convex ℝ (riSet n) := by
  intro x hx y hy s r hs hr hsr
  refine ⟨fun w => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx' := hx.1 w
    have hy' := hy.1 w
    rcases eq_or_lt_of_le hs with h | h
    · subst h
      have hr1 : r = 1 := by linarith
      subst hr1
      simpa using hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx') (mul_nonneg hr hy'.le)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, hsr]

theorem exists_pos_lower (n : ℕ) (x : Fin n → ℝ) (hx : x ∈ riSet n) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ u, m ≤ x u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, le_rfl, fun u => u.elim0⟩
  · obtain ⟨u0, -, hu0⟩ := Finset.exists_min_image Finset.univ x ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨x u0, hx.1 u0, ?_, fun u => hu0 u (Finset.mem_univ u)⟩
    exact (Finset.single_le_sum (fun w _ => (hx.1 w).le) (Finset.mem_univ u0)).trans_eq hx.2

/-- Jensen bound: on the inner simplex `(1-eps) x + eps Delta`, a convex `g` on `riSet`
is bounded by a constant depending only on the points `p_i = (1-eps) x + eps e_i`. -/
theorem jensen_bound (n : ℕ) (g : (Fin n → ℝ) → ℝ) (hg : ConvexOn ℝ (riSet n) g)
    (x : Fin n → ℝ) (hx : x ∈ riSet n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ w ∈ riSet n, (∀ u, (1 - ε) * x u ≤ w u) →
      g w ≤ ∑ i, |g ((1 - ε) • x + ε • Pi.single i (1 : ℝ))| := by
  intro w hw hwx
  set p : Fin n → (Fin n → ℝ) := fun i => (1 - ε) • x + ε • Pi.single i (1 : ℝ) with hp
  set lam : Fin n → ℝ := fun i => (w i - (1 - ε) * x i) * ε⁻¹ with hlam
  have hpS : ∀ i, p i ∈ riSet n := by
    intro i
    refine ⟨fun u => ?_, ?_⟩
    · have := hx.1 u
      show 0 < (1 - ε) * x u + ε * (Pi.single i (1 : ℝ) : Fin n → ℝ) u
      rw [Pi.single_apply]
      split_ifs <;> nlinarith [mul_pos (sub_pos.2 hε1) this]
    · show ∑ u, ((1 - ε) * x u + ε * (Pi.single i (1 : ℝ) : Fin n → ℝ) u) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2]
      have hs1' : ∑ u, (Pi.single i (1 : ℝ) : Fin n → ℝ) u = 1 := by simp
      rw [hs1']
      ring
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => mul_nonneg (sub_nonneg.2 (hwx i)) (inv_nonneg.2 hε0.le)
  have hlamsum : ∑ i, lam i = 1 := by
    simp only [hlam]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2, hx.2]
    rw [show (1 : ℝ) - (1 - ε) * 1 = ε by ring]
    exact mul_inv_cancel₀ hε0.ne'
  have hvec : ∑ i, lam i • p i = w := by
    funext u
    have hsum : ∑ i, lam i * (ε * (Pi.single i (1 : ℝ) : Fin n → ℝ) u) = ε * lam u := by
      rw [Finset.sum_eq_single u]
      · simp only [Pi.single_eq_same]
        ring
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact absurd (Finset.mem_univ u) h
    have hpart : ∑ i, lam i * ((1 - ε) * x u) = (1 - ε) * x u := by
      rw [← Finset.sum_mul, hlamsum, one_mul]
    simp only [hp, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    rw [hpart, hsum]
    simp only [hlam]
    field_simp
    ring
  have hJ := hg.map_sum_le (t := Finset.univ) (w := lam) (p := p)
    (fun i _ => hlam0 i) hlamsum (fun i _ => hpS i)
  rw [hvec] at hJ
  refine hJ.trans (Finset.sum_le_sum fun i _ => ?_)
  have hle1 : lam i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hlam0 j) (Finset.mem_univ i)).trans_eq hlamsum
  calc lam i • g (p i) = lam i * g (p i) := smul_eq_mul _ _
    _ ≤ |lam i * g (p i)| := le_abs_self _
    _ = lam i * |g (p i)| := by rw [abs_mul, abs_of_nonneg (hlam0 i)]
    _ ≤ 1 * |g (p i)| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
    _ = |g (p i)| := one_mul _

/-- Reflection bound: if `y` is in `riSet` and within `rho <= r` of `x` in each
coordinate, then `g y >= g x - (rho/r)(M - g x)`. -/
theorem lower_bound_local (n : ℕ) (g : (Fin n → ℝ) → ℝ) (hg : ConvexOn ℝ (riSet n) g)
    (x : Fin n → ℝ) (hx : x ∈ riSet n) (r M : ℝ) (hr : 0 < r) (hrx : ∀ u, r < x u)
    (hM : ∀ w ∈ riSet n, (∀ u, x u - r ≤ w u) → g w ≤ M)
    (y : Fin n → ℝ) (hy : y ∈ riSet n) (ρ : ℝ) (hρ0 : 0 < ρ) (hρr : ρ ≤ r)
    (hyρ : ∀ u, |y u - x u| ≤ ρ) :
    g x - (ρ / r) * (M - g x) ≤ g y := by
  set s : ℝ := ρ / r with hs
  have hs0 : 0 < s := div_pos hρ0 hr
  have hs1 : s ≤ 1 := (div_le_one hr).2 hρr
  have hsr : s * r = ρ := div_mul_cancel₀ ρ hr.ne'
  set w : Fin n → ℝ := fun u => x u + (x u - y u) / s with hw
  have hwlow : ∀ u, x u - r ≤ w u := by
    intro u
    have h1 : -r ≤ (x u - y u) / s := by
      rw [le_div_iff₀ hs0]
      have := (abs_le.1 (hyρ u)).2
      linarith
    simp only [hw]
    linarith
  have hwS : w ∈ riSet n := by
    refine ⟨fun u => ?_, ?_⟩
    · have := hwlow u
      have := hrx u
      linarith
    · show ∑ u, (x u + (x u - y u) / s) = 1
      simp only [div_eq_mul_inv]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hx.2, hy.2]
      simp
  have hy'S : (1 - s) • x + s • w ∈ riSet n :=
    riSet_convex n hx hwS (sub_nonneg.2 hs1) hs0.le (by ring)
  have hhalf : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • ((1 - s) • x + s • w) = x := by
    funext u
    simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hC1 := hg.2 hy hy'S (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [hhalf, smul_eq_mul, smul_eq_mul] at hC1
  have hC2 := hg.2 hx hwS (sub_nonneg.2 hs1) hs0.le (by ring : (1 - s) + s = 1)
  rw [smul_eq_mul, smul_eq_mul] at hC2
  have hC3 := hM w hwS hwlow
  have hC4 : s * g w ≤ s * M := mul_le_mul_of_nonneg_left hC3 hs0.le
  nlinarith [hC1, hC2, hC4]

/-- Step 4: `ricl T = T` on the relative interior `riSet n`, for `T` convex on the simplex,
with `T` finite and not `-infty` there. -/
theorem ricl_eq_on_riint (n : ℕ) (T : (Fin n → ℝ) → EReal) (hT : EpiConvexOn (simplex n) T)
    (hbot : ∀ γ ∈ riSet n, T γ ≠ ⊥) (hfin : ∀ γ ∈ riSet n, T γ ≠ ⊤)
    {x : Fin n → ℝ} (hx : x ∈ riSet n) :
    ricl (simplex n) T x = T x := by
  set g : (Fin n → ℝ) → ℝ := fun γ => (T γ).toReal with hgdef
  have hcoe : ∀ γ ∈ riSet n, T γ = ((g γ : ℝ) : EReal) := fun γ hγ =>
    (EReal.coe_toReal (hfin γ hγ) (hbot γ hγ)).symm
  have hg : ConvexOn ℝ (riSet n) g := by
    refine ⟨riSet_convex n, ?_⟩
    intro y hy z hz a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    have hb1 : b ≤ 1 := by linarith
    have hmix : (1 - b) • y + b • z ∈ riSet n := riSet_convex n hy hz ha hb hab
    have key := hT (riSet_subset n hy) (riSet_subset n hz) hb hb1 (hcoe y hy).le (hcoe z hz).le
    rw [hcoe _ hmix] at key
    have := EReal.coe_le_coe_iff.1 key
    simp only [smul_eq_mul]
    exact this
  have hgx : T x = ((g x : ℝ) : EReal) := hcoe x hx
  -- lower bound for every real c' < g x
  have hlow : ∀ c' : ℝ, c' < g x → ((c' : ℝ) : EReal) ≤ ricl (simplex n) T x := by
    intro c' hc'
    obtain ⟨m, hm0, hm1, hmx⟩ := exists_pos_lower n x hx
    set ε : ℝ := m / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hε1 : ε < 1 := by rw [hε]; linarith
    set r : ℝ := ε * m with hr
    have hr0 : 0 < r := mul_pos hε0 hm0
    have hrx : ∀ u, r < x u := fun u => by
      have := hmx u
      rw [hr, hε]
      nlinarith [mul_pos hm0 hm0]
    set M : ℝ := ∑ i, |g ((1 - ε) • x + ε • Pi.single i (1 : ℝ))| with hMdef
    have hM : ∀ w ∈ riSet n, (∀ u, x u - r ≤ w u) → g w ≤ M := by
      intro w hw hwr
      apply jensen_bound n g hg x hx ε hε0 hε1 w hw
      intro u
      have h1 : r ≤ ε * x u := by
        have := hmx u
        rw [hr]
        nlinarith
      nlinarith [hwr u]
    set δ : ℝ := g x - c' with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    set K : ℝ := |M - g x| + 1 with hK
    have hKpos : 0 < K := by rw [hK]; positivity
    set ρ : ℝ := r * min 1 (δ / K) with hρ
    have hminpos : 0 < min 1 (δ / K) := lt_min one_pos (div_pos hδpos hKpos)
    have hρ0 : 0 < ρ := mul_pos hr0 hminpos
    have hρr : ρ ≤ r := by
      rw [hρ]
      exact mul_le_of_le_one_right hr0.le (min_le_left _ _)
    have hρs : ρ / r ≤ δ / K := by
      rw [hρ, mul_div_cancel_left₀ _ hr0.ne']
      exact min_le_right _ _
    have hnhds : ∀ᶠ y in 𝓝 x, ∀ u, |y u - x u| < ρ := by
      rw [Filter.eventually_all]
      intro u
      have ht : Filter.Tendsto (fun y : Fin n → ℝ => |y u - x u|) (𝓝 x) (𝓝 0) := by
        have hc : Continuous (fun y : Fin n → ℝ => |y u - x u|) := by fun_prop
        have := hc.tendsto x
        simpa using this
      exact (tendsto_order.1 ht).2 ρ hρ0
    have hev : ∀ᶠ y in 𝓝[simplex n] x, (c' : EReal) ≤ T y := by
      apply eventually_nhdsWithin_iff.2
      filter_upwards [hnhds] with y hy hyS
      have hyR : y ∈ riSet n := by
        refine ⟨fun u => ?_, hyS.2⟩
        have h1 := (abs_lt.1 (hy u)).1
        have h2 := hrx u
        linarith
      have hloc := lower_bound_local n g hg x hx r M hr0 hrx hM y hyR ρ hρ0 hρr
        (fun u => (hy u).le)
      have hmul : (ρ / r) * (M - g x) ≤ δ := by
        calc (ρ / r) * (M - g x) ≤ (ρ / r) * |M - g x| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hρ0.le hr0.le)
          _ ≤ (δ / K) * |M - g x| := mul_le_mul_of_nonneg_right hρs (abs_nonneg _)
          _ ≤ (δ / K) * K := mul_le_mul_of_nonneg_left (by rw [hK]; linarith) (div_nonneg hδpos.le hKpos.le)
          _ = δ := div_mul_cancel₀ δ hKpos.ne'
      rw [hcoe y hyR]
      apply EReal.coe_le_coe_iff.2
      linarith
    unfold ricl
    exact le_liminf_of_le (by isBoundedDefault) hev
  rw [hgx]
  refine le_antisymm ?_ ?_
  · rw [← hgx]
    exact ricl_le_self (riSet_subset n hx)
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨c', hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    exact lt_of_lt_of_le hc1 (hlow c' (EReal.coe_lt_coe_iff.1 hc2))

end DeferredRI.Ricl

#print axioms DeferredRI.Ricl.ricl_le_simplex
#print axioms DeferredRI.Ricl.ricl_convex_simplex
#print axioms DeferredRI.Ricl.ricl_lsc_simplex
#print axioms DeferredRI.Ricl.ricl_eq_on_riint

