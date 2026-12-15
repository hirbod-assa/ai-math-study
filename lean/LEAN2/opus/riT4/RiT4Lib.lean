import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.EReal.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Filter.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Analysis.Convex.Join

/-! Library for ri:T4 (opus/riT4). Verbatim concatenation of lead-verified files:
haiku/ri4d/ricl_hull.lean, haiku/ri5/ri_T4_boundary.lean, haiku/ri5/ri_T4_exist.lean,
ri/ri_T4_general.lean (import lines merged, #print lines dropped), plus at the end a copy of
the two-action argument of ri_T4_general.lean with the relative interior replaced by an
abstract set I satisfying the open-segment property. -/

-- ===== begin copy of haiku/ri4d/ricl_hull.lean =====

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



-- ===== begin copy of haiku/ri5/ri_T4_boundary.lean =====

/-!
# ri:T4:supgrad-relint, the affine supergradient step at a RELATIVE interior point

## Label and statement in words

Label: `ri:T4:supgrad-relint`, the relative-interior form of the step used by the
document's Lemma `riP:sub` (APPROACH/proofs/ri.tex, "affine supergradient theta of
cav N at mu") in the proof of Theorem `ri:T4`(i). The claim needs the point mu to
lie in the RELATIVE interior of a convex set (for the simplex, the topological
interior is empty), so the topological version in `ri4b` does not cover it.

Standard statement (real-valued case). Let E be a finite-dimensional real normed
space, C a convex subset of E, and g : E -> R a real-valued function that is
concave on C. Let mu lie in the relative interior of C. Then there is an affine
function theta : E -> R, theta(x) = c + p(x) with c a real constant and p a
continuous linear functional, such that g(x) <= theta(x) for all x in C and
theta(mu) = g(mu).

Proved here as `DeferredRI.RIT4c.supgrad_relint` (general E) and
`DeferredRI.RIT4c.supgrad_relint_euclid` (E = R^m with the usual inner product,
theta(x) = c + <p, x>). The topological version is `supgrad_interior_top`, which is
the verbatim proof of `DeferredRI.RIT4.supgrad_interior` from
haiku/ri4b/ri_T4_supgrad.lean (copied here so this file is self-contained; the
ri4b file was not edited).

## Faithfulness of the Lean definitions against the standard definitions

* `intrinsicInterior ℝ C` (Mathlib, Analysis/Convex/Intrinsic.lean):
  defined as the image in E of the topological interior of `C` viewed as a subset
  of the affine span `affineSpan ℝ C` (with the subspace topology). This is the
  standard relative interior ri C = { x in C : there is eps > 0 with
  B(x, eps) intersected with aff C contained in C }. The two agree because the
  open subsets of aff C in the subspace topology are exactly O intersected with
  aff C for O open in E. This is the only point where the file relies on Mathlib's
  definition rather than the standard one; the proof uses it through
  `mem_intrinsicInterior` and `isOpen_induced_iff` only.
* `ConcaveOn ℝ C g` (Mathlib): C convex, and for x, y in C and a, b >= 0 with
  a + b = 1, a g(x) + b g(y) <= g(a x + b y). This is the standard definition of
  concavity on the set C. Used as a hypothesis, not defined here.
* `affineSpan ℝ C` (Mathlib): the smallest affine subspace containing C, the
  standard affine hull. Its direction `(affineSpan ℝ C).direction` is the standard
  linear subspace parallel to aff C.
* `FiniteDimensional ℝ E`: the standard finite-dimensional hypothesis.
* Conclusion `∃ p c, (∀ x ∈ C, g x ≤ c + p x) ∧ c + p μ = g μ` with
  `p : E →L[ℝ] ℝ` a continuous linear functional and `c : ℝ`. Since E is
  finite-dimensional every linear functional is continuous, so this is the general
  affine function theta(x) = c + p(x) on E.

## Differences from the standard (document) statement

1. Real-valued g. The document's N = N_T may take the value -infty on the boundary
   and is bounded above; the document applies this lemma to cav N. Here
   g : E -> R is real valued on all of E. This is the finite case only; the
   extended-value boundary extension is NOT proved in this file (see the report).
2. Concave g, not cav N. The lemma is proved for an arbitrary real valued function
   concave on C. The document's identification with cav N (concave, finite on
   the relative interior) is not in this file.
3. The ambient space is an arbitrary finite-dimensional real normed space E;
   the Euclidean corollary is the case E = EuclideanSpace ℝ (Fin m).
4. The conclusion is on E, not on the simplex coordinates; same content.

Nothing is weakened silently: the conclusion is the full supergradient inequality on
all of C, with equality at mu, for mu in the relative interior.

No placeholder proofs, no native-code tactics, no declared assumptions. The main
theorems were checked with `#print axioms` (see the report).

## Proof idea

1. Let A = aff C and F = A.direction (a finite-dimensional linear subspace).
   From mu in ri C, get an open O in E with mu in O and (A ∩ O) contained in C.
2. Let C' = { w in F : mu + w in C } and g'(w) = g(mu + w). Then C' is convex,
   g' is concave on C', and 0 is in the topological interior of C' in F
   (because mu + w lies in A ∩ O for w in F ∩ (O - mu)).
3. Apply the topological Version A (`supgrad_interior_top`) in the normed space F:
   get a continuous linear p' on F and c with g'(w) <= c + p'(w) on C' and
   c = g(mu).
4. Extend p' from F to a continuous linear p on E (Hahn-Banach,
   `exists_extension_norm_eq`). For x in C, x - mu lies in F, so
   g(x) <= c + p(x - mu). Put the constant c - p(mu); then theta(x) = c - p(mu) + p(x),
   and theta(mu) = c = g(mu).
-/

open Set

namespace DeferredRI.RIT4c

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Topological Version A (verbatim proof from ri4b `DeferredRI.RIT4.supgrad_interior`):
a concave real valued g on a convex C has an affine supergradient at a point mu in the
TOPOLOGICAL interior of C. Used below inside the affine hull. -/
theorem supgrad_interior_top [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) {g : E → ℝ} (hg : ConcaveOn ℝ C g)
    {μ : E} (hμ : μ ∈ interior C) :
    ∃ (p : E →L[ℝ] ℝ) (c : ℝ), (∀ x ∈ C, g x ≤ c + p x) ∧ c + p μ = g μ := by
  have hμC : μ ∈ C := interior_subset hμ
  have hgI : ContinuousOn g (interior C) := hg.continuousOn_interior
  -- the strict hypograph over the interior
  let A : Set (E × ℝ) := {q | q.1 ∈ interior C ∧ q.2 < g q.1}
  have hAconv : Convex ℝ A := by
    intro q hq r hr a b ha hb hab
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨hr1, hr2⟩ := hr
    refine ⟨hC.interior hq1 hr1 ha hb hab, ?_⟩
    have hcon := hg.2 (interior_subset hq1) (interior_subset hr1) ha hb hab
    simp only [smul_eq_mul] at hcon
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0
      subst hb1
      simp only [zero_mul, zero_add, one_mul, zero_smul, one_smul]
      exact hr2
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * q.2 < a * g q.1 := mul_lt_mul_of_pos_left hq2 hapos
      have h2 : b * r.2 ≤ b * g r.1 := mul_le_mul_of_nonneg_left hr2.le hb
      linarith
  have hAopen : IsOpen A := by
    have hS : IsOpen {q : E × ℝ | q.1 ∈ interior C} :=
      isOpen_interior.preimage continuous_fst
    have hF : ContinuousOn (fun q : E × ℝ => g q.1 - q.2) {q : E × ℝ | q.1 ∈ interior C} :=
      (hgI.comp continuousOn_fst (fun q hq => hq)).sub continuousOn_snd
    have key := hF.isOpen_inter_preimage hS (isOpen_Ioi (a := (0 : ℝ)))
    convert key using 1
    ext q
    simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, sub_pos]
  have hqA : (μ, g μ) ∉ A := fun h => lt_irrefl (g μ) h.2
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hAconv hAopen hqA
  -- split phi(x,t) = psi x + t * beta
  let ψ : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = φ (0, 1) := ⟨_, rfl⟩
  have hdec : ∀ x t, φ (x, t) = ψ x + t * β := by
    intro x t
    have hsplit : ((x, t) : E × ℝ) = (x, 0) + t • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    have hψ : ψ x = φ (x, 0) := rfl
    rw [hψ, hβdef, hsplit, map_add, map_smul, smul_eq_mul]
  have hβpos : 0 < β := by
    have h := hφ (μ, g μ - 1) ⟨hμ, by show g μ - 1 < g μ; linarith⟩
    rw [hdec μ (g μ - 1), hdec μ (g μ)] at h
    nlinarith
  have hβne : β ≠ 0 := hβpos.ne'
  have hinv : (1 / β) * β = 1 := one_div_mul_cancel hβne
  obtain ⟨p, hp⟩ : ∃ p : E →L[ℝ] ℝ, ∀ x, p x = -(1 / β) * ψ x :=
    ⟨(-(1 / β)) • ψ, fun x => by simp⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = g μ + (1 / β) * ψ μ := ⟨_, rfl⟩
  have hcm : c + p μ = g μ := by
    rw [hc, hp]
    ring
  -- inequality on the interior
  have hint : ∀ x ∈ interior C, g x ≤ c + p x := by
    intro x hx
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨t, ht1, ht2⟩ := exists_between hcon
    have hA' : (x, t) ∈ A := ⟨hx, ht2⟩
    have h := hφ (x, t) hA'
    rw [hdec x t, hdec μ (g μ)] at h
    have e : (c + p x) * β = g μ * β + ψ μ - ψ x := by
      rw [hc, hp]
      linear_combination (ψ μ - ψ x) * hinv
    have h2 : (c + p x) * β < t * β := mul_lt_mul_of_pos_right ht1 hβpos
    linarith
  refine ⟨p, c, ?_, hcm⟩
  intro x hx
  have hmid : (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • x ∈ interior C :=
    hC.combo_interior_closure_mem_interior hμ (subset_closure hx)
      (by norm_num) (by norm_num) (by norm_num)
  have hm := hint _ hmid
  have hcon := hg.2 hμC hx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hcon
  have hpm : c + p ((1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • x)
      = (1 / 2) * (c + p μ) + (1 / 2) * (c + p x) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  linarith

/-- Relative-interior version (general finite-dimensional real normed space).
Let C be convex and g : E → ℝ concave on C. If μ lies in the relative interior
`intrinsicInterior ℝ C`, there is an affine θ(x) = c + p x (p continuous linear,
c real) with g x ≤ θ x for all x ∈ C and θ μ = g μ. -/
theorem supgrad_relint [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) {g : E → ℝ} (hg : ConcaveOn ℝ C g)
    {μ : E} (hμ : μ ∈ intrinsicInterior ℝ C) :
    ∃ (p : E →L[ℝ] ℝ) (c : ℝ), (∀ x ∈ C, g x ≤ c + p x) ∧ c + p μ = g μ := by
  classical
  -- the affine hull A and its direction F (a submodule of E)
  set A : AffineSubspace ℝ E := affineSpan ℝ C with hAdef
  set F : Submodule ℝ E := A.direction with hFdef
  have hμC : μ ∈ C := intrinsicInterior_subset hμ
  have hμA : μ ∈ A := subset_affineSpan ℝ C hμC
  -- an open set O of E with A ∩ O ⊆ C and μ ∈ O
  obtain ⟨y, hy, hyμ⟩ := mem_intrinsicInterior.1 hμ
  obtain ⟨U, hUT, hUo, hyU⟩ := mem_interior.1 hy
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hUo
  have hkey : ∀ z ∈ A, z ∈ O → z ∈ C := by
    intro z hz hzO
    have hmem : (⟨z, hz⟩ : A) ∈ U := by
      rw [← hOU]
      exact hzO
    exact hUT hmem
  have hμO : μ ∈ O := by
    have : (y : E) ∈ O := by
      rw [← hOU] at hyU
      exact hyU
    rw [hyμ] at this
    exact this
  -- C' = the translate of C inside F, and g' the translated function
  set C' : Set F := (fun w : F => μ + (w : E)) ⁻¹' C with hC'def
  have hC' : Convex ℝ C' := by
    intro w1 hw1 w2 hw2 a b ha hb hab
    have hw1' : μ + (w1 : E) ∈ C := hw1
    have hw2' : μ + (w2 : E) ∈ C := hw2
    have e : μ + ((a • w1 + b • w2 : F) : E) = a • (μ + (w1 : E)) + b • (μ + (w2 : E)) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [Submodule.coe_add, Submodule.coe_smul]
      module
    show μ + ((a • w1 + b • w2 : F) : E) ∈ C
    rw [e]
    exact hC hw1' hw2' ha hb hab
  have hg' : ConcaveOn ℝ C' (fun w : F => g (μ + (w : E))) := by
    refine ⟨hC', fun w1 hw1 w2 hw2 a b ha hb hab => ?_⟩
    have hw1' : μ + (w1 : E) ∈ C := hw1
    have hw2' : μ + (w2 : E) ∈ C := hw2
    have e : μ + ((a • w1 + b • w2 : F) : E) = a • (μ + (w1 : E)) + b • (μ + (w2 : E)) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [Submodule.coe_add, Submodule.coe_smul]
      module
    have h := hg.2 hw1' hw2' ha hb hab
    dsimp only
    rw [e]
    simp only [smul_eq_mul] at h
    exact h
  -- 0 is in the topological interior of C' inside F
  have h0 : (0 : F) ∈ interior C' := by
    refine mem_interior.2 ⟨(fun w : F => μ + (w : E)) ⁻¹' O, ?_, ?_, ?_⟩
    · intro w hw
      have hwA : μ + (w : E) ∈ A := by
        have := AffineSubspace.vadd_mem_of_mem_direction w.2 hμA
        rw [vadd_eq_add, add_comm] at this
        exact this
      exact hkey (μ + (w : E)) hwA hw
    · exact hO.preimage (continuous_const.add continuous_subtype_val)
    · show μ + ((0 : F) : E) ∈ O
      simpa using hμO
  -- Version A inside the affine hull F
  obtain ⟨p', c, hle, heq⟩ := supgrad_interior_top hC' hg' h0
  have hcμ : c = g μ := by
    have h := heq
    simpa using h
  -- extend p' from F to E (Hahn-Banach)
  obtain ⟨p, hpext, -⟩ := exists_extension_norm_eq F p'
  refine ⟨p, c - p μ, ?_, ?_⟩
  · intro x hx
    have hxA : x ∈ A := subset_affineSpan ℝ C hx
    have hwF : x - μ ∈ F := AffineSubspace.vsub_mem_direction hxA hμA
    let w : F := ⟨x - μ, hwF⟩
    have hwmem : w ∈ C' := by
      show μ + (w : E) ∈ C
      have e : μ + (w : E) = x := by
        show μ + (x - μ) = x
        abel
      rw [e]
      exact hx
    have h1 : g (μ + (w : E)) ≤ c + p' w := hle w hwmem
    have e : μ + (w : E) = x := by
      show μ + (x - μ) = x
      abel
    rw [e] at h1
    have hpw : p' w = p x - p μ := by
      rw [← hpext w]
      show p (x - μ) = p x - p μ
      exact map_sub p x μ
    linarith
  · rw [sub_add_cancel]
    exact hcμ

/-- Relative-interior version for R^m with the usual inner product: a concave real
valued g on a convex C in R^m has, at a relative interior point μ, an affine
supergradient θ(x) = c + ⟪p, x⟫ with p in R^m. -/
theorem supgrad_relint_euclid {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))} (hC : Convex ℝ C)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ConcaveOn ℝ C g)
    {μ : EuclideanSpace ℝ (Fin m)} (hμ : μ ∈ intrinsicInterior ℝ C) :
    ∃ (p : EuclideanSpace ℝ (Fin m)) (c : ℝ),
      (∀ x ∈ C, g x ≤ c + inner ℝ p x) ∧ c + inner ℝ p μ = g μ := by
  obtain ⟨L, c, h1, h2⟩ := supgrad_relint hC hg hμ
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm L, c, ?_, ?_⟩
  · intro x hx
    rw [InnerProductSpace.toDual_symm_apply]
    exact h1 x hx
  · rw [InnerProductSpace.toDual_symm_apply]
    exact h2

/-!
## Extended-value boundary step (label `ri:T4:boundary-supgrad`)

Standing assumption (APPROACH/claims/ri.tex, Definitions, around line 175): the
generator is finite on the relative interior. In the Lean statements this is the
hypothesis `hfin`: the value is neither -infty nor +infty at every relative interior point.
Values on the boundary of C may be -infty or +infty (EReal). The convention for concavity
and convexity of EReal-valued functions is the hypograph/epigraph form, as in
`DeferredRI.Ricl.EpiConvexOn` (haiku/ri4d/ricl_hull.lean).

Proof route: (1) the relative interior of a convex set is convex; (2) the midpoint of a
relative interior point and a point of C is in the relative interior; (3) an open
neighbourhood O of mu with aff C intersected with O contained in ri C; (4) the affine
supergradient on ri C, via the topological Version A inside the affine hull (the proof of
`supgrad_relint` with C replaced by ri C); (5) extension to all of C by the midpoint
inequality. No hypothesis assumes (E), (C), (C*) or a supergradient conclusion.
-/

/-- The relative interior of a convex set is convex. -/
theorem relint_convex {C : Set E} (hC : Convex ℝ C) :
    Convex ℝ (intrinsicInterior ℝ C) := by
  intro x hx z hz a b ha hb hab
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by linarith
    rw [← ha0, hb1]
    simpa using hz
  · rcases eq_or_lt_of_le hb with hb0 | hb0
    · have ha1 : a = 1 := by linarith
      rw [← hb0, ha1]
      simpa using hx
    · exact Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hC hx
        (subset_intrinsicClosure (intrinsicInterior_subset hz))
        (show a • x + b • z ∈ openSegment ℝ x z from ⟨a, b, ha0, hb0, hab, rfl⟩)

/-- The midpoint of a relative interior point and a point of C is in the relative interior. -/
theorem relint_midpoint {C : Set E} (hC : Convex ℝ C) {μ x : E}
    (hμ : μ ∈ intrinsicInterior ℝ C) (hx : x ∈ C) :
    (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • x ∈ intrinsicInterior ℝ C :=
  Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hC hμ
    (subset_intrinsicClosure hx)
    (show (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • x ∈ openSegment ℝ μ x from
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩)

/-- An open set O around a relative interior point mu such that every point of aff C in O
lies in the relative interior of C. -/
theorem relint_nbhd {C : Set E} {μ : E} (hμ : μ ∈ intrinsicInterior ℝ C) :
    ∃ O : Set E, IsOpen O ∧ μ ∈ O ∧
      ∀ z ∈ affineSpan ℝ C, z ∈ O → z ∈ intrinsicInterior ℝ C := by
  obtain ⟨y, hy, hyμ⟩ := mem_intrinsicInterior.1 hμ
  obtain ⟨U, hUT, hUo, hyU⟩ := mem_interior.1 hy
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hUo
  refine ⟨O, hO, ?_, ?_⟩
  · have : (y : E) ∈ O := by
      rw [← hOU] at hyU
      exact hyU
    rw [hyμ] at this
    exact this
  · intro z hz hzO
    refine mem_intrinsicInterior.2 ⟨⟨z, hz⟩, ?_, rfl⟩
    refine mem_interior.2 ⟨U, hUT, hUo, ?_⟩
    rw [← hOU]
    exact hzO

/-- Affine supergradient on a set S inside C, at a point mu of S, given an open O with
aff C intersected with O contained in S. Proof as in `supgrad_relint`. -/
theorem supgrad_nbhd [FiniteDimensional ℝ E] {C S : Set E} (hSC : S ⊆ C)
    (hS : Convex ℝ S) {O : Set E} (hO : IsOpen O) {μ : E} (hμS : μ ∈ S) (hμO : μ ∈ O)
    (hkey : ∀ z ∈ affineSpan ℝ C, z ∈ O → z ∈ S) {g : E → ℝ} (hg : ConcaveOn ℝ S g) :
    ∃ (p : E →L[ℝ] ℝ) (c : ℝ), (∀ x ∈ S, g x ≤ c + p x) ∧ c + p μ = g μ := by
  classical
  set A : AffineSubspace ℝ E := affineSpan ℝ C with hAdef
  set F : Submodule ℝ E := A.direction with hFdef
  have hμC : μ ∈ C := hSC hμS
  have hμA : μ ∈ A := subset_affineSpan ℝ C hμC
  set C' : Set F := (fun w : F => μ + (w : E)) ⁻¹' S with hC'def
  have hC' : Convex ℝ C' := by
    intro w1 hw1 w2 hw2 a b ha hb hab
    have hw1' : μ + (w1 : E) ∈ S := hw1
    have hw2' : μ + (w2 : E) ∈ S := hw2
    have e : μ + ((a • w1 + b • w2 : F) : E) = a • (μ + (w1 : E)) + b • (μ + (w2 : E)) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [Submodule.coe_add, Submodule.coe_smul]
      module
    show μ + ((a • w1 + b • w2 : F) : E) ∈ S
    rw [e]
    exact hS hw1' hw2' ha hb hab
  have hg' : ConcaveOn ℝ C' (fun w : F => g (μ + (w : E))) := by
    refine ⟨hC', fun w1 hw1 w2 hw2 a b ha hb hab => ?_⟩
    have hw1' : μ + (w1 : E) ∈ S := hw1
    have hw2' : μ + (w2 : E) ∈ S := hw2
    have e : μ + ((a • w1 + b • w2 : F) : E) = a • (μ + (w1 : E)) + b • (μ + (w2 : E)) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [Submodule.coe_add, Submodule.coe_smul]
      module
    have h := hg.2 hw1' hw2' ha hb hab
    dsimp only
    rw [e]
    simp only [smul_eq_mul] at h
    exact h
  have h0 : (0 : F) ∈ interior C' := by
    refine mem_interior.2 ⟨(fun w : F => μ + (w : E)) ⁻¹' O, ?_, ?_, ?_⟩
    · intro w hw
      have hwA : μ + (w : E) ∈ A := by
        have := AffineSubspace.vadd_mem_of_mem_direction w.2 hμA
        rw [vadd_eq_add, add_comm] at this
        exact this
      exact hkey (μ + (w : E)) hwA hw
    · exact hO.preimage (continuous_const.add continuous_subtype_val)
    · show μ + ((0 : F) : E) ∈ O
      simpa using hμO
  obtain ⟨p', c, hle, heq⟩ := supgrad_interior_top hC' hg' h0
  have hcμ : c = g μ := by
    have h := heq
    simpa using h
  obtain ⟨p, hpext, -⟩ := exists_extension_norm_eq F p'
  refine ⟨p, c - p μ, ?_, ?_⟩
  · intro x hx
    have hxA : x ∈ A := subset_affineSpan ℝ C (hSC hx)
    have hwF : x - μ ∈ F := AffineSubspace.vsub_mem_direction hxA hμA
    let w : F := ⟨x - μ, hwF⟩
    have hwmem : w ∈ C' := by
      show μ + (w : E) ∈ S
      have e : μ + (w : E) = x := by
        show μ + (x - μ) = x
        abel
      rw [e]
      exact hx
    have h1 : g (μ + (w : E)) ≤ c + p' w := hle w hwmem
    have e : μ + (w : E) = x := by
      show μ + (x - μ) = x
      abel
    rw [e] at h1
    have hpw : p' w = p x - p μ := by
      rw [← hpext w]
      show p (x - μ) = p x - p μ
      exact map_sub p x μ
    linarith
  · rw [sub_add_cancel]
    exact hcμ

/-- Extended-value supergradient at a relative interior point. `g` is EReal valued, concave
in hypograph form on C, and finite on the relative interior of C (the standing assumption
that the generator is finite on the relative interior). Conclusion: an affine real function
theta = c + p with g <= theta on all of C (including boundary points where g may be -infty
or +infty) and equality at mu. -/
theorem supgrad_ext [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C) {g : E → EReal}
    (hconc : ∀ x ∈ C, ∀ z ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ α β : ℝ, (α : EReal) ≤ g x → (β : EReal) ≤ g z →
        ((a * α + b * β : ℝ) : EReal) ≤ g (a • x + b • z))
    (hfin : ∀ x ∈ intrinsicInterior ℝ C, g x ≠ ⊥ ∧ g x ≠ ⊤)
    {μ : E} (hμ : μ ∈ intrinsicInterior ℝ C) :
    ∃ (p : E →L[ℝ] ℝ) (c : ℝ), (∀ x ∈ C, g x ≤ ((c + p x : ℝ) : EReal)) ∧
      g μ = ((c + p μ : ℝ) : EReal) := by
  classical
  have hSC : intrinsicInterior ℝ C ⊆ C := intrinsicInterior_subset
  have hSconv : Convex ℝ (intrinsicInterior ℝ C) := relint_convex hC
  obtain ⟨f, hf⟩ : ∃ f : E → ℝ, ∀ x, f x = (g x).toReal := ⟨fun x => (g x).toReal, fun x => rfl⟩
  have hfe : ∀ x ∈ intrinsicInterior ℝ C, g x = ((f x : ℝ) : EReal) := by
    intro x hx
    rw [hf x]
    exact (EReal.coe_toReal (hfin x hx).2 (hfin x hx).1).symm
  have hfS : ConcaveOn ℝ (intrinsicInterior ℝ C) f := by
    refine ⟨hSconv, fun x hx z hz a b ha hb hab => ?_⟩
    have hcomb : a • x + b • z ∈ intrinsicInterior ℝ C := hSconv hx hz ha hb hab
    have h := hconc x (hSC hx) z (hSC hz) a b ha hb hab (f x) (f z)
      (le_of_eq (hfe x hx).symm) (le_of_eq (hfe z hz).symm)
    rw [hfe _ hcomb] at h
    simp only [smul_eq_mul]
    exact EReal.coe_le_coe_iff.1 h
  obtain ⟨O, hO, hμO, hkeyO⟩ := relint_nbhd hμ
  obtain ⟨p, c, hle, heq⟩ := supgrad_nbhd hSC hSconv hO hμ hμO hkeyO hfS
  have hμeq : g μ = ((c + p μ : ℝ) : EReal) := by
    rw [heq]
    exact hfe μ hμ
  refine ⟨p, c, ?_, hμeq⟩
  intro x hx
  have claim : ∀ r : ℝ, (r : EReal) ≤ g x → r ≤ c + p x := by
    intro r hr
    have hm : (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • x ∈ intrinsicInterior ℝ C :=
      relint_midpoint hC hμ hx
    have h := hconc μ (hSC hμ) x hx (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (f μ) r (le_of_eq (hfe μ hμ).symm) hr
    rw [hfe _ hm] at h
    have h2 := EReal.coe_le_coe_iff.1 h
    have hle' := hle _ hm
    have hpm : p ((1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • x) = (1 / 2 : ℝ) * p μ + (1 / 2 : ℝ) * p x := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hpm] at hle'
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
  have hr := claim r hr2.le
  have hr1' := EReal.coe_lt_coe_iff.1 hr1
  linarith

/-- Convex form (the document's subgradient convention): for `T : E -> EReal` convex in
epigraph form on C, finite on the relative interior of C, there is an affine
`ℓ = c + p` with `ℓ <= T` on all of C (EReal order) and `ℓ mu = T mu` at a relative interior
point mu. Obtained from `supgrad_ext` applied to `g = -T`. -/
theorem subgrad_ext_convex [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C) {T : E → EReal}
    (hconv : ∀ x ∈ C, ∀ z ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ α β : ℝ, T x ≤ (α : EReal) → T z ≤ (β : EReal) →
        T (a • x + b • z) ≤ ((a * α + b * β : ℝ) : EReal))
    (hfin : ∀ x ∈ intrinsicInterior ℝ C, T x ≠ ⊥ ∧ T x ≠ ⊤)
    {μ : E} (hμ : μ ∈ intrinsicInterior ℝ C) :
    ∃ (p : E →L[ℝ] ℝ) (c : ℝ), (∀ x ∈ C, ((c + p x : ℝ) : EReal) ≤ T x) ∧
      T μ = ((c + p μ : ℝ) : EReal) := by
  have hconc : ∀ x ∈ C, ∀ z ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ α β : ℝ, (α : EReal) ≤ -T x → (β : EReal) ≤ -T z →
        ((a * α + b * β : ℝ) : EReal) ≤ -T (a • x + b • z) := by
    intro x hx z hz a b ha hb hab α β hα hβ
    have hα' : T x ≤ ((-α : ℝ) : EReal) := by
      rw [EReal.coe_neg]
      exact EReal.le_neg.1 hα
    have hβ' : T z ≤ ((-β : ℝ) : EReal) := by
      rw [EReal.coe_neg]
      exact EReal.le_neg.1 hβ
    have h := hconv x hx z hz a b ha hb hab (-α) (-β) hα' hβ'
    rw [EReal.le_neg, ← EReal.coe_neg]
    refine le_trans h (EReal.coe_le_coe_iff.2 (le_of_eq ?_))
    ring
  have hfin' : ∀ x ∈ intrinsicInterior ℝ C, -T x ≠ ⊥ ∧ -T x ≠ ⊤ := by
    intro x hx
    constructor
    · intro h
      exact (hfin x hx).2 (by simpa using h)
    · intro h
      exact (hfin x hx).1 (by simpa using h)
  obtain ⟨p, c, hle, heq⟩ := supgrad_ext hC hconc hfin' hμ
  have e : ∀ q : E, ((-c + (-p) q : ℝ) : EReal) = -((c + p q : ℝ) : EReal) := by
    intro q
    rw [← EReal.coe_neg]
    congr 1
    rw [neg_apply]
    ring
  refine ⟨-p, -c, ?_, ?_⟩
  · intro x hx
    rw [e x]
    exact EReal.neg_le.1 (hle x hx)
  · calc T μ = -(-T μ) := (neg_neg _).symm
      _ = -((c + p μ : ℝ) : EReal) := by rw [heq]
      _ = ((-c + (-p) μ : ℝ) : EReal) := (e μ).symm

end DeferredRI.RIT4c


-- ===== begin copy of haiku/ri5/ri_T4_exist.lean =====

/-!
# ri:T4(i), the existence step: optimal policies exist for an upper semicontinuous net payoff

Label and statement (ri:T4(i), the step it uses). The document's Lemma
`riP:exist` (APPROACH/proofs/ri.tex, section "Closedness") says: if the
generator T is closed (lower semicontinuous), every decision problem has an
optimal policy with at most n+1 posteriors. Its proof takes the net payoff
N = g - T, which is upper semicontinuous on the compact simplex, and applies
Caratheodory's theorem and a limit of maximising sequences.

What is proved here (SPECIALISED, see "Differences"). For a finite-dimensional
real normed space E, a compact set K, a real-valued f that is upper
semicontinuous on K, and a point mu in the convex hull of K, the set of
achievable pairs (mean, value) has a largest value at mu:
  `exists_optimum_of_usc`:  there is v with (mu,v) in achievable K f and every
  w with (mu,w) in achievable K f satisfies w <= v.
Here achievable K f is the convex hull of the graph of f over K, exactly as in
`DeferredRI.Closedness.General.achievable` (copied, not edited).

Faithfulness of the Lean definitions against the document:
* `achievable D f`: the document's "value of a policy" uses finite-support
  policies (posteriors in D, weights >= 0 summing to 1, mean mu, value
  sum of w * f). The graph convex hull is the set of (mean, value) pairs of
  such policies; it is the same object as in ri_T4_general.lean.
* `f` plays the role of N = g - T, the net payoff. The document requires N
  upper semicontinuous, which follows from g continuous and T lower
  semicontinuous. HERE f is an arbitrary real valued function with
  `UpperSemicontinuousOn f K`; the lower semicontinuity of the hull and the
  continuity of g are NOT proved here (they are inputs of the caller).
* `K`: the document's simplex Delta is a compact convex subset of R^n. Here K
  is any compact set in a finite-dimensional E; convexity is not used in
  the existence statement (the hull does the convexifying).
* The Caratheodory bound: the document's "at most n+1 posteriors" (n states,
  simplex of dimension n-1, graph in dimension n) corresponds here to
  finrank E + 2 for the graph of f in E x R. The bound is used only to make
  the representation set compact; the existence conclusion does not depend
  on its exact value.

Differences from the document (all narrowing, none weakening the conclusion):
1. Real valued f on K (the document allows values in [-infty, infty), since
   T may be +infty). This is the specialisation to finite values.
2. Finite-dimensional E, not the simplex; compactness of K is assumed.
3. No maximising-sequence argument: the maximum of a usc function over the
   compact set of representations is taken directly (equivalent).
4. The lower semicontinuity of the hull, the affine supergradient of
   cav N (document's Lemma riP:sub) and the contact argument are NOT in this
   file; they remain assumed in ri_T4_general.lean.

Contains no placeholder proofs, no native-code tactics and no declared assumptions or unproved constants
declarations (checked by grep; see the progress note).
-/

namespace DeferredRI.Closedness.Finite

open Set Filter Topology
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- (mean, value) pairs of finite-support policies on `D` with payoff `f`.
Copy of `DeferredRI.Closedness.General.achievable`. -/
def achievable (D : Set E) (f : E → ℝ) : Set (E × ℝ) :=
  convexHull ℝ ((fun x => (x, f x)) '' D)

private theorem achievable_of_sum {I : Type} [Fintype I] {D : Set E} {f : E → ℝ}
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

/-- Caratheodory bound: an affinely independent family in P has at most
finrank P + 1 members. -/
private theorem card_le_of_affInd {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {I : Type} [Fintype I] {z : I → P}
    (h : AffineIndependent ℝ z) : Fintype.card I ≤ Module.finrank ℝ P + 1 := by
  have h1 := h.card_le_finrank_succ
  have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ P :=
    Submodule.finrank_le _
  omega

/-- Every achievable pair is a finite-support policy with at most
finrank E + 2 posteriors, with positive weights. -/
private theorem achievable_bounded [FiniteDimensional ℝ E] {D : Set E} {f : E → ℝ}
    {μ : E} {v : ℝ} (h : (μ, v) ∈ achievable D f) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (x : I → E),
      Fintype.card I ≤ Module.finrank ℝ E + 2 ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, x i ∈ D) ∧ (∑ i, w i • x i) = μ ∧ ∑ i, w i * f (x i) = v := by
  obtain ⟨ι, inst, z, w, hz, hai, hw, hsum, hpair⟩ :=
    eq_pos_convex_span_of_mem_convexHull h
  have hz' (i : ι) : (z i).1 ∈ D ∧ (z i).2 = f (z i).1 := by
    obtain ⟨p, hp, he⟩ := hz (mem_range_self i)
    rw [← he]
    exact ⟨hp, rfl⟩
  have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 2 := by
    have := card_le_of_affInd hai
    rw [Module.finrank_prod, Module.finrank_self] at this
    omega
  refine ⟨ι, inst, w, fun i => (z i).1, hcard, hw, hsum, fun i => (hz' i).1, ?_, ?_⟩
  · have hh := congrArg (LinearMap.fst ℝ E ℝ) hpair
    rw [map_sum] at hh
    exact hh
  · have hh := congrArg (LinearMap.snd ℝ E ℝ) hpair
    rw [map_sum] at hh
    change (∑ i, w i * (z i).2) = v at hh
    simpa only [show ∀ i, (z i).2 = f (z i).1 from fun i => (hz' i).2] using hh

/-- Re-indexing a policy with at most `k` posteriors into exactly `k` slots,
padding with zero weights. The new weights and points are obtained from an
injection `e : I ↪ Fin k`. -/
private theorem pad {I : Type} [Fintype I] {k : ℕ} (K : Set E) (f : E → ℝ)
    (hk : Fintype.card I ≤ k) (w : I → ℝ) (x : I → E) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hx : ∀ i, x i ∈ K) :
    ∃ (u : Fin k → ℝ) (y : Fin k → E), (∀ j, 0 ≤ u j) ∧ (∑ j, u j = 1) ∧
      (∀ j, y j ∈ K) ∧ (∑ j, u j • y j = ∑ i, w i • x i) ∧
      (∑ j, u j * f (y j) = ∑ i, w i * f (x i)) := by
  have hne : Nonempty I := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    simp at hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin k)
    (by simpa using hk)
  let inv : Fin k → I := Function.invFun e
  let u : Fin k → ℝ := fun j => ∑ i, if e i = j then w i else 0
  let y : Fin k → E := fun j => x (inv j)
  have hleft : ∀ i, inv (e i) = i := fun i => Function.leftInverse_invFun e.injective i
  have key {M : Type} [AddCommMonoid M] [Module ℝ M] (φ : Fin k → M) :
      ∑ j, u j • φ j = ∑ i, w i • φ (e i) := by
    simp only [u, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  refine ⟨u, y, ?_, ?_, fun j => hx _, ?_, ?_⟩
  · intro j
    exact Finset.sum_nonneg fun i _ => by
      by_cases h : e i = j <;> simp [h, hw i]
  · have := key (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at this
    rw [this]
    simpa using hs
  · refine (key y).trans (Finset.sum_congr rfl fun i _ => ?_)
    simp [y, hleft]
  · have := key (fun j => f (y j))
    simp only [smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by simp [y, hleft]

/-- Composition of a usc function with a map continuous within `S` and
sending `S` into `K`. -/
private theorem usc_comp_within {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {S : Set α} {K : Set β} {a : α} {g : β → ℝ} {φ : α → β}
    (hg : UpperSemicontinuousWithinAt g K (φ a)) (hφ : ContinuousWithinAt φ S a)
    (hmap : ∀ p ∈ S, φ p ∈ K) :
    UpperSemicontinuousWithinAt (fun p => g (φ p)) S a := by
  rw [upperSemicontinuousWithinAt_iff] at hg ⊢
  intro y hy
  exact (hφ.tendsto_nhdsWithin hmap).eventually (hg y hy)

/-- Product of a usc function with a continuous nonnegative weight is usc,
with no bound needed, since the value at the base point is finite. -/
private theorem usc_mul_within {α : Type} [TopologicalSpace α] {S : Set α} {a : α}
    (ha : a ∈ S) {f w : α → ℝ} (hf : UpperSemicontinuousWithinAt f S a)
    (hw : ContinuousWithinAt w S a) (hw0 : ∀ p ∈ S, 0 ≤ w p) :
    UpperSemicontinuousWithinAt (fun p => w p * f p) S a := by
  intro y hy
  have hy' : w a * f a < y := hy
  have hw0nn : 0 ≤ w a := hw0 a ha
  set c := f a with hc
  set w0 := w a with hw0a
  have hgap : 0 < y - w0 * c := by linarith
  set δ := (y - w0 * c) / (2 * (w0 + 1)) with hδ
  have hden : 0 < 2 * (w0 + 1) := by linarith
  have hδpos : 0 < δ := div_pos hgap hden
  have hδeq : δ * (2 * (w0 + 1)) = y - w0 * c := by
    rw [hδ]
    exact div_mul_cancel₀ _ hden.ne'
  have hlt : w0 * (c + δ) < y := by nlinarith [mul_nonneg hw0nn hδpos.le]
  have h1 : ∀ᶠ p in 𝓝[S] a, f p < c + δ :=
    (upperSemicontinuousWithinAt_iff.1 hf) (c + δ) (by linarith)
  have hcont : ContinuousWithinAt (fun p => w p * (c + δ)) S a := hw.mul_const _
  have h2 : ∀ᶠ p in 𝓝[S] a, w p * (c + δ) < y :=
    hcont.tendsto.eventually (gt_mem_nhds hlt)
  have h3 : ∀ᶠ p in 𝓝[S] a, 0 ≤ w p := eventually_nhdsWithin_of_forall hw0
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  calc w p * f p ≤ w p * (c + δ) := mul_le_mul_of_nonneg_left hp1.le hp3
    _ < y := hp2

/-- The compact set of representations: `k` points in `K` with a probability
vector of weights and mean `μ`. -/
def Rep (K : Set E) (k : ℕ) (μ : E) :
    Set ((Fin k → E) × (Fin k → ℝ)) :=
  ((Set.univ.pi fun _ : Fin k => K) ×ˢ stdSimplex ℝ (Fin k)) ∩
    {p | ∑ j, p.2 j • p.1 j = μ}

private theorem mem_Rep {K : Set E} {k : ℕ} {μ : E} {p : (Fin k → E) × (Fin k → ℝ)} :
    p ∈ Rep K k μ ↔ (∀ j, p.1 j ∈ K) ∧ (∀ j, 0 ≤ p.2 j) ∧ (∑ j, p.2 j = 1) ∧
      (∑ j, p.2 j • p.1 j = μ) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun j => h1 j (Set.mem_univ j), h2.1, h2.2, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨fun j _ => h1 j, ⟨h2, h3⟩⟩, h4⟩

private theorem rep_compact [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    (k : ℕ) (μ : E) : IsCompact (Rep K k μ) := by
  apply IsCompact.inter_right ((isCompact_univ_pi fun _ => hK).prod
    (isCompact_stdSimplex ℝ (Fin k)))
  exact isClosed_eq (by fun_prop) continuous_const

/-- Upper semicontinuity of the weighted payoff on the representations. -/
private theorem rep_usc {K : Set E} {f : E → ℝ} (hf : UpperSemicontinuousOn f K)
    {k : ℕ} {μ : E} :
    UpperSemicontinuousOn (fun p : (Fin k → E) × (Fin k → ℝ) => ∑ j, p.2 j * f (p.1 j))
      (Rep K k μ) := by
  intro p0 hp0
  have hm := mem_Rep.1 hp0
  refine upperSemicontinuousWithinAt_sum (fun j _ => ?_)
  have hfj : UpperSemicontinuousWithinAt (fun p : (Fin k → E) × (Fin k → ℝ) => f (p.1 j))
      (Rep K k μ) p0 :=
    usc_comp_within (hf (p0.1 j) (hm.1 j))
      (((continuous_apply j).comp continuous_fst).continuousWithinAt)
      (fun p hp => (mem_Rep.1 hp).1 j)
  exact usc_mul_within hp0 hfj
    (((continuous_apply j).comp continuous_snd).continuousWithinAt)
    (fun p hp => (mem_Rep.1 hp).2.1 j)

/-- Main theorem (ri:T4(i) existence step, specialised). -/
theorem exists_optimum_of_usc [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : UpperSemicontinuousOn f K) {μ : E} (hμ : μ ∈ convexHull ℝ K) :
    ∃ v, (μ, v) ∈ achievable K f ∧ ∀ w, (μ, w) ∈ achievable K f → w ≤ v := by
  set k := Module.finrank ℝ E + 2 with hkdef
  have hne : (Rep K k μ).Nonempty := by
    obtain ⟨ι, inst, z, w, hz, hai, hw, hsum, hpair⟩ :=
      eq_pos_convex_span_of_mem_convexHull hμ
    have hcard : Fintype.card ι ≤ k := by
      have := card_le_of_affInd hai
      omega
    obtain ⟨u, y, h1, h2, h3, h4, -⟩ :=
      pad K f hcard w z (fun i => (hw i).le) hsum (fun i => hz (mem_range_self i))
    exact ⟨(y, u), mem_Rep.2 ⟨h3, h1, h2, h4.trans hpair⟩⟩
  obtain ⟨p, hpR, hmax⟩ :=
    (rep_usc hf (k := k) (μ := μ)).exists_isMaxOn hne (rep_compact hK k μ)
  refine ⟨∑ j, p.2 j * f (p.1 j), ?_, ?_⟩
  · have hm := mem_Rep.1 hpR
    have := achievable_of_sum (f := f) p.2 p.1 (fun j => hm.2.1 j) hm.2.2.1
      (fun j => hm.1 j)
    rwa [hm.2.2.2] at this
  · intro w hw
    obtain ⟨I, inst, wt, x, hcard, hpos, hsum, hx, hmean, hval⟩ :=
      achievable_bounded hw
    obtain ⟨u, y, h1, h2, h3, h4, h5⟩ :=
      pad K f hcard wt x (fun i => (hpos i).le) hsum hx
    have hyR : (y, u) ∈ Rep K k μ := mem_Rep.2 ⟨h3, h1, h2, h4.trans hmean⟩
    calc w = ∑ i, wt i * f (x i) := hval.symm
      _ = ∑ j, u j * f (y j) := h5.symm
      _ ≤ ∑ j, p.2 j * f (p.1 j) := isMaxOn_iff.1 hmax (y, u) hyR

/-- The input `hopt` of `closed_hull_contact_transfer` (ri_T4_general.lean),
with the net payoff `g - barT` where `barT` is lower semicontinuous on `K`
and `g` is continuous on `K`. In the document `barT` is the hull `ricl T` of
the generator and `K` the simplex; the lower semicontinuity of the hull is
an input here, not proved. -/
theorem exists_optimum_of_lsc_hull [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {g barT : E → ℝ} (hg : ContinuousOn g K) (hbar : LowerSemicontinuousOn barT K)
    {μ : E} (hμ : μ ∈ convexHull ℝ K) :
    ∃ v, (μ, v) ∈ achievable K (fun x => g x - barT x) ∧
      ∀ w, (μ, w) ∈ achievable K (fun x => g x - barT x) → w ≤ v := by
  have hu : UpperSemicontinuousOn (fun x => g x - barT x) K := by
    have h1 : UpperSemicontinuousOn g K := hg.upperSemicontinuousOn
    have h2 : UpperSemicontinuousOn (fun x => -barT x) K := hbar.neg
    simpa only [sub_eq_add_neg] using h1.add h2
  exact exists_optimum_of_usc hK hu hμ


end DeferredRI.Closedness.Finite

-- ===== begin copy of ri/ri_T4_general.lean =====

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


end DeferredRI.Closedness.General

-- ===== copy of the two-action argument of ri/ri_T4_general.lean, relative interior
-- replaced by an abstract set I with the open-segment property hI =====

namespace DeferredRI.Closedness.GeneralI


universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem affine_sum {I : Type*} [Fintype I] (l : E →ᵃ[ℝ] ℝ)
    (w : I → ℝ) (x : I → E) (hw : ∑ i, w i = 1) :
    l (∑ i, w i • x i) = ∑ i, w i * l (x i) := by
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hw, Function.comp_apply,
    smul_eq_mul] using Finset.univ.map_affineCombination x w hw l

private theorem achievable_of_sum {I : Type*} [Fintype I] {D : Set E} {f : E → ℝ}
    (w : I → ℝ) (x : I → E) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ D) :
    (∑ i, w i • x i, ∑ i, w i * f (x i)) ∈ DeferredRI.Closedness.General.achievable D f := by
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
    (h : (μ, v) ∈ DeferredRI.Closedness.General.achievable D f) :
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

private theorem combo_interior {C I : Set E}
    (hI : ∀ x ∈ I, ∀ y ∈ C, ∀ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap x y t ∈ I)
    {x y : E} (hx : x ∈ I) (hy : y ∈ C)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    AffineMap.lineMap x y t ∈ I :=
  hI x hx y hy t ht

private theorem boundary_midpoint_excluded {C Z I : Set E} {x₀ y : E}
    (hI : ∀ x ∈ I, ∀ y ∈ C, ∀ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap x y t ∈ I)
    (hC : Convex ℝ C) (hZ : Convex ℝ Z) (hZC : Z ⊆ C)
    (hy : y ∈ I) (hx₀ : x₀ ∈ C)
    (hx : x₀ ∉ I) (hxZ : x₀ ∉ Z)
    (hZI : ∀ z ∈ Z, z ∉ I) :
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
    exact hx (he ▸ combo_interior hI hy (hZC hz) ⟨mul_pos (by norm_num) hb', by linarith⟩)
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
    exact hZI z hz (he ▸ combo_interior hI hy hx₀
      ⟨by positivity, (div_lt_one hb').mpr hgt⟩)

/-- The zero contacts of a two-action menu cannot carry the midpoint prior
when its non-interior contact set misses the boundary point. Under the radial
recovery hypothesis, the midpoint problem therefore has no optimum. -/
theorem boundary_menu_no_optimum {C D Z I : Set E} {x₀ y : E} {net : E → ℝ}
    (hI : ∀ x ∈ I, ∀ y ∈ C, ∀ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap x y t ∈ I)
    (hC : Convex ℝ C) (hZ : Convex ℝ Z) (hZC : Z ⊆ C)
    (hy : y ∈ I) (hx₀ : x₀ ∈ C) (hx : x₀ ∉ I)
    (hxZ : x₀ ∉ Z) (hZI : ∀ z ∈ Z, z ∉ I)
    (hID : I ⊆ D)
    (hbound : ∀ x ∈ D, net x ≤ 0) (hy0 : net y = 0)
    (hcontact : ∀ x ∈ D, net x = 0 → x ∈ insert y Z)
    (hrecover : ∀ r < 0, ∃ t ∈ Ioo (0 : ℝ) (1 / 2), r < net (AffineMap.lineMap x₀ y t)) :
    let μ := AffineMap.lineMap y x₀ (1 / 2 : ℝ)
    IsLUB {v | (μ, v) ∈ DeferredRI.Closedness.General.achievable D net} 0 ∧
      (μ, 0) ∉ DeferredRI.Closedness.General.achievable D net := by
  intro μ
  have hvle {v : ℝ} (hv : (μ, v) ∈ DeferredRI.Closedness.General.achievable D net) : v ≤ 0 :=
    DeferredRI.Closedness.General.affine_bound (AffineMap.const ℝ E 0) hbound hv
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
      exact hID (combo_interior hI hy hx₀ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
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
    have hz : (μ, w * net x) ∈ DeferredRI.Closedness.General.achievable D net := by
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
    exact boundary_midpoint_excluded hI hC hZ hZC hy hx₀ hx hxZ hZI hμ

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
theorem failed_hull_contact_no_optimum {C D B I : Set E} {T barT : E → ℝ}
    (hI : ∀ x ∈ I, ∀ y ∈ C, ∀ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap x y t ∈ I)
    {x₀ y : E} {la lb : E →ᵃ[ℝ] ℝ}
    (hC : Convex ℝ C) (hT : StrictConvexOn ℝ D T) (hbar : ConvexOn ℝ B barT)
    (hDB : D ⊆ B) (hBC : B ⊆ C) (hID : I ⊆ D)
    (hminor : ∀ x ∈ D, barT x ≤ T x)
    (hagree : ∀ x ∈ I, T x = barT x)
    (ha : DeferredRI.Closedness.General.SubgradientOn B barT la x₀) (hb : DeferredRI.Closedness.General.SubgradientOn B barT lb y)
    (hy : y ∈ I) (hfail : x₀ ∉ D ∨ la x₀ < T x₀) :
    let prior := AffineMap.lineMap y x₀ (1 / 2 : ℝ)
    let net := fun x => max (la x) (lb x) - T x
    IsLUB {v | (prior, v) ∈ DeferredRI.Closedness.General.achievable D net} 0 ∧
      (prior, 0) ∉ DeferredRI.Closedness.General.achievable D net := by
  let Z := {x ∈ D | T x = la x}
  have ham (x : E) (hx : x ∈ D) : la x ≤ T x := (ha.2.1 _ (hDB hx)).trans (hminor _ hx)
  have hbm (x : E) (hx : x ∈ D) : lb x ≤ T x := (hb.2.1 _ (hDB hx)).trans (hminor _ hx)
  have hxZ : x₀ ∉ Z := by
    rintro ⟨hxD, hxE⟩
    exact hfail.elim (fun h => h hxD) (fun h => h.ne hxE.symm)
  have hxI : x₀ ∉ I := fun hx =>
    hxZ ⟨hID hx, (hagree _ hx).trans ha.2.2.symm⟩
  have hZI (z : E) (hz : z ∈ Z) : z ∉ I := by
    intro hzI
    let m := AffineMap.lineMap z x₀ (1 / 2 : ℝ)
    have hmI : m ∈ I :=
      combo_interior hI hzI (hBC ha.1) (by norm_num)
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
    have hpI : p ∈ I := by
      have he : p = AffineMap.lineMap y x₀ (1 - t) := by
        dsimp [p]
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
        simp [add_comm]
      rw [he]
      exact combo_interior hI hy (hBC ha.1) ⟨by linarith [ht.2], by linarith [ht.1]⟩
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
  exact boundary_menu_no_optimum hI hC (contact_convex hT.convexOn ham)
    (fun _ hx => hBC (hDB hx.1)) hy (hBC ha.1) hxI hxZ hZI hID hbound hy0 hcontact hrecover


end DeferredRI.Closedness.GeneralI
