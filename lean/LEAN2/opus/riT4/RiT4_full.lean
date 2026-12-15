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
import Mathlib.Topology.Order.Lattice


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

-- ===== main development (copy of RiT4Main.lean) =====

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
