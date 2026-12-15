import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Algebra.Monoid
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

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

#print axioms DeferredRI.Closedness.Finite.exists_optimum_of_usc
#print axioms DeferredRI.Closedness.Finite.exists_optimum_of_lsc_hull

end DeferredRI.Closedness.Finite
