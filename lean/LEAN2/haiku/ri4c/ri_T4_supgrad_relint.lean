import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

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

end DeferredRI.RIT4c

#print axioms DeferredRI.RIT4c.supgrad_relint
#print axioms DeferredRI.RIT4c.supgrad_relint_euclid
