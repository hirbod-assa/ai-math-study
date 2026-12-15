import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# ri:T4, the affine supergradient step (Version A)

## Label and statement in words

Label: `ri:T4:supgrad`, the step used by the document's Lemma `riP:sub`
(APPROACH/proofs/ri.tex, "affine supergradient theta of cav N at mu") in the
proof of Theorem `ri:T4`(i).

Standard statement. Let C be a convex set and g a real-valued function that is
concave on C. Let mu lie in the interior of C. Then there is an affine function
theta with theta >= g on C and theta(mu) = g(mu).

Version A (proved here, `supgrad_interior`, `supgrad_euclid`): the same
statement for a finite-dimensional real normed space E (in particular R^m),
with theta(x) = c + p x for a continuous linear p : E -> R, and with
"interior" the topological interior of C in E. For R^m with the usual inner
product (`supgrad_euclid`), p is a vector and theta(x) = c + <p, x>.

## Faithfulness of the Lean definitions against the standard definitions

* `ConcaveOn R C g` (Mathlib): C convex, and for x, y in C and a, b >= 0 with
  a + b = 1, a g(x) + b g(y) <= g(a x + b y). This is the standard definition
  of concavity on the set C. Used as a hypothesis, not defined here.
* `interior C` (Mathlib): the topological interior of C in E. The document's
  Lemma riP:sub uses the RELATIVE interior of the simplex. See Differences.
* "g finite on C": g : E -> R is real valued everywhere, so finiteness is built
  in. The document's N takes values in [-infty, M]; see Differences.
* "theta affine with theta >= g on C and theta(mu) = g(mu)": the conclusion
  `exists p c, (forall x in C, g x <= c + p x) and c + p mu = g mu`, with p a
  continuous linear map E ->L[R] R (every linear map on a finite-dimensional
  space is continuous, so this is the general affine function) and c a real
  constant. theta(x) = c + p x. The Euclidean corollary states the same with
  p a vector and the inner product `inner ℝ p x`.
* `FiniteDimensional ℝ E`: the standard finite-dimensional hypothesis (used
  for continuity of a concave function on the interior of its domain).

## Differences from the standard (document) statement

1. Interior versus relative interior. The document needs mu in the RELATIVE
   interior of C (the simplex in R^n has empty interior, so the document's use
   is with the relative interior). Version A proves it only for the topological
   interior of C in E. Hence Version A does NOT by itself cover the simplex
   case of the claim. The relative-interior version is not proved here.
2. Real-valued g. The document's N = N_T may take the value -infty and is
   bounded above. Here g : E -> R is real valued (finite on all of E, in
   particular on C). This is the finite case.
3. Concave g, not cav N. The lemma is proved for an arbitrary real valued
   function concave on C. The document applies it to cav N (the concave
   envelope), which is concave and finite on the relative interior; that
   identification is not in this file.
4. The conclusion gives an affine function on E (E finite-dimensional) rather
   than on the simplex coordinates; same content.

Nothing is weakened silently: the conclusion is the full supergradient
inequality on all of C with equality at mu, for a general finite-dimensional E.

No placeholder proofs, no native-code tactics, no declared assumptions.
Checked with `#print axioms` (see the report).

## Proof idea

1. The strict hypograph A = {(x,t) : x in int C, t < g x} is convex (concavity
   of g) and open (continuity of g on int C, which Mathlib gives for a concave
   function on a finite-dimensional space).
2. (mu, g mu) is not in A. Separation (`geometric_hahn_banach_open_point`) gives
   a continuous linear phi on E x R with phi(a) < phi(mu, g mu) on A.
3. Write phi(x,t) = psi x + beta t. Testing at (mu, g mu - 1) gives beta > 0.
   Set p = -(1/beta) psi and c = g mu + (1/beta) psi mu. Then c + p mu = g mu,
   and the separation gives g x <= c + p x for x in int C.
4. For x in C, the midpoint m = (mu + x)/2 is in int C (mu interior, x in the
   closure). Concavity gives (g mu + g x)/2 <= g m <= c + p m = (g mu + (c + p x))/2,
   so g x <= c + p x.
-/

open Set

namespace DeferredRI.RIT4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Version A (general finite-dimensional real normed space): a concave real
valued g on a convex C has an affine supergradient at an interior point mu,
i.e. c and a continuous linear p with g x <= c + p x on C and c + p mu = g mu. -/
theorem supgrad_interior [FiniteDimensional ℝ E]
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

/-- Version A for R^m with the usual inner product: a concave real valued g on
a convex C in R^m has an affine supergradient at an interior point mu,
theta(x) = c + <p, x> with p in R^m. -/
theorem supgrad_euclid {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))} (hC : Convex ℝ C)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ConcaveOn ℝ C g)
    {μ : EuclideanSpace ℝ (Fin m)} (hμ : μ ∈ interior C) :
    ∃ (p : EuclideanSpace ℝ (Fin m)) (c : ℝ),
      (∀ x ∈ C, g x ≤ c + inner ℝ p x) ∧ c + inner ℝ p μ = g μ := by
  obtain ⟨L, c, h1, h2⟩ := supgrad_interior hC hg hμ
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm L, c, ?_, ?_⟩
  · intro x hx
    rw [InnerProductSpace.toDual_symm_apply]
    exact h1 x hx
  · rw [InnerProductSpace.toDual_symm_apply]
    exact h2

end DeferredRI.RIT4

#print axioms DeferredRI.RIT4.supgrad_interior
#print axioms DeferredRI.RIT4.supgrad_euclid
