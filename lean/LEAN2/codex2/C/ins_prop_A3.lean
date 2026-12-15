/-
ins:prop:A3 (gradient rule without affinity), partial: convexity and the sufficiency half.

(a) Claim.  f concave, (X,Y) of finite support.  J is convex in the cession increments, and a MIF is
optimal iff there is a probability vector Q in the convex hull of the Choquet weight vectors of the
orderings that sort the optimal retained loss decreasingly with m_Q(t) = (1+ρ)g(S_X(t)) - E_Q[Y 1{X ≥ t}]
≤ 0 where the cession is full, ≥ 0 where it is zero, = 0 at interior increments.  For any f the exact
global minimum is attained at a vertex of the arrangement of tie hyperplanes.

(b) Lean objects.  Atoms `Fin n` with law ν (finite support: the law of (X,Y) is all that matters, as in
insthmA1A2.lean), losses ξ a, recoveries y a.  Cession increments d j ∈ [0, D j] on the segments j : Fin L
with upper endpoint x j (the box `box D`); retained loss Z(d) a = ξ a - y a Σ_{j : x j ≤ ξ a} d j.
`InsA.rho ν f M Z = ∫_0^M f(P(Z>s)) ds` = ρ_f(Z) (Z ∈ [0,M]); premium (1+ρ) Σ_j g(S_j) d_j with
S_j = P(X ≥ x_j) = Σ_{a : x j ≤ ξ a} ν{a} (the premium ∫ g(S_X(t)) h(t) dt on a segment where S_X is
constant).  `InsA.wts ν f σ k` is the Choquet weight of the k-th atom of the ordering σ; the weight
vector of σ as a function of the atoms is a ↦ wts σ (σ⁻¹ a).  Q = Σ_σ λ_σ w^σ with λ a probability
vector supported on orderings that sort Z(d*) decreasingly.

(c) Proved: `J_convex` (J convex on the box) and `A3_suff` (the stated condition implies optimality over
the box).  Differences: the problem is posed in the increments d (the document's proof works there;
the map from MIFs to increments is not formalised); that Z(d) ∈ [0,M] on the box is a hypothesis
(`hZ`, true in the document's setting because the increments up to ξ_a sum to at most ξ_a).
NOT done: the necessity half ("only if": needs the subdifferential of ρ_f, i.e. LP duality) and the
vertex statement for arbitrary f.
-/
import insthmA1A2

open MeasureTheory Set Finset
namespace InsA3
open InsA

variable {n L : ℕ} (ν : Measure (Fin n)) [IsProbabilityMeasure ν]

def box (D : Fin L → ℝ) : Set (Fin L → ℝ) := {d | ∀ j, 0 ≤ d j ∧ d j ≤ D j}

noncomputable def Zd (ξ y : Fin n → ℝ) (x : Fin L → ℝ) (d : Fin L → ℝ) (a : Fin n) : ℝ :=
  ξ a - y a * ∑ j, (if x j ≤ ξ a then d j else 0)

noncomputable def Sx (ξ : Fin n → ℝ) (x : Fin L → ℝ) (j : Fin L) : ℝ :=
  ∑ a, (if x j ≤ ξ a then ν.real {a} else 0)

noncomputable def Jd (f g : Dist) (ρ M : ℝ) (ξ y : Fin n → ℝ) (x : Fin L → ℝ) (d : Fin L → ℝ) : ℝ :=
  rho ν f M (Zd ξ y x d) + (1 + ρ) * ∑ j, g.φ (Sx ν ξ x j) * d j

/-- the weight vector of the ordering σ, as a function of the atoms -/
noncomputable def wvec (f : Dist) (σ : Equiv.Perm (Fin n)) (a : Fin n) : ℝ := wts ν f.φ σ (σ.symm a)

lemma wvec_dot (f : Dist) (σ : Equiv.Perm (Fin n)) (Z : Fin n → ℝ) :
    ∑ a, wvec ν f σ a * Z a = ∑ k, wts ν f.φ σ k * Z (σ k) := by
  rw [← Equiv.sum_comp σ]
  simp [wvec]

lemma rho_int (f : Dist) {M : ℝ} (Z : Fin n → ℝ) :
    IntervalIntegrable (fun s => f.φ (ν.real {k | s < Z k})) volume 0 M :=
  (integrand_anti ν f Z).antitoneOn _ |>.intervalIntegrable

/-- every weight vector gives a lower bound (f concave) -/
lemma wdot_le (f : Dist) (hf : ConcaveOn ℝ (Icc 0 1) f.φ) (σ : Equiv.Perm (Fin n)) {M : ℝ}
    (hM0 : 0 ≤ M) (Z : Fin n → ℝ) (hZ : ∀ a, Z a ∈ Icc 0 M) :
    ∑ a, wvec ν f σ a * Z a ≤ rho ν f M Z := by
  rw [wvec_dot]
  exact (sum_le_choquet ν hf f.zero σ Z hM0 (fun a => (hZ a).1) (fun a => (hZ a).2)
    (rho_int ν f Z)).1

/-- sorting orders attain it -/
lemma wdot_eq (f : Dist) (σ : Equiv.Perm (Fin n)) {M : ℝ} (hM0 : 0 ≤ M) (Z : Fin n → ℝ)
    (hZ : ∀ a, Z a ∈ Icc 0 M) (hs : Antitone (Z ∘ σ)) :
    ∑ a, wvec ν f σ a * Z a = rho ν f M Z := by
  rw [wvec_dot, rho_sorted ν f σ Z hM0 (fun a => (hZ a).1) (fun a => (hZ a).2) hs]

lemma exists_sort (Z : Fin n → ℝ) : ∃ σ : Equiv.Perm (Fin n), Antitone (Z ∘ σ) := by
  refine ⟨Fin.revPerm.trans (Tuple.sort Z), ?_⟩
  intro k l hkl
  exact Tuple.monotone_sort Z (Fin.rev_le_rev.2 hkl)

lemma Zd_affine (ξ y : Fin n → ℝ) (x : Fin L → ℝ) (d e : Fin L → ℝ) (s t : ℝ) (hst : s + t = 1) :
    Zd ξ y x (s • d + t • e) = s • Zd ξ y x d + t • Zd ξ y x e := by
  funext a
  simp only [Zd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : ∑ j, (if x j ≤ ξ a then s * d j + t * e j else 0)
      = s * ∑ j, (if x j ≤ ξ a then d j else 0) + t * ∑ j, (if x j ≤ ξ a then e j else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_); split_ifs <;> ring
  rw [this]
  have : ξ a = (s + t) * ξ a := by rw [hst, one_mul]
  nlinarith [this]

/-- **ins:prop:A3**, convexity: `J` is convex on the box of increments (f concave). -/
theorem J_convex (f g : Dist) (hf : ConcaveOn ℝ (Icc 0 1) f.φ) (ρ : ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (ξ y : Fin n → ℝ) (x D : Fin L → ℝ)
    (hZ : ∀ d ∈ box D, ∀ a, Zd ξ y x d a ∈ Icc 0 M) :
    ConvexOn ℝ (box D) (Jd ν f g ρ M ξ y x) := by
  have hbox : Convex ℝ (box D) := by
    intro d hd e he s t hs ht hst j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hd j; have h2 := he j
    constructor
    · nlinarith
    · nlinarith
  refine ⟨hbox, fun d hd e he s t hs ht hst => ?_⟩
  have hm := hbox hd he hs ht hst
  obtain ⟨σ, hσ⟩ := exists_sort (Zd ξ y x (s • d + t • e))
  have hr := wdot_eq ν f σ hM0 _ (hZ _ hm) hσ
  have h1 := wdot_le ν f hf σ hM0 _ (hZ d hd)
  have h2 := wdot_le ν f hf σ hM0 _ (hZ e he)
  have hval : ∑ a, wvec ν f σ a * Zd ξ y x (s • d + t • e) a
      = s * ∑ a, wvec ν f σ a * Zd ξ y x d a + t * ∑ a, wvec ν f σ a * Zd ξ y x e a := by
    rw [Zd_affine ξ y x d e s t hst]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_); ring
  have hprem : (1 + ρ) * ∑ j, g.φ (Sx ν ξ x j) * (s • d + t • e) j
      = s * ((1 + ρ) * ∑ j, g.φ (Sx ν ξ x j) * d j) + t * ((1 + ρ) * ∑ j, g.φ (Sx ν ξ x j) * e j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_); ring
  simp only [Jd, smul_eq_mul]
  rw [hprem, ← hr, hval]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

/-- the multiplier function `m_Q j = (1+ρ) g(S_j) - E_Q[Y 1{X ≥ x_j}]` -/
noncomputable def mQ (g : Dist) (ρ : ℝ) (ξ y : Fin n → ℝ) (x : Fin L → ℝ) (Q : Fin n → ℝ) (j : Fin L) : ℝ :=
  (1 + ρ) * g.φ (Sx ν ξ x j) - ∑ a, Q a * (y a * (if x j ≤ ξ a then 1 else 0))

/-- **ins:prop:A3**, sufficiency ("if" half): a probability vector `Q = Σ λ_σ w^σ` over orderings
sorting `Z(d*)` decreasingly, with the sign conditions on `m_Q`, certifies that `d*` minimises `J`
over the box. -/
theorem A3_suff (f g : Dist) (hf : ConcaveOn ℝ (Icc 0 1) f.φ) (ρ : ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (ξ y : Fin n → ℝ) (x D : Fin L → ℝ)
    (hZ : ∀ d ∈ box D, ∀ a, Zd ξ y x d a ∈ Icc 0 M)
    (ds : Fin L → ℝ) (hds : ds ∈ box D)
    (lam : Equiv.Perm (Fin n) → ℝ) (hlam0 : ∀ σ, 0 ≤ lam σ) (hlam1 : ∑ σ, lam σ = 1)
    (hsort : ∀ σ, 0 < lam σ → Antitone (Zd ξ y x ds ∘ σ))
    (hsign : ∀ j, (0 < ds j → mQ ν g ρ ξ y x (fun a => ∑ σ, lam σ * wvec ν f σ a) j ≤ 0) ∧
      (ds j < D j → 0 ≤ mQ ν g ρ ξ y x (fun a => ∑ σ, lam σ * wvec ν f σ a) j)) :
    ∀ d ∈ box D, Jd ν f g ρ M ξ y x ds ≤ Jd ν f g ρ M ξ y x d := by
  intro d hd
  set Q : Fin n → ℝ := fun a => ∑ σ, lam σ * wvec ν f σ a with hQ
  -- E_Q Z is a lower bound of ρ_f(Z), with equality at d*
  have dotQ : ∀ Z : Fin n → ℝ, ∑ a, Q a * Z a = ∑ σ, lam σ * ∑ a, wvec ν f σ a * Z a := by
    intro Z
    simp only [hQ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun a _ => by ring))
  have low : ∑ a, Q a * Zd ξ y x d a ≤ rho ν f M (Zd ξ y x d) := by
    rw [dotQ]
    calc ∑ σ, lam σ * ∑ a, wvec ν f σ a * Zd ξ y x d a
        ≤ ∑ σ, lam σ * rho ν f M (Zd ξ y x d) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
            (wdot_le ν f hf σ hM0 _ (hZ d hd)) (hlam0 σ)
      _ = rho ν f M (Zd ξ y x d) := by rw [← Finset.sum_mul, hlam1, one_mul]
  have eqs : ∑ a, Q a * Zd ξ y x ds a = rho ν f M (Zd ξ y x ds) := by
    rw [dotQ]
    calc ∑ σ, lam σ * ∑ a, wvec ν f σ a * Zd ξ y x ds a
        = ∑ σ, lam σ * rho ν f M (Zd ξ y x ds) := by
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          rcases (hlam0 σ).lt_or_eq with h | h
          · rw [wdot_eq ν f σ hM0 _ (hZ ds hds) (hsort σ h)]
          · rw [← h]; ring
      _ = rho ν f M (Zd ξ y x ds) := by rw [← Finset.sum_mul, hlam1, one_mul]
  -- E_Q Z(d) + premium is affine in d with slopes m_Q
  have lin : ∀ e : Fin L → ℝ, ∑ a, Q a * Zd ξ y x e a + (1 + ρ) * ∑ j, g.φ (Sx ν ξ x j) * e j
      = ∑ a, Q a * ξ a + ∑ j, mQ ν g ρ ξ y x Q j * e j := by
    intro e
    simp only [Zd, mQ, mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.mul_sum, Finset.sum_mul]
    have : ∑ a, ∑ j, Q a * (y a * (if x j ≤ ξ a then e j else 0))
        = ∑ j, ∑ a, Q a * (y a * (if x j ≤ ξ a then 1 else 0)) * e j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ => ?_))
      split_ifs <;> ring
    rw [this]
    have : ∑ j, (1 + ρ) * (g.φ (Sx ν ξ x j) * e j) = ∑ j, (1 + ρ) * g.φ (Sx ν ξ x j) * e j :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]
    ring
  have step : ∑ j, mQ ν g ρ ξ y x Q j * ds j ≤ ∑ j, mQ ν g ρ ξ y x Q j * d j := by
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨s1, s2⟩ := hsign j
    have b1 := hd j; have b2 := hds j
    rcases le_or_gt (ds j) (d j) with h | h
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [h']
      · have := s2 (lt_of_lt_of_le h' b1.2)
        nlinarith
    · have := s1 (lt_of_le_of_lt b1.1 h)
      nlinarith
  have e1 := lin ds
  have e2 := lin d
  simp only [Jd]
  linarith

end InsA3

#print axioms InsA3.J_convex
#print axioms InsA3.A3_suff
